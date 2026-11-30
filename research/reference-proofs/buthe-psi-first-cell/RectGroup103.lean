module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup103
private theorem s47129x0_1 : Sum (candidate 47129) 1 191 487 := checked (by decide +kernel)
private theorem p47129x0_1 : Sum (page 47129) 0 32 19553 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47129x1_2 : Sum (page 47129) 32 32 (-15804) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47129x0_2 : Sum (page 47129) 0 64 3749 := join (a:=0) (n:=32) (m:=32) (z:=19553) (w:=(-15804)) p47129x0_1 p47129x1_2
private theorem p47129x2_3 : Sum (page 47129) 64 32 (-20056) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47129x3_4 : Sum (page 47129) 96 12 16585 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47129x2_4 : Sum (page 47129) 64 44 (-3471) := join (a:=64) (n:=32) (m:=12) (z:=(-20056)) (w:=16585) p47129x2_3 p47129x3_4
private theorem p47129x0_4 : Sum (page 47129) 0 108 278 := join (a:=0) (n:=64) (m:=44) (z:=3749) (w:=(-3471)) p47129x0_2 p47129x2_4
private theorem r47129 : Mixed 47129 47130 := rect_one (certify (K:=191) (blocks:=108) (s:=487) (t:=278) (by decide +kernel) s47129x0_1 p47129x0_4 (by decide +kernel))
private theorem g47129 : Mixed 47130 47137 := from_sparse (skip_interval (n:=7) (w:=0x800a02048100e02) (by decide +kernel))
private theorem s47137x0_1 : Sum (candidate 47137) 1 191 500 := checked (by decide +kernel)
private theorem p47137x0_1 : Sum (page 47137) 0 32 19519 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47137x1_2 : Sum (page 47137) 32 32 (-15807) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47137x0_2 : Sum (page 47137) 0 64 3712 := join (a:=0) (n:=32) (m:=32) (z:=19519) (w:=(-15807)) p47137x0_1 p47137x1_2
private theorem p47137x2_3 : Sum (page 47137) 64 32 (-20035) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47137x3_4 : Sum (page 47137) 96 12 16588 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47137x2_4 : Sum (page 47137) 64 44 (-3447) := join (a:=64) (n:=32) (m:=12) (z:=(-20035)) (w:=16588) p47137x2_3 p47137x3_4
private theorem p47137x0_4 : Sum (page 47137) 0 108 265 := join (a:=0) (n:=64) (m:=44) (z:=3712) (w:=(-3447)) p47137x0_2 p47137x2_4
private theorem r47137 : Mixed 47137 47138 := rect_one (certify (K:=191) (blocks:=108) (s:=500) (t:=265) (by decide +kernel) s47137x0_1 p47137x0_4 (by decide +kernel))
private theorem g47137 : Mixed 47138 47143 := from_sparse (skip_interval (n:=5) (w:=0x2088100602) (by decide +kernel))
private theorem s47143x0_1 : Sum (candidate 47143) 1 191 507 := checked (by decide +kernel)
private theorem p47143x0_1 : Sum (page 47143) 0 32 19504 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47143x1_2 : Sum (page 47143) 32 32 (-15776) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47143x0_2 : Sum (page 47143) 0 64 3728 := join (a:=0) (n:=32) (m:=32) (z:=19504) (w:=(-15776)) p47143x0_1 p47143x1_2
private theorem p47143x2_3 : Sum (page 47143) 64 32 (-20053) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47143x3_4 : Sum (page 47143) 96 12 16583 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47143x2_4 : Sum (page 47143) 64 44 (-3470) := join (a:=64) (n:=32) (m:=12) (z:=(-20053)) (w:=16583) p47143x2_3 p47143x3_4
private theorem p47143x0_4 : Sum (page 47143) 0 108 258 := join (a:=0) (n:=64) (m:=44) (z:=3728) (w:=(-3470)) p47143x0_2 p47143x2_4
private theorem r47143 : Mixed 47143 47144 := rect_one (certify (K:=191) (blocks:=108) (s:=507) (t:=258) (by decide +kernel) s47143x0_1 p47143x0_4 (by decide +kernel))
private theorem g47143 : Mixed 47144 47147 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s47147x0_1 : Sum (candidate 47147) 1 191 489 := checked (by decide +kernel)
private theorem p47147x0_1 : Sum (page 47147) 0 32 19552 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47147x1_2 : Sum (page 47147) 32 32 (-15783) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47147x0_2 : Sum (page 47147) 0 64 3769 := join (a:=0) (n:=32) (m:=32) (z:=19552) (w:=(-15783)) p47147x0_1 p47147x1_2
private theorem p47147x2_3 : Sum (page 47147) 64 32 (-20077) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47147x3_4 : Sum (page 47147) 96 12 16584 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47147x2_4 : Sum (page 47147) 64 44 (-3493) := join (a:=64) (n:=32) (m:=12) (z:=(-20077)) (w:=16584) p47147x2_3 p47147x3_4
private theorem p47147x0_4 : Sum (page 47147) 0 108 276 := join (a:=0) (n:=64) (m:=44) (z:=3769) (w:=(-3493)) p47147x0_2 p47147x2_4
private theorem r47147 : Mixed 47147 47148 := rect_one (certify (K:=191) (blocks:=108) (s:=489) (t:=276) (by decide +kernel) s47147x0_1 p47147x0_4 (by decide +kernel))
private theorem g47147 : Mixed 47148 47149 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s47149x0_1 : Sum (candidate 47149) 1 191 462 := checked (by decide +kernel)
private theorem p47149x0_1 : Sum (page 47149) 0 32 19560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47149x1_2 : Sum (page 47149) 32 32 (-15796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47149x0_2 : Sum (page 47149) 0 64 3764 := join (a:=0) (n:=32) (m:=32) (z:=19560) (w:=(-15796)) p47149x0_1 p47149x1_2
private theorem p47149x2_3 : Sum (page 47149) 64 32 (-20051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47149x3_4 : Sum (page 47149) 96 12 16590 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47149x2_4 : Sum (page 47149) 64 44 (-3461) := join (a:=64) (n:=32) (m:=12) (z:=(-20051)) (w:=16590) p47149x2_3 p47149x3_4
private theorem p47149x0_4 : Sum (page 47149) 0 108 303 := join (a:=0) (n:=64) (m:=44) (z:=3764) (w:=(-3461)) p47149x0_2 p47149x2_4
private theorem r47149 : Mixed 47149 47150 := rect_one (certify (K:=191) (blocks:=108) (s:=462) (t:=303) (by decide +kernel) s47149x0_1 p47149x0_4 (by decide +kernel))
private theorem g47149 : Mixed 47150 47161 := from_sparse (skip_interval (n:=11) (w:=0x200e02018100a021e8401202) (by decide +kernel))
private theorem s47161x0_1 : Sum (candidate 47161) 1 191 423 := checked (by decide +kernel)
private theorem p47161x0_1 : Sum (page 47161) 0 32 19546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47161x1_2 : Sum (page 47161) 32 32 (-15766) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47161x0_2 : Sum (page 47161) 0 64 3780 := join (a:=0) (n:=32) (m:=32) (z:=19546) (w:=(-15766)) p47161x0_1 p47161x1_2
private theorem p47161x2_3 : Sum (page 47161) 64 32 (-20034) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47161x3_4 : Sum (page 47161) 96 12 16596 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47161x2_4 : Sum (page 47161) 64 44 (-3438) := join (a:=64) (n:=32) (m:=12) (z:=(-20034)) (w:=16596) p47161x2_3 p47161x3_4
private theorem p47161x0_4 : Sum (page 47161) 0 108 342 := join (a:=0) (n:=64) (m:=44) (z:=3780) (w:=(-3438)) p47161x0_2 p47161x2_4
private theorem r47161 : Mixed 47161 47162 := rect_one (certify (K:=191) (blocks:=108) (s:=423) (t:=342) (by decide +kernel) s47161x0_1 p47161x0_4 (by decide +kernel))
private theorem g47161 : Mixed 47162 47189 := from_sparse (skip_interval (n:=27) (w:=0x101202028403a020181016020682006020381056020d900ca02028100602) (by decide +kernel))
private theorem s47189x0_1 : Sum (candidate 47189) 1 191 444 := checked (by decide +kernel)
private theorem p47189x0_1 : Sum (page 47189) 0 32 19469 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47189x1_2 : Sum (page 47189) 32 32 (-15674) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47189x0_2 : Sum (page 47189) 0 64 3795 := join (a:=0) (n:=32) (m:=32) (z:=19469) (w:=(-15674)) p47189x0_1 p47189x1_2
private theorem p47189x2_3 : Sum (page 47189) 64 32 (-20035) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47189x3_4 : Sum (page 47189) 96 12 16561 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47189x2_4 : Sum (page 47189) 64 44 (-3474) := join (a:=64) (n:=32) (m:=12) (z:=(-20035)) (w:=16561) p47189x2_3 p47189x3_4
private theorem p47189x0_4 : Sum (page 47189) 0 108 321 := join (a:=0) (n:=64) (m:=44) (z:=3795) (w:=(-3474)) p47189x0_2 p47189x2_4
private theorem r47189 : Mixed 47189 47190 := rect_one (certify (K:=191) (blocks:=108) (s:=444) (t:=321) (by decide +kernel) s47189x0_1 p47189x0_4 (by decide +kernel))
private theorem g47189 : Mixed 47190 47207 := from_sparse (skip_interval (n:=17) (w:=0x2048101a02038800602368100a02018205202) (by decide +kernel))
private theorem s47207x0_1 : Sum (candidate 47207) 1 191 491 := checked (by decide +kernel)
private theorem p47207x0_1 : Sum (page 47207) 0 32 19528 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47207x1_2 : Sum (page 47207) 32 32 (-15655) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47207x0_2 : Sum (page 47207) 0 64 3873 := join (a:=0) (n:=32) (m:=32) (z:=19528) (w:=(-15655)) p47207x0_1 p47207x1_2
private theorem p47207x2_3 : Sum (page 47207) 64 32 (-20123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47207x3_4 : Sum (page 47207) 96 12 16524 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47207x2_4 : Sum (page 47207) 64 44 (-3599) := join (a:=64) (n:=32) (m:=12) (z:=(-20123)) (w:=16524) p47207x2_3 p47207x3_4
private theorem p47207x0_4 : Sum (page 47207) 0 108 274 := join (a:=0) (n:=64) (m:=44) (z:=3873) (w:=(-3599)) p47207x0_2 p47207x2_4
private theorem r47207 : Mixed 47207 47208 := rect_one (certify (K:=191) (blocks:=108) (s:=491) (t:=274) (by decide +kernel) s47207x0_1 p47207x0_4 (by decide +kernel))
private theorem g47207 : Mixed 47208 47221 := from_sparse (skip_interval (n:=13) (w:=0x40b8080610028083e04018082208) (by decide +kernel))
private theorem s47221x0_1 : Sum (candidate 47221) 1 191 446 := checked (by decide +kernel)
private theorem p47221x0_1 : Sum (page 47221) 0 32 19538 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47221x1_2 : Sum (page 47221) 32 32 (-15673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47221x0_2 : Sum (page 47221) 0 64 3865 := join (a:=0) (n:=32) (m:=32) (z:=19538) (w:=(-15673)) p47221x0_1 p47221x1_2
private theorem p47221x2_3 : Sum (page 47221) 64 32 (-20077) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47221x3_4 : Sum (page 47221) 96 12 16531 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47221x2_4 : Sum (page 47221) 64 44 (-3546) := join (a:=64) (n:=32) (m:=12) (z:=(-20077)) (w:=16531) p47221x2_3 p47221x3_4
private theorem p47221x0_4 : Sum (page 47221) 0 108 319 := join (a:=0) (n:=64) (m:=44) (z:=3865) (w:=(-3546)) p47221x0_2 p47221x2_4
private theorem r47221 : Mixed 47221 47222 := rect_one (certify (K:=191) (blocks:=108) (s:=446) (t:=319) (by decide +kernel) s47221x0_1 p47221x0_4 (by decide +kernel))
private theorem g47221 : Mixed 47222 47237 := from_sparse (skip_interval (n:=15) (w:=0x1006024aa00920201810a6020c820a202) (by decide +kernel))
private theorem s47237x0_1 : Sum (candidate 47237) 1 191 532 := checked (by decide +kernel)
private theorem p47237x0_1 : Sum (page 47237) 0 32 19515 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47237x1_2 : Sum (page 47237) 32 32 (-15729) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47237x0_2 : Sum (page 47237) 0 64 3786 := join (a:=0) (n:=32) (m:=32) (z:=19515) (w:=(-15729)) p47237x0_1 p47237x1_2
private theorem p47237x2_3 : Sum (page 47237) 64 32 (-20081) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47237x3_4 : Sum (page 47237) 96 12 16528 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47237x2_4 : Sum (page 47237) 64 44 (-3553) := join (a:=64) (n:=32) (m:=12) (z:=(-20081)) (w:=16528) p47237x2_3 p47237x3_4
private theorem p47237x0_4 : Sum (page 47237) 0 108 233 := join (a:=0) (n:=64) (m:=44) (z:=3786) (w:=(-3553)) p47237x0_2 p47237x2_4
private theorem r47237 : Mixed 47237 47238 := rect_one (certify (K:=191) (blocks:=108) (s:=532) (t:=233) (by decide +kernel) s47237x0_1 p47237x0_4 (by decide +kernel))
private theorem g47237 : Mixed 47238 47251 := from_sparse (skip_interval (n:=13) (w:=0x2128400602028100e0204820c202) (by decide +kernel))
private theorem s47251x0_1 : Sum (candidate 47251) 1 191 653 := checked (by decide +kernel)
private theorem p47251x0_1 : Sum (page 47251) 0 32 19437 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47251x1_2 : Sum (page 47251) 32 32 (-15783) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47251x0_2 : Sum (page 47251) 0 64 3654 := join (a:=0) (n:=32) (m:=32) (z:=19437) (w:=(-15783)) p47251x0_1 p47251x1_2
private theorem p47251x2_3 : Sum (page 47251) 64 32 (-20065) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47251x3_4 : Sum (page 47251) 96 12 16523 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47251x2_4 : Sum (page 47251) 64 44 (-3542) := join (a:=64) (n:=32) (m:=12) (z:=(-20065)) (w:=16523) p47251x2_3 p47251x3_4
private theorem p47251x0_4 : Sum (page 47251) 0 108 112 := join (a:=0) (n:=64) (m:=44) (z:=3654) (w:=(-3542)) p47251x0_2 p47251x2_4
private theorem r47251 : Mixed 47251 47252 := rect_one (certify (K:=191) (blocks:=108) (s:=653) (t:=112) (by decide +kernel) s47251x0_1 p47251x0_4 (by decide +kernel))
private theorem g47251 : Mixed 47252 47269 := from_sparse (skip_interval (n:=17) (w:=0x40580806204b8094e04048080e08028080604) (by decide +kernel))
private theorem s47269x0_1 : Sum (candidate 47269) 1 191 617 := checked (by decide +kernel)
private theorem p47269x0_1 : Sum (page 47269) 0 32 19467 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47269x1_2 : Sum (page 47269) 32 32 (-15724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47269x0_2 : Sum (page 47269) 0 64 3743 := join (a:=0) (n:=32) (m:=32) (z:=19467) (w:=(-15724)) p47269x0_1 p47269x1_2
private theorem p47269x2_3 : Sum (page 47269) 64 32 (-20064) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47269x3_4 : Sum (page 47269) 96 12 16469 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47269x2_4 : Sum (page 47269) 64 44 (-3595) := join (a:=64) (n:=32) (m:=12) (z:=(-20064)) (w:=16469) p47269x2_3 p47269x3_4
private theorem p47269x0_4 : Sum (page 47269) 0 108 148 := join (a:=0) (n:=64) (m:=44) (z:=3743) (w:=(-3595)) p47269x0_2 p47269x2_4
private theorem r47269 : Mixed 47269 47270 := rect_one (certify (K:=191) (blocks:=108) (s:=617) (t:=148) (by decide +kernel) s47269x0_1 p47269x0_4 (by decide +kernel))
private theorem g47269 : Mixed 47270 47279 := from_sparse (skip_interval (n:=9) (w:=0x20d8103202148200602) (by decide +kernel))
private theorem s47279x0_1 : Sum (candidate 47279) 1 191 528 := checked (by decide +kernel)
private theorem p47279x0_1 : Sum (page 47279) 0 32 19504 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47279x1_2 : Sum (page 47279) 32 32 (-15714) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47279x0_2 : Sum (page 47279) 0 64 3790 := join (a:=0) (n:=32) (m:=32) (z:=19504) (w:=(-15714)) p47279x0_1 p47279x1_2
private theorem p47279x2_3 : Sum (page 47279) 64 32 (-20015) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47279x3_4 : Sum (page 47279) 96 12 16462 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47279x2_4 : Sum (page 47279) 64 44 (-3553) := join (a:=64) (n:=32) (m:=12) (z:=(-20015)) (w:=16462) p47279x2_3 p47279x3_4
private theorem p47279x0_4 : Sum (page 47279) 0 108 237 := join (a:=0) (n:=64) (m:=44) (z:=3790) (w:=(-3553)) p47279x0_2 p47279x2_4
private theorem r47279 : Mixed 47279 47280 := rect_one (certify (K:=191) (blocks:=108) (s:=528) (t:=237) (by decide +kernel) s47279x0_1 p47279x0_4 (by decide +kernel))
private theorem g47279 : Mixed 47280 47287 := from_sparse (skip_interval (n:=7) (w:=0x80a04018081a10) (by decide +kernel))
private theorem s47287x0_1 : Sum (candidate 47287) 1 191 488 := checked (by decide +kernel)
private theorem p47287x0_1 : Sum (page 47287) 0 32 19524 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47287x1_2 : Sum (page 47287) 32 32 (-15741) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47287x0_2 : Sum (page 47287) 0 64 3783 := join (a:=0) (n:=32) (m:=32) (z:=19524) (w:=(-15741)) p47287x0_1 p47287x1_2
private theorem p47287x2_3 : Sum (page 47287) 64 32 (-19977) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47287x3_4 : Sum (page 47287) 96 12 16471 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47287x2_4 : Sum (page 47287) 64 44 (-3506) := join (a:=64) (n:=32) (m:=12) (z:=(-19977)) (w:=16471) p47287x2_3 p47287x3_4
private theorem p47287x0_4 : Sum (page 47287) 0 108 277 := join (a:=0) (n:=64) (m:=44) (z:=3783) (w:=(-3506)) p47287x0_2 p47287x2_4
private theorem r47287 : Mixed 47287 47288 := rect_one (certify (K:=191) (blocks:=108) (s:=488) (t:=277) (by decide +kernel) s47287x0_1 p47287x0_4 (by decide +kernel))
private theorem g47287 : Mixed 47288 47293 := from_sparse (skip_interval (n:=5) (w:=0x4418080608) (by decide +kernel))
private theorem s47293x0_1 : Sum (candidate 47293) 1 191 488 := checked (by decide +kernel)
private theorem p47293x0_1 : Sum (page 47293) 0 32 19528 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47293x1_2 : Sum (page 47293) 32 32 (-15717) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47293x0_2 : Sum (page 47293) 0 64 3811 := join (a:=0) (n:=32) (m:=32) (z:=19528) (w:=(-15717)) p47293x0_1 p47293x1_2
private theorem p47293x2_3 : Sum (page 47293) 64 32 (-20004) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47293x3_4 : Sum (page 47293) 96 12 16470 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47293x2_4 : Sum (page 47293) 64 44 (-3534) := join (a:=64) (n:=32) (m:=12) (z:=(-20004)) (w:=16470) p47293x2_3 p47293x3_4
private theorem p47293x0_4 : Sum (page 47293) 0 108 277 := join (a:=0) (n:=64) (m:=44) (z:=3811) (w:=(-3534)) p47293x0_2 p47293x2_4
private theorem r47293 : Mixed 47293 47294 := rect_one (certify (K:=191) (blocks:=108) (s:=488) (t:=277) (by decide +kernel) s47293x0_1 p47293x0_4 (by decide +kernel))
private theorem g47293 : Mixed 47294 47297 := from_sparse (skip_interval (n:=3) (w:=0x1001202) (by decide +kernel))
private theorem s47297x0_1 : Sum (candidate 47297) 1 191 471 := checked (by decide +kernel)
private theorem p47297x0_1 : Sum (page 47297) 0 32 19502 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47297x1_2 : Sum (page 47297) 32 32 (-15678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47297x0_2 : Sum (page 47297) 0 64 3824 := join (a:=0) (n:=32) (m:=32) (z:=19502) (w:=(-15678)) p47297x0_1 p47297x1_2
private theorem p47297x2_3 : Sum (page 47297) 64 32 (-19984) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47297x3_4 : Sum (page 47297) 96 12 16454 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47297x2_4 : Sum (page 47297) 64 44 (-3530) := join (a:=64) (n:=32) (m:=12) (z:=(-19984)) (w:=16454) p47297x2_3 p47297x3_4
private theorem p47297x0_4 : Sum (page 47297) 0 108 294 := join (a:=0) (n:=64) (m:=44) (z:=3824) (w:=(-3530)) p47297x0_2 p47297x2_4
private theorem r47297 : Mixed 47297 47298 := rect_one (certify (K:=191) (blocks:=108) (s:=471) (t:=294) (by decide +kernel) s47297x0_1 p47297x0_4 (by decide +kernel))
private theorem g47297 : Mixed 47298 47303 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s47303x0_1 : Sum (candidate 47303) 1 191 453 := checked (by decide +kernel)
private theorem p47303x0_1 : Sum (page 47303) 0 32 19454 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47303x1_2 : Sum (page 47303) 32 32 (-15631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47303x0_2 : Sum (page 47303) 0 64 3823 := join (a:=0) (n:=32) (m:=32) (z:=19454) (w:=(-15631)) p47303x0_1 p47303x1_2
private theorem p47303x2_3 : Sum (page 47303) 64 32 (-19976) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47303x3_4 : Sum (page 47303) 96 12 16465 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47303x2_4 : Sum (page 47303) 64 44 (-3511) := join (a:=64) (n:=32) (m:=12) (z:=(-19976)) (w:=16465) p47303x2_3 p47303x3_4
private theorem p47303x0_4 : Sum (page 47303) 0 108 312 := join (a:=0) (n:=64) (m:=44) (z:=3823) (w:=(-3511)) p47303x0_2 p47303x2_4
private theorem r47303 : Mixed 47303 47304 := rect_one (certify (K:=191) (blocks:=108) (s:=453) (t:=312) (by decide +kernel) s47303x0_1 p47303x0_4 (by decide +kernel))
private theorem g47303 : Mixed 47304 47309 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s47309x0_1 : Sum (candidate 47309) 1 191 460 := checked (by decide +kernel)
private theorem p47309x0_1 : Sum (page 47309) 0 32 19420 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47309x1_2 : Sum (page 47309) 32 32 (-15626) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47309x0_2 : Sum (page 47309) 0 64 3794 := join (a:=0) (n:=32) (m:=32) (z:=19420) (w:=(-15626)) p47309x0_1 p47309x1_2
private theorem p47309x2_3 : Sum (page 47309) 64 32 (-19949) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47309x3_4 : Sum (page 47309) 96 12 16460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47309x2_4 : Sum (page 47309) 64 44 (-3489) := join (a:=64) (n:=32) (m:=12) (z:=(-19949)) (w:=16460) p47309x2_3 p47309x3_4
private theorem p47309x0_4 : Sum (page 47309) 0 108 305 := join (a:=0) (n:=64) (m:=44) (z:=3794) (w:=(-3489)) p47309x0_2 p47309x2_4
private theorem r47309 : Mixed 47309 47310 := rect_one (certify (K:=191) (blocks:=108) (s:=460) (t:=305) (by decide +kernel) s47309x0_1 p47309x0_4 (by decide +kernel))
private theorem g47309 : Mixed 47310 47317 := from_sparse (skip_interval (n:=7) (w:=0x100a0204840f202) (by decide +kernel))
private theorem s47317x0_1 : Sum (candidate 47317) 1 191 458 := checked (by decide +kernel)
private theorem p47317x0_1 : Sum (page 47317) 0 32 19389 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47317x1_2 : Sum (page 47317) 32 32 (-15606) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47317x0_2 : Sum (page 47317) 0 64 3783 := join (a:=0) (n:=32) (m:=32) (z:=19389) (w:=(-15606)) p47317x0_1 p47317x1_2
private theorem p47317x2_3 : Sum (page 47317) 64 32 (-19941) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47317x3_4 : Sum (page 47317) 96 12 16465 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47317x2_4 : Sum (page 47317) 64 44 (-3476) := join (a:=64) (n:=32) (m:=12) (z:=(-19941)) (w:=16465) p47317x2_3 p47317x3_4
private theorem p47317x0_4 : Sum (page 47317) 0 108 307 := join (a:=0) (n:=64) (m:=44) (z:=3783) (w:=(-3476)) p47317x0_2 p47317x2_4
private theorem r47317 : Mixed 47317 47318 := rect_one (certify (K:=191) (blocks:=108) (s:=458) (t:=307) (by decide +kernel) s47317x0_1 p47317x0_4 (by decide +kernel))
private theorem g47317 : Mixed 47318 47339 := from_sparse (skip_interval (n:=21) (w:=0x2018200a02058103602098800e02018104a02278200602) (by decide +kernel))
private theorem s47339x0_1 : Sum (candidate 47339) 1 191 466 := checked (by decide +kernel)
private theorem p47339x0_1 : Sum (page 47339) 0 32 19452 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47339x1_2 : Sum (page 47339) 32 32 (-15684) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47339x0_2 : Sum (page 47339) 0 64 3768 := join (a:=0) (n:=32) (m:=32) (z:=19452) (w:=(-15684)) p47339x0_1 p47339x1_2
private theorem p47339x2_3 : Sum (page 47339) 64 32 (-19951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47339x3_4 : Sum (page 47339) 96 12 16482 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47339x2_4 : Sum (page 47339) 64 44 (-3469) := join (a:=64) (n:=32) (m:=12) (z:=(-19951)) (w:=16482) p47339x2_3 p47339x3_4
private theorem p47339x0_4 : Sum (page 47339) 0 108 299 := join (a:=0) (n:=64) (m:=44) (z:=3768) (w:=(-3469)) p47339x0_2 p47339x2_4
private theorem r47339 : Mixed 47339 47340 := rect_one (certify (K:=191) (blocks:=108) (s:=466) (t:=299) (by decide +kernel) s47339x0_1 p47339x0_4 (by decide +kernel))
private theorem g47339 : Mixed 47340 47351 := from_sparse (skip_interval (n:=11) (w:=0x81204388080a10018080e04) (by decide +kernel))
private theorem s47351x0_1 : Sum (candidate 47351) 1 190 463 := checked (by decide +kernel)
private theorem p47351x0_1 : Sum (page 47351) 0 32 19469 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47351x1_2 : Sum (page 47351) 32 32 (-15697) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47351x0_2 : Sum (page 47351) 0 64 3772 := join (a:=0) (n:=32) (m:=32) (z:=19469) (w:=(-15697)) p47351x0_1 p47351x1_2
private theorem p47351x2_3 : Sum (page 47351) 64 32 (-19952) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47351x3_4 : Sum (page 47351) 96 12 16478 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47351x2_4 : Sum (page 47351) 64 44 (-3474) := join (a:=64) (n:=32) (m:=12) (z:=(-19952)) (w:=16478) p47351x2_3 p47351x3_4
private theorem p47351x0_4 : Sum (page 47351) 0 108 298 := join (a:=0) (n:=64) (m:=44) (z:=3772) (w:=(-3474)) p47351x0_2 p47351x2_4
private theorem r47351 : Mixed 47351 47352 := rect_one (certify (K:=190) (blocks:=108) (s:=463) (t:=298) (by decide +kernel) s47351x0_1 p47351x0_4 (by decide +kernel))
private theorem g47351 : Mixed 47352 47353 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s47353x0_1 : Sum (candidate 47353) 1 190 466 := checked (by decide +kernel)
private theorem p47353x0_1 : Sum (page 47353) 0 32 19436 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47353x1_2 : Sum (page 47353) 32 32 (-15677) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47353x0_2 : Sum (page 47353) 0 64 3759 := join (a:=0) (n:=32) (m:=32) (z:=19436) (w:=(-15677)) p47353x0_1 p47353x1_2
private theorem p47353x2_3 : Sum (page 47353) 64 32 (-19956) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47353x3_4 : Sum (page 47353) 96 12 16492 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47353x2_4 : Sum (page 47353) 64 44 (-3464) := join (a:=64) (n:=32) (m:=12) (z:=(-19956)) (w:=16492) p47353x2_3 p47353x3_4
private theorem p47353x0_4 : Sum (page 47353) 0 108 295 := join (a:=0) (n:=64) (m:=44) (z:=3759) (w:=(-3464)) p47353x0_2 p47353x2_4
private theorem r47353 : Mixed 47353 47354 := rect_one (certify (K:=190) (blocks:=108) (s:=466) (t:=295) (by decide +kernel) s47353x0_1 p47353x0_4 (by decide +kernel))
private theorem g47353 : Mixed 47354 47363 := from_sparse (skip_interval (n:=9) (w:=0x201ae41a020b8100602) (by decide +kernel))
private theorem s47363x0_1 : Sum (candidate 47363) 1 190 481 := checked (by decide +kernel)
private theorem p47363x0_1 : Sum (page 47363) 0 32 19450 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47363x1_2 : Sum (page 47363) 32 32 (-15708) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47363x0_2 : Sum (page 47363) 0 64 3742 := join (a:=0) (n:=32) (m:=32) (z:=19450) (w:=(-15708)) p47363x0_1 p47363x1_2
private theorem p47363x2_3 : Sum (page 47363) 64 32 (-19972) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47363x3_4 : Sum (page 47363) 96 12 16510 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47363x2_4 : Sum (page 47363) 64 44 (-3462) := join (a:=64) (n:=32) (m:=12) (z:=(-19972)) (w:=16510) p47363x2_3 p47363x3_4
private theorem p47363x0_4 : Sum (page 47363) 0 108 280 := join (a:=0) (n:=64) (m:=44) (z:=3742) (w:=(-3462)) p47363x0_2 p47363x2_4
private theorem r47363 : Mixed 47363 47364 := rect_one (certify (K:=190) (blocks:=108) (s:=481) (t:=280) (by decide +kernel) s47363x0_1 p47363x0_4 (by decide +kernel))
private theorem g47363 : Mixed 47364 47381 := from_sparse (skip_interval (n:=17) (w:=0x40180816103e80806043f8080e08048080a04) (by decide +kernel))
private theorem s47381x0_1 : Sum (candidate 47381) 1 190 446 := checked (by decide +kernel)
private theorem p47381x0_1 : Sum (page 47381) 0 32 19400 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47381x1_2 : Sum (page 47381) 32 32 (-15614) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47381x0_2 : Sum (page 47381) 0 64 3786 := join (a:=0) (n:=32) (m:=32) (z:=19400) (w:=(-15614)) p47381x0_1 p47381x1_2
private theorem p47381x2_3 : Sum (page 47381) 64 32 (-19968) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47381x3_4 : Sum (page 47381) 96 12 16497 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47381x2_4 : Sum (page 47381) 64 44 (-3471) := join (a:=64) (n:=32) (m:=12) (z:=(-19968)) (w:=16497) p47381x2_3 p47381x3_4
private theorem p47381x0_4 : Sum (page 47381) 0 108 315 := join (a:=0) (n:=64) (m:=44) (z:=3786) (w:=(-3471)) p47381x0_2 p47381x2_4
private theorem r47381 : Mixed 47381 47382 := rect_one (certify (K:=190) (blocks:=108) (s:=446) (t:=315) (by decide +kernel) s47381x0_1 p47381x0_4 (by decide +kernel))
private theorem g47381 : Mixed 47382 47387 := from_sparse (skip_interval (n:=5) (w:=0x2208206202) (by decide +kernel))
private theorem s47387x0_1 : Sum (candidate 47387) 1 190 488 := checked (by decide +kernel)
private theorem p47387x0_1 : Sum (page 47387) 0 32 19365 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47387x1_2 : Sum (page 47387) 32 32 (-15636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47387x0_2 : Sum (page 47387) 0 64 3729 := join (a:=0) (n:=32) (m:=32) (z:=19365) (w:=(-15636)) p47387x0_1 p47387x1_2
private theorem p47387x2_3 : Sum (page 47387) 64 32 (-19967) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47387x3_4 : Sum (page 47387) 96 12 16511 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47387x2_4 : Sum (page 47387) 64 44 (-3456) := join (a:=64) (n:=32) (m:=12) (z:=(-19967)) (w:=16511) p47387x2_3 p47387x3_4
private theorem p47387x0_4 : Sum (page 47387) 0 108 273 := join (a:=0) (n:=64) (m:=44) (z:=3729) (w:=(-3456)) p47387x0_2 p47387x2_4
private theorem r47387 : Mixed 47387 47388 := rect_one (certify (K:=190) (blocks:=108) (s:=488) (t:=273) (by decide +kernel) s47387x0_1 p47387x0_4 (by decide +kernel))
private theorem g47387 : Mixed 47388 47389 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s47389x0_1 : Sum (candidate 47389) 1 190 517 := checked (by decide +kernel)
private theorem p47389x0_1 : Sum (page 47389) 0 32 19381 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47389x1_2 : Sum (page 47389) 32 32 (-15641) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47389x0_2 : Sum (page 47389) 0 64 3740 := join (a:=0) (n:=32) (m:=32) (z:=19381) (w:=(-15641)) p47389x0_1 p47389x1_2
private theorem p47389x2_3 : Sum (page 47389) 64 32 (-19997) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47389x3_4 : Sum (page 47389) 96 12 16501 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47389x2_4 : Sum (page 47389) 64 44 (-3496) := join (a:=64) (n:=32) (m:=12) (z:=(-19997)) (w:=16501) p47389x2_3 p47389x3_4
private theorem p47389x0_4 : Sum (page 47389) 0 108 244 := join (a:=0) (n:=64) (m:=44) (z:=3740) (w:=(-3496)) p47389x0_2 p47389x2_4
private theorem r47389 : Mixed 47389 47390 := rect_one (certify (K:=190) (blocks:=108) (s:=517) (t:=244) (by decide +kernel) s47389x0_1 p47389x0_4 (by decide +kernel))
private theorem g47389 : Mixed 47390 47407 := from_sparse (skip_interval (n:=17) (w:=0x2028101202358201602018100a02298800602) (by decide +kernel))
private theorem s47407x0_1 : Sum (candidate 47407) 1 190 566 := checked (by decide +kernel)
private theorem p47407x0_1 : Sum (page 47407) 0 32 19442 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47407x1_2 : Sum (page 47407) 32 32 (-15728) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47407x0_2 : Sum (page 47407) 0 64 3714 := join (a:=0) (n:=32) (m:=32) (z:=19442) (w:=(-15728)) p47407x0_1 p47407x1_2
private theorem p47407x2_3 : Sum (page 47407) 64 32 (-20029) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47407x3_4 : Sum (page 47407) 96 12 16510 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47407x2_4 : Sum (page 47407) 64 44 (-3519) := join (a:=64) (n:=32) (m:=12) (z:=(-20029)) (w:=16510) p47407x2_3 p47407x3_4
private theorem p47407x0_4 : Sum (page 47407) 0 108 195 := join (a:=0) (n:=64) (m:=44) (z:=3714) (w:=(-3519)) p47407x0_2 p47407x2_4
private theorem r47407 : Mixed 47407 47408 := rect_one (certify (K:=190) (blocks:=108) (s:=566) (t:=195) (by decide +kernel) s47407x0_1 p47407x0_4 (by decide +kernel))
private theorem g47407 : Mixed 47408 47417 := from_sparse (skip_interval (n:=9) (w:=0x8018082204038080610) (by decide +kernel))
private theorem s47417x0_1 : Sum (candidate 47417) 1 190 548 := checked (by decide +kernel)
private theorem p47417x0_1 : Sum (page 47417) 0 32 19462 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47417x1_2 : Sum (page 47417) 32 32 (-15723) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47417x0_2 : Sum (page 47417) 0 64 3739 := join (a:=0) (n:=32) (m:=32) (z:=19462) (w:=(-15723)) p47417x0_1 p47417x1_2
private theorem p47417x2_3 : Sum (page 47417) 64 32 (-20018) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47417x3_4 : Sum (page 47417) 96 12 16492 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47417x2_4 : Sum (page 47417) 64 44 (-3526) := join (a:=64) (n:=32) (m:=12) (z:=(-20018)) (w:=16492) p47417x2_3 p47417x3_4
private theorem p47417x0_4 : Sum (page 47417) 0 108 213 := join (a:=0) (n:=64) (m:=44) (z:=3739) (w:=(-3526)) p47417x0_2 p47417x2_4
private theorem r47417 : Mixed 47417 47418 := rect_one (certify (K:=190) (blocks:=108) (s:=548) (t:=213) (by decide +kernel) s47417x0_1 p47417x0_4 (by decide +kernel))
private theorem g47417 : Mixed 47418 47419 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s47419x0_1 : Sum (candidate 47419) 1 190 544 := checked (by decide +kernel)
private theorem p47419x0_1 : Sum (page 47419) 0 32 19440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47419x1_2 : Sum (page 47419) 32 32 (-15687) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47419x0_2 : Sum (page 47419) 0 64 3753 := join (a:=0) (n:=32) (m:=32) (z:=19440) (w:=(-15687)) p47419x0_1 p47419x1_2
private theorem p47419x2_3 : Sum (page 47419) 64 32 (-20025) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47419x3_4 : Sum (page 47419) 96 12 16489 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47419x2_4 : Sum (page 47419) 64 44 (-3536) := join (a:=64) (n:=32) (m:=12) (z:=(-20025)) (w:=16489) p47419x2_3 p47419x3_4
private theorem p47419x0_4 : Sum (page 47419) 0 108 217 := join (a:=0) (n:=64) (m:=44) (z:=3753) (w:=(-3536)) p47419x0_2 p47419x2_4
private theorem r47419 : Mixed 47419 47420 := rect_one (certify (K:=190) (blocks:=108) (s:=544) (t:=217) (by decide +kernel) s47419x0_1 p47419x0_4 (by decide +kernel))
private theorem g47419 : Mixed 47420 47431 := from_sparse (skip_interval (n:=11) (w:=0x85604018083240178081204) (by decide +kernel))
private theorem s47431x0_1 : Sum (candidate 47431) 1 190 544 := checked (by decide +kernel)
private theorem p47431x0_1 : Sum (page 47431) 0 32 19393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47431x1_2 : Sum (page 47431) 32 32 (-15642) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47431x0_2 : Sum (page 47431) 0 64 3751 := join (a:=0) (n:=32) (m:=32) (z:=19393) (w:=(-15642)) p47431x0_1 p47431x1_2
private theorem p47431x2_3 : Sum (page 47431) 64 32 (-19993) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47431x3_4 : Sum (page 47431) 96 12 16459 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47431x2_4 : Sum (page 47431) 64 44 (-3534) := join (a:=64) (n:=32) (m:=12) (z:=(-19993)) (w:=16459) p47431x2_3 p47431x3_4
private theorem p47431x0_4 : Sum (page 47431) 0 108 217 := join (a:=0) (n:=64) (m:=44) (z:=3751) (w:=(-3534)) p47431x0_2 p47431x2_4
private theorem r47431 : Mixed 47431 47432 := rect_one (certify (K:=190) (blocks:=108) (s:=544) (t:=217) (by decide +kernel) s47431x0_1 p47431x0_4 (by decide +kernel))
private theorem g47431 : Mixed 47432 47441 := from_sparse (skip_interval (n:=9) (w:=0x100d8081a04028080608) (by decide +kernel))
private theorem s47441x0_1 : Sum (candidate 47441) 1 190 561 := checked (by decide +kernel)
private theorem p47441x0_1 : Sum (page 47441) 0 32 19388 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47441x1_2 : Sum (page 47441) 32 32 (-15624) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47441x0_2 : Sum (page 47441) 0 64 3764 := join (a:=0) (n:=32) (m:=32) (z:=19388) (w:=(-15624)) p47441x0_1 p47441x1_2
private theorem p47441x2_3 : Sum (page 47441) 64 32 (-20017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47441x3_4 : Sum (page 47441) 96 12 16453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47441x2_4 : Sum (page 47441) 64 44 (-3564) := join (a:=64) (n:=32) (m:=12) (z:=(-20017)) (w:=16453) p47441x2_3 p47441x3_4
private theorem p47441x0_4 : Sum (page 47441) 0 108 200 := join (a:=0) (n:=64) (m:=44) (z:=3764) (w:=(-3564)) p47441x0_2 p47441x2_4
private theorem r47441 : Mixed 47441 47442 := rect_one (certify (K:=190) (blocks:=108) (s:=561) (t:=200) (by decide +kernel) s47441x0_1 p47441x0_4 (by decide +kernel))
private theorem g47441 : Mixed 47442 47459 := from_sparse (skip_interval (n:=17) (w:=0x2048800a020381006020b8202202018101602) (by decide +kernel))
private theorem s47459x0_1 : Sum (candidate 47459) 1 190 465 := checked (by decide +kernel)
private theorem p47459x0_1 : Sum (page 47459) 0 32 19383 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47459x1_2 : Sum (page 47459) 32 32 (-15589) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47459x0_2 : Sum (page 47459) 0 64 3794 := join (a:=0) (n:=32) (m:=32) (z:=19383) (w:=(-15589)) p47459x0_1 p47459x1_2
private theorem p47459x2_3 : Sum (page 47459) 64 32 (-19958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47459x3_4 : Sum (page 47459) 96 12 16460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47459x2_4 : Sum (page 47459) 64 44 (-3498) := join (a:=64) (n:=32) (m:=12) (z:=(-19958)) (w:=16460) p47459x2_3 p47459x3_4
private theorem p47459x0_4 : Sum (page 47459) 0 108 296 := join (a:=0) (n:=64) (m:=44) (z:=3794) (w:=(-3498)) p47459x0_2 p47459x2_4
private theorem r47459 : Mixed 47459 47460 := rect_one (certify (K:=190) (blocks:=108) (s:=465) (t:=296) (by decide +kernel) s47459x0_1 p47459x0_4 (by decide +kernel))
private theorem g47459 : Mixed 47460 47491 := from_sparse (skip_interval (n:=31) (w:=0x95280018080a04338080608278098a04048083a10128080604038080a08018083e04) (by decide +kernel))
private theorem s47491x0_1 : Sum (candidate 47491) 1 190 471 := checked (by decide +kernel)
private theorem p47491x0_1 : Sum (page 47491) 0 32 19375 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47491x1_2 : Sum (page 47491) 32 32 (-15649) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47491x0_2 : Sum (page 47491) 0 64 3726 := join (a:=0) (n:=32) (m:=32) (z:=19375) (w:=(-15649)) p47491x0_1 p47491x1_2
private theorem p47491x2_3 : Sum (page 47491) 64 32 (-19858) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47491x3_4 : Sum (page 47491) 96 12 16422 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47491x2_4 : Sum (page 47491) 64 44 (-3436) := join (a:=64) (n:=32) (m:=12) (z:=(-19858)) (w:=16422) p47491x2_3 p47491x3_4
private theorem p47491x0_4 : Sum (page 47491) 0 108 290 := join (a:=0) (n:=64) (m:=44) (z:=3726) (w:=(-3436)) p47491x0_2 p47491x2_4
private theorem r47491 : Mixed 47491 47492 := rect_one (certify (K:=190) (blocks:=108) (s:=471) (t:=290) (by decide +kernel) s47491x0_1 p47491x0_4 (by decide +kernel))
private theorem g47491 : Mixed 47492 47497 := from_sparse (skip_interval (n:=5) (w:=0x8028083604) (by decide +kernel))
private theorem s47497x0_1 : Sum (candidate 47497) 1 190 478 := checked (by decide +kernel)
private theorem p47497x0_1 : Sum (page 47497) 0 32 19371 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47497x1_2 : Sum (page 47497) 32 32 (-15660) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47497x0_2 : Sum (page 47497) 0 64 3711 := join (a:=0) (n:=32) (m:=32) (z:=19371) (w:=(-15660)) p47497x0_1 p47497x1_2
private theorem p47497x2_3 : Sum (page 47497) 64 32 (-19828) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47497x3_4 : Sum (page 47497) 96 12 16400 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47497x2_4 : Sum (page 47497) 64 44 (-3428) := join (a:=64) (n:=32) (m:=12) (z:=(-19828)) (w:=16400) p47497x2_3 p47497x3_4
private theorem p47497x0_4 : Sum (page 47497) 0 108 283 := join (a:=0) (n:=64) (m:=44) (z:=3711) (w:=(-3428)) p47497x0_2 p47497x2_4
private theorem r47497 : Mixed 47497 47498 := rect_one (certify (K:=190) (blocks:=108) (s:=478) (t:=283) (by decide +kernel) s47497x0_1 p47497x0_4 (by decide +kernel))
private theorem g47497 : Mixed 47498 47501 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s47501x0_1 : Sum (candidate 47501) 1 190 492 := checked (by decide +kernel)
private theorem p47501x0_1 : Sum (page 47501) 0 32 19365 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47501x1_2 : Sum (page 47501) 32 32 (-15661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47501x0_2 : Sum (page 47501) 0 64 3704 := join (a:=0) (n:=32) (m:=32) (z:=19365) (w:=(-15661)) p47501x0_1 p47501x1_2
private theorem p47501x2_3 : Sum (page 47501) 64 32 (-19828) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47501x3_4 : Sum (page 47501) 96 12 16393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47501x2_4 : Sum (page 47501) 64 44 (-3435) := join (a:=64) (n:=32) (m:=12) (z:=(-19828)) (w:=16393) p47501x2_3 p47501x3_4
private theorem p47501x0_4 : Sum (page 47501) 0 108 269 := join (a:=0) (n:=64) (m:=44) (z:=3704) (w:=(-3435)) p47501x0_2 p47501x2_4
private theorem r47501 : Mixed 47501 47502 := rect_one (certify (K:=190) (blocks:=108) (s:=492) (t:=269) (by decide +kernel) s47501x0_1 p47501x0_4 (by decide +kernel))
private theorem g47501 : Mixed 47502 47507 := from_sparse (skip_interval (n:=5) (w:=0x2018408602) (by decide +kernel))
private theorem s47507x0_1 : Sum (candidate 47507) 1 190 538 := checked (by decide +kernel)
private theorem p47507x0_1 : Sum (page 47507) 0 32 19337 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47507x1_2 : Sum (page 47507) 32 32 (-15621) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47507x0_2 : Sum (page 47507) 0 64 3716 := join (a:=0) (n:=32) (m:=32) (z:=19337) (w:=(-15621)) p47507x0_1 p47507x1_2
private theorem p47507x2_3 : Sum (page 47507) 64 32 (-19862) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47507x3_4 : Sum (page 47507) 96 12 16369 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47507x2_4 : Sum (page 47507) 64 44 (-3493) := join (a:=64) (n:=32) (m:=12) (z:=(-19862)) (w:=16369) p47507x2_3 p47507x3_4
private theorem p47507x0_4 : Sum (page 47507) 0 108 223 := join (a:=0) (n:=64) (m:=44) (z:=3716) (w:=(-3493)) p47507x0_2 p47507x2_4
private theorem r47507 : Mixed 47507 47508 := rect_one (certify (K:=190) (blocks:=108) (s:=538) (t:=223) (by decide +kernel) s47507x0_1 p47507x0_4 (by decide +kernel))
private theorem g47507 : Mixed 47508 47513 := from_sparse (skip_interval (n:=5) (w:=0x8048080e04) (by decide +kernel))
private theorem s47513x0_1 : Sum (candidate 47513) 1 190 527 := checked (by decide +kernel)
private theorem p47513x0_1 : Sum (page 47513) 0 32 19372 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47513x1_2 : Sum (page 47513) 32 32 (-15653) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47513x0_2 : Sum (page 47513) 0 64 3719 := join (a:=0) (n:=32) (m:=32) (z:=19372) (w:=(-15653)) p47513x0_1 p47513x1_2
private theorem p47513x2_3 : Sum (page 47513) 64 32 (-19859) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47513x3_4 : Sum (page 47513) 96 12 16374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47513x2_4 : Sum (page 47513) 64 44 (-3485) := join (a:=64) (n:=32) (m:=12) (z:=(-19859)) (w:=16374) p47513x2_3 p47513x3_4
private theorem p47513x0_4 : Sum (page 47513) 0 108 234 := join (a:=0) (n:=64) (m:=44) (z:=3719) (w:=(-3485)) p47513x0_2 p47513x2_4
private theorem r47513 : Mixed 47513 47514 := rect_one (certify (K:=190) (blocks:=108) (s:=527) (t:=234) (by decide +kernel) s47513x0_1 p47513x0_4 (by decide +kernel))
private theorem g47513 : Mixed 47514 47521 := from_sparse (skip_interval (n:=7) (w:=0x802602018100a02) (by decide +kernel))
private theorem s47521x0_1 : Sum (candidate 47521) 1 190 532 := checked (by decide +kernel)
private theorem p47521x0_1 : Sum (page 47521) 0 32 19385 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47521x1_2 : Sum (page 47521) 32 32 (-15621) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47521x0_2 : Sum (page 47521) 0 64 3764 := join (a:=0) (n:=32) (m:=32) (z:=19385) (w:=(-15621)) p47521x0_1 p47521x1_2
private theorem p47521x2_3 : Sum (page 47521) 64 32 (-19912) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47521x3_4 : Sum (page 47521) 96 12 16377 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47521x2_4 : Sum (page 47521) 64 44 (-3535) := join (a:=64) (n:=32) (m:=12) (z:=(-19912)) (w:=16377) p47521x2_3 p47521x3_4
private theorem p47521x0_4 : Sum (page 47521) 0 108 229 := join (a:=0) (n:=64) (m:=44) (z:=3764) (w:=(-3535)) p47521x0_2 p47521x2_4
private theorem r47521 : Mixed 47521 47522 := rect_one (certify (K:=190) (blocks:=108) (s:=532) (t:=229) (by decide +kernel) s47521x0_1 p47521x0_4 (by decide +kernel))
private theorem g47521 : Mixed 47522 47527 := from_sparse (skip_interval (n:=5) (w:=0x20c8100602) (by decide +kernel))
private theorem s47527x0_1 : Sum (candidate 47527) 1 190 555 := checked (by decide +kernel)
private theorem p47527x0_1 : Sum (page 47527) 0 32 19363 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47527x1_2 : Sum (page 47527) 32 32 (-15615) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47527x0_2 : Sum (page 47527) 0 64 3748 := join (a:=0) (n:=32) (m:=32) (z:=19363) (w:=(-15615)) p47527x0_1 p47527x1_2
private theorem p47527x2_3 : Sum (page 47527) 64 32 (-19930) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47527x3_4 : Sum (page 47527) 96 12 16388 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47527x2_4 : Sum (page 47527) 64 44 (-3542) := join (a:=64) (n:=32) (m:=12) (z:=(-19930)) (w:=16388) p47527x2_3 p47527x3_4
private theorem p47527x0_4 : Sum (page 47527) 0 108 206 := join (a:=0) (n:=64) (m:=44) (z:=3748) (w:=(-3542)) p47527x0_2 p47527x2_4
private theorem r47527 : Mixed 47527 47528 := rect_one (certify (K:=190) (blocks:=108) (s:=555) (t:=206) (by decide +kernel) s47527x0_1 p47527x0_4 (by decide +kernel))
private theorem g47527 : Mixed 47528 47533 := from_sparse (skip_interval (n:=5) (w:=0x4058081208) (by decide +kernel))
private theorem s47533x0_1 : Sum (candidate 47533) 1 190 561 := checked (by decide +kernel)
private theorem p47533x0_1 : Sum (page 47533) 0 32 19371 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47533x1_2 : Sum (page 47533) 32 32 (-15629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47533x0_2 : Sum (page 47533) 0 64 3742 := join (a:=0) (n:=32) (m:=32) (z:=19371) (w:=(-15629)) p47533x0_1 p47533x1_2
private theorem p47533x2_3 : Sum (page 47533) 64 32 (-19939) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47533x3_4 : Sum (page 47533) 96 12 16397 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47533x2_4 : Sum (page 47533) 64 44 (-3542) := join (a:=64) (n:=32) (m:=12) (z:=(-19939)) (w:=16397) p47533x2_3 p47533x3_4
private theorem p47533x0_4 : Sum (page 47533) 0 108 200 := join (a:=0) (n:=64) (m:=44) (z:=3742) (w:=(-3542)) p47533x0_2 p47533x2_4
private theorem r47533 : Mixed 47533 47534 := rect_one (certify (K:=190) (blocks:=108) (s:=561) (t:=200) (by decide +kernel) s47533x0_1 p47533x0_4 (by decide +kernel))
private theorem g47533 : Mixed 47534 47543 := from_sparse (skip_interval (n:=9) (w:=0x2018111202038400602) (by decide +kernel))
private theorem s47543x0_1 : Sum (candidate 47543) 1 190 537 := checked (by decide +kernel)
private theorem p47543x0_1 : Sum (page 47543) 0 32 19365 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47543x1_2 : Sum (page 47543) 32 32 (-15637) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47543x0_2 : Sum (page 47543) 0 64 3728 := join (a:=0) (n:=32) (m:=32) (z:=19365) (w:=(-15637)) p47543x0_1 p47543x1_2
private theorem p47543x2_3 : Sum (page 47543) 64 32 (-19876) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47543x3_4 : Sum (page 47543) 96 12 16372 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47543x2_4 : Sum (page 47543) 64 44 (-3504) := join (a:=64) (n:=32) (m:=12) (z:=(-19876)) (w:=16372) p47543x2_3 p47543x3_4
private theorem p47543x0_4 : Sum (page 47543) 0 108 224 := join (a:=0) (n:=64) (m:=44) (z:=3728) (w:=(-3504)) p47543x0_2 p47543x2_4
private theorem r47543 : Mixed 47543 47544 := rect_one (certify (K:=190) (blocks:=108) (s:=537) (t:=224) (by decide +kernel) s47543x0_1 p47543x0_4 (by decide +kernel))
private theorem g47543 : Mixed 47544 47563 := from_sparse (skip_interval (n:=19) (w:=0x98e08018082604028080640038082204288080a08) (by decide +kernel))
private theorem s47563x0_1 : Sum (candidate 47563) 1 190 498 := checked (by decide +kernel)
private theorem p47563x0_1 : Sum (page 47563) 0 32 19359 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47563x1_2 : Sum (page 47563) 32 32 (-15592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47563x0_2 : Sum (page 47563) 0 64 3767 := join (a:=0) (n:=32) (m:=32) (z:=19359) (w:=(-15592)) p47563x0_1 p47563x1_2
private theorem p47563x2_3 : Sum (page 47563) 64 32 (-19897) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47563x3_4 : Sum (page 47563) 96 12 16393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47563x2_4 : Sum (page 47563) 64 44 (-3504) := join (a:=64) (n:=32) (m:=12) (z:=(-19897)) (w:=16393) p47563x2_3 p47563x3_4
private theorem p47563x0_4 : Sum (page 47563) 0 108 263 := join (a:=0) (n:=64) (m:=44) (z:=3767) (w:=(-3504)) p47563x0_2 p47563x2_4
private theorem r47563 : Mixed 47563 47564 := rect_one (certify (K:=190) (blocks:=108) (s:=498) (t:=263) (by decide +kernel) s47563x0_1 p47563x0_4 (by decide +kernel))
private theorem g47563 : Mixed 47564 47569 := from_sparse (skip_interval (n:=5) (w:=0x10068081204) (by decide +kernel))
private theorem s47569x0_1 : Sum (candidate 47569) 1 190 527 := checked (by decide +kernel)
private theorem p47569x0_1 : Sum (page 47569) 0 32 19385 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47569x1_2 : Sum (page 47569) 32 32 (-15631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47569x0_2 : Sum (page 47569) 0 64 3754 := join (a:=0) (n:=32) (m:=32) (z:=19385) (w:=(-15631)) p47569x0_1 p47569x1_2
private theorem p47569x2_3 : Sum (page 47569) 64 32 (-19907) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47569x3_4 : Sum (page 47569) 96 12 16387 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47569x2_4 : Sum (page 47569) 64 44 (-3520) := join (a:=64) (n:=32) (m:=12) (z:=(-19907)) (w:=16387) p47569x2_3 p47569x3_4
private theorem p47569x0_4 : Sum (page 47569) 0 108 234 := join (a:=0) (n:=64) (m:=44) (z:=3754) (w:=(-3520)) p47569x0_2 p47569x2_4
private theorem r47569 : Mixed 47569 47570 := rect_one (certify (K:=190) (blocks:=108) (s:=527) (t:=234) (by decide +kernel) s47569x0_1 p47569x0_4 (by decide +kernel))
private theorem g47569 : Mixed 47570 47581 := from_sparse (skip_interval (n:=11) (w:=0x106202018203202388100602) (by decide +kernel))
private theorem s47581x0_1 : Sum (candidate 47581) 1 190 532 := checked (by decide +kernel)
private theorem p47581x0_1 : Sum (page 47581) 0 32 19371 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47581x1_2 : Sum (page 47581) 32 32 (-15586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47581x0_2 : Sum (page 47581) 0 64 3785 := join (a:=0) (n:=32) (m:=32) (z:=19371) (w:=(-15586)) p47581x0_1 p47581x1_2
private theorem p47581x2_3 : Sum (page 47581) 64 32 (-19946) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47581x3_4 : Sum (page 47581) 96 12 16390 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47581x2_4 : Sum (page 47581) 64 44 (-3556) := join (a:=64) (n:=32) (m:=12) (z:=(-19946)) (w:=16390) p47581x2_3 p47581x3_4
private theorem p47581x0_4 : Sum (page 47581) 0 108 229 := join (a:=0) (n:=64) (m:=44) (z:=3785) (w:=(-3556)) p47581x0_2 p47581x2_4
private theorem r47581 : Mixed 47581 47582 := rect_one (certify (K:=190) (blocks:=108) (s:=532) (t:=229) (by decide +kernel) s47581x0_1 p47581x0_4 (by decide +kernel))
private theorem g47581 : Mixed 47582 47591 := from_sparse (skip_interval (n:=9) (w:=0x2018102e02028801202) (by decide +kernel))
private theorem s47591x0_1 : Sum (candidate 47591) 1 189 491 := checked (by decide +kernel)
private theorem p47591x0_1 : Sum (page 47591) 0 32 19299 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47591x1_2 : Sum (page 47591) 32 32 (-15522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47591x0_2 : Sum (page 47591) 0 64 3777 := join (a:=0) (n:=32) (m:=32) (z:=19299) (w:=(-15522)) p47591x0_1 p47591x1_2
private theorem p47591x2_3 : Sum (page 47591) 64 32 (-19908) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47591x3_4 : Sum (page 47591) 96 12 16397 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47591x2_4 : Sum (page 47591) 64 44 (-3511) := join (a:=64) (n:=32) (m:=12) (z:=(-19908)) (w:=16397) p47591x2_3 p47591x3_4
private theorem p47591x0_4 : Sum (page 47591) 0 108 266 := join (a:=0) (n:=64) (m:=44) (z:=3777) (w:=(-3511)) p47591x0_2 p47591x2_4
private theorem r47591 : Mixed 47591 47592 := rect_one (certify (K:=189) (blocks:=108) (s:=491) (t:=266) (by decide +kernel) s47591x0_1 p47591x0_4 (by decide +kernel))
private theorem g47591 : Mixed 47592 47599 := from_sparse (skip_interval (n:=7) (w:=0x81604018080e08) (by decide +kernel))
private theorem s47599x0_1 : Sum (candidate 47599) 1 189 468 := checked (by decide +kernel)
private theorem p47599x0_1 : Sum (page 47599) 0 32 19338 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47599x1_2 : Sum (page 47599) 32 32 (-15575) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47599x0_2 : Sum (page 47599) 0 64 3763 := join (a:=0) (n:=32) (m:=32) (z:=19338) (w:=(-15575)) p47599x0_1 p47599x1_2
private theorem p47599x2_3 : Sum (page 47599) 64 32 (-19894) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47599x3_4 : Sum (page 47599) 96 12 16420 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47599x2_4 : Sum (page 47599) 64 44 (-3474) := join (a:=64) (n:=32) (m:=12) (z:=(-19894)) (w:=16420) p47599x2_3 p47599x3_4
private theorem p47599x0_4 : Sum (page 47599) 0 108 289 := join (a:=0) (n:=64) (m:=44) (z:=3763) (w:=(-3474)) p47599x0_2 p47599x2_4
private theorem r47599 : Mixed 47599 47600 := rect_one (certify (K:=189) (blocks:=108) (s:=468) (t:=289) (by decide +kernel) s47599x0_1 p47599x0_4 (by decide +kernel))
private theorem g47599 : Mixed 47600 47609 := from_sparse (skip_interval (n:=9) (w:=0x8018080a045a8083610) (by decide +kernel))
private theorem s47609x0_1 : Sum (candidate 47609) 1 189 535 := checked (by decide +kernel)
private theorem p47609x0_1 : Sum (page 47609) 0 32 19362 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47609x1_2 : Sum (page 47609) 32 32 (-15631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47609x0_2 : Sum (page 47609) 0 64 3731 := join (a:=0) (n:=32) (m:=32) (z:=19362) (w:=(-15631)) p47609x0_1 p47609x1_2
private theorem p47609x2_3 : Sum (page 47609) 64 32 (-19941) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47609x3_4 : Sum (page 47609) 96 12 16432 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47609x2_4 : Sum (page 47609) 64 44 (-3509) := join (a:=64) (n:=32) (m:=12) (z:=(-19941)) (w:=16432) p47609x2_3 p47609x3_4
private theorem p47609x0_4 : Sum (page 47609) 0 108 222 := join (a:=0) (n:=64) (m:=44) (z:=3731) (w:=(-3509)) p47609x0_2 p47609x2_4
private theorem r47609 : Mixed 47609 47610 := rect_one (certify (K:=189) (blocks:=108) (s:=535) (t:=222) (by decide +kernel) s47609x0_1 p47609x0_4 (by decide +kernel))
private theorem g47609 : Mixed 47610 47623 := from_sparse (skip_interval (n:=13) (w:=0x2038101202089740a02018105e02) (by decide +kernel))
private theorem s47623x0_1 : Sum (candidate 47623) 1 189 458 := checked (by decide +kernel)
private theorem p47623x0_1 : Sum (page 47623) 0 32 19319 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47623x1_2 : Sum (page 47623) 32 32 (-15542) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47623x0_2 : Sum (page 47623) 0 64 3777 := join (a:=0) (n:=32) (m:=32) (z:=19319) (w:=(-15542)) p47623x0_1 p47623x1_2
private theorem p47623x2_3 : Sum (page 47623) 64 32 (-19910) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47623x3_4 : Sum (page 47623) 96 12 16432 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47623x2_4 : Sum (page 47623) 64 44 (-3478) := join (a:=64) (n:=32) (m:=12) (z:=(-19910)) (w:=16432) p47623x2_3 p47623x3_4
private theorem p47623x0_4 : Sum (page 47623) 0 108 299 := join (a:=0) (n:=64) (m:=44) (z:=3777) (w:=(-3478)) p47623x0_2 p47623x2_4
private theorem r47623 : Mixed 47623 47624 := rect_one (certify (K:=189) (blocks:=108) (s:=458) (t:=299) (by decide +kernel) s47623x0_1 p47623x0_4 (by decide +kernel))
private theorem g47623 : Mixed 47624 47629 := from_sparse (skip_interval (n:=5) (w:=0x4308080608) (by decide +kernel))
private theorem h0_1 : Mixed 47129 47130 := r47129
private theorem h1_2 : Mixed 47130 47137 := g47129
private theorem h2_3 : Mixed 47137 47138 := r47137
private theorem h1_3 : Mixed 47130 47138 := mixed_join (b:=47137) h1_2 h2_3
private theorem h0_3 : Mixed 47129 47138 := mixed_join (b:=47130) h0_1 h1_3
private theorem h3_4 : Mixed 47138 47143 := g47137
private theorem h4_5 : Mixed 47143 47144 := r47143
private theorem h5_6 : Mixed 47144 47147 := g47143
private theorem h4_6 : Mixed 47143 47147 := mixed_join (b:=47144) h4_5 h5_6
private theorem h3_6 : Mixed 47138 47147 := mixed_join (b:=47143) h3_4 h4_6
private theorem h0_6 : Mixed 47129 47147 := mixed_join (b:=47138) h0_3 h3_6
private theorem h6_7 : Mixed 47147 47148 := r47147
private theorem h7_8 : Mixed 47148 47149 := g47147
private theorem h8_9 : Mixed 47149 47150 := r47149
private theorem h7_9 : Mixed 47148 47150 := mixed_join (b:=47149) h7_8 h8_9
private theorem h6_9 : Mixed 47147 47150 := mixed_join (b:=47148) h6_7 h7_9
private theorem h9_10 : Mixed 47150 47161 := g47149
private theorem h10_11 : Mixed 47161 47162 := r47161
private theorem h11_12 : Mixed 47162 47189 := g47161
private theorem h10_12 : Mixed 47161 47189 := mixed_join (b:=47162) h10_11 h11_12
private theorem h9_12 : Mixed 47150 47189 := mixed_join (b:=47161) h9_10 h10_12
private theorem h6_12 : Mixed 47147 47189 := mixed_join (b:=47150) h6_9 h9_12
private theorem h0_12 : Mixed 47129 47189 := mixed_join (b:=47147) h0_6 h6_12
private theorem h12_13 : Mixed 47189 47190 := r47189
private theorem h13_14 : Mixed 47190 47207 := g47189
private theorem h14_15 : Mixed 47207 47208 := r47207
private theorem h13_15 : Mixed 47190 47208 := mixed_join (b:=47207) h13_14 h14_15
private theorem h12_15 : Mixed 47189 47208 := mixed_join (b:=47190) h12_13 h13_15
private theorem h15_16 : Mixed 47208 47221 := g47207
private theorem h16_17 : Mixed 47221 47222 := r47221
private theorem h17_18 : Mixed 47222 47237 := g47221
private theorem h16_18 : Mixed 47221 47237 := mixed_join (b:=47222) h16_17 h17_18
private theorem h15_18 : Mixed 47208 47237 := mixed_join (b:=47221) h15_16 h16_18
private theorem h12_18 : Mixed 47189 47237 := mixed_join (b:=47208) h12_15 h15_18
private theorem h18_19 : Mixed 47237 47238 := r47237
private theorem h19_20 : Mixed 47238 47251 := g47237
private theorem h20_21 : Mixed 47251 47252 := r47251
private theorem h19_21 : Mixed 47238 47252 := mixed_join (b:=47251) h19_20 h20_21
private theorem h18_21 : Mixed 47237 47252 := mixed_join (b:=47238) h18_19 h19_21
private theorem h21_22 : Mixed 47252 47269 := g47251
private theorem h22_23 : Mixed 47269 47270 := r47269
private theorem h23_24 : Mixed 47270 47279 := g47269
private theorem h22_24 : Mixed 47269 47279 := mixed_join (b:=47270) h22_23 h23_24
private theorem h21_24 : Mixed 47252 47279 := mixed_join (b:=47269) h21_22 h22_24
private theorem h18_24 : Mixed 47237 47279 := mixed_join (b:=47252) h18_21 h21_24
private theorem h12_24 : Mixed 47189 47279 := mixed_join (b:=47237) h12_18 h18_24
private theorem h0_24 : Mixed 47129 47279 := mixed_join (b:=47189) h0_12 h12_24
private theorem h24_25 : Mixed 47279 47280 := r47279
private theorem h25_26 : Mixed 47280 47287 := g47279
private theorem h26_27 : Mixed 47287 47288 := r47287
private theorem h25_27 : Mixed 47280 47288 := mixed_join (b:=47287) h25_26 h26_27
private theorem h24_27 : Mixed 47279 47288 := mixed_join (b:=47280) h24_25 h25_27
private theorem h27_28 : Mixed 47288 47293 := g47287
private theorem h28_29 : Mixed 47293 47294 := r47293
private theorem h29_30 : Mixed 47294 47297 := g47293
private theorem h28_30 : Mixed 47293 47297 := mixed_join (b:=47294) h28_29 h29_30
private theorem h27_30 : Mixed 47288 47297 := mixed_join (b:=47293) h27_28 h28_30
private theorem h24_30 : Mixed 47279 47297 := mixed_join (b:=47288) h24_27 h27_30
private theorem h30_31 : Mixed 47297 47298 := r47297
private theorem h31_32 : Mixed 47298 47303 := g47297
private theorem h32_33 : Mixed 47303 47304 := r47303
private theorem h31_33 : Mixed 47298 47304 := mixed_join (b:=47303) h31_32 h32_33
private theorem h30_33 : Mixed 47297 47304 := mixed_join (b:=47298) h30_31 h31_33
private theorem h33_34 : Mixed 47304 47309 := g47303
private theorem h34_35 : Mixed 47309 47310 := r47309
private theorem h35_36 : Mixed 47310 47317 := g47309
private theorem h34_36 : Mixed 47309 47317 := mixed_join (b:=47310) h34_35 h35_36
private theorem h33_36 : Mixed 47304 47317 := mixed_join (b:=47309) h33_34 h34_36
private theorem h30_36 : Mixed 47297 47317 := mixed_join (b:=47304) h30_33 h33_36
private theorem h24_36 : Mixed 47279 47317 := mixed_join (b:=47297) h24_30 h30_36
private theorem h36_37 : Mixed 47317 47318 := r47317
private theorem h37_38 : Mixed 47318 47339 := g47317
private theorem h38_39 : Mixed 47339 47340 := r47339
private theorem h37_39 : Mixed 47318 47340 := mixed_join (b:=47339) h37_38 h38_39
private theorem h36_39 : Mixed 47317 47340 := mixed_join (b:=47318) h36_37 h37_39
private theorem h39_40 : Mixed 47340 47351 := g47339
private theorem h40_41 : Mixed 47351 47352 := r47351
private theorem h41_42 : Mixed 47352 47353 := g47351
private theorem h40_42 : Mixed 47351 47353 := mixed_join (b:=47352) h40_41 h41_42
private theorem h39_42 : Mixed 47340 47353 := mixed_join (b:=47351) h39_40 h40_42
private theorem h36_42 : Mixed 47317 47353 := mixed_join (b:=47340) h36_39 h39_42
private theorem h42_43 : Mixed 47353 47354 := r47353
private theorem h43_44 : Mixed 47354 47363 := g47353
private theorem h44_45 : Mixed 47363 47364 := r47363
private theorem h43_45 : Mixed 47354 47364 := mixed_join (b:=47363) h43_44 h44_45
private theorem h42_45 : Mixed 47353 47364 := mixed_join (b:=47354) h42_43 h43_45
private theorem h45_46 : Mixed 47364 47381 := g47363
private theorem h46_47 : Mixed 47381 47382 := r47381
private theorem h47_48 : Mixed 47382 47387 := g47381
private theorem h46_48 : Mixed 47381 47387 := mixed_join (b:=47382) h46_47 h47_48
private theorem h45_48 : Mixed 47364 47387 := mixed_join (b:=47381) h45_46 h46_48
private theorem h42_48 : Mixed 47353 47387 := mixed_join (b:=47364) h42_45 h45_48
private theorem h36_48 : Mixed 47317 47387 := mixed_join (b:=47353) h36_42 h42_48
private theorem h24_48 : Mixed 47279 47387 := mixed_join (b:=47317) h24_36 h36_48
private theorem h0_48 : Mixed 47129 47387 := mixed_join (b:=47279) h0_24 h24_48
private theorem h48_49 : Mixed 47387 47388 := r47387
private theorem h49_50 : Mixed 47388 47389 := g47387
private theorem h50_51 : Mixed 47389 47390 := r47389
private theorem h49_51 : Mixed 47388 47390 := mixed_join (b:=47389) h49_50 h50_51
private theorem h48_51 : Mixed 47387 47390 := mixed_join (b:=47388) h48_49 h49_51
private theorem h51_52 : Mixed 47390 47407 := g47389
private theorem h52_53 : Mixed 47407 47408 := r47407
private theorem h53_54 : Mixed 47408 47417 := g47407
private theorem h52_54 : Mixed 47407 47417 := mixed_join (b:=47408) h52_53 h53_54
private theorem h51_54 : Mixed 47390 47417 := mixed_join (b:=47407) h51_52 h52_54
private theorem h48_54 : Mixed 47387 47417 := mixed_join (b:=47390) h48_51 h51_54
private theorem h54_55 : Mixed 47417 47418 := r47417
private theorem h55_56 : Mixed 47418 47419 := g47417
private theorem h56_57 : Mixed 47419 47420 := r47419
private theorem h55_57 : Mixed 47418 47420 := mixed_join (b:=47419) h55_56 h56_57
private theorem h54_57 : Mixed 47417 47420 := mixed_join (b:=47418) h54_55 h55_57
private theorem h57_58 : Mixed 47420 47431 := g47419
private theorem h58_59 : Mixed 47431 47432 := r47431
private theorem h59_60 : Mixed 47432 47441 := g47431
private theorem h58_60 : Mixed 47431 47441 := mixed_join (b:=47432) h58_59 h59_60
private theorem h57_60 : Mixed 47420 47441 := mixed_join (b:=47431) h57_58 h58_60
private theorem h54_60 : Mixed 47417 47441 := mixed_join (b:=47420) h54_57 h57_60
private theorem h48_60 : Mixed 47387 47441 := mixed_join (b:=47417) h48_54 h54_60
private theorem h60_61 : Mixed 47441 47442 := r47441
private theorem h61_62 : Mixed 47442 47459 := g47441
private theorem h62_63 : Mixed 47459 47460 := r47459
private theorem h61_63 : Mixed 47442 47460 := mixed_join (b:=47459) h61_62 h62_63
private theorem h60_63 : Mixed 47441 47460 := mixed_join (b:=47442) h60_61 h61_63
private theorem h63_64 : Mixed 47460 47491 := g47459
private theorem h64_65 : Mixed 47491 47492 := r47491
private theorem h65_66 : Mixed 47492 47497 := g47491
private theorem h64_66 : Mixed 47491 47497 := mixed_join (b:=47492) h64_65 h65_66
private theorem h63_66 : Mixed 47460 47497 := mixed_join (b:=47491) h63_64 h64_66
private theorem h60_66 : Mixed 47441 47497 := mixed_join (b:=47460) h60_63 h63_66
private theorem h66_67 : Mixed 47497 47498 := r47497
private theorem h67_68 : Mixed 47498 47501 := g47497
private theorem h68_69 : Mixed 47501 47502 := r47501
private theorem h67_69 : Mixed 47498 47502 := mixed_join (b:=47501) h67_68 h68_69
private theorem h66_69 : Mixed 47497 47502 := mixed_join (b:=47498) h66_67 h67_69
private theorem h69_70 : Mixed 47502 47507 := g47501
private theorem h70_71 : Mixed 47507 47508 := r47507
private theorem h71_72 : Mixed 47508 47513 := g47507
private theorem h70_72 : Mixed 47507 47513 := mixed_join (b:=47508) h70_71 h71_72
private theorem h69_72 : Mixed 47502 47513 := mixed_join (b:=47507) h69_70 h70_72
private theorem h66_72 : Mixed 47497 47513 := mixed_join (b:=47502) h66_69 h69_72
private theorem h60_72 : Mixed 47441 47513 := mixed_join (b:=47497) h60_66 h66_72
private theorem h48_72 : Mixed 47387 47513 := mixed_join (b:=47441) h48_60 h60_72
private theorem h72_73 : Mixed 47513 47514 := r47513
private theorem h73_74 : Mixed 47514 47521 := g47513
private theorem h74_75 : Mixed 47521 47522 := r47521
private theorem h73_75 : Mixed 47514 47522 := mixed_join (b:=47521) h73_74 h74_75
private theorem h72_75 : Mixed 47513 47522 := mixed_join (b:=47514) h72_73 h73_75
private theorem h75_76 : Mixed 47522 47527 := g47521
private theorem h76_77 : Mixed 47527 47528 := r47527
private theorem h77_78 : Mixed 47528 47533 := g47527
private theorem h76_78 : Mixed 47527 47533 := mixed_join (b:=47528) h76_77 h77_78
private theorem h75_78 : Mixed 47522 47533 := mixed_join (b:=47527) h75_76 h76_78
private theorem h72_78 : Mixed 47513 47533 := mixed_join (b:=47522) h72_75 h75_78
private theorem h78_79 : Mixed 47533 47534 := r47533
private theorem h79_80 : Mixed 47534 47543 := g47533
private theorem h80_81 : Mixed 47543 47544 := r47543
private theorem h79_81 : Mixed 47534 47544 := mixed_join (b:=47543) h79_80 h80_81
private theorem h78_81 : Mixed 47533 47544 := mixed_join (b:=47534) h78_79 h79_81
private theorem h81_82 : Mixed 47544 47563 := g47543
private theorem h82_83 : Mixed 47563 47564 := r47563
private theorem h83_84 : Mixed 47564 47569 := g47563
private theorem h82_84 : Mixed 47563 47569 := mixed_join (b:=47564) h82_83 h83_84
private theorem h81_84 : Mixed 47544 47569 := mixed_join (b:=47563) h81_82 h82_84
private theorem h78_84 : Mixed 47533 47569 := mixed_join (b:=47544) h78_81 h81_84
private theorem h72_84 : Mixed 47513 47569 := mixed_join (b:=47533) h72_78 h78_84
private theorem h84_85 : Mixed 47569 47570 := r47569
private theorem h85_86 : Mixed 47570 47581 := g47569
private theorem h86_87 : Mixed 47581 47582 := r47581
private theorem h85_87 : Mixed 47570 47582 := mixed_join (b:=47581) h85_86 h86_87
private theorem h84_87 : Mixed 47569 47582 := mixed_join (b:=47570) h84_85 h85_87
private theorem h87_88 : Mixed 47582 47591 := g47581
private theorem h88_89 : Mixed 47591 47592 := r47591
private theorem h89_90 : Mixed 47592 47599 := g47591
private theorem h88_90 : Mixed 47591 47599 := mixed_join (b:=47592) h88_89 h89_90
private theorem h87_90 : Mixed 47582 47599 := mixed_join (b:=47591) h87_88 h88_90
private theorem h84_90 : Mixed 47569 47599 := mixed_join (b:=47582) h84_87 h87_90
private theorem h90_91 : Mixed 47599 47600 := r47599
private theorem h91_92 : Mixed 47600 47609 := g47599
private theorem h92_93 : Mixed 47609 47610 := r47609
private theorem h91_93 : Mixed 47600 47610 := mixed_join (b:=47609) h91_92 h92_93
private theorem h90_93 : Mixed 47599 47610 := mixed_join (b:=47600) h90_91 h91_93
private theorem h93_94 : Mixed 47610 47623 := g47609
private theorem h94_95 : Mixed 47623 47624 := r47623
private theorem h95_96 : Mixed 47624 47629 := g47623
private theorem h94_96 : Mixed 47623 47629 := mixed_join (b:=47624) h94_95 h95_96
private theorem h93_96 : Mixed 47610 47629 := mixed_join (b:=47623) h93_94 h94_96
private theorem h90_96 : Mixed 47599 47629 := mixed_join (b:=47610) h90_93 h93_96
private theorem h84_96 : Mixed 47569 47629 := mixed_join (b:=47599) h84_90 h90_96
private theorem h72_96 : Mixed 47513 47629 := mixed_join (b:=47569) h72_84 h84_96
private theorem h48_96 : Mixed 47387 47629 := mixed_join (b:=47513) h48_72 h72_96
private theorem h0_96 : Mixed 47129 47629 := mixed_join (b:=47387) h0_48 h48_96
public theorem rows : Mixed 47129 47629 := h0_96
end ButheNumeric.Rect.RectGroup103
