module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup082
private theorem s36373x0_1 : Sum (candidate 36373) 1 192 (-547) := checked (by decide +kernel)
private theorem s36373x1_2 : Sum (candidate 36373) 193 26 (-692) := checked (by decide +kernel)
private theorem s36373x0_2 : Sum (candidate 36373) 1 218 (-1239) := join (a:=1) (n:=192) (m:=26) (z:=(-547)) (w:=(-692)) s36373x0_1 s36373x1_2
private theorem p36373x0_1 : Sum (page 36373) 0 32 25338 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36373x1_2 : Sum (page 36373) 32 32 (-20388) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36373x0_2 : Sum (page 36373) 0 64 4950 := join (a:=0) (n:=32) (m:=32) (z:=25338) (w:=(-20388)) p36373x0_1 p36373x1_2
private theorem p36373x2_3 : Sum (page 36373) 64 32 (-26129) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36373x3_4 : Sum (page 36373) 96 27 24381 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36373x2_4 : Sum (page 36373) 64 59 (-1748) := join (a:=64) (n:=32) (m:=27) (z:=(-26129)) (w:=24381) p36373x2_3 p36373x3_4
private theorem p36373x0_4 : Sum (page 36373) 0 123 3202 := join (a:=0) (n:=64) (m:=59) (z:=4950) (w:=(-1748)) p36373x0_2 p36373x2_4
private theorem r36373 : Mixed 36373 36374 := rect_one (certify (K:=218) (blocks:=123) (s:=(-1239)) (t:=3202) (by decide +kernel) s36373x0_2 p36373x0_4 (by decide +kernel))
private theorem g36373 : Mixed 36374 36383 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02058200602) (by decide +kernel))
private theorem s36383x0_1 : Sum (candidate 36383) 1 192 (-568) := checked (by decide +kernel)
private theorem s36383x1_2 : Sum (candidate 36383) 193 26 (-664) := checked (by decide +kernel)
private theorem s36383x0_2 : Sum (candidate 36383) 1 218 (-1232) := join (a:=1) (n:=192) (m:=26) (z:=(-568)) (w:=(-664)) s36383x0_1 s36383x1_2
private theorem p36383x0_1 : Sum (page 36383) 0 32 25305 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36383x1_2 : Sum (page 36383) 32 32 (-20425) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36383x0_2 : Sum (page 36383) 0 64 4880 := join (a:=0) (n:=32) (m:=32) (z:=25305) (w:=(-20425)) p36383x0_1 p36383x1_2
private theorem p36383x2_3 : Sum (page 36383) 64 32 (-26051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36383x3_4 : Sum (page 36383) 96 27 24366 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36383x2_4 : Sum (page 36383) 64 59 (-1685) := join (a:=64) (n:=32) (m:=27) (z:=(-26051)) (w:=24366) p36383x2_3 p36383x3_4
private theorem p36383x0_4 : Sum (page 36383) 0 123 3195 := join (a:=0) (n:=64) (m:=59) (z:=4880) (w:=(-1685)) p36383x0_2 p36383x2_4
private theorem r36383 : Mixed 36383 36384 := rect_one (certify (K:=218) (blocks:=123) (s:=(-1232)) (t:=3195) (by decide +kernel) s36383x0_2 p36383x0_4 (by decide +kernel))
private theorem g36383 : Mixed 36384 36389 := from_sparse (skip_interval (n:=5) (w:=0x4048080a20) (by decide +kernel))
private theorem s36389x0_1 : Sum (candidate 36389) 1 192 (-591) := checked (by decide +kernel)
private theorem s36389x1_2 : Sum (candidate 36389) 193 26 (-631) := checked (by decide +kernel)
private theorem s36389x0_2 : Sum (candidate 36389) 1 218 (-1222) := join (a:=1) (n:=192) (m:=26) (z:=(-591)) (w:=(-631)) s36389x0_1 s36389x1_2
private theorem p36389x0_1 : Sum (page 36389) 0 32 25265 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36389x1_2 : Sum (page 36389) 32 32 (-20393) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36389x0_2 : Sum (page 36389) 0 64 4872 := join (a:=0) (n:=32) (m:=32) (z:=25265) (w:=(-20393)) p36389x0_1 p36389x1_2
private theorem p36389x2_3 : Sum (page 36389) 64 32 (-26038) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36389x3_4 : Sum (page 36389) 96 27 24351 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36389x2_4 : Sum (page 36389) 64 59 (-1687) := join (a:=64) (n:=32) (m:=27) (z:=(-26038)) (w:=24351) p36389x2_3 p36389x3_4
private theorem p36389x0_4 : Sum (page 36389) 0 123 3185 := join (a:=0) (n:=64) (m:=59) (z:=4872) (w:=(-1687)) p36389x0_2 p36389x2_4
private theorem r36389 : Mixed 36389 36390 := rect_one (certify (K:=218) (blocks:=123) (s:=(-1222)) (t:=3185) (by decide +kernel) s36389x0_2 p36389x0_4 (by decide +kernel))
private theorem g36389 : Mixed 36390 36433 := from_sparse (skip_interval (n:=43) (w:=0x4022020181092020c8203602038109e02019000a020681006020b82062020481076022c8400602088100a02018212e02) (by decide +kernel))
private theorem s36433x0_1 : Sum (candidate 36433) 1 192 (-739) := checked (by decide +kernel)
private theorem s36433x1_2 : Sum (candidate 36433) 193 25 (-662) := checked (by decide +kernel)
private theorem s36433x0_2 : Sum (candidate 36433) 1 217 (-1401) := join (a:=1) (n:=192) (m:=25) (z:=(-739)) (w:=(-662)) s36433x0_1 s36433x1_2
private theorem p36433x0_1 : Sum (page 36433) 0 32 25311 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36433x1_2 : Sum (page 36433) 32 32 (-20368) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36433x0_2 : Sum (page 36433) 0 64 4943 := join (a:=0) (n:=32) (m:=32) (z:=25311) (w:=(-20368)) p36433x0_1 p36433x1_2
private theorem p36433x2_3 : Sum (page 36433) 64 32 (-25942) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36433x3_4 : Sum (page 36433) 96 27 24354 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36433x2_4 : Sum (page 36433) 64 59 (-1588) := join (a:=64) (n:=32) (m:=27) (z:=(-25942)) (w:=24354) p36433x2_3 p36433x3_4
private theorem p36433x0_4 : Sum (page 36433) 0 123 3355 := join (a:=0) (n:=64) (m:=59) (z:=4943) (w:=(-1588)) p36433x0_2 p36433x2_4
private theorem r36433 : Mixed 36433 36434 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1401)) (t:=3355) (by decide +kernel) s36433x0_2 p36433x0_4 (by decide +kernel))
private theorem g36433 : Mixed 36434 36451 := from_sparse (skip_interval (n:=17) (w:=0x2038800602028101602048201a02298100602) (by decide +kernel))
private theorem s36451x0_1 : Sum (candidate 36451) 1 192 (-736) := checked (by decide +kernel)
private theorem s36451x1_2 : Sum (candidate 36451) 193 25 (-621) := checked (by decide +kernel)
private theorem s36451x0_2 : Sum (candidate 36451) 1 217 (-1357) := join (a:=1) (n:=192) (m:=25) (z:=(-736)) (w:=(-621)) s36451x0_1 s36451x1_2
private theorem p36451x0_1 : Sum (page 36451) 0 32 25293 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36451x1_2 : Sum (page 36451) 32 32 (-20392) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36451x0_2 : Sum (page 36451) 0 64 4901 := join (a:=0) (n:=32) (m:=32) (z:=25293) (w:=(-20392)) p36451x0_1 p36451x1_2
private theorem p36451x2_3 : Sum (page 36451) 64 32 (-25940) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36451x3_4 : Sum (page 36451) 96 27 24350 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36451x2_4 : Sum (page 36451) 64 59 (-1590) := join (a:=64) (n:=32) (m:=27) (z:=(-25940)) (w:=24350) p36451x2_3 p36451x3_4
private theorem p36451x0_4 : Sum (page 36451) 0 123 3311 := join (a:=0) (n:=64) (m:=59) (z:=4901) (w:=(-1590)) p36451x0_2 p36451x2_4
private theorem r36451 : Mixed 36451 36452 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1357)) (t:=3311) (by decide +kernel) s36451x0_2 p36451x0_4 (by decide +kernel))
private theorem g36451 : Mixed 36452 36457 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s36457x0_1 : Sum (candidate 36457) 1 192 (-653) := checked (by decide +kernel)
private theorem s36457x1_2 : Sum (candidate 36457) 193 25 (-630) := checked (by decide +kernel)
private theorem s36457x0_2 : Sum (candidate 36457) 1 217 (-1283) := join (a:=1) (n:=192) (m:=25) (z:=(-653)) (w:=(-630)) s36457x0_1 s36457x1_2
private theorem p36457x0_1 : Sum (page 36457) 0 32 25244 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36457x1_2 : Sum (page 36457) 32 32 (-20350) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36457x0_2 : Sum (page 36457) 0 64 4894 := join (a:=0) (n:=32) (m:=32) (z:=25244) (w:=(-20350)) p36457x0_1 p36457x1_2
private theorem p36457x2_3 : Sum (page 36457) 64 32 (-26002) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36457x3_4 : Sum (page 36457) 96 27 24345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36457x2_4 : Sum (page 36457) 64 59 (-1657) := join (a:=64) (n:=32) (m:=27) (z:=(-26002)) (w:=24345) p36457x2_3 p36457x3_4
private theorem p36457x0_4 : Sum (page 36457) 0 123 3237 := join (a:=0) (n:=64) (m:=59) (z:=4894) (w:=(-1657)) p36457x0_2 p36457x2_4
private theorem r36457 : Mixed 36457 36458 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1283)) (t:=3237) (by decide +kernel) s36457x0_2 p36457x0_4 (by decide +kernel))
private theorem g36457 : Mixed 36458 36467 := from_sparse (skip_interval (n:=9) (w:=0x2018400e02328101202) (by decide +kernel))
private theorem s36467x0_1 : Sum (candidate 36467) 1 192 (-654) := checked (by decide +kernel)
private theorem s36467x1_2 : Sum (candidate 36467) 193 25 (-643) := checked (by decide +kernel)
private theorem s36467x0_2 : Sum (candidate 36467) 1 217 (-1297) := join (a:=1) (n:=192) (m:=25) (z:=(-654)) (w:=(-643)) s36467x0_1 s36467x1_2
private theorem p36467x0_1 : Sum (page 36467) 0 32 25277 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36467x1_2 : Sum (page 36467) 32 32 (-20370) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36467x0_2 : Sum (page 36467) 0 64 4907 := join (a:=0) (n:=32) (m:=32) (z:=25277) (w:=(-20370)) p36467x0_1 p36467x1_2
private theorem p36467x2_3 : Sum (page 36467) 64 32 (-26004) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36467x3_4 : Sum (page 36467) 96 27 24348 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36467x2_4 : Sum (page 36467) 64 59 (-1656) := join (a:=64) (n:=32) (m:=27) (z:=(-26004)) (w:=24348) p36467x2_3 p36467x3_4
private theorem p36467x0_4 : Sum (page 36467) 0 123 3251 := join (a:=0) (n:=64) (m:=59) (z:=4907) (w:=(-1656)) p36467x0_2 p36467x2_4
private theorem r36467 : Mixed 36467 36468 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1297)) (t:=3251) (by decide +kernel) s36467x0_2 p36467x0_4 (by decide +kernel))
private theorem g36467 : Mixed 36468 36469 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s36469x0_1 : Sum (candidate 36469) 1 192 (-656) := checked (by decide +kernel)
private theorem s36469x1_2 : Sum (candidate 36469) 193 25 (-647) := checked (by decide +kernel)
private theorem s36469x0_2 : Sum (candidate 36469) 1 217 (-1303) := join (a:=1) (n:=192) (m:=25) (z:=(-656)) (w:=(-647)) s36469x0_1 s36469x1_2
private theorem p36469x0_1 : Sum (page 36469) 0 32 25245 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36469x1_2 : Sum (page 36469) 32 32 (-20378) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36469x0_2 : Sum (page 36469) 0 64 4867 := join (a:=0) (n:=32) (m:=32) (z:=25245) (w:=(-20378)) p36469x0_1 p36469x1_2
private theorem p36469x2_3 : Sum (page 36469) 64 32 (-25972) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36469x3_4 : Sum (page 36469) 96 27 24362 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36469x2_4 : Sum (page 36469) 64 59 (-1610) := join (a:=64) (n:=32) (m:=27) (z:=(-25972)) (w:=24362) p36469x2_3 p36469x3_4
private theorem p36469x0_4 : Sum (page 36469) 0 123 3257 := join (a:=0) (n:=64) (m:=59) (z:=4867) (w:=(-1610)) p36469x0_2 p36469x2_4
private theorem r36469 : Mixed 36469 36470 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1303)) (t:=3257) (by decide +kernel) s36469x0_2 p36469x0_4 (by decide +kernel))
private theorem g36469 : Mixed 36470 36473 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s36473x0_1 : Sum (candidate 36473) 1 192 (-601) := checked (by decide +kernel)
private theorem s36473x1_2 : Sum (candidate 36473) 193 25 (-640) := checked (by decide +kernel)
private theorem s36473x0_2 : Sum (candidate 36473) 1 217 (-1241) := join (a:=1) (n:=192) (m:=25) (z:=(-601)) (w:=(-640)) s36473x0_1 s36473x1_2
private theorem p36473x0_1 : Sum (page 36473) 0 32 25233 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36473x1_2 : Sum (page 36473) 32 32 (-20388) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36473x0_2 : Sum (page 36473) 0 64 4845 := join (a:=0) (n:=32) (m:=32) (z:=25233) (w:=(-20388)) p36473x0_1 p36473x1_2
private theorem p36473x2_3 : Sum (page 36473) 64 32 (-25963) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36473x3_4 : Sum (page 36473) 96 27 24313 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36473x2_4 : Sum (page 36473) 64 59 (-1650) := join (a:=64) (n:=32) (m:=27) (z:=(-25963)) (w:=24313) p36473x2_3 p36473x3_4
private theorem p36473x0_4 : Sum (page 36473) 0 123 3195 := join (a:=0) (n:=64) (m:=59) (z:=4845) (w:=(-1650)) p36473x0_2 p36473x2_4
private theorem r36473 : Mixed 36473 36474 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1241)) (t:=3195) (by decide +kernel) s36473x0_2 p36473x0_4 (by decide +kernel))
private theorem g36473 : Mixed 36474 36479 := from_sparse (skip_interval (n:=5) (w:=0x20d8103202) (by decide +kernel))
private theorem s36479x0_1 : Sum (candidate 36479) 1 192 (-603) := checked (by decide +kernel)
private theorem s36479x1_2 : Sum (candidate 36479) 193 25 (-659) := checked (by decide +kernel)
private theorem s36479x0_2 : Sum (candidate 36479) 1 217 (-1262) := join (a:=1) (n:=192) (m:=25) (z:=(-603)) (w:=(-659)) s36479x0_1 s36479x1_2
private theorem p36479x0_1 : Sum (page 36479) 0 32 25243 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36479x1_2 : Sum (page 36479) 32 32 (-20366) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36479x0_2 : Sum (page 36479) 0 64 4877 := join (a:=0) (n:=32) (m:=32) (z:=25243) (w:=(-20366)) p36479x0_1 p36479x1_2
private theorem p36479x2_3 : Sum (page 36479) 64 32 (-25959) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36479x3_4 : Sum (page 36479) 96 27 24298 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36479x2_4 : Sum (page 36479) 64 59 (-1661) := join (a:=64) (n:=32) (m:=27) (z:=(-25959)) (w:=24298) p36479x2_3 p36479x3_4
private theorem p36479x0_4 : Sum (page 36479) 0 123 3216 := join (a:=0) (n:=64) (m:=59) (z:=4877) (w:=(-1661)) p36479x0_2 p36479x2_4
private theorem r36479 : Mixed 36479 36480 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1262)) (t:=3216) (by decide +kernel) s36479x0_2 p36479x0_4 (by decide +kernel))
private theorem g36479 : Mixed 36480 36481 := from_sparse (skip_interval (n:=1) (w:=0x80) (by decide +kernel))
private theorem s36481x0_1 : Sum (candidate 36481) 1 192 (-562) := checked (by decide +kernel)
private theorem s36481x1_2 : Sum (candidate 36481) 193 25 (-662) := checked (by decide +kernel)
private theorem s36481x0_2 : Sum (candidate 36481) 1 217 (-1224) := join (a:=1) (n:=192) (m:=25) (z:=(-562)) (w:=(-662)) s36481x0_1 s36481x1_2
private theorem p36481x0_1 : Sum (page 36481) 0 32 25196 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36481x1_2 : Sum (page 36481) 32 32 (-20321) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36481x0_2 : Sum (page 36481) 0 64 4875 := join (a:=0) (n:=32) (m:=32) (z:=25196) (w:=(-20321)) p36481x0_1 p36481x1_2
private theorem p36481x2_3 : Sum (page 36481) 64 32 (-25973) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36481x3_4 : Sum (page 36481) 96 27 24276 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36481x2_4 : Sum (page 36481) 64 59 (-1697) := join (a:=64) (n:=32) (m:=27) (z:=(-25973)) (w:=24276) p36481x2_3 p36481x3_4
private theorem p36481x0_4 : Sum (page 36481) 0 123 3178 := join (a:=0) (n:=64) (m:=59) (z:=4875) (w:=(-1697)) p36481x0_2 p36481x2_4
private theorem r36481 : Mixed 36481 36482 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1224)) (t:=3178) (by decide +kernel) s36481x0_2 p36481x0_4 (by decide +kernel))
private theorem g36481 : Mixed 36482 36493 := from_sparse (skip_interval (n:=11) (w:=0x100e02018201602028100602) (by decide +kernel))
private theorem s36493x0_1 : Sum (candidate 36493) 1 192 (-559) := checked (by decide +kernel)
private theorem s36493x1_2 : Sum (candidate 36493) 193 25 (-620) := checked (by decide +kernel)
private theorem s36493x0_2 : Sum (candidate 36493) 1 217 (-1179) := join (a:=1) (n:=192) (m:=25) (z:=(-559)) (w:=(-620)) s36493x0_1 s36493x1_2
private theorem p36493x0_1 : Sum (page 36493) 0 32 25272 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36493x1_2 : Sum (page 36493) 32 32 (-20293) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36493x0_2 : Sum (page 36493) 0 64 4979 := join (a:=0) (n:=32) (m:=32) (z:=25272) (w:=(-20293)) p36493x0_1 p36493x1_2
private theorem p36493x2_3 : Sum (page 36493) 64 32 (-26082) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36493x3_4 : Sum (page 36493) 96 27 24236 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36493x2_4 : Sum (page 36493) 64 59 (-1846) := join (a:=64) (n:=32) (m:=27) (z:=(-26082)) (w:=24236) p36493x2_3 p36493x3_4
private theorem p36493x0_4 : Sum (page 36493) 0 123 3133 := join (a:=0) (n:=64) (m:=59) (z:=4979) (w:=(-1846)) p36493x0_2 p36493x2_4
private theorem r36493 : Mixed 36493 36494 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1179)) (t:=3133) (by decide +kernel) s36493x0_2 p36493x0_4 (by decide +kernel))
private theorem g36493 : Mixed 36494 36497 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s36497x0_1 : Sum (candidate 36497) 1 192 (-619) := checked (by decide +kernel)
private theorem s36497x1_2 : Sum (candidate 36497) 193 25 (-616) := checked (by decide +kernel)
private theorem s36497x0_2 : Sum (candidate 36497) 1 217 (-1235) := join (a:=1) (n:=192) (m:=25) (z:=(-619)) (w:=(-616)) s36497x0_1 s36497x1_2
private theorem p36497x0_1 : Sum (page 36497) 0 32 25268 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36497x1_2 : Sum (page 36497) 32 32 (-20300) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36497x0_2 : Sum (page 36497) 0 64 4968 := join (a:=0) (n:=32) (m:=32) (z:=25268) (w:=(-20300)) p36497x0_1 p36497x1_2
private theorem p36497x2_3 : Sum (page 36497) 64 32 (-26032) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36497x3_4 : Sum (page 36497) 96 27 24253 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36497x2_4 : Sum (page 36497) 64 59 (-1779) := join (a:=64) (n:=32) (m:=27) (z:=(-26032)) (w:=24253) p36497x2_3 p36497x3_4
private theorem p36497x0_4 : Sum (page 36497) 0 123 3189 := join (a:=0) (n:=64) (m:=59) (z:=4968) (w:=(-1779)) p36497x0_2 p36497x2_4
private theorem r36497 : Mixed 36497 36498 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1235)) (t:=3189) (by decide +kernel) s36497x0_2 p36497x0_4 (by decide +kernel))
private theorem g36497 : Mixed 36498 36523 := from_sparse (skip_interval (n:=25) (w:=0x21d8200602068100a02048803a02058100602028215a02018102202) (by decide +kernel))
private theorem s36523x0_1 : Sum (candidate 36523) 1 192 (-688) := checked (by decide +kernel)
private theorem s36523x1_2 : Sum (candidate 36523) 193 25 (-623) := checked (by decide +kernel)
private theorem s36523x0_2 : Sum (candidate 36523) 1 217 (-1311) := join (a:=1) (n:=192) (m:=25) (z:=(-688)) (w:=(-623)) s36523x0_1 s36523x1_2
private theorem p36523x0_1 : Sum (page 36523) 0 32 25227 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36523x1_2 : Sum (page 36523) 32 32 (-20334) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36523x0_2 : Sum (page 36523) 0 64 4893 := join (a:=0) (n:=32) (m:=32) (z:=25227) (w:=(-20334)) p36523x0_1 p36523x1_2
private theorem p36523x2_3 : Sum (page 36523) 64 32 (-25894) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36523x3_4 : Sum (page 36523) 96 27 24266 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36523x2_4 : Sum (page 36523) 64 59 (-1628) := join (a:=64) (n:=32) (m:=27) (z:=(-25894)) (w:=24266) p36523x2_3 p36523x3_4
private theorem p36523x0_4 : Sum (page 36523) 0 123 3265 := join (a:=0) (n:=64) (m:=59) (z:=4893) (w:=(-1628)) p36523x0_2 p36523x2_4
private theorem r36523 : Mixed 36523 36524 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1311)) (t:=3265) (by decide +kernel) s36523x0_2 p36523x0_4 (by decide +kernel))
private theorem g36523 : Mixed 36524 36527 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s36527x0_1 : Sum (candidate 36527) 1 192 (-678) := checked (by decide +kernel)
private theorem s36527x1_2 : Sum (candidate 36527) 193 25 (-650) := checked (by decide +kernel)
private theorem s36527x0_2 : Sum (candidate 36527) 1 217 (-1328) := join (a:=1) (n:=192) (m:=25) (z:=(-678)) (w:=(-650)) s36527x0_1 s36527x1_2
private theorem p36527x0_1 : Sum (page 36527) 0 32 25228 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36527x1_2 : Sum (page 36527) 32 32 (-20344) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36527x0_2 : Sum (page 36527) 0 64 4884 := join (a:=0) (n:=32) (m:=32) (z:=25228) (w:=(-20344)) p36527x0_1 p36527x1_2
private theorem p36527x2_3 : Sum (page 36527) 64 32 (-25882) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36527x3_4 : Sum (page 36527) 96 27 24280 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36527x2_4 : Sum (page 36527) 64 59 (-1602) := join (a:=64) (n:=32) (m:=27) (z:=(-25882)) (w:=24280) p36527x2_3 p36527x3_4
private theorem p36527x0_4 : Sum (page 36527) 0 123 3282 := join (a:=0) (n:=64) (m:=59) (z:=4884) (w:=(-1602)) p36527x0_2 p36527x2_4
private theorem r36527 : Mixed 36527 36528 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1328)) (t:=3282) (by decide +kernel) s36527x0_2 p36527x0_4 (by decide +kernel))
private theorem g36527 : Mixed 36528 36529 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s36529x0_1 : Sum (candidate 36529) 1 192 (-682) := checked (by decide +kernel)
private theorem s36529x1_2 : Sum (candidate 36529) 193 25 (-638) := checked (by decide +kernel)
private theorem s36529x0_2 : Sum (candidate 36529) 1 217 (-1320) := join (a:=1) (n:=192) (m:=25) (z:=(-682)) (w:=(-638)) s36529x0_1 s36529x1_2
private theorem p36529x0_1 : Sum (page 36529) 0 32 25227 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36529x1_2 : Sum (page 36529) 32 32 (-20361) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36529x0_2 : Sum (page 36529) 0 64 4866 := join (a:=0) (n:=32) (m:=32) (z:=25227) (w:=(-20361)) p36529x0_1 p36529x1_2
private theorem p36529x2_3 : Sum (page 36529) 64 32 (-25885) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36529x3_4 : Sum (page 36529) 96 27 24293 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36529x2_4 : Sum (page 36529) 64 59 (-1592) := join (a:=64) (n:=32) (m:=27) (z:=(-25885)) (w:=24293) p36529x2_3 p36529x3_4
private theorem p36529x0_4 : Sum (page 36529) 0 123 3274 := join (a:=0) (n:=64) (m:=59) (z:=4866) (w:=(-1592)) p36529x0_2 p36529x2_4
private theorem r36529 : Mixed 36529 36530 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1320)) (t:=3274) (by decide +kernel) s36529x0_2 p36529x0_4 (by decide +kernel))
private theorem g36529 : Mixed 36530 36541 := from_sparse (skip_interval (n:=11) (w:=0x107a02018200a0203810a202) (by decide +kernel))
private theorem s36541x0_1 : Sum (candidate 36541) 1 192 (-749) := checked (by decide +kernel)
private theorem s36541x1_2 : Sum (candidate 36541) 193 25 (-568) := checked (by decide +kernel)
private theorem s36541x0_2 : Sum (candidate 36541) 1 217 (-1317) := join (a:=1) (n:=192) (m:=25) (z:=(-749)) (w:=(-568)) s36541x0_1 s36541x1_2
private theorem p36541x0_1 : Sum (page 36541) 0 32 25198 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36541x1_2 : Sum (page 36541) 32 32 (-20298) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36541x0_2 : Sum (page 36541) 0 64 4900 := join (a:=0) (n:=32) (m:=32) (z:=25198) (w:=(-20298)) p36541x0_1 p36541x1_2
private theorem p36541x2_3 : Sum (page 36541) 64 32 (-25882) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36541x3_4 : Sum (page 36541) 96 27 24253 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36541x2_4 : Sum (page 36541) 64 59 (-1629) := join (a:=64) (n:=32) (m:=27) (z:=(-25882)) (w:=24253) p36541x2_3 p36541x3_4
private theorem p36541x0_4 : Sum (page 36541) 0 123 3271 := join (a:=0) (n:=64) (m:=59) (z:=4900) (w:=(-1629)) p36541x0_2 p36541x2_4
private theorem r36541 : Mixed 36541 36542 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1317)) (t:=3271) (by decide +kernel) s36541x0_2 p36541x0_4 (by decide +kernel))
private theorem g36541 : Mixed 36542 36551 := from_sparse (skip_interval (n:=9) (w:=0x2048100e02029000602) (by decide +kernel))
private theorem s36551x0_1 : Sum (candidate 36551) 1 192 (-731) := checked (by decide +kernel)
private theorem s36551x1_2 : Sum (candidate 36551) 193 25 (-546) := checked (by decide +kernel)
private theorem s36551x0_2 : Sum (candidate 36551) 1 217 (-1277) := join (a:=1) (n:=192) (m:=25) (z:=(-731)) (w:=(-546)) s36551x0_1 s36551x1_2
private theorem p36551x0_1 : Sum (page 36551) 0 32 25185 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36551x1_2 : Sum (page 36551) 32 32 (-20354) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36551x0_2 : Sum (page 36551) 0 64 4831 := join (a:=0) (n:=32) (m:=32) (z:=25185) (w:=(-20354)) p36551x0_1 p36551x1_2
private theorem p36551x2_3 : Sum (page 36551) 64 32 (-25868) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36551x3_4 : Sum (page 36551) 96 27 24268 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36551x2_4 : Sum (page 36551) 64 59 (-1600) := join (a:=64) (n:=32) (m:=27) (z:=(-25868)) (w:=24268) p36551x2_3 p36551x3_4
private theorem p36551x0_4 : Sum (page 36551) 0 123 3231 := join (a:=0) (n:=64) (m:=59) (z:=4831) (w:=(-1600)) p36551x0_2 p36551x2_4
private theorem r36551 : Mixed 36551 36552 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1277)) (t:=3231) (by decide +kernel) s36551x0_2 p36551x0_4 (by decide +kernel))
private theorem g36551 : Mixed 36552 36559 := from_sparse (skip_interval (n:=7) (w:=0x91604018081608) (by decide +kernel))
private theorem s36559x0_1 : Sum (candidate 36559) 1 192 (-758) := checked (by decide +kernel)
private theorem s36559x1_2 : Sum (candidate 36559) 193 25 (-559) := checked (by decide +kernel)
private theorem s36559x0_2 : Sum (candidate 36559) 1 217 (-1317) := join (a:=1) (n:=192) (m:=25) (z:=(-758)) (w:=(-559)) s36559x0_1 s36559x1_2
private theorem p36559x0_1 : Sum (page 36559) 0 32 25180 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36559x1_2 : Sum (page 36559) 32 32 (-20291) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36559x0_2 : Sum (page 36559) 0 64 4889 := join (a:=0) (n:=32) (m:=32) (z:=25180) (w:=(-20291)) p36559x0_1 p36559x1_2
private theorem p36559x2_3 : Sum (page 36559) 64 32 (-25911) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36559x3_4 : Sum (page 36559) 96 27 24293 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36559x2_4 : Sum (page 36559) 64 59 (-1618) := join (a:=64) (n:=32) (m:=27) (z:=(-25911)) (w:=24293) p36559x2_3 p36559x3_4
private theorem p36559x0_4 : Sum (page 36559) 0 123 3271 := join (a:=0) (n:=64) (m:=59) (z:=4889) (w:=(-1618)) p36559x0_2 p36559x2_4
private theorem r36559 : Mixed 36559 36560 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1317)) (t:=3271) (by decide +kernel) s36559x0_2 p36559x0_4 (by decide +kernel))
private theorem g36559 : Mixed 36560 36563 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s36563x0_1 : Sum (candidate 36563) 1 192 (-803) := checked (by decide +kernel)
private theorem s36563x1_2 : Sum (candidate 36563) 193 25 (-557) := checked (by decide +kernel)
private theorem s36563x0_2 : Sum (candidate 36563) 1 217 (-1360) := join (a:=1) (n:=192) (m:=25) (z:=(-803)) (w:=(-557)) s36563x0_1 s36563x1_2
private theorem p36563x0_1 : Sum (page 36563) 0 32 25181 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36563x1_2 : Sum (page 36563) 32 32 (-20297) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36563x0_2 : Sum (page 36563) 0 64 4884 := join (a:=0) (n:=32) (m:=32) (z:=25181) (w:=(-20297)) p36563x0_1 p36563x1_2
private theorem p36563x2_3 : Sum (page 36563) 64 32 (-25873) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36563x3_4 : Sum (page 36563) 96 27 24303 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36563x2_4 : Sum (page 36563) 64 59 (-1570) := join (a:=64) (n:=32) (m:=27) (z:=(-25873)) (w:=24303) p36563x2_3 p36563x3_4
private theorem p36563x0_4 : Sum (page 36563) 0 123 3314 := join (a:=0) (n:=64) (m:=59) (z:=4884) (w:=(-1570)) p36563x0_2 p36563x2_4
private theorem r36563 : Mixed 36563 36564 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1360)) (t:=3314) (by decide +kernel) s36563x0_2 p36563x0_4 (by decide +kernel))
private theorem g36563 : Mixed 36564 36571 := from_sparse (skip_interval (n:=7) (w:=0x81a08048080a04) (by decide +kernel))
private theorem s36571x0_1 : Sum (candidate 36571) 1 192 (-840) := checked (by decide +kernel)
private theorem s36571x1_2 : Sum (candidate 36571) 193 25 (-540) := checked (by decide +kernel)
private theorem s36571x0_2 : Sum (candidate 36571) 1 217 (-1380) := join (a:=1) (n:=192) (m:=25) (z:=(-840)) (w:=(-540)) s36571x0_1 s36571x1_2
private theorem p36571x0_1 : Sum (page 36571) 0 32 25216 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36571x1_2 : Sum (page 36571) 32 32 (-20323) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36571x0_2 : Sum (page 36571) 0 64 4893 := join (a:=0) (n:=32) (m:=32) (z:=25216) (w:=(-20323)) p36571x0_1 p36571x1_2
private theorem p36571x2_3 : Sum (page 36571) 64 32 (-25864) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36571x3_4 : Sum (page 36571) 96 27 24305 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36571x2_4 : Sum (page 36571) 64 59 (-1559) := join (a:=64) (n:=32) (m:=27) (z:=(-25864)) (w:=24305) p36571x2_3 p36571x3_4
private theorem p36571x0_4 : Sum (page 36571) 0 123 3334 := join (a:=0) (n:=64) (m:=59) (z:=4893) (w:=(-1559)) p36571x0_2 p36571x2_4
private theorem r36571 : Mixed 36571 36572 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1380)) (t:=3334) (by decide +kernel) s36571x0_2 p36571x0_4 (by decide +kernel))
private theorem g36571 : Mixed 36572 36583 := from_sparse (skip_interval (n:=11) (w:=0x93a04018089e200c8080604) (by decide +kernel))
private theorem s36583x0_1 : Sum (candidate 36583) 1 192 (-775) := checked (by decide +kernel)
private theorem s36583x1_2 : Sum (candidate 36583) 193 25 (-532) := checked (by decide +kernel)
private theorem s36583x0_2 : Sum (candidate 36583) 1 217 (-1307) := join (a:=1) (n:=192) (m:=25) (z:=(-775)) (w:=(-532)) s36583x0_1 s36583x1_2
private theorem p36583x0_1 : Sum (page 36583) 0 32 25153 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36583x1_2 : Sum (page 36583) 32 32 (-20254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36583x0_2 : Sum (page 36583) 0 64 4899 := join (a:=0) (n:=32) (m:=32) (z:=25153) (w:=(-20254)) p36583x0_1 p36583x1_2
private theorem p36583x2_3 : Sum (page 36583) 64 32 (-25906) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36583x3_4 : Sum (page 36583) 96 27 24268 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36583x2_4 : Sum (page 36583) 64 59 (-1638) := join (a:=64) (n:=32) (m:=27) (z:=(-25906)) (w:=24268) p36583x2_3 p36583x3_4
private theorem p36583x0_4 : Sum (page 36583) 0 123 3261 := join (a:=0) (n:=64) (m:=59) (z:=4899) (w:=(-1638)) p36583x0_2 p36583x2_4
private theorem r36583 : Mixed 36583 36584 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1307)) (t:=3261) (by decide +kernel) s36583x0_2 p36583x0_4 (by decide +kernel))
private theorem g36583 : Mixed 36584 36587 := from_sparse (skip_interval (n:=3) (w:=0x83608) (by decide +kernel))
private theorem s36587x0_1 : Sum (candidate 36587) 1 192 (-720) := checked (by decide +kernel)
private theorem s36587x1_2 : Sum (candidate 36587) 193 25 (-524) := checked (by decide +kernel)
private theorem s36587x0_2 : Sum (candidate 36587) 1 217 (-1244) := join (a:=1) (n:=192) (m:=25) (z:=(-720)) (w:=(-524)) s36587x0_1 s36587x1_2
private theorem p36587x0_1 : Sum (page 36587) 0 32 25152 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36587x1_2 : Sum (page 36587) 32 32 (-20251) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36587x0_2 : Sum (page 36587) 0 64 4901 := join (a:=0) (n:=32) (m:=32) (z:=25152) (w:=(-20251)) p36587x0_1 p36587x1_2
private theorem p36587x2_3 : Sum (page 36587) 64 32 (-25939) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36587x3_4 : Sum (page 36587) 96 27 24236 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36587x2_4 : Sum (page 36587) 64 59 (-1703) := join (a:=64) (n:=32) (m:=27) (z:=(-25939)) (w:=24236) p36587x2_3 p36587x3_4
private theorem p36587x0_4 : Sum (page 36587) 0 123 3198 := join (a:=0) (n:=64) (m:=59) (z:=4901) (w:=(-1703)) p36587x0_2 p36587x2_4
private theorem r36587 : Mixed 36587 36588 := rect_one (certify (K:=217) (blocks:=123) (s:=(-1244)) (t:=3198) (by decide +kernel) s36587x0_2 p36587x0_4 (by decide +kernel))
private theorem g36587 : Mixed 36588 36599 := from_sparse (skip_interval (n:=11) (w:=0x80604028082e10018080e04) (by decide +kernel))
private theorem s36599x0_1 : Sum (candidate 36599) 1 192 (-709) := checked (by decide +kernel)
private theorem s36599x1_2 : Sum (candidate 36599) 193 24 (-535) := checked (by decide +kernel)
private theorem s36599x0_2 : Sum (candidate 36599) 1 216 (-1244) := join (a:=1) (n:=192) (m:=24) (z:=(-709)) (w:=(-535)) s36599x0_1 s36599x1_2
private theorem p36599x0_1 : Sum (page 36599) 0 32 25155 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36599x1_2 : Sum (page 36599) 32 32 (-20287) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36599x0_2 : Sum (page 36599) 0 64 4868 := join (a:=0) (n:=32) (m:=32) (z:=25155) (w:=(-20287)) p36599x0_1 p36599x1_2
private theorem p36599x2_3 : Sum (page 36599) 64 32 (-25919) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36599x3_4 : Sum (page 36599) 96 27 24240 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36599x2_4 : Sum (page 36599) 64 59 (-1679) := join (a:=64) (n:=32) (m:=27) (z:=(-25919)) (w:=24240) p36599x2_3 p36599x3_4
private theorem p36599x0_4 : Sum (page 36599) 0 123 3189 := join (a:=0) (n:=64) (m:=59) (z:=4868) (w:=(-1679)) p36599x0_2 p36599x2_4
private theorem r36599 : Mixed 36599 36600 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1244)) (t:=3189) (by decide +kernel) s36599x0_2 p36599x0_4 (by decide +kernel))
private theorem g36599 : Mixed 36600 36607 := from_sparse (skip_interval (n:=7) (w:=0x80a04048082208) (by decide +kernel))
private theorem s36607x0_1 : Sum (candidate 36607) 1 192 (-732) := checked (by decide +kernel)
private theorem s36607x1_2 : Sum (candidate 36607) 193 24 (-530) := checked (by decide +kernel)
private theorem s36607x0_2 : Sum (candidate 36607) 1 216 (-1262) := join (a:=1) (n:=192) (m:=24) (z:=(-732)) (w:=(-530)) s36607x0_1 s36607x1_2
private theorem p36607x0_1 : Sum (page 36607) 0 32 25141 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36607x1_2 : Sum (page 36607) 32 32 (-20314) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36607x0_2 : Sum (page 36607) 0 64 4827 := join (a:=0) (n:=32) (m:=32) (z:=25141) (w:=(-20314)) p36607x0_1 p36607x1_2
private theorem p36607x2_3 : Sum (page 36607) 64 32 (-25901) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36607x3_4 : Sum (page 36607) 96 27 24281 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36607x2_4 : Sum (page 36607) 64 59 (-1620) := join (a:=64) (n:=32) (m:=27) (z:=(-25901)) (w:=24281) p36607x2_3 p36607x3_4
private theorem p36607x0_4 : Sum (page 36607) 0 123 3207 := join (a:=0) (n:=64) (m:=59) (z:=4827) (w:=(-1620)) p36607x0_2 p36607x2_4
private theorem r36607 : Mixed 36607 36608 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1262)) (t:=3207) (by decide +kernel) s36607x0_2 p36607x0_4 (by decide +kernel))
private theorem g36607 : Mixed 36608 36629 := from_sparse (skip_interval (n:=21) (w:=0x401808fa101a8081204058080e080180826040f808068f) (by decide +kernel))
private theorem s36629x0_1 : Sum (candidate 36629) 1 192 (-731) := checked (by decide +kernel)
private theorem s36629x1_2 : Sum (candidate 36629) 193 24 (-527) := checked (by decide +kernel)
private theorem s36629x0_2 : Sum (candidate 36629) 1 216 (-1258) := join (a:=1) (n:=192) (m:=24) (z:=(-731)) (w:=(-527)) s36629x0_1 s36629x1_2
private theorem p36629x0_1 : Sum (page 36629) 0 32 25054 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36629x1_2 : Sum (page 36629) 32 32 (-20203) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36629x0_2 : Sum (page 36629) 0 64 4851 := join (a:=0) (n:=32) (m:=32) (z:=25054) (w:=(-20203)) p36629x0_1 p36629x1_2
private theorem p36629x2_3 : Sum (page 36629) 64 32 (-25850) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36629x3_4 : Sum (page 36629) 96 27 24202 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36629x2_4 : Sum (page 36629) 64 59 (-1648) := join (a:=64) (n:=32) (m:=27) (z:=(-25850)) (w:=24202) p36629x2_3 p36629x3_4
private theorem p36629x0_4 : Sum (page 36629) 0 123 3203 := join (a:=0) (n:=64) (m:=59) (z:=4851) (w:=(-1648)) p36629x0_2 p36629x2_4
private theorem r36629 : Mixed 36629 36630 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1258)) (t:=3203) (by decide +kernel) s36629x0_2 p36629x0_4 (by decide +kernel))
private theorem g36629 : Mixed 36630 36637 := from_sparse (skip_interval (n:=7) (w:=0x100a02018200e02) (by decide +kernel))
private theorem s36637x0_1 : Sum (candidate 36637) 1 192 (-805) := checked (by decide +kernel)
private theorem s36637x1_2 : Sum (candidate 36637) 193 24 (-527) := checked (by decide +kernel)
private theorem s36637x0_2 : Sum (candidate 36637) 1 216 (-1332) := join (a:=1) (n:=192) (m:=24) (z:=(-805)) (w:=(-527)) s36637x0_1 s36637x1_2
private theorem p36637x0_1 : Sum (page 36637) 0 32 25171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36637x1_2 : Sum (page 36637) 32 32 (-20236) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36637x0_2 : Sum (page 36637) 0 64 4935 := join (a:=0) (n:=32) (m:=32) (z:=25171) (w:=(-20236)) p36637x0_1 p36637x1_2
private theorem p36637x2_3 : Sum (page 36637) 64 32 (-25812) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36637x3_4 : Sum (page 36637) 96 27 24154 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36637x2_4 : Sum (page 36637) 64 59 (-1658) := join (a:=64) (n:=32) (m:=27) (z:=(-25812)) (w:=24154) p36637x2_3 p36637x3_4
private theorem p36637x0_4 : Sum (page 36637) 0 123 3277 := join (a:=0) (n:=64) (m:=59) (z:=4935) (w:=(-1658)) p36637x0_2 p36637x2_4
private theorem r36637 : Mixed 36637 36638 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1332)) (t:=3277) (by decide +kernel) s36637x0_2 p36637x0_4 (by decide +kernel))
private theorem g36637 : Mixed 36638 36643 := from_sparse (skip_interval (n:=5) (w:=0x2058803602) (by decide +kernel))
private theorem s36643x0_1 : Sum (candidate 36643) 1 192 (-792) := checked (by decide +kernel)
private theorem s36643x1_2 : Sum (candidate 36643) 193 24 (-527) := checked (by decide +kernel)
private theorem s36643x0_2 : Sum (candidate 36643) 1 216 (-1319) := join (a:=1) (n:=192) (m:=24) (z:=(-792)) (w:=(-527)) s36643x0_1 s36643x1_2
private theorem p36643x0_1 : Sum (page 36643) 0 32 25160 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36643x1_2 : Sum (page 36643) 32 32 (-20266) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36643x0_2 : Sum (page 36643) 0 64 4894 := join (a:=0) (n:=32) (m:=32) (z:=25160) (w:=(-20266)) p36643x0_1 p36643x1_2
private theorem p36643x2_3 : Sum (page 36643) 64 32 (-25792) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36643x3_4 : Sum (page 36643) 96 27 24162 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36643x2_4 : Sum (page 36643) 64 59 (-1630) := join (a:=64) (n:=32) (m:=27) (z:=(-25792)) (w:=24162) p36643x2_3 p36643x3_4
private theorem p36643x0_4 : Sum (page 36643) 0 123 3264 := join (a:=0) (n:=64) (m:=59) (z:=4894) (w:=(-1630)) p36643x0_2 p36643x2_4
private theorem r36643 : Mixed 36643 36644 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1319)) (t:=3264) (by decide +kernel) s36643x0_2 p36643x0_4 (by decide +kernel))
private theorem g36643 : Mixed 36644 36653 := from_sparse (skip_interval (n:=9) (w:=0x4018088608068080604) (by decide +kernel))
private theorem s36653x0_1 : Sum (candidate 36653) 1 192 (-738) := checked (by decide +kernel)
private theorem s36653x1_2 : Sum (candidate 36653) 193 24 (-549) := checked (by decide +kernel)
private theorem s36653x0_2 : Sum (candidate 36653) 1 216 (-1287) := join (a:=1) (n:=192) (m:=24) (z:=(-738)) (w:=(-549)) s36653x0_1 s36653x1_2
private theorem p36653x0_1 : Sum (page 36653) 0 32 25114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36653x1_2 : Sum (page 36653) 32 32 (-20254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36653x0_2 : Sum (page 36653) 0 64 4860 := join (a:=0) (n:=32) (m:=32) (z:=25114) (w:=(-20254)) p36653x0_1 p36653x1_2
private theorem p36653x2_3 : Sum (page 36653) 64 32 (-25794) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36653x3_4 : Sum (page 36653) 96 27 24166 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36653x2_4 : Sum (page 36653) 64 59 (-1628) := join (a:=64) (n:=32) (m:=27) (z:=(-25794)) (w:=24166) p36653x2_3 p36653x3_4
private theorem p36653x0_4 : Sum (page 36653) 0 123 3232 := join (a:=0) (n:=64) (m:=59) (z:=4860) (w:=(-1628)) p36653x0_2 p36653x2_4
private theorem r36653 : Mixed 36653 36654 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1287)) (t:=3232) (by decide +kernel) s36653x0_2 p36653x0_4 (by decide +kernel))
private theorem g36653 : Mixed 36654 36671 := from_sparse (skip_interval (n:=17) (w:=0x2018104a020282006021e8100e02048400a02) (by decide +kernel))
private theorem s36671x0_1 : Sum (candidate 36671) 1 192 (-811) := checked (by decide +kernel)
private theorem s36671x1_2 : Sum (candidate 36671) 193 24 (-527) := checked (by decide +kernel)
private theorem s36671x0_2 : Sum (candidate 36671) 1 216 (-1338) := join (a:=1) (n:=192) (m:=24) (z:=(-811)) (w:=(-527)) s36671x0_1 s36671x1_2
private theorem p36671x0_1 : Sum (page 36671) 0 32 25132 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36671x1_2 : Sum (page 36671) 32 32 (-20218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36671x0_2 : Sum (page 36671) 0 64 4914 := join (a:=0) (n:=32) (m:=32) (z:=25132) (w:=(-20218)) p36671x0_1 p36671x1_2
private theorem p36671x2_3 : Sum (page 36671) 64 32 (-25797) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36671x3_4 : Sum (page 36671) 96 27 24166 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36671x2_4 : Sum (page 36671) 64 59 (-1631) := join (a:=64) (n:=32) (m:=27) (z:=(-25797)) (w:=24166) p36671x2_3 p36671x3_4
private theorem p36671x0_4 : Sum (page 36671) 0 123 3283 := join (a:=0) (n:=64) (m:=59) (z:=4914) (w:=(-1631)) p36671x0_2 p36671x2_4
private theorem r36671 : Mixed 36671 36672 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1338)) (t:=3283) (by decide +kernel) s36671x0_2 p36671x0_4 (by decide +kernel))
private theorem g36671 : Mixed 36672 36677 := from_sparse (skip_interval (n:=5) (w:=0x4048080e40) (by decide +kernel))
private theorem s36677x0_1 : Sum (candidate 36677) 1 192 (-829) := checked (by decide +kernel)
private theorem s36677x1_2 : Sum (candidate 36677) 193 24 (-508) := checked (by decide +kernel)
private theorem s36677x0_2 : Sum (candidate 36677) 1 216 (-1337) := join (a:=1) (n:=192) (m:=24) (z:=(-829)) (w:=(-508)) s36677x0_1 s36677x1_2
private theorem p36677x0_1 : Sum (page 36677) 0 32 25122 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36677x1_2 : Sum (page 36677) 32 32 (-20198) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36677x0_2 : Sum (page 36677) 0 64 4924 := join (a:=0) (n:=32) (m:=32) (z:=25122) (w:=(-20198)) p36677x0_1 p36677x1_2
private theorem p36677x2_3 : Sum (page 36677) 64 32 (-25809) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36677x3_4 : Sum (page 36677) 96 27 24167 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36677x2_4 : Sum (page 36677) 64 59 (-1642) := join (a:=64) (n:=32) (m:=27) (z:=(-25809)) (w:=24167) p36677x2_3 p36677x3_4
private theorem p36677x0_4 : Sum (page 36677) 0 123 3282 := join (a:=0) (n:=64) (m:=59) (z:=4924) (w:=(-1642)) p36677x0_2 p36677x2_4
private theorem r36677 : Mixed 36677 36678 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1337)) (t:=3282) (by decide +kernel) s36677x0_2 p36677x0_4 (by decide +kernel))
private theorem g36677 : Mixed 36678 36683 := from_sparse (skip_interval (n:=5) (w:=0x2018205602) (by decide +kernel))
private theorem s36683x0_1 : Sum (candidate 36683) 1 192 (-819) := checked (by decide +kernel)
private theorem s36683x1_2 : Sum (candidate 36683) 193 24 (-515) := checked (by decide +kernel)
private theorem s36683x0_2 : Sum (candidate 36683) 1 216 (-1334) := join (a:=1) (n:=192) (m:=24) (z:=(-819)) (w:=(-515)) s36683x0_1 s36683x1_2
private theorem p36683x0_1 : Sum (page 36683) 0 32 25073 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36683x1_2 : Sum (page 36683) 32 32 (-20180) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36683x0_2 : Sum (page 36683) 0 64 4893 := join (a:=0) (n:=32) (m:=32) (z:=25073) (w:=(-20180)) p36683x0_1 p36683x1_2
private theorem p36683x2_3 : Sum (page 36683) 64 32 (-25796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36683x3_4 : Sum (page 36683) 96 27 24182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36683x2_4 : Sum (page 36683) 64 59 (-1614) := join (a:=64) (n:=32) (m:=27) (z:=(-25796)) (w:=24182) p36683x2_3 p36683x3_4
private theorem p36683x0_4 : Sum (page 36683) 0 123 3279 := join (a:=0) (n:=64) (m:=59) (z:=4893) (w:=(-1614)) p36683x0_2 p36683x2_4
private theorem r36683 : Mixed 36683 36684 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1334)) (t:=3279) (by decide +kernel) s36683x0_2 p36683x0_4 (by decide +kernel))
private theorem g36683 : Mixed 36684 36691 := from_sparse (skip_interval (n:=7) (w:=0x82610018080a04) (by decide +kernel))
private theorem s36691x0_1 : Sum (candidate 36691) 1 192 (-838) := checked (by decide +kernel)
private theorem s36691x1_2 : Sum (candidate 36691) 193 24 (-479) := checked (by decide +kernel)
private theorem s36691x0_2 : Sum (candidate 36691) 1 216 (-1317) := join (a:=1) (n:=192) (m:=24) (z:=(-838)) (w:=(-479)) s36691x0_1 s36691x1_2
private theorem p36691x0_1 : Sum (page 36691) 0 32 25109 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36691x1_2 : Sum (page 36691) 32 32 (-20246) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36691x0_2 : Sum (page 36691) 0 64 4863 := join (a:=0) (n:=32) (m:=32) (z:=25109) (w:=(-20246)) p36691x0_1 p36691x1_2
private theorem p36691x2_3 : Sum (page 36691) 64 32 (-25785) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36691x3_4 : Sum (page 36691) 96 27 24184 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36691x2_4 : Sum (page 36691) 64 59 (-1601) := join (a:=64) (n:=32) (m:=27) (z:=(-25785)) (w:=24184) p36691x2_3 p36691x3_4
private theorem p36691x0_4 : Sum (page 36691) 0 123 3262 := join (a:=0) (n:=64) (m:=59) (z:=4863) (w:=(-1601)) p36691x0_2 p36691x2_4
private theorem r36691 : Mixed 36691 36692 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1317)) (t:=3262) (by decide +kernel) s36691x0_2 p36691x0_4 (by decide +kernel))
private theorem g36691 : Mixed 36692 36697 := from_sparse (skip_interval (n:=5) (w:=0x8028092e04) (by decide +kernel))
private theorem s36697x0_1 : Sum (candidate 36697) 1 192 (-806) := checked (by decide +kernel)
private theorem s36697x1_2 : Sum (candidate 36697) 193 24 (-478) := checked (by decide +kernel)
private theorem s36697x0_2 : Sum (candidate 36697) 1 216 (-1284) := join (a:=1) (n:=192) (m:=24) (z:=(-806)) (w:=(-478)) s36697x0_1 s36697x1_2
private theorem p36697x0_1 : Sum (page 36697) 0 32 25112 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36697x1_2 : Sum (page 36697) 32 32 (-20261) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36697x0_2 : Sum (page 36697) 0 64 4851 := join (a:=0) (n:=32) (m:=32) (z:=25112) (w:=(-20261)) p36697x0_1 p36697x1_2
private theorem p36697x2_3 : Sum (page 36697) 64 32 (-25785) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36697x3_4 : Sum (page 36697) 96 27 24163 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36697x2_4 : Sum (page 36697) 64 59 (-1622) := join (a:=64) (n:=32) (m:=27) (z:=(-25785)) (w:=24163) p36697x2_3 p36697x3_4
private theorem p36697x0_4 : Sum (page 36697) 0 123 3229 := join (a:=0) (n:=64) (m:=59) (z:=4851) (w:=(-1622)) p36697x0_2 p36697x2_4
private theorem r36697 : Mixed 36697 36698 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1284)) (t:=3229) (by decide +kernel) s36697x0_2 p36697x0_4 (by decide +kernel))
private theorem g36697 : Mixed 36698 36709 := from_sparse (skip_interval (n:=11) (w:=0x10160201880fe02358100602) (by decide +kernel))
private theorem s36709x0_1 : Sum (candidate 36709) 1 192 (-803) := checked (by decide +kernel)
private theorem s36709x1_2 : Sum (candidate 36709) 193 24 (-464) := checked (by decide +kernel)
private theorem s36709x0_2 : Sum (candidate 36709) 1 216 (-1267) := join (a:=1) (n:=192) (m:=24) (z:=(-803)) (w:=(-464)) s36709x0_1 s36709x1_2
private theorem p36709x0_1 : Sum (page 36709) 0 32 25075 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36709x1_2 : Sum (page 36709) 32 32 (-20227) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36709x0_2 : Sum (page 36709) 0 64 4848 := join (a:=0) (n:=32) (m:=32) (z:=25075) (w:=(-20227)) p36709x0_1 p36709x1_2
private theorem p36709x2_3 : Sum (page 36709) 64 32 (-25815) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36709x3_4 : Sum (page 36709) 96 27 24179 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36709x2_4 : Sum (page 36709) 64 59 (-1636) := join (a:=64) (n:=32) (m:=27) (z:=(-25815)) (w:=24179) p36709x2_3 p36709x3_4
private theorem p36709x0_4 : Sum (page 36709) 0 123 3212 := join (a:=0) (n:=64) (m:=59) (z:=4848) (w:=(-1636)) p36709x0_2 p36709x2_4
private theorem r36709 : Mixed 36709 36710 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1267)) (t:=3212) (by decide +kernel) s36709x0_2 p36709x0_4 (by decide +kernel))
private theorem g36709 : Mixed 36710 36713 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s36713x0_1 : Sum (candidate 36713) 1 192 (-851) := checked (by decide +kernel)
private theorem s36713x1_2 : Sum (candidate 36713) 193 24 (-443) := checked (by decide +kernel)
private theorem s36713x0_2 : Sum (candidate 36713) 1 216 (-1294) := join (a:=1) (n:=192) (m:=24) (z:=(-851)) (w:=(-443)) s36713x0_1 s36713x1_2
private theorem p36713x0_1 : Sum (page 36713) 0 32 25031 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36713x1_2 : Sum (page 36713) 32 32 (-20238) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36713x0_2 : Sum (page 36713) 0 64 4793 := join (a:=0) (n:=32) (m:=32) (z:=25031) (w:=(-20238)) p36713x0_1 p36713x1_2
private theorem p36713x2_3 : Sum (page 36713) 64 32 (-25780) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36713x3_4 : Sum (page 36713) 96 27 24226 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36713x2_4 : Sum (page 36713) 64 59 (-1554) := join (a:=64) (n:=32) (m:=27) (z:=(-25780)) (w:=24226) p36713x2_3 p36713x3_4
private theorem p36713x0_4 : Sum (page 36713) 0 123 3239 := join (a:=0) (n:=64) (m:=59) (z:=4793) (w:=(-1554)) p36713x0_2 p36713x2_4
private theorem r36713 : Mixed 36713 36714 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1294)) (t:=3239) (by decide +kernel) s36713x0_2 p36713x0_4 (by decide +kernel))
private theorem g36713 : Mixed 36714 36721 := from_sparse (skip_interval (n:=7) (w:=0x409202018100a02) (by decide +kernel))
private theorem s36721x0_1 : Sum (candidate 36721) 1 192 (-901) := checked (by decide +kernel)
private theorem s36721x1_2 : Sum (candidate 36721) 193 24 (-426) := checked (by decide +kernel)
private theorem s36721x0_2 : Sum (candidate 36721) 1 216 (-1327) := join (a:=1) (n:=192) (m:=24) (z:=(-901)) (w:=(-426)) s36721x0_1 s36721x1_2
private theorem p36721x0_1 : Sum (page 36721) 0 32 25074 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36721x1_2 : Sum (page 36721) 32 32 (-20192) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36721x0_2 : Sum (page 36721) 0 64 4882 := join (a:=0) (n:=32) (m:=32) (z:=25074) (w:=(-20192)) p36721x0_1 p36721x1_2
private theorem p36721x2_3 : Sum (page 36721) 64 32 (-25813) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36721x3_4 : Sum (page 36721) 96 27 24203 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36721x2_4 : Sum (page 36721) 64 59 (-1610) := join (a:=64) (n:=32) (m:=27) (z:=(-25813)) (w:=24203) p36721x2_3 p36721x3_4
private theorem p36721x0_4 : Sum (page 36721) 0 123 3272 := join (a:=0) (n:=64) (m:=59) (z:=4882) (w:=(-1610)) p36721x0_2 p36721x2_4
private theorem r36721 : Mixed 36721 36722 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1327)) (t:=3272) (by decide +kernel) s36721x0_2 p36721x0_4 (by decide +kernel))
private theorem g36721 : Mixed 36722 36739 := from_sparse (skip_interval (n:=17) (w:=0x208a000602368102e020482026020c8100602) (by decide +kernel))
private theorem s36739x0_1 : Sum (candidate 36739) 1 192 (-812) := checked (by decide +kernel)
private theorem s36739x1_2 : Sum (candidate 36739) 193 24 (-414) := checked (by decide +kernel)
private theorem s36739x0_2 : Sum (candidate 36739) 1 216 (-1226) := join (a:=1) (n:=192) (m:=24) (z:=(-812)) (w:=(-414)) s36739x0_1 s36739x1_2
private theorem p36739x0_1 : Sum (page 36739) 0 32 24984 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36739x1_2 : Sum (page 36739) 32 32 (-20146) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36739x0_2 : Sum (page 36739) 0 64 4838 := join (a:=0) (n:=32) (m:=32) (z:=24984) (w:=(-20146)) p36739x0_1 p36739x1_2
private theorem p36739x2_3 : Sum (page 36739) 64 32 (-25820) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36739x3_4 : Sum (page 36739) 96 27 24153 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36739x2_4 : Sum (page 36739) 64 59 (-1667) := join (a:=64) (n:=32) (m:=27) (z:=(-25820)) (w:=24153) p36739x2_3 p36739x3_4
private theorem p36739x0_4 : Sum (page 36739) 0 123 3171 := join (a:=0) (n:=64) (m:=59) (z:=4838) (w:=(-1667)) p36739x0_2 p36739x2_4
private theorem r36739 : Mixed 36739 36740 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1226)) (t:=3171) (by decide +kernel) s36739x0_2 p36739x0_4 (by decide +kernel))
private theorem g36739 : Mixed 36740 36749 := from_sparse (skip_interval (n:=9) (w:=0x40d8080a08038080604) (by decide +kernel))
private theorem s36749x0_1 : Sum (candidate 36749) 1 192 (-804) := checked (by decide +kernel)
private theorem s36749x1_2 : Sum (candidate 36749) 193 24 (-442) := checked (by decide +kernel)
private theorem s36749x0_2 : Sum (candidate 36749) 1 216 (-1246) := join (a:=1) (n:=192) (m:=24) (z:=(-804)) (w:=(-442)) s36749x0_1 s36749x1_2
private theorem p36749x0_1 : Sum (page 36749) 0 32 25037 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36749x1_2 : Sum (page 36749) 32 32 (-20160) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36749x0_2 : Sum (page 36749) 0 64 4877 := join (a:=0) (n:=32) (m:=32) (z:=25037) (w:=(-20160)) p36749x0_1 p36749x1_2
private theorem p36749x2_3 : Sum (page 36749) 64 32 (-25804) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36749x3_4 : Sum (page 36749) 96 27 24118 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36749x2_4 : Sum (page 36749) 64 59 (-1686) := join (a:=64) (n:=32) (m:=27) (z:=(-25804)) (w:=24118) p36749x2_3 p36749x3_4
private theorem p36749x0_4 : Sum (page 36749) 0 123 3191 := join (a:=0) (n:=64) (m:=59) (z:=4877) (w:=(-1686)) p36749x0_2 p36749x2_4
private theorem r36749 : Mixed 36749 36750 := rect_one (certify (K:=216) (blocks:=123) (s:=(-1246)) (t:=3191) (by decide +kernel) s36749x0_2 p36749x0_4 (by decide +kernel))
private theorem g36749 : Mixed 36750 36761 := from_sparse (skip_interval (n:=11) (w:=0x200602038100a02018401602) (by decide +kernel))
private theorem s36761x0_1 : Sum (candidate 36761) 1 192 (-881) := checked (by decide +kernel)
private theorem s36761x1_2 : Sum (candidate 36761) 193 23 (-436) := checked (by decide +kernel)
private theorem s36761x0_2 : Sum (candidate 36761) 1 215 (-1317) := join (a:=1) (n:=192) (m:=23) (z:=(-881)) (w:=(-436)) s36761x0_1 s36761x1_2
private theorem p36761x0_1 : Sum (page 36761) 0 32 25044 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36761x1_2 : Sum (page 36761) 32 32 (-20204) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36761x0_2 : Sum (page 36761) 0 64 4840 := join (a:=0) (n:=32) (m:=32) (z:=25044) (w:=(-20204)) p36761x0_1 p36761x1_2
private theorem p36761x2_3 : Sum (page 36761) 64 32 (-25713) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36761x3_4 : Sum (page 36761) 96 27 24126 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36761x2_4 : Sum (page 36761) 64 59 (-1587) := join (a:=64) (n:=32) (m:=27) (z:=(-25713)) (w:=24126) p36761x2_3 p36761x3_4
private theorem p36761x0_4 : Sum (page 36761) 0 123 3253 := join (a:=0) (n:=64) (m:=59) (z:=4840) (w:=(-1587)) p36761x0_2 p36761x2_4
private theorem r36761 : Mixed 36761 36762 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1317)) (t:=3253) (by decide +kernel) s36761x0_2 p36761x0_4 (by decide +kernel))
private theorem g36761 : Mixed 36762 36767 := from_sparse (skip_interval (n:=5) (w:=0x204810c202) (by decide +kernel))
private theorem s36767x0_1 : Sum (candidate 36767) 1 192 (-855) := checked (by decide +kernel)
private theorem s36767x1_2 : Sum (candidate 36767) 193 23 (-431) := checked (by decide +kernel)
private theorem s36767x0_2 : Sum (candidate 36767) 1 215 (-1286) := join (a:=1) (n:=192) (m:=23) (z:=(-855)) (w:=(-431)) s36767x0_1 s36767x1_2
private theorem p36767x0_1 : Sum (page 36767) 0 32 24999 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36767x1_2 : Sum (page 36767) 32 32 (-20165) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36767x0_2 : Sum (page 36767) 0 64 4834 := join (a:=0) (n:=32) (m:=32) (z:=24999) (w:=(-20165)) p36767x0_1 p36767x1_2
private theorem p36767x2_3 : Sum (page 36767) 64 32 (-25743) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36767x3_4 : Sum (page 36767) 96 27 24131 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36767x2_4 : Sum (page 36767) 64 59 (-1612) := join (a:=64) (n:=32) (m:=27) (z:=(-25743)) (w:=24131) p36767x2_3 p36767x3_4
private theorem p36767x0_4 : Sum (page 36767) 0 123 3222 := join (a:=0) (n:=64) (m:=59) (z:=4834) (w:=(-1612)) p36767x0_2 p36767x2_4
private theorem r36767 : Mixed 36767 36768 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1286)) (t:=3222) (by decide +kernel) s36767x0_2 p36767x0_4 (by decide +kernel))
private theorem g36767 : Mixed 36768 36779 := from_sparse (skip_interval (n:=11) (w:=0x806080c808160401808a620) (by decide +kernel))
private theorem s36779x0_1 : Sum (candidate 36779) 1 192 (-835) := checked (by decide +kernel)
private theorem s36779x1_2 : Sum (candidate 36779) 193 23 (-438) := checked (by decide +kernel)
private theorem s36779x0_2 : Sum (candidate 36779) 1 215 (-1273) := join (a:=1) (n:=192) (m:=23) (z:=(-835)) (w:=(-438)) s36779x0_1 s36779x1_2
private theorem p36779x0_1 : Sum (page 36779) 0 32 25017 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36779x1_2 : Sum (page 36779) 32 32 (-20214) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36779x0_2 : Sum (page 36779) 0 64 4803 := join (a:=0) (n:=32) (m:=32) (z:=25017) (w:=(-20214)) p36779x0_1 p36779x1_2
private theorem p36779x2_3 : Sum (page 36779) 64 32 (-25692) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36779x3_4 : Sum (page 36779) 96 27 24098 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36779x2_4 : Sum (page 36779) 64 59 (-1594) := join (a:=64) (n:=32) (m:=27) (z:=(-25692)) (w:=24098) p36779x2_3 p36779x3_4
private theorem p36779x0_4 : Sum (page 36779) 0 123 3209 := join (a:=0) (n:=64) (m:=59) (z:=4803) (w:=(-1594)) p36779x0_2 p36779x2_4
private theorem r36779 : Mixed 36779 36780 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1273)) (t:=3209) (by decide +kernel) s36779x0_2 p36779x0_4 (by decide +kernel))
private theorem g36779 : Mixed 36780 36781 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s36781x0_1 : Sum (candidate 36781) 1 192 (-835) := checked (by decide +kernel)
private theorem s36781x1_2 : Sum (candidate 36781) 193 23 (-447) := checked (by decide +kernel)
private theorem s36781x0_2 : Sum (candidate 36781) 1 215 (-1282) := join (a:=1) (n:=192) (m:=23) (z:=(-835)) (w:=(-447)) s36781x0_1 s36781x1_2
private theorem p36781x0_1 : Sum (page 36781) 0 32 25042 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36781x1_2 : Sum (page 36781) 32 32 (-20215) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36781x0_2 : Sum (page 36781) 0 64 4827 := join (a:=0) (n:=32) (m:=32) (z:=25042) (w:=(-20215)) p36781x0_1 p36781x1_2
private theorem p36781x2_3 : Sum (page 36781) 64 32 (-25700) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36781x3_4 : Sum (page 36781) 96 27 24091 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36781x2_4 : Sum (page 36781) 64 59 (-1609) := join (a:=64) (n:=32) (m:=27) (z:=(-25700)) (w:=24091) p36781x2_3 p36781x3_4
private theorem p36781x0_4 : Sum (page 36781) 0 123 3218 := join (a:=0) (n:=64) (m:=59) (z:=4827) (w:=(-1609)) p36781x0_2 p36781x2_4
private theorem r36781 : Mixed 36781 36782 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1282)) (t:=3218) (by decide +kernel) s36781x0_2 p36781x0_4 (by decide +kernel))
private theorem g36781 : Mixed 36782 36787 := from_sparse (skip_interval (n:=5) (w:=0x2028401202) (by decide +kernel))
private theorem s36787x0_1 : Sum (candidate 36787) 1 192 (-880) := checked (by decide +kernel)
private theorem s36787x1_2 : Sum (candidate 36787) 193 23 (-403) := checked (by decide +kernel)
private theorem s36787x0_2 : Sum (candidate 36787) 1 215 (-1283) := join (a:=1) (n:=192) (m:=23) (z:=(-880)) (w:=(-403)) s36787x0_1 s36787x1_2
private theorem p36787x0_1 : Sum (page 36787) 0 32 25052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36787x1_2 : Sum (page 36787) 32 32 (-20181) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36787x0_2 : Sum (page 36787) 0 64 4871 := join (a:=0) (n:=32) (m:=32) (z:=25052) (w:=(-20181)) p36787x0_1 p36787x1_2
private theorem p36787x2_3 : Sum (page 36787) 64 32 (-25718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36787x3_4 : Sum (page 36787) 96 27 24066 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36787x2_4 : Sum (page 36787) 64 59 (-1652) := join (a:=64) (n:=32) (m:=27) (z:=(-25718)) (w:=24066) p36787x2_3 p36787x3_4
private theorem p36787x0_4 : Sum (page 36787) 0 123 3219 := join (a:=0) (n:=64) (m:=59) (z:=4871) (w:=(-1652)) p36787x0_2 p36787x2_4
private theorem r36787 : Mixed 36787 36788 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1283)) (t:=3219) (by decide +kernel) s36787x0_2 p36787x0_4 (by decide +kernel))
private theorem g36787 : Mixed 36788 36791 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s36791x0_1 : Sum (candidate 36791) 1 192 (-863) := checked (by decide +kernel)
private theorem s36791x1_2 : Sum (candidate 36791) 193 23 (-407) := checked (by decide +kernel)
private theorem s36791x0_2 : Sum (candidate 36791) 1 215 (-1270) := join (a:=1) (n:=192) (m:=23) (z:=(-863)) (w:=(-407)) s36791x0_1 s36791x1_2
private theorem p36791x0_1 : Sum (page 36791) 0 32 25046 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36791x1_2 : Sum (page 36791) 32 32 (-20163) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36791x0_2 : Sum (page 36791) 0 64 4883 := join (a:=0) (n:=32) (m:=32) (z:=25046) (w:=(-20163)) p36791x0_1 p36791x1_2
private theorem p36791x2_3 : Sum (page 36791) 64 32 (-25739) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36791x3_4 : Sum (page 36791) 96 27 24062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36791x2_4 : Sum (page 36791) 64 59 (-1677) := join (a:=64) (n:=32) (m:=27) (z:=(-25739)) (w:=24062) p36791x2_3 p36791x3_4
private theorem p36791x0_4 : Sum (page 36791) 0 123 3206 := join (a:=0) (n:=64) (m:=59) (z:=4883) (w:=(-1677)) p36791x0_2 p36791x2_4
private theorem r36791 : Mixed 36791 36792 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1270)) (t:=3206) (by decide +kernel) s36791x0_2 p36791x0_4 (by decide +kernel))
private theorem g36791 : Mixed 36792 36793 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s36793x0_1 : Sum (candidate 36793) 1 192 (-856) := checked (by decide +kernel)
private theorem s36793x1_2 : Sum (candidate 36793) 193 23 (-422) := checked (by decide +kernel)
private theorem s36793x0_2 : Sum (candidate 36793) 1 215 (-1278) := join (a:=1) (n:=192) (m:=23) (z:=(-856)) (w:=(-422)) s36793x0_1 s36793x1_2
private theorem p36793x0_1 : Sum (page 36793) 0 32 25034 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36793x1_2 : Sum (page 36793) 32 32 (-20155) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36793x0_2 : Sum (page 36793) 0 64 4879 := join (a:=0) (n:=32) (m:=32) (z:=25034) (w:=(-20155)) p36793x0_1 p36793x1_2
private theorem p36793x2_3 : Sum (page 36793) 64 32 (-25718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36793x3_4 : Sum (page 36793) 96 27 24053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36793x2_4 : Sum (page 36793) 64 59 (-1665) := join (a:=64) (n:=32) (m:=27) (z:=(-25718)) (w:=24053) p36793x2_3 p36793x3_4
private theorem p36793x0_4 : Sum (page 36793) 0 123 3214 := join (a:=0) (n:=64) (m:=59) (z:=4879) (w:=(-1665)) p36793x0_2 p36793x2_4
private theorem r36793 : Mixed 36793 36794 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1278)) (t:=3214) (by decide +kernel) s36793x0_2 p36793x0_4 (by decide +kernel))
private theorem g36793 : Mixed 36794 36809 := from_sparse (skip_interval (n:=15) (w:=0x200602028101a020d90062020f8100602) (by decide +kernel))
private theorem s36809x0_1 : Sum (candidate 36809) 1 192 (-888) := checked (by decide +kernel)
private theorem s36809x1_2 : Sum (candidate 36809) 193 23 (-456) := checked (by decide +kernel)
private theorem s36809x0_2 : Sum (candidate 36809) 1 215 (-1344) := join (a:=1) (n:=192) (m:=23) (z:=(-888)) (w:=(-456)) s36809x0_1 s36809x1_2
private theorem p36809x0_1 : Sum (page 36809) 0 32 24996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36809x1_2 : Sum (page 36809) 32 32 (-20162) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36809x0_2 : Sum (page 36809) 0 64 4834 := join (a:=0) (n:=32) (m:=32) (z:=24996) (w:=(-20162)) p36809x0_1 p36809x1_2
private theorem p36809x2_3 : Sum (page 36809) 64 32 (-25655) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36809x3_4 : Sum (page 36809) 96 27 24101 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36809x2_4 : Sum (page 36809) 64 59 (-1554) := join (a:=64) (n:=32) (m:=27) (z:=(-25655)) (w:=24101) p36809x2_3 p36809x3_4
private theorem p36809x0_4 : Sum (page 36809) 0 123 3280 := join (a:=0) (n:=64) (m:=59) (z:=4834) (w:=(-1554)) p36809x0_2 p36809x2_4
private theorem r36809 : Mixed 36809 36810 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1344)) (t:=3280) (by decide +kernel) s36809x0_2 p36809x0_4 (by decide +kernel))
private theorem g36809 : Mixed 36810 36821 := from_sparse (skip_interval (n:=11) (w:=0x101202058400a02018110602) (by decide +kernel))
private theorem s36821x0_1 : Sum (candidate 36821) 1 192 (-859) := checked (by decide +kernel)
private theorem s36821x1_2 : Sum (candidate 36821) 193 23 (-437) := checked (by decide +kernel)
private theorem s36821x0_2 : Sum (candidate 36821) 1 215 (-1296) := join (a:=1) (n:=192) (m:=23) (z:=(-859)) (w:=(-437)) s36821x0_1 s36821x1_2
private theorem p36821x0_1 : Sum (page 36821) 0 32 25058 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36821x1_2 : Sum (page 36821) 32 32 (-20170) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36821x0_2 : Sum (page 36821) 0 64 4888 := join (a:=0) (n:=32) (m:=32) (z:=25058) (w:=(-20170)) p36821x0_1 p36821x1_2
private theorem p36821x2_3 : Sum (page 36821) 64 32 (-25703) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36821x3_4 : Sum (page 36821) 96 27 24047 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p36821x2_4 : Sum (page 36821) 64 59 (-1656) := join (a:=64) (n:=32) (m:=27) (z:=(-25703)) (w:=24047) p36821x2_3 p36821x3_4
private theorem p36821x0_4 : Sum (page 36821) 0 123 3232 := join (a:=0) (n:=64) (m:=59) (z:=4888) (w:=(-1656)) p36821x0_2 p36821x2_4
private theorem r36821 : Mixed 36821 36822 := rect_one (certify (K:=215) (blocks:=123) (s:=(-1296)) (t:=3232) (by decide +kernel) s36821x0_2 p36821x0_4 (by decide +kernel))
private theorem g36821 : Mixed 36822 36833 := from_sparse (skip_interval (n:=11) (w:=0x800602068100e02018202e02) (by decide +kernel))
private theorem h0_1 : Mixed 36373 36374 := r36373
private theorem h1_2 : Mixed 36374 36383 := g36373
private theorem h2_3 : Mixed 36383 36384 := r36383
private theorem h1_3 : Mixed 36374 36384 := mixed_join (b:=36383) h1_2 h2_3
private theorem h0_3 : Mixed 36373 36384 := mixed_join (b:=36374) h0_1 h1_3
private theorem h3_4 : Mixed 36384 36389 := g36383
private theorem h4_5 : Mixed 36389 36390 := r36389
private theorem h5_6 : Mixed 36390 36433 := g36389
private theorem h4_6 : Mixed 36389 36433 := mixed_join (b:=36390) h4_5 h5_6
private theorem h3_6 : Mixed 36384 36433 := mixed_join (b:=36389) h3_4 h4_6
private theorem h0_6 : Mixed 36373 36433 := mixed_join (b:=36384) h0_3 h3_6
private theorem h6_7 : Mixed 36433 36434 := r36433
private theorem h7_8 : Mixed 36434 36451 := g36433
private theorem h8_9 : Mixed 36451 36452 := r36451
private theorem h7_9 : Mixed 36434 36452 := mixed_join (b:=36451) h7_8 h8_9
private theorem h6_9 : Mixed 36433 36452 := mixed_join (b:=36434) h6_7 h7_9
private theorem h9_10 : Mixed 36452 36457 := g36451
private theorem h10_11 : Mixed 36457 36458 := r36457
private theorem h11_12 : Mixed 36458 36467 := g36457
private theorem h10_12 : Mixed 36457 36467 := mixed_join (b:=36458) h10_11 h11_12
private theorem h9_12 : Mixed 36452 36467 := mixed_join (b:=36457) h9_10 h10_12
private theorem h6_12 : Mixed 36433 36467 := mixed_join (b:=36452) h6_9 h9_12
private theorem h0_12 : Mixed 36373 36467 := mixed_join (b:=36433) h0_6 h6_12
private theorem h12_13 : Mixed 36467 36468 := r36467
private theorem h13_14 : Mixed 36468 36469 := g36467
private theorem h14_15 : Mixed 36469 36470 := r36469
private theorem h13_15 : Mixed 36468 36470 := mixed_join (b:=36469) h13_14 h14_15
private theorem h12_15 : Mixed 36467 36470 := mixed_join (b:=36468) h12_13 h13_15
private theorem h15_16 : Mixed 36470 36473 := g36469
private theorem h16_17 : Mixed 36473 36474 := r36473
private theorem h17_18 : Mixed 36474 36479 := g36473
private theorem h16_18 : Mixed 36473 36479 := mixed_join (b:=36474) h16_17 h17_18
private theorem h15_18 : Mixed 36470 36479 := mixed_join (b:=36473) h15_16 h16_18
private theorem h12_18 : Mixed 36467 36479 := mixed_join (b:=36470) h12_15 h15_18
private theorem h18_19 : Mixed 36479 36480 := r36479
private theorem h19_20 : Mixed 36480 36481 := g36479
private theorem h20_21 : Mixed 36481 36482 := r36481
private theorem h19_21 : Mixed 36480 36482 := mixed_join (b:=36481) h19_20 h20_21
private theorem h18_21 : Mixed 36479 36482 := mixed_join (b:=36480) h18_19 h19_21
private theorem h21_22 : Mixed 36482 36493 := g36481
private theorem h22_23 : Mixed 36493 36494 := r36493
private theorem h23_24 : Mixed 36494 36497 := g36493
private theorem h22_24 : Mixed 36493 36497 := mixed_join (b:=36494) h22_23 h23_24
private theorem h21_24 : Mixed 36482 36497 := mixed_join (b:=36493) h21_22 h22_24
private theorem h18_24 : Mixed 36479 36497 := mixed_join (b:=36482) h18_21 h21_24
private theorem h12_24 : Mixed 36467 36497 := mixed_join (b:=36479) h12_18 h18_24
private theorem h0_24 : Mixed 36373 36497 := mixed_join (b:=36467) h0_12 h12_24
private theorem h24_25 : Mixed 36497 36498 := r36497
private theorem h25_26 : Mixed 36498 36523 := g36497
private theorem h26_27 : Mixed 36523 36524 := r36523
private theorem h25_27 : Mixed 36498 36524 := mixed_join (b:=36523) h25_26 h26_27
private theorem h24_27 : Mixed 36497 36524 := mixed_join (b:=36498) h24_25 h25_27
private theorem h27_28 : Mixed 36524 36527 := g36523
private theorem h28_29 : Mixed 36527 36528 := r36527
private theorem h29_30 : Mixed 36528 36529 := g36527
private theorem h28_30 : Mixed 36527 36529 := mixed_join (b:=36528) h28_29 h29_30
private theorem h27_30 : Mixed 36524 36529 := mixed_join (b:=36527) h27_28 h28_30
private theorem h24_30 : Mixed 36497 36529 := mixed_join (b:=36524) h24_27 h27_30
private theorem h30_31 : Mixed 36529 36530 := r36529
private theorem h31_32 : Mixed 36530 36541 := g36529
private theorem h32_33 : Mixed 36541 36542 := r36541
private theorem h31_33 : Mixed 36530 36542 := mixed_join (b:=36541) h31_32 h32_33
private theorem h30_33 : Mixed 36529 36542 := mixed_join (b:=36530) h30_31 h31_33
private theorem h33_34 : Mixed 36542 36551 := g36541
private theorem h34_35 : Mixed 36551 36552 := r36551
private theorem h35_36 : Mixed 36552 36559 := g36551
private theorem h34_36 : Mixed 36551 36559 := mixed_join (b:=36552) h34_35 h35_36
private theorem h33_36 : Mixed 36542 36559 := mixed_join (b:=36551) h33_34 h34_36
private theorem h30_36 : Mixed 36529 36559 := mixed_join (b:=36542) h30_33 h33_36
private theorem h24_36 : Mixed 36497 36559 := mixed_join (b:=36529) h24_30 h30_36
private theorem h36_37 : Mixed 36559 36560 := r36559
private theorem h37_38 : Mixed 36560 36563 := g36559
private theorem h38_39 : Mixed 36563 36564 := r36563
private theorem h37_39 : Mixed 36560 36564 := mixed_join (b:=36563) h37_38 h38_39
private theorem h36_39 : Mixed 36559 36564 := mixed_join (b:=36560) h36_37 h37_39
private theorem h39_40 : Mixed 36564 36571 := g36563
private theorem h40_41 : Mixed 36571 36572 := r36571
private theorem h41_42 : Mixed 36572 36583 := g36571
private theorem h40_42 : Mixed 36571 36583 := mixed_join (b:=36572) h40_41 h41_42
private theorem h39_42 : Mixed 36564 36583 := mixed_join (b:=36571) h39_40 h40_42
private theorem h36_42 : Mixed 36559 36583 := mixed_join (b:=36564) h36_39 h39_42
private theorem h42_43 : Mixed 36583 36584 := r36583
private theorem h43_44 : Mixed 36584 36587 := g36583
private theorem h44_45 : Mixed 36587 36588 := r36587
private theorem h43_45 : Mixed 36584 36588 := mixed_join (b:=36587) h43_44 h44_45
private theorem h42_45 : Mixed 36583 36588 := mixed_join (b:=36584) h42_43 h43_45
private theorem h45_46 : Mixed 36588 36599 := g36587
private theorem h46_47 : Mixed 36599 36600 := r36599
private theorem h47_48 : Mixed 36600 36607 := g36599
private theorem h46_48 : Mixed 36599 36607 := mixed_join (b:=36600) h46_47 h47_48
private theorem h45_48 : Mixed 36588 36607 := mixed_join (b:=36599) h45_46 h46_48
private theorem h42_48 : Mixed 36583 36607 := mixed_join (b:=36588) h42_45 h45_48
private theorem h36_48 : Mixed 36559 36607 := mixed_join (b:=36583) h36_42 h42_48
private theorem h24_48 : Mixed 36497 36607 := mixed_join (b:=36559) h24_36 h36_48
private theorem h0_48 : Mixed 36373 36607 := mixed_join (b:=36497) h0_24 h24_48
private theorem h48_49 : Mixed 36607 36608 := r36607
private theorem h49_50 : Mixed 36608 36629 := g36607
private theorem h50_51 : Mixed 36629 36630 := r36629
private theorem h49_51 : Mixed 36608 36630 := mixed_join (b:=36629) h49_50 h50_51
private theorem h48_51 : Mixed 36607 36630 := mixed_join (b:=36608) h48_49 h49_51
private theorem h51_52 : Mixed 36630 36637 := g36629
private theorem h52_53 : Mixed 36637 36638 := r36637
private theorem h53_54 : Mixed 36638 36643 := g36637
private theorem h52_54 : Mixed 36637 36643 := mixed_join (b:=36638) h52_53 h53_54
private theorem h51_54 : Mixed 36630 36643 := mixed_join (b:=36637) h51_52 h52_54
private theorem h48_54 : Mixed 36607 36643 := mixed_join (b:=36630) h48_51 h51_54
private theorem h54_55 : Mixed 36643 36644 := r36643
private theorem h55_56 : Mixed 36644 36653 := g36643
private theorem h56_57 : Mixed 36653 36654 := r36653
private theorem h55_57 : Mixed 36644 36654 := mixed_join (b:=36653) h55_56 h56_57
private theorem h54_57 : Mixed 36643 36654 := mixed_join (b:=36644) h54_55 h55_57
private theorem h57_58 : Mixed 36654 36671 := g36653
private theorem h58_59 : Mixed 36671 36672 := r36671
private theorem h59_60 : Mixed 36672 36677 := g36671
private theorem h58_60 : Mixed 36671 36677 := mixed_join (b:=36672) h58_59 h59_60
private theorem h57_60 : Mixed 36654 36677 := mixed_join (b:=36671) h57_58 h58_60
private theorem h54_60 : Mixed 36643 36677 := mixed_join (b:=36654) h54_57 h57_60
private theorem h48_60 : Mixed 36607 36677 := mixed_join (b:=36643) h48_54 h54_60
private theorem h60_61 : Mixed 36677 36678 := r36677
private theorem h61_62 : Mixed 36678 36683 := g36677
private theorem h62_63 : Mixed 36683 36684 := r36683
private theorem h61_63 : Mixed 36678 36684 := mixed_join (b:=36683) h61_62 h62_63
private theorem h60_63 : Mixed 36677 36684 := mixed_join (b:=36678) h60_61 h61_63
private theorem h63_64 : Mixed 36684 36691 := g36683
private theorem h64_65 : Mixed 36691 36692 := r36691
private theorem h65_66 : Mixed 36692 36697 := g36691
private theorem h64_66 : Mixed 36691 36697 := mixed_join (b:=36692) h64_65 h65_66
private theorem h63_66 : Mixed 36684 36697 := mixed_join (b:=36691) h63_64 h64_66
private theorem h60_66 : Mixed 36677 36697 := mixed_join (b:=36684) h60_63 h63_66
private theorem h66_67 : Mixed 36697 36698 := r36697
private theorem h67_68 : Mixed 36698 36709 := g36697
private theorem h68_69 : Mixed 36709 36710 := r36709
private theorem h67_69 : Mixed 36698 36710 := mixed_join (b:=36709) h67_68 h68_69
private theorem h66_69 : Mixed 36697 36710 := mixed_join (b:=36698) h66_67 h67_69
private theorem h69_70 : Mixed 36710 36713 := g36709
private theorem h70_71 : Mixed 36713 36714 := r36713
private theorem h71_72 : Mixed 36714 36721 := g36713
private theorem h70_72 : Mixed 36713 36721 := mixed_join (b:=36714) h70_71 h71_72
private theorem h69_72 : Mixed 36710 36721 := mixed_join (b:=36713) h69_70 h70_72
private theorem h66_72 : Mixed 36697 36721 := mixed_join (b:=36710) h66_69 h69_72
private theorem h60_72 : Mixed 36677 36721 := mixed_join (b:=36697) h60_66 h66_72
private theorem h48_72 : Mixed 36607 36721 := mixed_join (b:=36677) h48_60 h60_72
private theorem h72_73 : Mixed 36721 36722 := r36721
private theorem h73_74 : Mixed 36722 36739 := g36721
private theorem h74_75 : Mixed 36739 36740 := r36739
private theorem h73_75 : Mixed 36722 36740 := mixed_join (b:=36739) h73_74 h74_75
private theorem h72_75 : Mixed 36721 36740 := mixed_join (b:=36722) h72_73 h73_75
private theorem h75_76 : Mixed 36740 36749 := g36739
private theorem h76_77 : Mixed 36749 36750 := r36749
private theorem h77_78 : Mixed 36750 36761 := g36749
private theorem h76_78 : Mixed 36749 36761 := mixed_join (b:=36750) h76_77 h77_78
private theorem h75_78 : Mixed 36740 36761 := mixed_join (b:=36749) h75_76 h76_78
private theorem h72_78 : Mixed 36721 36761 := mixed_join (b:=36740) h72_75 h75_78
private theorem h78_79 : Mixed 36761 36762 := r36761
private theorem h79_80 : Mixed 36762 36767 := g36761
private theorem h80_81 : Mixed 36767 36768 := r36767
private theorem h79_81 : Mixed 36762 36768 := mixed_join (b:=36767) h79_80 h80_81
private theorem h78_81 : Mixed 36761 36768 := mixed_join (b:=36762) h78_79 h79_81
private theorem h81_82 : Mixed 36768 36779 := g36767
private theorem h82_83 : Mixed 36779 36780 := r36779
private theorem h83_84 : Mixed 36780 36781 := g36779
private theorem h82_84 : Mixed 36779 36781 := mixed_join (b:=36780) h82_83 h83_84
private theorem h81_84 : Mixed 36768 36781 := mixed_join (b:=36779) h81_82 h82_84
private theorem h78_84 : Mixed 36761 36781 := mixed_join (b:=36768) h78_81 h81_84
private theorem h72_84 : Mixed 36721 36781 := mixed_join (b:=36761) h72_78 h78_84
private theorem h84_85 : Mixed 36781 36782 := r36781
private theorem h85_86 : Mixed 36782 36787 := g36781
private theorem h86_87 : Mixed 36787 36788 := r36787
private theorem h85_87 : Mixed 36782 36788 := mixed_join (b:=36787) h85_86 h86_87
private theorem h84_87 : Mixed 36781 36788 := mixed_join (b:=36782) h84_85 h85_87
private theorem h87_88 : Mixed 36788 36791 := g36787
private theorem h88_89 : Mixed 36791 36792 := r36791
private theorem h89_90 : Mixed 36792 36793 := g36791
private theorem h88_90 : Mixed 36791 36793 := mixed_join (b:=36792) h88_89 h89_90
private theorem h87_90 : Mixed 36788 36793 := mixed_join (b:=36791) h87_88 h88_90
private theorem h84_90 : Mixed 36781 36793 := mixed_join (b:=36788) h84_87 h87_90
private theorem h90_91 : Mixed 36793 36794 := r36793
private theorem h91_92 : Mixed 36794 36809 := g36793
private theorem h92_93 : Mixed 36809 36810 := r36809
private theorem h91_93 : Mixed 36794 36810 := mixed_join (b:=36809) h91_92 h92_93
private theorem h90_93 : Mixed 36793 36810 := mixed_join (b:=36794) h90_91 h91_93
private theorem h93_94 : Mixed 36810 36821 := g36809
private theorem h94_95 : Mixed 36821 36822 := r36821
private theorem h95_96 : Mixed 36822 36833 := g36821
private theorem h94_96 : Mixed 36821 36833 := mixed_join (b:=36822) h94_95 h95_96
private theorem h93_96 : Mixed 36810 36833 := mixed_join (b:=36821) h93_94 h94_96
private theorem h90_96 : Mixed 36793 36833 := mixed_join (b:=36810) h90_93 h93_96
private theorem h84_96 : Mixed 36781 36833 := mixed_join (b:=36793) h84_90 h90_96
private theorem h72_96 : Mixed 36721 36833 := mixed_join (b:=36781) h72_84 h84_96
private theorem h48_96 : Mixed 36607 36833 := mixed_join (b:=36721) h48_72 h72_96
private theorem h0_96 : Mixed 36373 36833 := mixed_join (b:=36607) h0_48 h48_96
public theorem rows : Mixed 36373 36833 := h0_96
end ButheNumeric.Rect.RectGroup082
