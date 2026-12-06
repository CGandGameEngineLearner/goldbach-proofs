module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup119
private theorem s55381x0_1 : Sum (candidate 55381) 1 176 221 := checked (by decide +kernel)
private theorem p55381x0_1 : Sum (page 55381) 0 32 16637 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55381x1_2 : Sum (page 55381) 32 32 (-13394) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55381x0_2 : Sum (page 55381) 0 64 3243 := join (a:=0) (n:=32) (m:=32) (z:=16637) (w:=(-13394)) p55381x0_1 p55381x1_2
private theorem p55381x2_3 : Sum (page 55381) 64 32 (-17096) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55381x3_4 : Sum (page 55381) 96 4 3249 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55381x2_4 : Sum (page 55381) 64 36 (-13847) := join (a:=64) (n:=32) (m:=4) (z:=(-17096)) (w:=3249) p55381x2_3 p55381x3_4
private theorem p55381x0_4 : Sum (page 55381) 0 100 (-10604) := join (a:=0) (n:=64) (m:=36) (z:=3243) (w:=(-13847)) p55381x0_2 p55381x2_4
private theorem r55381 : Mixed 55381 55382 := rect_one (certify (K:=176) (blocks:=100) (s:=221) (t:=(-10604)) (by decide +kernel) s55381x0_1 p55381x0_4 (by decide +kernel))
private theorem g55381 : Mixed 55382 55399 := from_sparse (skip_interval (n:=17) (w:=0x20f8101202068800e0201810c202028200602) (by decide +kernel))
private theorem s55399x0_1 : Sum (candidate 55399) 1 176 248 := checked (by decide +kernel)
private theorem p55399x0_1 : Sum (page 55399) 0 32 16615 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55399x1_2 : Sum (page 55399) 32 32 (-13386) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55399x0_2 : Sum (page 55399) 0 64 3229 := join (a:=0) (n:=32) (m:=32) (z:=16615) (w:=(-13386)) p55399x0_1 p55399x1_2
private theorem p55399x2_3 : Sum (page 55399) 64 32 (-17109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55399x3_4 : Sum (page 55399) 96 4 3249 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55399x2_4 : Sum (page 55399) 64 36 (-13860) := join (a:=64) (n:=32) (m:=4) (z:=(-17109)) (w:=3249) p55399x2_3 p55399x3_4
private theorem p55399x0_4 : Sum (page 55399) 0 100 (-10631) := join (a:=0) (n:=64) (m:=36) (z:=3229) (w:=(-13860)) p55399x0_2 p55399x2_4
private theorem r55399 : Mixed 55399 55400 := rect_one (certify (K:=176) (blocks:=100) (s:=248) (t:=(-10631)) (by decide +kernel) s55399x0_1 p55399x0_4 (by decide +kernel))
private theorem g55399 : Mixed 55400 55411 := from_sparse (skip_interval (n:=11) (w:=0x88610018080a04088080608) (by decide +kernel))
private theorem s55411x0_1 : Sum (candidate 55411) 1 176 226 := checked (by decide +kernel)
private theorem p55411x0_1 : Sum (page 55411) 0 32 16611 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55411x1_2 : Sum (page 55411) 32 32 (-13410) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55411x0_2 : Sum (page 55411) 0 64 3201 := join (a:=0) (n:=32) (m:=32) (z:=16611) (w:=(-13410)) p55411x0_1 p55411x1_2
private theorem p55411x2_3 : Sum (page 55411) 64 32 (-17075) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55411x3_4 : Sum (page 55411) 96 4 3265 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55411x2_4 : Sum (page 55411) 64 36 (-13810) := join (a:=64) (n:=32) (m:=4) (z:=(-17075)) (w:=3265) p55411x2_3 p55411x3_4
private theorem p55411x0_4 : Sum (page 55411) 0 100 (-10609) := join (a:=0) (n:=64) (m:=36) (z:=3201) (w:=(-13810)) p55411x0_2 p55411x2_4
private theorem r55411 : Mixed 55411 55412 := rect_one (certify (K:=176) (blocks:=100) (s:=226) (t:=(-10609)) (by decide +kernel) s55411x0_1 p55411x0_4 (by decide +kernel))
private theorem g55411 : Mixed 55412 55439 := from_sparse (skip_interval (n:=27) (w:=0x80604028080e080d8081604158080680098093a04018092e08028081204) (by decide +kernel))
private theorem s55439x0_1 : Sum (candidate 55439) 1 176 166 := checked (by decide +kernel)
private theorem p55439x0_1 : Sum (page 55439) 0 32 16609 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55439x1_2 : Sum (page 55439) 32 32 (-13394) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55439x0_2 : Sum (page 55439) 0 64 3215 := join (a:=0) (n:=32) (m:=32) (z:=16609) (w:=(-13394)) p55439x0_1 p55439x1_2
private theorem p55439x2_3 : Sum (page 55439) 64 32 (-17017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55439x3_4 : Sum (page 55439) 96 4 3253 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55439x2_4 : Sum (page 55439) 64 36 (-13764) := join (a:=64) (n:=32) (m:=4) (z:=(-17017)) (w:=3253) p55439x2_3 p55439x3_4
private theorem p55439x0_4 : Sum (page 55439) 0 100 (-10549) := join (a:=0) (n:=64) (m:=36) (z:=3215) (w:=(-13764)) p55439x0_2 p55439x2_4
private theorem r55439 : Mixed 55439 55440 := rect_one (certify (K:=176) (blocks:=100) (s:=166) (t:=(-10549)) (by decide +kernel) s55439x0_1 p55439x0_4 (by decide +kernel))
private theorem g55439 : Mixed 55440 55441 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s55441x0_1 : Sum (candidate 55441) 1 176 173 := checked (by decide +kernel)
private theorem p55441x0_1 : Sum (page 55441) 0 32 16593 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55441x1_2 : Sum (page 55441) 32 32 (-13401) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55441x0_2 : Sum (page 55441) 0 64 3192 := join (a:=0) (n:=32) (m:=32) (z:=16593) (w:=(-13401)) p55441x0_1 p55441x1_2
private theorem p55441x2_3 : Sum (page 55441) 64 32 (-17002) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55441x3_4 : Sum (page 55441) 96 4 3254 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55441x2_4 : Sum (page 55441) 64 36 (-13748) := join (a:=64) (n:=32) (m:=4) (z:=(-17002)) (w:=3254) p55441x2_3 p55441x3_4
private theorem p55441x0_4 : Sum (page 55441) 0 100 (-10556) := join (a:=0) (n:=64) (m:=36) (z:=3192) (w:=(-13748)) p55441x0_2 p55441x2_4
private theorem r55441 : Mixed 55441 55442 := rect_one (certify (K:=176) (blocks:=100) (s:=173) (t:=(-10556)) (by decide +kernel) s55441x0_1 p55441x0_4 (by decide +kernel))
private theorem g55441 : Mixed 55442 55457 := from_sparse (skip_interval (n:=15) (w:=0x8006020b8101602048200e02028100602) (by decide +kernel))
private theorem s55457x0_1 : Sum (candidate 55457) 1 176 221 := checked (by decide +kernel)
private theorem p55457x0_1 : Sum (page 55457) 0 32 16550 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55457x1_2 : Sum (page 55457) 32 32 (-13376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55457x0_2 : Sum (page 55457) 0 64 3174 := join (a:=0) (n:=32) (m:=32) (z:=16550) (w:=(-13376)) p55457x0_1 p55457x1_2
private theorem p55457x2_3 : Sum (page 55457) 64 32 (-17024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55457x3_4 : Sum (page 55457) 96 4 3246 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55457x2_4 : Sum (page 55457) 64 36 (-13778) := join (a:=64) (n:=32) (m:=4) (z:=(-17024)) (w:=3246) p55457x2_3 p55457x3_4
private theorem p55457x0_4 : Sum (page 55457) 0 100 (-10604) := join (a:=0) (n:=64) (m:=36) (z:=3174) (w:=(-13778)) p55457x0_2 p55457x2_4
private theorem r55457 : Mixed 55457 55458 := rect_one (certify (K:=176) (blocks:=100) (s:=221) (t:=(-10604)) (by decide +kernel) s55457x0_1 p55457x0_4 (by decide +kernel))
private theorem g55457 : Mixed 55458 55469 := from_sparse (skip_interval (n:=11) (w:=0x101202028204a02018103e02) (by decide +kernel))
private theorem s55469x0_1 : Sum (candidate 55469) 1 176 233 := checked (by decide +kernel)
private theorem p55469x0_1 : Sum (page 55469) 0 32 16612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55469x1_2 : Sum (page 55469) 32 32 (-13384) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55469x0_2 : Sum (page 55469) 0 64 3228 := join (a:=0) (n:=32) (m:=32) (z:=16612) (w:=(-13384)) p55469x0_1 p55469x1_2
private theorem p55469x2_3 : Sum (page 55469) 64 32 (-17080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55469x3_4 : Sum (page 55469) 96 4 3236 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55469x2_4 : Sum (page 55469) 64 36 (-13844) := join (a:=64) (n:=32) (m:=4) (z:=(-17080)) (w:=3236) p55469x2_3 p55469x3_4
private theorem p55469x0_4 : Sum (page 55469) 0 100 (-10616) := join (a:=0) (n:=64) (m:=36) (z:=3228) (w:=(-13844)) p55469x0_2 p55469x2_4
private theorem r55469 : Mixed 55469 55470 := rect_one (certify (K:=176) (blocks:=100) (s:=233) (t:=(-10616)) (by decide +kernel) s55469x0_1 p55469x0_4 (by decide +kernel))
private theorem g55469 : Mixed 55470 55487 := from_sparse (skip_interval (n:=17) (w:=0x228810e2023682006020e8103202018401a02) (by decide +kernel))
private theorem s55487x0_1 : Sum (candidate 55487) 1 175 305 := checked (by decide +kernel)
private theorem p55487x0_1 : Sum (page 55487) 0 32 16577 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55487x1_2 : Sum (page 55487) 32 32 (-13368) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55487x0_2 : Sum (page 55487) 0 64 3209 := join (a:=0) (n:=32) (m:=32) (z:=16577) (w:=(-13368)) p55487x0_1 p55487x1_2
private theorem p55487x2_3 : Sum (page 55487) 64 32 (-17066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55487x3_4 : Sum (page 55487) 96 4 3228 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55487x2_4 : Sum (page 55487) 64 36 (-13838) := join (a:=64) (n:=32) (m:=4) (z:=(-17066)) (w:=3228) p55487x2_3 p55487x3_4
private theorem p55487x0_4 : Sum (page 55487) 0 100 (-10629) := join (a:=0) (n:=64) (m:=36) (z:=3209) (w:=(-13838)) p55487x0_2 p55487x2_4
private theorem r55487 : Mixed 55487 55488 := rect_one (certify (K:=175) (blocks:=100) (s:=305) (t:=(-10629)) (by decide +kernel) s55487x0_1 p55487x0_4 (by decide +kernel))
private theorem g55487 : Mixed 55488 55501 := from_sparse (skip_interval (n:=13) (w:=0x409808060802809a604018080e40) (by decide +kernel))
private theorem s55501x0_1 : Sum (candidate 55501) 1 175 290 := checked (by decide +kernel)
private theorem p55501x0_1 : Sum (page 55501) 0 32 16585 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55501x1_2 : Sum (page 55501) 32 32 (-13352) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55501x0_2 : Sum (page 55501) 0 64 3233 := join (a:=0) (n:=32) (m:=32) (z:=16585) (w:=(-13352)) p55501x0_1 p55501x1_2
private theorem p55501x2_3 : Sum (page 55501) 64 32 (-17063) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55501x3_4 : Sum (page 55501) 96 4 3216 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55501x2_4 : Sum (page 55501) 64 36 (-13847) := join (a:=64) (n:=32) (m:=4) (z:=(-17063)) (w:=3216) p55501x2_3 p55501x3_4
private theorem p55501x0_4 : Sum (page 55501) 0 100 (-10614) := join (a:=0) (n:=64) (m:=36) (z:=3233) (w:=(-13847)) p55501x0_2 p55501x2_4
private theorem r55501 : Mixed 55501 55502 := rect_one (certify (K:=175) (blocks:=100) (s:=290) (t:=(-10614)) (by decide +kernel) s55501x0_1 p55501x0_4 (by decide +kernel))
private theorem g55501 : Mixed 55502 55511 := from_sparse (skip_interval (n:=9) (w:=0x2018105e02028401202) (by decide +kernel))
private theorem s55511x0_1 : Sum (candidate 55511) 1 175 321 := checked (by decide +kernel)
private theorem p55511x0_1 : Sum (page 55511) 0 32 16595 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55511x1_2 : Sum (page 55511) 32 32 (-13352) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55511x0_2 : Sum (page 55511) 0 64 3243 := join (a:=0) (n:=32) (m:=32) (z:=16595) (w:=(-13352)) p55511x0_1 p55511x1_2
private theorem p55511x2_3 : Sum (page 55511) 64 32 (-17102) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55511x3_4 : Sum (page 55511) 96 4 3214 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55511x2_4 : Sum (page 55511) 64 36 (-13888) := join (a:=64) (n:=32) (m:=4) (z:=(-17102)) (w:=3214) p55511x2_3 p55511x3_4
private theorem p55511x0_4 : Sum (page 55511) 0 100 (-10645) := join (a:=0) (n:=64) (m:=36) (z:=3243) (w:=(-13888)) p55511x0_2 p55511x2_4
private theorem r55511 : Mixed 55511 55512 := rect_one (certify (K:=175) (blocks:=100) (s:=321) (t:=(-10645)) (by decide +kernel) s55511x0_1 p55511x0_4 (by decide +kernel))
private theorem g55511 : Mixed 55512 55529 := from_sparse (skip_interval (n:=17) (w:=0x80180832040680812201d8086204018085608) (by decide +kernel))
private theorem s55529x0_1 : Sum (candidate 55529) 1 175 310 := checked (by decide +kernel)
private theorem p55529x0_1 : Sum (page 55529) 0 32 16558 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55529x1_2 : Sum (page 55529) 32 32 (-13360) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55529x0_2 : Sum (page 55529) 0 64 3198 := join (a:=0) (n:=32) (m:=32) (z:=16558) (w:=(-13360)) p55529x0_1 p55529x1_2
private theorem p55529x2_3 : Sum (page 55529) 64 32 (-17051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55529x3_4 : Sum (page 55529) 96 4 3219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55529x2_4 : Sum (page 55529) 64 36 (-13832) := join (a:=64) (n:=32) (m:=4) (z:=(-17051)) (w:=3219) p55529x2_3 p55529x3_4
private theorem p55529x0_4 : Sum (page 55529) 0 100 (-10634) := join (a:=0) (n:=64) (m:=36) (z:=3198) (w:=(-13832)) p55529x0_2 p55529x2_4
private theorem r55529 : Mixed 55529 55530 := rect_one (certify (K:=175) (blocks:=100) (s:=310) (t:=(-10634)) (by decide +kernel) s55529x0_1 p55529x0_4 (by decide +kernel))
private theorem g55529 : Mixed 55530 55541 := from_sparse (skip_interval (n:=11) (w:=0x103602098400a02018100e02) (by decide +kernel))
private theorem s55541x0_1 : Sum (candidate 55541) 1 175 362 := checked (by decide +kernel)
private theorem p55541x0_1 : Sum (page 55541) 0 32 16531 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55541x1_2 : Sum (page 55541) 32 32 (-13320) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55541x0_2 : Sum (page 55541) 0 64 3211 := join (a:=0) (n:=32) (m:=32) (z:=16531) (w:=(-13320)) p55541x0_1 p55541x1_2
private theorem p55541x2_3 : Sum (page 55541) 64 32 (-17097) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55541x3_4 : Sum (page 55541) 96 4 3200 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55541x2_4 : Sum (page 55541) 64 36 (-13897) := join (a:=64) (n:=32) (m:=4) (z:=(-17097)) (w:=3200) p55541x2_3 p55541x3_4
private theorem p55541x0_4 : Sum (page 55541) 0 100 (-10686) := join (a:=0) (n:=64) (m:=36) (z:=3211) (w:=(-13897)) p55541x0_2 p55541x2_4
private theorem r55541 : Mixed 55541 55542 := rect_one (certify (K:=175) (blocks:=100) (s:=362) (t:=(-10686)) (by decide +kernel) s55541x0_1 p55541x0_4 (by decide +kernel))
private theorem g55541 : Mixed 55542 55547 := from_sparse (skip_interval (n:=5) (w:=0x2018208602) (by decide +kernel))
private theorem s55547x0_1 : Sum (candidate 55547) 1 175 354 := checked (by decide +kernel)
private theorem p55547x0_1 : Sum (page 55547) 0 32 16547 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55547x1_2 : Sum (page 55547) 32 32 (-13345) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55547x0_2 : Sum (page 55547) 0 64 3202 := join (a:=0) (n:=32) (m:=32) (z:=16547) (w:=(-13345)) p55547x0_1 p55547x1_2
private theorem p55547x2_3 : Sum (page 55547) 64 32 (-17083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55547x3_4 : Sum (page 55547) 96 4 3203 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55547x2_4 : Sum (page 55547) 64 36 (-13880) := join (a:=64) (n:=32) (m:=4) (z:=(-17083)) (w:=3203) p55547x2_3 p55547x3_4
private theorem p55547x0_4 : Sum (page 55547) 0 100 (-10678) := join (a:=0) (n:=64) (m:=36) (z:=3202) (w:=(-13880)) p55547x0_2 p55547x2_4
private theorem r55547 : Mixed 55547 55548 := rect_one (certify (K:=175) (blocks:=100) (s:=354) (t:=(-10678)) (by decide +kernel) s55547x0_1 p55547x0_4 (by decide +kernel))
private theorem g55547 : Mixed 55548 55579 := from_sparse (skip_interval (n:=31) (w:=0x92a08048080e041e80806105a8080a040180816080380812040280892d9018081a04) (by decide +kernel))
private theorem s55579x0_1 : Sum (candidate 55579) 1 175 277 := checked (by decide +kernel)
private theorem p55579x0_1 : Sum (page 55579) 0 32 16587 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55579x1_2 : Sum (page 55579) 32 32 (-13332) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55579x0_2 : Sum (page 55579) 0 64 3255 := join (a:=0) (n:=32) (m:=32) (z:=16587) (w:=(-13332)) p55579x0_1 p55579x1_2
private theorem p55579x2_3 : Sum (page 55579) 64 32 (-17042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55579x3_4 : Sum (page 55579) 96 4 3186 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55579x2_4 : Sum (page 55579) 64 36 (-13856) := join (a:=64) (n:=32) (m:=4) (z:=(-17042)) (w:=3186) p55579x2_3 p55579x3_4
private theorem p55579x0_4 : Sum (page 55579) 0 100 (-10601) := join (a:=0) (n:=64) (m:=36) (z:=3255) (w:=(-13856)) p55579x0_2 p55579x2_4
private theorem r55579 : Mixed 55579 55580 := rect_one (certify (K:=175) (blocks:=100) (s:=277) (t:=(-10601)) (by decide +kernel) s55579x0_1 p55579x0_4 (by decide +kernel))
private theorem g55579 : Mixed 55580 55589 := from_sparse (skip_interval (n:=9) (w:=0x4018080a20058080604) (by decide +kernel))
private theorem s55589x0_1 : Sum (candidate 55589) 1 175 262 := checked (by decide +kernel)
private theorem p55589x0_1 : Sum (page 55589) 0 32 16563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55589x1_2 : Sum (page 55589) 32 32 (-13335) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55589x0_2 : Sum (page 55589) 0 64 3228 := join (a:=0) (n:=32) (m:=32) (z:=16563) (w:=(-13335)) p55589x0_1 p55589x1_2
private theorem p55589x2_3 : Sum (page 55589) 64 32 (-17004) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55589x3_4 : Sum (page 55589) 96 4 3190 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55589x2_4 : Sum (page 55589) 64 36 (-13814) := join (a:=64) (n:=32) (m:=4) (z:=(-17004)) (w:=3190) p55589x2_3 p55589x3_4
private theorem p55589x0_4 : Sum (page 55589) 0 100 (-10586) := join (a:=0) (n:=64) (m:=36) (z:=3228) (w:=(-13814)) p55589x0_2 p55589x2_4
private theorem r55589 : Mixed 55589 55590 := rect_one (certify (K:=175) (blocks:=100) (s:=262) (t:=(-10586)) (by decide +kernel) s55589x0_1 p55589x0_4 (by decide +kernel))
private theorem g55589 : Mixed 55590 55603 := from_sparse (skip_interval (n:=13) (w:=0x20384006021a8100a020d8202e02) (by decide +kernel))
private theorem s55603x0_1 : Sum (candidate 55603) 1 175 306 := checked (by decide +kernel)
private theorem p55603x0_1 : Sum (page 55603) 0 32 16553 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55603x1_2 : Sum (page 55603) 32 32 (-13408) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55603x0_2 : Sum (page 55603) 0 64 3145 := join (a:=0) (n:=32) (m:=32) (z:=16553) (w:=(-13408)) p55603x0_1 p55603x1_2
private theorem p55603x2_3 : Sum (page 55603) 64 32 (-16971) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55603x3_4 : Sum (page 55603) 96 4 3196 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55603x2_4 : Sum (page 55603) 64 36 (-13775) := join (a:=64) (n:=32) (m:=4) (z:=(-16971)) (w:=3196) p55603x2_3 p55603x3_4
private theorem p55603x0_4 : Sum (page 55603) 0 100 (-10630) := join (a:=0) (n:=64) (m:=36) (z:=3145) (w:=(-13775)) p55603x0_2 p55603x2_4
private theorem r55603 : Mixed 55603 55604 := rect_one (certify (K:=175) (blocks:=100) (s:=306) (t:=(-10630)) (by decide +kernel) s55603x0_1 p55603x0_4 (by decide +kernel))
private theorem g55603 : Mixed 55604 55609 := from_sparse (skip_interval (n:=5) (w:=0x8088080604) (by decide +kernel))
private theorem s55609x0_1 : Sum (candidate 55609) 1 175 306 := checked (by decide +kernel)
private theorem p55609x0_1 : Sum (page 55609) 0 32 16559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55609x1_2 : Sum (page 55609) 32 32 (-13402) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55609x0_2 : Sum (page 55609) 0 64 3157 := join (a:=0) (n:=32) (m:=32) (z:=16559) (w:=(-13402)) p55609x0_1 p55609x1_2
private theorem p55609x2_3 : Sum (page 55609) 64 32 (-16990) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55609x3_4 : Sum (page 55609) 96 4 3203 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55609x2_4 : Sum (page 55609) 64 36 (-13787) := join (a:=64) (n:=32) (m:=4) (z:=(-16990)) (w:=3203) p55609x2_3 p55609x3_4
private theorem p55609x0_4 : Sum (page 55609) 0 100 (-10630) := join (a:=0) (n:=64) (m:=36) (z:=3157) (w:=(-13787)) p55609x0_2 p55609x2_4
private theorem r55609 : Mixed 55609 55610 := rect_one (certify (K:=175) (blocks:=100) (s:=306) (t:=(-10630)) (by decide +kernel) s55609x0_1 p55609x0_4 (by decide +kernel))
private theorem g55609 : Mixed 55610 55619 := from_sparse (skip_interval (n:=9) (w:=0x2019000a02098101202) (by decide +kernel))
private theorem s55619x0_1 : Sum (candidate 55619) 1 175 308 := checked (by decide +kernel)
private theorem p55619x0_1 : Sum (page 55619) 0 32 16538 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55619x1_2 : Sum (page 55619) 32 32 (-13373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55619x0_2 : Sum (page 55619) 0 64 3165 := join (a:=0) (n:=32) (m:=32) (z:=16538) (w:=(-13373)) p55619x0_1 p55619x1_2
private theorem p55619x2_3 : Sum (page 55619) 64 32 (-17002) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55619x3_4 : Sum (page 55619) 96 4 3205 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55619x2_4 : Sum (page 55619) 64 36 (-13797) := join (a:=64) (n:=32) (m:=4) (z:=(-17002)) (w:=3205) p55619x2_3 p55619x3_4
private theorem p55619x0_4 : Sum (page 55619) 0 100 (-10632) := join (a:=0) (n:=64) (m:=36) (z:=3165) (w:=(-13797)) p55619x0_2 p55619x2_4
private theorem r55619 : Mixed 55619 55620 := rect_one (certify (K:=175) (blocks:=100) (s:=308) (t:=(-10632)) (by decide +kernel) s55619x0_1 p55619x0_4 (by decide +kernel))
private theorem g55619 : Mixed 55620 55621 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s55621x0_1 : Sum (candidate 55621) 1 175 274 := checked (by decide +kernel)
private theorem p55621x0_1 : Sum (page 55621) 0 32 16580 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55621x1_2 : Sum (page 55621) 32 32 (-13394) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55621x0_2 : Sum (page 55621) 0 64 3186 := join (a:=0) (n:=32) (m:=32) (z:=16580) (w:=(-13394)) p55621x0_1 p55621x1_2
private theorem p55621x2_3 : Sum (page 55621) 64 32 (-16987) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55621x3_4 : Sum (page 55621) 96 4 3203 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55621x2_4 : Sum (page 55621) 64 36 (-13784) := join (a:=64) (n:=32) (m:=4) (z:=(-16987)) (w:=3203) p55621x2_3 p55621x3_4
private theorem p55621x0_4 : Sum (page 55621) 0 100 (-10598) := join (a:=0) (n:=64) (m:=36) (z:=3186) (w:=(-13784)) p55621x0_2 p55621x2_4
private theorem r55621 : Mixed 55621 55622 := rect_one (certify (K:=175) (blocks:=100) (s:=274) (t:=(-10598)) (by decide +kernel) s55621x0_1 p55621x0_4 (by decide +kernel))
private theorem g55621 : Mixed 55622 55631 := from_sparse (skip_interval (n:=9) (w:=0x20481016022c8200602) (by decide +kernel))
private theorem s55631x0_1 : Sum (candidate 55631) 1 175 270 := checked (by decide +kernel)
private theorem p55631x0_1 : Sum (page 55631) 0 32 16564 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55631x1_2 : Sum (page 55631) 32 32 (-13389) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55631x0_2 : Sum (page 55631) 0 64 3175 := join (a:=0) (n:=32) (m:=32) (z:=16564) (w:=(-13389)) p55631x0_1 p55631x1_2
private theorem p55631x2_3 : Sum (page 55631) 64 32 (-16967) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55631x3_4 : Sum (page 55631) 96 4 3198 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55631x2_4 : Sum (page 55631) 64 36 (-13769) := join (a:=64) (n:=32) (m:=4) (z:=(-16967)) (w:=3198) p55631x2_3 p55631x3_4
private theorem p55631x0_4 : Sum (page 55631) 0 100 (-10594) := join (a:=0) (n:=64) (m:=36) (z:=3175) (w:=(-13769)) p55631x0_2 p55631x2_4
private theorem r55631 : Mixed 55631 55632 := rect_one (certify (K:=175) (blocks:=100) (s:=270) (t:=(-10594)) (by decide +kernel) s55631x0_1 p55631x0_4 (by decide +kernel))
private theorem g55631 : Mixed 55632 55633 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s55633x0_1 : Sum (candidate 55633) 1 175 259 := checked (by decide +kernel)
private theorem p55633x0_1 : Sum (page 55633) 0 32 16563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55633x1_2 : Sum (page 55633) 32 32 (-13387) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55633x0_2 : Sum (page 55633) 0 64 3176 := join (a:=0) (n:=32) (m:=32) (z:=16563) (w:=(-13387)) p55633x0_1 p55633x1_2
private theorem p55633x2_3 : Sum (page 55633) 64 32 (-16955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55633x3_4 : Sum (page 55633) 96 4 3196 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55633x2_4 : Sum (page 55633) 64 36 (-13759) := join (a:=64) (n:=32) (m:=4) (z:=(-16955)) (w:=3196) p55633x2_3 p55633x3_4
private theorem p55633x0_4 : Sum (page 55633) 0 100 (-10583) := join (a:=0) (n:=64) (m:=36) (z:=3176) (w:=(-13759)) p55633x0_2 p55633x2_4
private theorem r55633 : Mixed 55633 55634 := rect_one (certify (K:=175) (blocks:=100) (s:=259) (t:=(-10583)) (by decide +kernel) s55633x0_1 p55633x0_4 (by decide +kernel))
private theorem g55633 : Mixed 55634 55639 := from_sparse (skip_interval (n:=5) (w:=0x20b8100602) (by decide +kernel))
private theorem s55639x0_1 : Sum (candidate 55639) 1 175 258 := checked (by decide +kernel)
private theorem p55639x0_1 : Sum (page 55639) 0 32 16519 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55639x1_2 : Sum (page 55639) 32 32 (-13353) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55639x0_2 : Sum (page 55639) 0 64 3166 := join (a:=0) (n:=32) (m:=32) (z:=16519) (w:=(-13353)) p55639x0_1 p55639x1_2
private theorem p55639x2_3 : Sum (page 55639) 64 32 (-16940) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55639x3_4 : Sum (page 55639) 96 4 3192 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55639x2_4 : Sum (page 55639) 64 36 (-13748) := join (a:=64) (n:=32) (m:=4) (z:=(-16940)) (w:=3192) p55639x2_3 p55639x3_4
private theorem p55639x0_4 : Sum (page 55639) 0 100 (-10582) := join (a:=0) (n:=64) (m:=36) (z:=3166) (w:=(-13748)) p55639x0_2 p55639x2_4
private theorem r55639 : Mixed 55639 55640 := rect_one (certify (K:=175) (blocks:=100) (s:=258) (t:=(-10582)) (by decide +kernel) s55639x0_1 p55639x0_4 (by decide +kernel))
private theorem g55639 : Mixed 55640 55661 := from_sparse (skip_interval (n:=21) (w:=0x4018080e08028080604098081620728080a04038080608) (by decide +kernel))
private theorem s55661x0_1 : Sum (candidate 55661) 1 175 198 := checked (by decide +kernel)
private theorem p55661x0_1 : Sum (page 55661) 0 32 16540 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55661x1_2 : Sum (page 55661) 32 32 (-13306) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55661x0_2 : Sum (page 55661) 0 64 3234 := join (a:=0) (n:=32) (m:=32) (z:=16540) (w:=(-13306)) p55661x0_1 p55661x1_2
private theorem p55661x2_3 : Sum (page 55661) 64 32 (-16967) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55661x3_4 : Sum (page 55661) 96 4 3211 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55661x2_4 : Sum (page 55661) 64 36 (-13756) := join (a:=64) (n:=32) (m:=4) (z:=(-16967)) (w:=3211) p55661x2_3 p55661x3_4
private theorem p55661x0_4 : Sum (page 55661) 0 100 (-10522) := join (a:=0) (n:=64) (m:=36) (z:=3234) (w:=(-13756)) p55661x0_2 p55661x2_4
private theorem r55661 : Mixed 55661 55662 := rect_one (certify (K:=175) (blocks:=100) (s:=198) (t:=(-10522)) (by decide +kernel) s55661x0_1 p55661x0_4 (by decide +kernel))
private theorem g55661 : Mixed 55662 55663 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s55663x0_1 : Sum (candidate 55663) 1 175 169 := checked (by decide +kernel)
private theorem p55663x0_1 : Sum (page 55663) 0 32 16562 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55663x1_2 : Sum (page 55663) 32 32 (-13316) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55663x0_2 : Sum (page 55663) 0 64 3246 := join (a:=0) (n:=32) (m:=32) (z:=16562) (w:=(-13316)) p55663x0_1 p55663x1_2
private theorem p55663x2_3 : Sum (page 55663) 64 32 (-16958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55663x3_4 : Sum (page 55663) 96 4 3219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55663x2_4 : Sum (page 55663) 64 36 (-13739) := join (a:=64) (n:=32) (m:=4) (z:=(-16958)) (w:=3219) p55663x2_3 p55663x3_4
private theorem p55663x0_4 : Sum (page 55663) 0 100 (-10493) := join (a:=0) (n:=64) (m:=36) (z:=3246) (w:=(-13739)) p55663x0_2 p55663x2_4
private theorem r55663 : Mixed 55663 55664 := rect_one (certify (K:=175) (blocks:=100) (s:=169) (t:=(-10493)) (by decide +kernel) s55663x0_1 p55663x0_4 (by decide +kernel))
private theorem g55663 : Mixed 55664 55667 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s55667x0_1 : Sum (candidate 55667) 1 175 189 := checked (by decide +kernel)
private theorem p55667x0_1 : Sum (page 55667) 0 32 16519 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55667x1_2 : Sum (page 55667) 32 32 (-13304) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55667x0_2 : Sum (page 55667) 0 64 3215 := join (a:=0) (n:=32) (m:=32) (z:=16519) (w:=(-13304)) p55667x0_1 p55667x1_2
private theorem p55667x2_3 : Sum (page 55667) 64 32 (-16953) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55667x3_4 : Sum (page 55667) 96 4 3225 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55667x2_4 : Sum (page 55667) 64 36 (-13728) := join (a:=64) (n:=32) (m:=4) (z:=(-16953)) (w:=3225) p55667x2_3 p55667x3_4
private theorem p55667x0_4 : Sum (page 55667) 0 100 (-10513) := join (a:=0) (n:=64) (m:=36) (z:=3215) (w:=(-13728)) p55667x0_2 p55667x2_4
private theorem r55667 : Mixed 55667 55668 := rect_one (certify (K:=175) (blocks:=100) (s:=189) (t:=(-10513)) (by decide +kernel) s55667x0_1 p55667x0_4 (by decide +kernel))
private theorem g55667 : Mixed 55668 55673 := from_sparse (skip_interval (n:=5) (w:=0x8018096604) (by decide +kernel))
private theorem s55673x0_1 : Sum (candidate 55673) 1 175 179 := checked (by decide +kernel)
private theorem p55673x0_1 : Sum (page 55673) 0 32 16523 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55673x1_2 : Sum (page 55673) 32 32 (-13314) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55673x0_2 : Sum (page 55673) 0 64 3209 := join (a:=0) (n:=32) (m:=32) (z:=16523) (w:=(-13314)) p55673x0_1 p55673x1_2
private theorem p55673x2_3 : Sum (page 55673) 64 32 (-16938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55673x3_4 : Sum (page 55673) 96 4 3226 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55673x2_4 : Sum (page 55673) 64 36 (-13712) := join (a:=64) (n:=32) (m:=4) (z:=(-16938)) (w:=3226) p55673x2_3 p55673x3_4
private theorem p55673x0_4 : Sum (page 55673) 0 100 (-10503) := join (a:=0) (n:=64) (m:=36) (z:=3209) (w:=(-13712)) p55673x0_2 p55673x2_4
private theorem r55673 : Mixed 55673 55674 := rect_one (certify (K:=175) (blocks:=100) (s:=179) (t:=(-10503)) (by decide +kernel) s55673x0_1 p55673x0_4 (by decide +kernel))
private theorem g55673 : Mixed 55674 55681 := from_sparse (skip_interval (n:=7) (w:=0x2001a02018103202) (by decide +kernel))
private theorem s55681x0_1 : Sum (candidate 55681) 1 175 184 := checked (by decide +kernel)
private theorem p55681x0_1 : Sum (page 55681) 0 32 16580 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55681x1_2 : Sum (page 55681) 32 32 (-13348) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55681x0_2 : Sum (page 55681) 0 64 3232 := join (a:=0) (n:=32) (m:=32) (z:=16580) (w:=(-13348)) p55681x0_1 p55681x1_2
private theorem p55681x2_3 : Sum (page 55681) 64 32 (-16976) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55681x3_4 : Sum (page 55681) 96 4 3236 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55681x2_4 : Sum (page 55681) 64 36 (-13740) := join (a:=64) (n:=32) (m:=4) (z:=(-16976)) (w:=3236) p55681x2_3 p55681x3_4
private theorem p55681x0_4 : Sum (page 55681) 0 100 (-10508) := join (a:=0) (n:=64) (m:=36) (z:=3232) (w:=(-13740)) p55681x0_2 p55681x2_4
private theorem r55681 : Mixed 55681 55682 := rect_one (certify (K:=175) (blocks:=100) (s:=184) (t:=(-10508)) (by decide +kernel) s55681x0_1 p55681x0_4 (by decide +kernel))
private theorem g55681 : Mixed 55682 55691 := from_sparse (skip_interval (n:=9) (w:=0x201821d202028101202) (by decide +kernel))
private theorem s55691x0_1 : Sum (candidate 55691) 1 175 146 := checked (by decide +kernel)
private theorem p55691x0_1 : Sum (page 55691) 0 32 16562 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55691x1_2 : Sum (page 55691) 32 32 (-13307) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55691x0_2 : Sum (page 55691) 0 64 3255 := join (a:=0) (n:=32) (m:=32) (z:=16562) (w:=(-13307)) p55691x0_1 p55691x1_2
private theorem p55691x2_3 : Sum (page 55691) 64 32 (-16953) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55691x3_4 : Sum (page 55691) 96 4 3228 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55691x2_4 : Sum (page 55691) 64 36 (-13725) := join (a:=64) (n:=32) (m:=4) (z:=(-16953)) (w:=3228) p55691x2_3 p55691x3_4
private theorem p55691x0_4 : Sum (page 55691) 0 100 (-10470) := join (a:=0) (n:=64) (m:=36) (z:=3255) (w:=(-13725)) p55691x0_2 p55691x2_4
private theorem r55691 : Mixed 55691 55692 := rect_one (certify (K:=175) (blocks:=100) (s:=146) (t:=(-10470)) (by decide +kernel) s55691x0_1 p55691x0_4 (by decide +kernel))
private theorem g55691 : Mixed 55692 55697 := from_sparse (skip_interval (n:=5) (w:=0x10018081604) (by decide +kernel))
private theorem s55697x0_1 : Sum (candidate 55697) 1 175 146 := checked (by decide +kernel)
private theorem p55697x0_1 : Sum (page 55697) 0 32 16534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55697x1_2 : Sum (page 55697) 32 32 (-13266) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55697x0_2 : Sum (page 55697) 0 64 3268 := join (a:=0) (n:=32) (m:=32) (z:=16534) (w:=(-13266)) p55697x0_1 p55697x1_2
private theorem p55697x2_3 : Sum (page 55697) 64 32 (-16969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55697x3_4 : Sum (page 55697) 96 4 3231 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55697x2_4 : Sum (page 55697) 64 36 (-13738) := join (a:=64) (n:=32) (m:=4) (z:=(-16969)) (w:=3231) p55697x2_3 p55697x3_4
private theorem p55697x0_4 : Sum (page 55697) 0 100 (-10470) := join (a:=0) (n:=64) (m:=36) (z:=3268) (w:=(-13738)) p55697x0_2 p55697x2_4
private theorem r55697 : Mixed 55697 55698 := rect_one (certify (K:=175) (blocks:=100) (s:=146) (t:=(-10470)) (by decide +kernel) s55697x0_1 p55697x0_4 (by decide +kernel))
private theorem g55697 : Mixed 55698 55711 := from_sparse (skip_interval (n:=13) (w:=0x2088100602028206a020d8100e02) (by decide +kernel))
private theorem s55711x0_1 : Sum (candidate 55711) 1 175 216 := checked (by decide +kernel)
private theorem p55711x0_1 : Sum (page 55711) 0 32 16472 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55711x1_2 : Sum (page 55711) 32 32 (-13256) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55711x0_2 : Sum (page 55711) 0 64 3216 := join (a:=0) (n:=32) (m:=32) (z:=16472) (w:=(-13256)) p55711x0_1 p55711x1_2
private theorem p55711x2_3 : Sum (page 55711) 64 32 (-16990) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55711x3_4 : Sum (page 55711) 96 4 3234 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55711x2_4 : Sum (page 55711) 64 36 (-13756) := join (a:=64) (n:=32) (m:=4) (z:=(-16990)) (w:=3234) p55711x2_3 p55711x3_4
private theorem p55711x0_4 : Sum (page 55711) 0 100 (-10540) := join (a:=0) (n:=64) (m:=36) (z:=3216) (w:=(-13756)) p55711x0_2 p55711x2_4
private theorem r55711 : Mixed 55711 55712 := rect_one (certify (K:=175) (blocks:=100) (s:=216) (t:=(-10540)) (by decide +kernel) s55711x0_1 p55711x0_4 (by decide +kernel))
private theorem g55711 : Mixed 55712 55717 := from_sparse (skip_interval (n:=5) (w:=0x4028080620) (by decide +kernel))
private theorem s55717x0_1 : Sum (candidate 55717) 1 175 241 := checked (by decide +kernel)
private theorem p55717x0_1 : Sum (page 55717) 0 32 16520 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55717x1_2 : Sum (page 55717) 32 32 (-13308) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55717x0_2 : Sum (page 55717) 0 64 3212 := join (a:=0) (n:=32) (m:=32) (z:=16520) (w:=(-13308)) p55717x0_1 p55717x1_2
private theorem p55717x2_3 : Sum (page 55717) 64 32 (-17015) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55717x3_4 : Sum (page 55717) 96 4 3238 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55717x2_4 : Sum (page 55717) 64 36 (-13777) := join (a:=64) (n:=32) (m:=4) (z:=(-17015)) (w:=3238) p55717x2_3 p55717x3_4
private theorem p55717x0_4 : Sum (page 55717) 0 100 (-10565) := join (a:=0) (n:=64) (m:=36) (z:=3212) (w:=(-13777)) p55717x0_2 p55717x2_4
private theorem r55717 : Mixed 55717 55718 := rect_one (certify (K:=175) (blocks:=100) (s:=241) (t:=(-10565)) (by decide +kernel) s55717x0_1 p55717x0_4 (by decide +kernel))
private theorem g55717 : Mixed 55718 55721 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s55721x0_1 : Sum (candidate 55721) 1 175 211 := checked (by decide +kernel)
private theorem p55721x0_1 : Sum (page 55721) 0 32 16533 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55721x1_2 : Sum (page 55721) 32 32 (-13309) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55721x0_2 : Sum (page 55721) 0 64 3224 := join (a:=0) (n:=32) (m:=32) (z:=16533) (w:=(-13309)) p55721x0_1 p55721x1_2
private theorem p55721x2_3 : Sum (page 55721) 64 32 (-17001) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55721x3_4 : Sum (page 55721) 96 4 3242 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55721x2_4 : Sum (page 55721) 64 36 (-13759) := join (a:=64) (n:=32) (m:=4) (z:=(-17001)) (w:=3242) p55721x2_3 p55721x3_4
private theorem p55721x0_4 : Sum (page 55721) 0 100 (-10535) := join (a:=0) (n:=64) (m:=36) (z:=3224) (w:=(-13759)) p55721x0_2 p55721x2_4
private theorem r55721 : Mixed 55721 55722 := rect_one (certify (K:=175) (blocks:=100) (s:=211) (t:=(-10535)) (by decide +kernel) s55721x0_1 p55721x0_4 (by decide +kernel))
private theorem g55721 : Mixed 55722 55733 := from_sparse (skip_interval (n:=11) (w:=0x1006020b8400e0201810ce02) (by decide +kernel))
private theorem s55733x0_1 : Sum (candidate 55733) 1 175 181 := checked (by decide +kernel)
private theorem p55733x0_1 : Sum (page 55733) 0 32 16535 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55733x1_2 : Sum (page 55733) 32 32 (-13340) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55733x0_2 : Sum (page 55733) 0 64 3195 := join (a:=0) (n:=32) (m:=32) (z:=16535) (w:=(-13340)) p55733x0_1 p55733x1_2
private theorem p55733x2_3 : Sum (page 55733) 64 32 (-16936) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55733x3_4 : Sum (page 55733) 96 4 3236 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55733x2_4 : Sum (page 55733) 64 36 (-13700) := join (a:=64) (n:=32) (m:=4) (z:=(-16936)) (w:=3236) p55733x2_3 p55733x3_4
private theorem p55733x0_4 : Sum (page 55733) 0 100 (-10505) := join (a:=0) (n:=64) (m:=36) (z:=3195) (w:=(-13700)) p55733x0_2 p55733x2_4
private theorem r55733 : Mixed 55733 55734 := rect_one (certify (K:=175) (blocks:=100) (s:=181) (t:=(-10505)) (by decide +kernel) s55733x0_1 p55733x0_4 (by decide +kernel))
private theorem g55733 : Mixed 55734 55763 := from_sparse (skip_interval (n:=29) (w:=0x20184016020681036023f8218a0201810d602029000602038111602048200a02) (by decide +kernel))
private theorem s55763x0_1 : Sum (candidate 55763) 1 175 320 := checked (by decide +kernel)
private theorem p55763x0_1 : Sum (page 55763) 0 32 16522 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55763x1_2 : Sum (page 55763) 32 32 (-13360) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55763x0_2 : Sum (page 55763) 0 64 3162 := join (a:=0) (n:=32) (m:=32) (z:=16522) (w:=(-13360)) p55763x0_1 p55763x1_2
private theorem p55763x2_3 : Sum (page 55763) 64 32 (-17034) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55763x3_4 : Sum (page 55763) 96 4 3228 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55763x2_4 : Sum (page 55763) 64 36 (-13806) := join (a:=64) (n:=32) (m:=4) (z:=(-17034)) (w:=3228) p55763x2_3 p55763x3_4
private theorem p55763x0_4 : Sum (page 55763) 0 100 (-10644) := join (a:=0) (n:=64) (m:=36) (z:=3162) (w:=(-13806)) p55763x0_2 p55763x2_4
private theorem r55763 : Mixed 55763 55764 := rect_one (certify (K:=175) (blocks:=100) (s:=320) (t:=(-10644)) (by decide +kernel) s55763x0_1 p55763x0_4 (by decide +kernel))
private theorem g55763 : Mixed 55764 55787 := from_sparse (skip_interval (n:=23) (w:=0x8060803808f2040180982200c8081204158080e08018080a04) (by decide +kernel))
private theorem s55787x0_1 : Sum (candidate 55787) 1 175 277 := checked (by decide +kernel)
private theorem p55787x0_1 : Sum (page 55787) 0 32 16509 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55787x1_2 : Sum (page 55787) 32 32 (-13281) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55787x0_2 : Sum (page 55787) 0 64 3228 := join (a:=0) (n:=32) (m:=32) (z:=16509) (w:=(-13281)) p55787x0_1 p55787x1_2
private theorem p55787x2_3 : Sum (page 55787) 64 32 (-17049) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55787x3_4 : Sum (page 55787) 96 4 3220 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55787x2_4 : Sum (page 55787) 64 36 (-13829) := join (a:=64) (n:=32) (m:=4) (z:=(-17049)) (w:=3220) p55787x2_3 p55787x3_4
private theorem p55787x0_4 : Sum (page 55787) 0 100 (-10601) := join (a:=0) (n:=64) (m:=36) (z:=3228) (w:=(-13829)) p55787x0_2 p55787x2_4
private theorem r55787 : Mixed 55787 55788 := rect_one (certify (K:=175) (blocks:=100) (s:=277) (t:=(-10601)) (by decide +kernel) s55787x0_1 p55787x0_4 (by decide +kernel))
private theorem g55787 : Mixed 55788 55793 := from_sparse (skip_interval (n:=5) (w:=0x10048085e04) (by decide +kernel))
private theorem s55793x0_1 : Sum (candidate 55793) 1 175 255 := checked (by decide +kernel)
private theorem p55793x0_1 : Sum (page 55793) 0 32 16510 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55793x1_2 : Sum (page 55793) 32 32 (-13280) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55793x0_2 : Sum (page 55793) 0 64 3230 := join (a:=0) (n:=32) (m:=32) (z:=16510) (w:=(-13280)) p55793x0_1 p55793x1_2
private theorem p55793x2_3 : Sum (page 55793) 64 32 (-17029) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55793x3_4 : Sum (page 55793) 96 4 3220 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55793x2_4 : Sum (page 55793) 64 36 (-13809) := join (a:=64) (n:=32) (m:=4) (z:=(-17029)) (w:=3220) p55793x2_3 p55793x3_4
private theorem p55793x0_4 : Sum (page 55793) 0 100 (-10579) := join (a:=0) (n:=64) (m:=36) (z:=3230) (w:=(-13809)) p55793x0_2 p55793x2_4
private theorem r55793 : Mixed 55793 55794 := rect_one (certify (K:=175) (blocks:=100) (s:=255) (t:=(-10579)) (by decide +kernel) s55793x0_1 p55793x0_4 (by decide +kernel))
private theorem g55793 : Mixed 55794 55799 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s55799x0_1 : Sum (candidate 55799) 1 175 272 := checked (by decide +kernel)
private theorem p55799x0_1 : Sum (page 55799) 0 32 16503 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55799x1_2 : Sum (page 55799) 32 32 (-13308) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55799x0_2 : Sum (page 55799) 0 64 3195 := join (a:=0) (n:=32) (m:=32) (z:=16503) (w:=(-13308)) p55799x0_1 p55799x1_2
private theorem p55799x2_3 : Sum (page 55799) 64 32 (-17005) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55799x3_4 : Sum (page 55799) 96 4 3214 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55799x2_4 : Sum (page 55799) 64 36 (-13791) := join (a:=64) (n:=32) (m:=4) (z:=(-17005)) (w:=3214) p55799x2_3 p55799x3_4
private theorem p55799x0_4 : Sum (page 55799) 0 100 (-10596) := join (a:=0) (n:=64) (m:=36) (z:=3195) (w:=(-13791)) p55799x0_2 p55799x2_4
private theorem r55799 : Mixed 55799 55800 := rect_one (certify (K:=175) (blocks:=100) (s:=272) (t:=(-10596)) (by decide +kernel) s55799x0_1 p55799x0_4 (by decide +kernel))
private theorem g55799 : Mixed 55800 55807 := from_sparse (skip_interval (n:=7) (w:=0x80a04018085208) (by decide +kernel))
private theorem s55807x0_1 : Sum (candidate 55807) 1 174 346 := checked (by decide +kernel)
private theorem p55807x0_1 : Sum (page 55807) 0 32 16475 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55807x1_2 : Sum (page 55807) 32 32 (-13305) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55807x0_2 : Sum (page 55807) 0 64 3170 := join (a:=0) (n:=32) (m:=32) (z:=16475) (w:=(-13305)) p55807x0_1 p55807x1_2
private theorem p55807x2_3 : Sum (page 55807) 64 32 (-16996) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55807x3_4 : Sum (page 55807) 96 4 3215 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55807x2_4 : Sum (page 55807) 64 36 (-13781) := join (a:=64) (n:=32) (m:=4) (z:=(-16996)) (w:=3215) p55807x2_3 p55807x3_4
private theorem p55807x0_4 : Sum (page 55807) 0 100 (-10611) := join (a:=0) (n:=64) (m:=36) (z:=3170) (w:=(-13781)) p55807x0_2 p55807x2_4
private theorem r55807 : Mixed 55807 55808 := rect_one (certify (K:=174) (blocks:=100) (s:=346) (t:=(-10611)) (by decide +kernel) s55807x0_1 p55807x0_4 (by decide +kernel))
private theorem g55807 : Mixed 55808 55813 := from_sparse (skip_interval (n:=5) (w:=0x418808a26d) (by decide +kernel))
private theorem s55813x0_1 : Sum (candidate 55813) 1 174 364 := checked (by decide +kernel)
private theorem p55813x0_1 : Sum (page 55813) 0 32 16482 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55813x1_2 : Sum (page 55813) 32 32 (-13299) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55813x0_2 : Sum (page 55813) 0 64 3183 := join (a:=0) (n:=32) (m:=32) (z:=16482) (w:=(-13299)) p55813x0_1 p55813x1_2
private theorem p55813x2_3 : Sum (page 55813) 64 32 (-17007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55813x3_4 : Sum (page 55813) 96 4 3195 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55813x2_4 : Sum (page 55813) 64 36 (-13812) := join (a:=64) (n:=32) (m:=4) (z:=(-17007)) (w:=3195) p55813x2_3 p55813x3_4
private theorem p55813x0_4 : Sum (page 55813) 0 100 (-10629) := join (a:=0) (n:=64) (m:=36) (z:=3183) (w:=(-13812)) p55813x0_2 p55813x2_4
private theorem r55813 : Mixed 55813 55814 := rect_one (certify (K:=174) (blocks:=100) (s:=364) (t:=(-10629)) (by decide +kernel) s55813x0_1 p55813x0_4 (by decide +kernel))
private theorem g55813 : Mixed 55814 55817 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s55817x0_1 : Sum (candidate 55817) 1 174 349 := checked (by decide +kernel)
private theorem p55817x0_1 : Sum (page 55817) 0 32 16493 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55817x1_2 : Sum (page 55817) 32 32 (-13278) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55817x0_2 : Sum (page 55817) 0 64 3215 := join (a:=0) (n:=32) (m:=32) (z:=16493) (w:=(-13278)) p55817x0_1 p55817x1_2
private theorem p55817x2_3 : Sum (page 55817) 64 32 (-17028) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55817x3_4 : Sum (page 55817) 96 4 3199 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55817x2_4 : Sum (page 55817) 64 36 (-13829) := join (a:=64) (n:=32) (m:=4) (z:=(-17028)) (w:=3199) p55817x2_3 p55817x3_4
private theorem p55817x0_4 : Sum (page 55817) 0 100 (-10614) := join (a:=0) (n:=64) (m:=36) (z:=3215) (w:=(-13829)) p55817x0_2 p55817x2_4
private theorem r55817 : Mixed 55817 55818 := rect_one (certify (K:=174) (blocks:=100) (s:=349) (t:=(-10614)) (by decide +kernel) s55817x0_1 p55817x0_4 (by decide +kernel))
private theorem g55817 : Mixed 55818 55819 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s55819x0_1 : Sum (candidate 55819) 1 174 343 := checked (by decide +kernel)
private theorem p55819x0_1 : Sum (page 55819) 0 32 16506 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55819x1_2 : Sum (page 55819) 32 32 (-13285) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55819x0_2 : Sum (page 55819) 0 64 3221 := join (a:=0) (n:=32) (m:=32) (z:=16506) (w:=(-13285)) p55819x0_1 p55819x1_2
private theorem p55819x2_3 : Sum (page 55819) 64 32 (-17023) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55819x3_4 : Sum (page 55819) 96 4 3194 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55819x2_4 : Sum (page 55819) 64 36 (-13829) := join (a:=64) (n:=32) (m:=4) (z:=(-17023)) (w:=3194) p55819x2_3 p55819x3_4
private theorem p55819x0_4 : Sum (page 55819) 0 100 (-10608) := join (a:=0) (n:=64) (m:=36) (z:=3221) (w:=(-13829)) p55819x0_2 p55819x2_4
private theorem r55819 : Mixed 55819 55820 := rect_one (certify (K:=174) (blocks:=100) (s:=343) (t:=(-10608)) (by decide +kernel) s55819x0_1 p55819x0_4 (by decide +kernel))
private theorem g55819 : Mixed 55820 55823 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s55823x0_1 : Sum (candidate 55823) 1 174 346 := checked (by decide +kernel)
private theorem p55823x0_1 : Sum (page 55823) 0 32 16480 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55823x1_2 : Sum (page 55823) 32 32 (-13245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55823x0_2 : Sum (page 55823) 0 64 3235 := join (a:=0) (n:=32) (m:=32) (z:=16480) (w:=(-13245)) p55823x0_1 p55823x1_2
private theorem p55823x2_3 : Sum (page 55823) 64 32 (-17037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55823x3_4 : Sum (page 55823) 96 4 3191 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55823x2_4 : Sum (page 55823) 64 36 (-13846) := join (a:=64) (n:=32) (m:=4) (z:=(-17037)) (w:=3191) p55823x2_3 p55823x3_4
private theorem p55823x0_4 : Sum (page 55823) 0 100 (-10611) := join (a:=0) (n:=64) (m:=36) (z:=3235) (w:=(-13846)) p55823x0_2 p55823x2_4
private theorem r55823 : Mixed 55823 55824 := rect_one (certify (K:=174) (blocks:=100) (s:=346) (t:=(-10611)) (by decide +kernel) s55823x0_1 p55823x0_4 (by decide +kernel))
private theorem g55823 : Mixed 55824 55829 := from_sparse (skip_interval (n:=5) (w:=0x4048083210) (by decide +kernel))
private theorem s55829x0_1 : Sum (candidate 55829) 1 174 315 := checked (by decide +kernel)
private theorem p55829x0_1 : Sum (page 55829) 0 32 16468 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55829x1_2 : Sum (page 55829) 32 32 (-13224) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55829x0_2 : Sum (page 55829) 0 64 3244 := join (a:=0) (n:=32) (m:=32) (z:=16468) (w:=(-13224)) p55829x0_1 p55829x1_2
private theorem p55829x2_3 : Sum (page 55829) 64 32 (-17019) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55829x3_4 : Sum (page 55829) 96 4 3195 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55829x2_4 : Sum (page 55829) 64 36 (-13824) := join (a:=64) (n:=32) (m:=4) (z:=(-17019)) (w:=3195) p55829x2_3 p55829x3_4
private theorem p55829x0_4 : Sum (page 55829) 0 100 (-10580) := join (a:=0) (n:=64) (m:=36) (z:=3244) (w:=(-13824)) p55829x0_2 p55829x2_4
private theorem r55829 : Mixed 55829 55830 := rect_one (certify (K:=174) (blocks:=100) (s:=315) (t:=(-10580)) (by decide +kernel) s55829x0_1 p55829x0_4 (by decide +kernel))
private theorem g55829 : Mixed 55830 55837 := from_sparse (skip_interval (n:=7) (w:=0x100a02018203e02) (by decide +kernel))
private theorem s55837x0_1 : Sum (candidate 55837) 1 174 333 := checked (by decide +kernel)
private theorem p55837x0_1 : Sum (page 55837) 0 32 16491 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55837x1_2 : Sum (page 55837) 32 32 (-13278) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55837x0_2 : Sum (page 55837) 0 64 3213 := join (a:=0) (n:=32) (m:=32) (z:=16491) (w:=(-13278)) p55837x0_1 p55837x1_2
private theorem p55837x2_3 : Sum (page 55837) 64 32 (-16999) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55837x3_4 : Sum (page 55837) 96 4 3188 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55837x2_4 : Sum (page 55837) 64 36 (-13811) := join (a:=64) (n:=32) (m:=4) (z:=(-16999)) (w:=3188) p55837x2_3 p55837x3_4
private theorem p55837x0_4 : Sum (page 55837) 0 100 (-10598) := join (a:=0) (n:=64) (m:=36) (z:=3213) (w:=(-13811)) p55837x0_2 p55837x2_4
private theorem r55837 : Mixed 55837 55838 := rect_one (certify (K:=174) (blocks:=100) (s:=333) (t:=(-10598)) (by decide +kernel) s55837x0_1 p55837x0_4 (by decide +kernel))
private theorem g55837 : Mixed 55838 55843 := from_sparse (skip_interval (n:=5) (w:=0x2098800602) (by decide +kernel))
private theorem s55843x0_1 : Sum (candidate 55843) 1 174 335 := checked (by decide +kernel)
private theorem p55843x0_1 : Sum (page 55843) 0 32 16491 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55843x1_2 : Sum (page 55843) 32 32 (-13293) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55843x0_2 : Sum (page 55843) 0 64 3198 := join (a:=0) (n:=32) (m:=32) (z:=16491) (w:=(-13293)) p55843x0_1 p55843x1_2
private theorem p55843x2_3 : Sum (page 55843) 64 32 (-16988) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55843x3_4 : Sum (page 55843) 96 4 3190 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55843x2_4 : Sum (page 55843) 64 36 (-13798) := join (a:=64) (n:=32) (m:=4) (z:=(-16988)) (w:=3190) p55843x2_3 p55843x3_4
private theorem p55843x0_4 : Sum (page 55843) 0 100 (-10600) := join (a:=0) (n:=64) (m:=36) (z:=3198) (w:=(-13798)) p55843x0_2 p55843x2_4
private theorem r55843 : Mixed 55843 55844 := rect_one (certify (K:=174) (blocks:=100) (s:=335) (t:=(-10600)) (by decide +kernel) s55843x0_1 p55843x0_4 (by decide +kernel))
private theorem g55843 : Mixed 55844 55849 := from_sparse (skip_interval (n:=5) (w:=0x8058081204) (by decide +kernel))
private theorem s55849x0_1 : Sum (candidate 55849) 1 174 330 := checked (by decide +kernel)
private theorem p55849x0_1 : Sum (page 55849) 0 32 16513 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55849x1_2 : Sum (page 55849) 32 32 (-13297) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55849x0_2 : Sum (page 55849) 0 64 3216 := join (a:=0) (n:=32) (m:=32) (z:=16513) (w:=(-13297)) p55849x0_1 p55849x1_2
private theorem p55849x2_3 : Sum (page 55849) 64 32 (-16996) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55849x3_4 : Sum (page 55849) 96 4 3185 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55849x2_4 : Sum (page 55849) 64 36 (-13811) := join (a:=64) (n:=32) (m:=4) (z:=(-16996)) (w:=3185) p55849x2_3 p55849x3_4
private theorem p55849x0_4 : Sum (page 55849) 0 100 (-10595) := join (a:=0) (n:=64) (m:=36) (z:=3216) (w:=(-13811)) p55849x0_2 p55849x2_4
private theorem r55849 : Mixed 55849 55850 := rect_one (certify (K:=174) (blocks:=100) (s:=330) (t:=(-10595)) (by decide +kernel) s55849x0_1 p55849x0_4 (by decide +kernel))
private theorem g55849 : Mixed 55850 55871 := from_sparse (skip_interval (n:=21) (w:=0x2018100e0202820360206810a602018400a02038100602) (by decide +kernel))
private theorem s55871x0_1 : Sum (candidate 55871) 1 174 283 := checked (by decide +kernel)
private theorem p55871x0_1 : Sum (page 55871) 0 32 16433 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55871x1_2 : Sum (page 55871) 32 32 (-13271) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55871x0_2 : Sum (page 55871) 0 64 3162 := join (a:=0) (n:=32) (m:=32) (z:=16433) (w:=(-13271)) p55871x0_1 p55871x1_2
private theorem p55871x2_3 : Sum (page 55871) 64 32 (-16884) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55871x3_4 : Sum (page 55871) 96 4 3174 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55871x2_4 : Sum (page 55871) 64 36 (-13710) := join (a:=64) (n:=32) (m:=4) (z:=(-16884)) (w:=3174) p55871x2_3 p55871x3_4
private theorem p55871x0_4 : Sum (page 55871) 0 100 (-10548) := join (a:=0) (n:=64) (m:=36) (z:=3162) (w:=(-13710)) p55871x0_2 p55871x2_4
private theorem r55871 : Mixed 55871 55872 := rect_one (certify (K:=174) (blocks:=100) (s:=283) (t:=(-10548)) (by decide +kernel) s55871x0_1 p55871x0_4 (by decide +kernel))
private theorem g55871 : Mixed 55872 55889 := from_sparse (skip_interval (n:=17) (w:=0x10018080a040e8081208088088e04018087640) (by decide +kernel))
private theorem s55889x0_1 : Sum (candidate 55889) 1 174 227 := checked (by decide +kernel)
private theorem p55889x0_1 : Sum (page 55889) 0 32 16452 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55889x1_2 : Sum (page 55889) 32 32 (-13311) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55889x0_2 : Sum (page 55889) 0 64 3141 := join (a:=0) (n:=32) (m:=32) (z:=16452) (w:=(-13311)) p55889x0_1 p55889x1_2
private theorem p55889x2_3 : Sum (page 55889) 64 32 (-16806) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55889x3_4 : Sum (page 55889) 96 4 3173 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55889x2_4 : Sum (page 55889) 64 36 (-13633) := join (a:=64) (n:=32) (m:=4) (z:=(-16806)) (w:=3173) p55889x2_3 p55889x3_4
private theorem p55889x0_4 : Sum (page 55889) 0 100 (-10492) := join (a:=0) (n:=64) (m:=36) (z:=3141) (w:=(-13633)) p55889x0_2 p55889x2_4
private theorem r55889 : Mixed 55889 55890 := rect_one (certify (K:=174) (blocks:=100) (s:=227) (t:=(-10492)) (by decide +kernel) s55889x0_1 p55889x0_4 (by decide +kernel))
private theorem g55889 : Mixed 55890 55897 := from_sparse (skip_interval (n:=7) (w:=0x200a02018101602) (by decide +kernel))
private theorem h0_1 : Mixed 55381 55382 := r55381
private theorem h1_2 : Mixed 55382 55399 := g55381
private theorem h2_3 : Mixed 55399 55400 := r55399
private theorem h1_3 : Mixed 55382 55400 := mixed_join (b:=55399) h1_2 h2_3
private theorem h0_3 : Mixed 55381 55400 := mixed_join (b:=55382) h0_1 h1_3
private theorem h3_4 : Mixed 55400 55411 := g55399
private theorem h4_5 : Mixed 55411 55412 := r55411
private theorem h5_6 : Mixed 55412 55439 := g55411
private theorem h4_6 : Mixed 55411 55439 := mixed_join (b:=55412) h4_5 h5_6
private theorem h3_6 : Mixed 55400 55439 := mixed_join (b:=55411) h3_4 h4_6
private theorem h0_6 : Mixed 55381 55439 := mixed_join (b:=55400) h0_3 h3_6
private theorem h6_7 : Mixed 55439 55440 := r55439
private theorem h7_8 : Mixed 55440 55441 := g55439
private theorem h8_9 : Mixed 55441 55442 := r55441
private theorem h7_9 : Mixed 55440 55442 := mixed_join (b:=55441) h7_8 h8_9
private theorem h6_9 : Mixed 55439 55442 := mixed_join (b:=55440) h6_7 h7_9
private theorem h9_10 : Mixed 55442 55457 := g55441
private theorem h10_11 : Mixed 55457 55458 := r55457
private theorem h11_12 : Mixed 55458 55469 := g55457
private theorem h10_12 : Mixed 55457 55469 := mixed_join (b:=55458) h10_11 h11_12
private theorem h9_12 : Mixed 55442 55469 := mixed_join (b:=55457) h9_10 h10_12
private theorem h6_12 : Mixed 55439 55469 := mixed_join (b:=55442) h6_9 h9_12
private theorem h0_12 : Mixed 55381 55469 := mixed_join (b:=55439) h0_6 h6_12
private theorem h12_13 : Mixed 55469 55470 := r55469
private theorem h13_14 : Mixed 55470 55487 := g55469
private theorem h14_15 : Mixed 55487 55488 := r55487
private theorem h13_15 : Mixed 55470 55488 := mixed_join (b:=55487) h13_14 h14_15
private theorem h12_15 : Mixed 55469 55488 := mixed_join (b:=55470) h12_13 h13_15
private theorem h15_16 : Mixed 55488 55501 := g55487
private theorem h16_17 : Mixed 55501 55502 := r55501
private theorem h17_18 : Mixed 55502 55511 := g55501
private theorem h16_18 : Mixed 55501 55511 := mixed_join (b:=55502) h16_17 h17_18
private theorem h15_18 : Mixed 55488 55511 := mixed_join (b:=55501) h15_16 h16_18
private theorem h12_18 : Mixed 55469 55511 := mixed_join (b:=55488) h12_15 h15_18
private theorem h18_19 : Mixed 55511 55512 := r55511
private theorem h19_20 : Mixed 55512 55529 := g55511
private theorem h20_21 : Mixed 55529 55530 := r55529
private theorem h19_21 : Mixed 55512 55530 := mixed_join (b:=55529) h19_20 h20_21
private theorem h18_21 : Mixed 55511 55530 := mixed_join (b:=55512) h18_19 h19_21
private theorem h21_22 : Mixed 55530 55541 := g55529
private theorem h22_23 : Mixed 55541 55542 := r55541
private theorem h23_24 : Mixed 55542 55547 := g55541
private theorem h22_24 : Mixed 55541 55547 := mixed_join (b:=55542) h22_23 h23_24
private theorem h21_24 : Mixed 55530 55547 := mixed_join (b:=55541) h21_22 h22_24
private theorem h18_24 : Mixed 55511 55547 := mixed_join (b:=55530) h18_21 h21_24
private theorem h12_24 : Mixed 55469 55547 := mixed_join (b:=55511) h12_18 h18_24
private theorem h0_24 : Mixed 55381 55547 := mixed_join (b:=55469) h0_12 h12_24
private theorem h24_25 : Mixed 55547 55548 := r55547
private theorem h25_26 : Mixed 55548 55579 := g55547
private theorem h26_27 : Mixed 55579 55580 := r55579
private theorem h25_27 : Mixed 55548 55580 := mixed_join (b:=55579) h25_26 h26_27
private theorem h24_27 : Mixed 55547 55580 := mixed_join (b:=55548) h24_25 h25_27
private theorem h27_28 : Mixed 55580 55589 := g55579
private theorem h28_29 : Mixed 55589 55590 := r55589
private theorem h29_30 : Mixed 55590 55603 := g55589
private theorem h28_30 : Mixed 55589 55603 := mixed_join (b:=55590) h28_29 h29_30
private theorem h27_30 : Mixed 55580 55603 := mixed_join (b:=55589) h27_28 h28_30
private theorem h24_30 : Mixed 55547 55603 := mixed_join (b:=55580) h24_27 h27_30
private theorem h30_31 : Mixed 55603 55604 := r55603
private theorem h31_32 : Mixed 55604 55609 := g55603
private theorem h32_33 : Mixed 55609 55610 := r55609
private theorem h31_33 : Mixed 55604 55610 := mixed_join (b:=55609) h31_32 h32_33
private theorem h30_33 : Mixed 55603 55610 := mixed_join (b:=55604) h30_31 h31_33
private theorem h33_34 : Mixed 55610 55619 := g55609
private theorem h34_35 : Mixed 55619 55620 := r55619
private theorem h35_36 : Mixed 55620 55621 := g55619
private theorem h34_36 : Mixed 55619 55621 := mixed_join (b:=55620) h34_35 h35_36
private theorem h33_36 : Mixed 55610 55621 := mixed_join (b:=55619) h33_34 h34_36
private theorem h30_36 : Mixed 55603 55621 := mixed_join (b:=55610) h30_33 h33_36
private theorem h24_36 : Mixed 55547 55621 := mixed_join (b:=55603) h24_30 h30_36
private theorem h36_37 : Mixed 55621 55622 := r55621
private theorem h37_38 : Mixed 55622 55631 := g55621
private theorem h38_39 : Mixed 55631 55632 := r55631
private theorem h37_39 : Mixed 55622 55632 := mixed_join (b:=55631) h37_38 h38_39
private theorem h36_39 : Mixed 55621 55632 := mixed_join (b:=55622) h36_37 h37_39
private theorem h39_40 : Mixed 55632 55633 := g55631
private theorem h40_41 : Mixed 55633 55634 := r55633
private theorem h41_42 : Mixed 55634 55639 := g55633
private theorem h40_42 : Mixed 55633 55639 := mixed_join (b:=55634) h40_41 h41_42
private theorem h39_42 : Mixed 55632 55639 := mixed_join (b:=55633) h39_40 h40_42
private theorem h36_42 : Mixed 55621 55639 := mixed_join (b:=55632) h36_39 h39_42
private theorem h42_43 : Mixed 55639 55640 := r55639
private theorem h43_44 : Mixed 55640 55661 := g55639
private theorem h44_45 : Mixed 55661 55662 := r55661
private theorem h43_45 : Mixed 55640 55662 := mixed_join (b:=55661) h43_44 h44_45
private theorem h42_45 : Mixed 55639 55662 := mixed_join (b:=55640) h42_43 h43_45
private theorem h45_46 : Mixed 55662 55663 := g55661
private theorem h46_47 : Mixed 55663 55664 := r55663
private theorem h47_48 : Mixed 55664 55667 := g55663
private theorem h46_48 : Mixed 55663 55667 := mixed_join (b:=55664) h46_47 h47_48
private theorem h45_48 : Mixed 55662 55667 := mixed_join (b:=55663) h45_46 h46_48
private theorem h42_48 : Mixed 55639 55667 := mixed_join (b:=55662) h42_45 h45_48
private theorem h36_48 : Mixed 55621 55667 := mixed_join (b:=55639) h36_42 h42_48
private theorem h24_48 : Mixed 55547 55667 := mixed_join (b:=55621) h24_36 h36_48
private theorem h0_48 : Mixed 55381 55667 := mixed_join (b:=55547) h0_24 h24_48
private theorem h48_49 : Mixed 55667 55668 := r55667
private theorem h49_50 : Mixed 55668 55673 := g55667
private theorem h50_51 : Mixed 55673 55674 := r55673
private theorem h49_51 : Mixed 55668 55674 := mixed_join (b:=55673) h49_50 h50_51
private theorem h48_51 : Mixed 55667 55674 := mixed_join (b:=55668) h48_49 h49_51
private theorem h51_52 : Mixed 55674 55681 := g55673
private theorem h52_53 : Mixed 55681 55682 := r55681
private theorem h53_54 : Mixed 55682 55691 := g55681
private theorem h52_54 : Mixed 55681 55691 := mixed_join (b:=55682) h52_53 h53_54
private theorem h51_54 : Mixed 55674 55691 := mixed_join (b:=55681) h51_52 h52_54
private theorem h48_54 : Mixed 55667 55691 := mixed_join (b:=55674) h48_51 h51_54
private theorem h54_55 : Mixed 55691 55692 := r55691
private theorem h55_56 : Mixed 55692 55697 := g55691
private theorem h56_57 : Mixed 55697 55698 := r55697
private theorem h55_57 : Mixed 55692 55698 := mixed_join (b:=55697) h55_56 h56_57
private theorem h54_57 : Mixed 55691 55698 := mixed_join (b:=55692) h54_55 h55_57
private theorem h57_58 : Mixed 55698 55711 := g55697
private theorem h58_59 : Mixed 55711 55712 := r55711
private theorem h59_60 : Mixed 55712 55717 := g55711
private theorem h58_60 : Mixed 55711 55717 := mixed_join (b:=55712) h58_59 h59_60
private theorem h57_60 : Mixed 55698 55717 := mixed_join (b:=55711) h57_58 h58_60
private theorem h54_60 : Mixed 55691 55717 := mixed_join (b:=55698) h54_57 h57_60
private theorem h48_60 : Mixed 55667 55717 := mixed_join (b:=55691) h48_54 h54_60
private theorem h60_61 : Mixed 55717 55718 := r55717
private theorem h61_62 : Mixed 55718 55721 := g55717
private theorem h62_63 : Mixed 55721 55722 := r55721
private theorem h61_63 : Mixed 55718 55722 := mixed_join (b:=55721) h61_62 h62_63
private theorem h60_63 : Mixed 55717 55722 := mixed_join (b:=55718) h60_61 h61_63
private theorem h63_64 : Mixed 55722 55733 := g55721
private theorem h64_65 : Mixed 55733 55734 := r55733
private theorem h65_66 : Mixed 55734 55763 := g55733
private theorem h64_66 : Mixed 55733 55763 := mixed_join (b:=55734) h64_65 h65_66
private theorem h63_66 : Mixed 55722 55763 := mixed_join (b:=55733) h63_64 h64_66
private theorem h60_66 : Mixed 55717 55763 := mixed_join (b:=55722) h60_63 h63_66
private theorem h66_67 : Mixed 55763 55764 := r55763
private theorem h67_68 : Mixed 55764 55787 := g55763
private theorem h68_69 : Mixed 55787 55788 := r55787
private theorem h67_69 : Mixed 55764 55788 := mixed_join (b:=55787) h67_68 h68_69
private theorem h66_69 : Mixed 55763 55788 := mixed_join (b:=55764) h66_67 h67_69
private theorem h69_70 : Mixed 55788 55793 := g55787
private theorem h70_71 : Mixed 55793 55794 := r55793
private theorem h71_72 : Mixed 55794 55799 := g55793
private theorem h70_72 : Mixed 55793 55799 := mixed_join (b:=55794) h70_71 h71_72
private theorem h69_72 : Mixed 55788 55799 := mixed_join (b:=55793) h69_70 h70_72
private theorem h66_72 : Mixed 55763 55799 := mixed_join (b:=55788) h66_69 h69_72
private theorem h60_72 : Mixed 55717 55799 := mixed_join (b:=55763) h60_66 h66_72
private theorem h48_72 : Mixed 55667 55799 := mixed_join (b:=55717) h48_60 h60_72
private theorem h72_73 : Mixed 55799 55800 := r55799
private theorem h73_74 : Mixed 55800 55807 := g55799
private theorem h74_75 : Mixed 55807 55808 := r55807
private theorem h73_75 : Mixed 55800 55808 := mixed_join (b:=55807) h73_74 h74_75
private theorem h72_75 : Mixed 55799 55808 := mixed_join (b:=55800) h72_73 h73_75
private theorem h75_76 : Mixed 55808 55813 := g55807
private theorem h76_77 : Mixed 55813 55814 := r55813
private theorem h77_78 : Mixed 55814 55817 := g55813
private theorem h76_78 : Mixed 55813 55817 := mixed_join (b:=55814) h76_77 h77_78
private theorem h75_78 : Mixed 55808 55817 := mixed_join (b:=55813) h75_76 h76_78
private theorem h72_78 : Mixed 55799 55817 := mixed_join (b:=55808) h72_75 h75_78
private theorem h78_79 : Mixed 55817 55818 := r55817
private theorem h79_80 : Mixed 55818 55819 := g55817
private theorem h80_81 : Mixed 55819 55820 := r55819
private theorem h79_81 : Mixed 55818 55820 := mixed_join (b:=55819) h79_80 h80_81
private theorem h78_81 : Mixed 55817 55820 := mixed_join (b:=55818) h78_79 h79_81
private theorem h81_82 : Mixed 55820 55823 := g55819
private theorem h82_83 : Mixed 55823 55824 := r55823
private theorem h83_84 : Mixed 55824 55829 := g55823
private theorem h82_84 : Mixed 55823 55829 := mixed_join (b:=55824) h82_83 h83_84
private theorem h81_84 : Mixed 55820 55829 := mixed_join (b:=55823) h81_82 h82_84
private theorem h78_84 : Mixed 55817 55829 := mixed_join (b:=55820) h78_81 h81_84
private theorem h72_84 : Mixed 55799 55829 := mixed_join (b:=55817) h72_78 h78_84
private theorem h84_85 : Mixed 55829 55830 := r55829
private theorem h85_86 : Mixed 55830 55837 := g55829
private theorem h86_87 : Mixed 55837 55838 := r55837
private theorem h85_87 : Mixed 55830 55838 := mixed_join (b:=55837) h85_86 h86_87
private theorem h84_87 : Mixed 55829 55838 := mixed_join (b:=55830) h84_85 h85_87
private theorem h87_88 : Mixed 55838 55843 := g55837
private theorem h88_89 : Mixed 55843 55844 := r55843
private theorem h89_90 : Mixed 55844 55849 := g55843
private theorem h88_90 : Mixed 55843 55849 := mixed_join (b:=55844) h88_89 h89_90
private theorem h87_90 : Mixed 55838 55849 := mixed_join (b:=55843) h87_88 h88_90
private theorem h84_90 : Mixed 55829 55849 := mixed_join (b:=55838) h84_87 h87_90
private theorem h90_91 : Mixed 55849 55850 := r55849
private theorem h91_92 : Mixed 55850 55871 := g55849
private theorem h92_93 : Mixed 55871 55872 := r55871
private theorem h91_93 : Mixed 55850 55872 := mixed_join (b:=55871) h91_92 h92_93
private theorem h90_93 : Mixed 55849 55872 := mixed_join (b:=55850) h90_91 h91_93
private theorem h93_94 : Mixed 55872 55889 := g55871
private theorem h94_95 : Mixed 55889 55890 := r55889
private theorem h95_96 : Mixed 55890 55897 := g55889
private theorem h94_96 : Mixed 55889 55897 := mixed_join (b:=55890) h94_95 h95_96
private theorem h93_96 : Mixed 55872 55897 := mixed_join (b:=55889) h93_94 h94_96
private theorem h90_96 : Mixed 55849 55897 := mixed_join (b:=55872) h90_93 h93_96
private theorem h84_96 : Mixed 55829 55897 := mixed_join (b:=55849) h84_90 h90_96
private theorem h72_96 : Mixed 55799 55897 := mixed_join (b:=55829) h72_84 h84_96
private theorem h48_96 : Mixed 55667 55897 := mixed_join (b:=55799) h48_72 h72_96
private theorem h0_96 : Mixed 55381 55897 := mixed_join (b:=55667) h0_48 h48_96
public theorem rows : Mixed 55381 55897 := h0_96
end ButheNumeric.Rect.RectGroup119
