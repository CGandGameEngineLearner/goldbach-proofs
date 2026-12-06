module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup177
private theorem s86297x0_1 : Sum (candidate 86297) 1 141 (-453) := checked (by decide +kernel)
private theorem p86297x0_1 : Sum (page 86297) 0 32 10639 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86297x1_2 : Sum (page 86297) 32 32 (-8612) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86297x2_3 : Sum (page 86297) 64 16 (-4534) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86297x1_3 : Sum (page 86297) 32 48 (-13146) := join (a:=32) (n:=32) (m:=16) (z:=(-8612)) (w:=(-4534)) p86297x1_2 p86297x2_3
private theorem p86297x0_3 : Sum (page 86297) 0 80 (-2507) := join (a:=0) (n:=32) (m:=48) (z:=10639) (w:=(-13146)) p86297x0_1 p86297x1_3
private theorem r86297 : Mixed 86297 86298 := rect_one (certify (K:=141) (blocks:=80) (s:=(-453)) (t:=(-2507)) (by decide +kernel) s86297x0_1 p86297x0_3 (by decide +kernel))
private theorem g86297 : Mixed 86298 86311 := from_sparse (skip_interval (n:=13) (w:=0x2088100602028800e0204811a602) (by decide +kernel))
private theorem s86311x0_1 : Sum (candidate 86311) 1 141 (-477) := checked (by decide +kernel)
private theorem p86311x0_1 : Sum (page 86311) 0 32 10620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86311x1_2 : Sum (page 86311) 32 32 (-8597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86311x2_3 : Sum (page 86311) 64 16 (-4506) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86311x1_3 : Sum (page 86311) 32 48 (-13103) := join (a:=32) (n:=32) (m:=16) (z:=(-8597)) (w:=(-4506)) p86311x1_2 p86311x2_3
private theorem p86311x0_3 : Sum (page 86311) 0 80 (-2483) := join (a:=0) (n:=32) (m:=48) (z:=10620) (w:=(-13103)) p86311x0_1 p86311x1_3
private theorem r86311 : Mixed 86311 86312 := rect_one (certify (K:=141) (blocks:=80) (s:=(-477)) (t:=(-2483)) (by decide +kernel) s86311x0_1 p86311x0_3 (by decide +kernel))
private theorem g86311 : Mixed 86312 86323 := from_sparse (skip_interval (n:=11) (w:=0x84a100d8080e04028080608) (by decide +kernel))
private theorem s86323x0_1 : Sum (candidate 86323) 1 141 (-479) := checked (by decide +kernel)
private theorem p86323x0_1 : Sum (page 86323) 0 32 10628 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86323x1_2 : Sum (page 86323) 32 32 (-8600) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86323x2_3 : Sum (page 86323) 64 16 (-4509) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86323x1_3 : Sum (page 86323) 32 48 (-13109) := join (a:=32) (n:=32) (m:=16) (z:=(-8600)) (w:=(-4509)) p86323x1_2 p86323x2_3
private theorem p86323x0_3 : Sum (page 86323) 0 80 (-2481) := join (a:=0) (n:=32) (m:=48) (z:=10628) (w:=(-13109)) p86323x0_1 p86323x1_3
private theorem r86323 : Mixed 86323 86324 := rect_one (certify (K:=141) (blocks:=80) (s:=(-479)) (t:=(-2481)) (by decide +kernel) s86323x0_1 p86323x0_3 (by decide +kernel))
private theorem g86323 : Mixed 86324 86341 := from_sparse (skip_interval (n:=17) (w:=0x4058081240028081a04018090608568080604) (by decide +kernel))
private theorem s86341x0_1 : Sum (candidate 86341) 1 141 (-492) := checked (by decide +kernel)
private theorem p86341x0_1 : Sum (page 86341) 0 32 10645 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86341x1_2 : Sum (page 86341) 32 32 (-8609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86341x2_3 : Sum (page 86341) 64 16 (-4504) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86341x1_3 : Sum (page 86341) 32 48 (-13113) := join (a:=32) (n:=32) (m:=16) (z:=(-8609)) (w:=(-4504)) p86341x1_2 p86341x2_3
private theorem p86341x0_3 : Sum (page 86341) 0 80 (-2468) := join (a:=0) (n:=32) (m:=48) (z:=10645) (w:=(-13113)) p86341x0_1 p86341x1_3
private theorem r86341 : Mixed 86341 86342 := rect_one (certify (K:=141) (blocks:=80) (s:=(-492)) (t:=(-2468)) (by decide +kernel) s86341x0_1 p86341x0_3 (by decide +kernel))
private theorem g86341 : Mixed 86342 86351 := from_sparse (skip_interval (n:=9) (w:=0x2018109e02028200602) (by decide +kernel))
private theorem s86351x0_1 : Sum (candidate 86351) 1 141 (-534) := checked (by decide +kernel)
private theorem p86351x0_1 : Sum (page 86351) 0 32 10662 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86351x1_2 : Sum (page 86351) 32 32 (-8595) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86351x2_3 : Sum (page 86351) 64 16 (-4493) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86351x1_3 : Sum (page 86351) 32 48 (-13088) := join (a:=32) (n:=32) (m:=16) (z:=(-8595)) (w:=(-4493)) p86351x1_2 p86351x2_3
private theorem p86351x0_3 : Sum (page 86351) 0 80 (-2426) := join (a:=0) (n:=32) (m:=48) (z:=10662) (w:=(-13088)) p86351x0_1 p86351x1_3
private theorem r86351 : Mixed 86351 86352 := rect_one (certify (K:=141) (blocks:=80) (s:=(-534)) (t:=(-2426)) (by decide +kernel) s86351x0_1 p86351x0_3 (by decide +kernel))
private theorem g86351 : Mixed 86352 86353 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s86353x0_1 : Sum (candidate 86353) 1 141 (-550) := checked (by decide +kernel)
private theorem p86353x0_1 : Sum (page 86353) 0 32 10668 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86353x1_2 : Sum (page 86353) 32 32 (-8596) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86353x2_3 : Sum (page 86353) 64 16 (-4482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86353x1_3 : Sum (page 86353) 32 48 (-13078) := join (a:=32) (n:=32) (m:=16) (z:=(-8596)) (w:=(-4482)) p86353x1_2 p86353x2_3
private theorem p86353x0_3 : Sum (page 86353) 0 80 (-2410) := join (a:=0) (n:=32) (m:=48) (z:=10668) (w:=(-13078)) p86353x0_1 p86353x1_3
private theorem r86353 : Mixed 86353 86354 := rect_one (certify (K:=141) (blocks:=80) (s:=(-550)) (t:=(-2410)) (by decide +kernel) s86353x0_1 p86353x0_3 (by decide +kernel))
private theorem g86353 : Mixed 86354 86357 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s86357x0_1 : Sum (candidate 86357) 1 141 (-561) := checked (by decide +kernel)
private theorem p86357x0_1 : Sum (page 86357) 0 32 10663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86357x1_2 : Sum (page 86357) 32 32 (-8580) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86357x2_3 : Sum (page 86357) 64 16 (-4482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86357x1_3 : Sum (page 86357) 32 48 (-13062) := join (a:=32) (n:=32) (m:=16) (z:=(-8580)) (w:=(-4482)) p86357x1_2 p86357x2_3
private theorem p86357x0_3 : Sum (page 86357) 0 80 (-2399) := join (a:=0) (n:=32) (m:=48) (z:=10663) (w:=(-13062)) p86357x0_1 p86357x1_3
private theorem r86357 : Mixed 86357 86358 := rect_one (certify (K:=141) (blocks:=80) (s:=(-561)) (t:=(-2399)) (by decide +kernel) s86357x0_1 p86357x0_3 (by decide +kernel))
private theorem g86357 : Mixed 86358 86369 := from_sparse (skip_interval (n:=11) (w:=0x800602028108602018200e02) (by decide +kernel))
private theorem s86369x0_1 : Sum (candidate 86369) 1 141 (-578) := checked (by decide +kernel)
private theorem p86369x0_1 : Sum (page 86369) 0 32 10641 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86369x1_2 : Sum (page 86369) 32 32 (-8563) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86369x2_3 : Sum (page 86369) 64 16 (-4460) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86369x1_3 : Sum (page 86369) 32 48 (-13023) := join (a:=32) (n:=32) (m:=16) (z:=(-8563)) (w:=(-4460)) p86369x1_2 p86369x2_3
private theorem p86369x0_3 : Sum (page 86369) 0 80 (-2382) := join (a:=0) (n:=32) (m:=48) (z:=10641) (w:=(-13023)) p86369x0_1 p86369x1_3
private theorem r86369 : Mixed 86369 86370 := rect_one (certify (K:=141) (blocks:=80) (s:=(-578)) (t:=(-2382)) (by decide +kernel) s86369x0_1 p86369x0_3 (by decide +kernel))
private theorem g86369 : Mixed 86370 86371 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s86371x0_1 : Sum (candidate 86371) 1 141 (-574) := checked (by decide +kernel)
private theorem p86371x0_1 : Sum (page 86371) 0 32 10647 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86371x1_2 : Sum (page 86371) 32 32 (-8578) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86371x2_3 : Sum (page 86371) 64 16 (-4455) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86371x1_3 : Sum (page 86371) 32 48 (-13033) := join (a:=32) (n:=32) (m:=16) (z:=(-8578)) (w:=(-4455)) p86371x1_2 p86371x2_3
private theorem p86371x0_3 : Sum (page 86371) 0 80 (-2386) := join (a:=0) (n:=32) (m:=48) (z:=10647) (w:=(-13033)) p86371x0_1 p86371x1_3
private theorem r86371 : Mixed 86371 86372 := rect_one (certify (K:=141) (blocks:=80) (s:=(-574)) (t:=(-2386)) (by decide +kernel) s86371x0_1 p86371x0_3 (by decide +kernel))
private theorem g86371 : Mixed 86372 86381 := from_sparse (skip_interval (n:=9) (w:=0x40180822083e8083604) (by decide +kernel))
private theorem s86381x0_1 : Sum (candidate 86381) 1 141 (-585) := checked (by decide +kernel)
private theorem p86381x0_1 : Sum (page 86381) 0 32 10662 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86381x1_2 : Sum (page 86381) 32 32 (-8579) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86381x2_3 : Sum (page 86381) 64 16 (-4458) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86381x1_3 : Sum (page 86381) 32 48 (-13037) := join (a:=32) (n:=32) (m:=16) (z:=(-8579)) (w:=(-4458)) p86381x1_2 p86381x2_3
private theorem p86381x0_3 : Sum (page 86381) 0 80 (-2375) := join (a:=0) (n:=32) (m:=48) (z:=10662) (w:=(-13037)) p86381x0_1 p86381x1_3
private theorem r86381 : Mixed 86381 86382 := rect_one (certify (K:=141) (blocks:=80) (s:=(-585)) (t:=(-2375)) (by decide +kernel) s86381x0_1 p86381x0_3 (by decide +kernel))
private theorem g86381 : Mixed 86382 86389 := from_sparse (skip_interval (n:=7) (w:=0x106202018401602) (by decide +kernel))
private theorem s86389x0_1 : Sum (candidate 86389) 1 141 (-609) := checked (by decide +kernel)
private theorem p86389x0_1 : Sum (page 86389) 0 32 10681 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86389x1_2 : Sum (page 86389) 32 32 (-8570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86389x2_3 : Sum (page 86389) 64 16 (-4462) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86389x1_3 : Sum (page 86389) 32 48 (-13032) := join (a:=32) (n:=32) (m:=16) (z:=(-8570)) (w:=(-4462)) p86389x1_2 p86389x2_3
private theorem p86389x0_3 : Sum (page 86389) 0 80 (-2351) := join (a:=0) (n:=32) (m:=48) (z:=10681) (w:=(-13032)) p86389x0_1 p86389x1_3
private theorem r86389 : Mixed 86389 86390 := rect_one (certify (K:=141) (blocks:=80) (s:=(-609)) (t:=(-2351)) (by decide +kernel) s86389x0_1 p86389x0_3 (by decide +kernel))
private theorem g86389 : Mixed 86390 86399 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02098201202) (by decide +kernel))
private theorem s86399x0_1 : Sum (candidate 86399) 1 141 (-623) := checked (by decide +kernel)
private theorem p86399x0_1 : Sum (page 86399) 0 32 10722 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86399x1_2 : Sum (page 86399) 32 32 (-8590) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86399x2_3 : Sum (page 86399) 64 16 (-4469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86399x1_3 : Sum (page 86399) 32 48 (-13059) := join (a:=32) (n:=32) (m:=16) (z:=(-8590)) (w:=(-4469)) p86399x1_2 p86399x2_3
private theorem p86399x0_3 : Sum (page 86399) 0 80 (-2337) := join (a:=0) (n:=32) (m:=48) (z:=10722) (w:=(-13059)) p86399x0_1 p86399x1_3
private theorem r86399 : Mixed 86399 86400 := rect_one (certify (K:=141) (blocks:=80) (s:=(-623)) (t:=(-2337)) (by decide +kernel) s86399x0_1 p86399x0_3 (by decide +kernel))
private theorem g86399 : Mixed 86400 86413 := from_sparse (skip_interval (n:=13) (w:=0x4068081208238080a04018080e80) (by decide +kernel))
private theorem s86413x0_1 : Sum (candidate 86413) 1 141 (-594) := checked (by decide +kernel)
private theorem p86413x0_1 : Sum (page 86413) 0 32 10701 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86413x1_2 : Sum (page 86413) 32 32 (-8618) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86413x2_3 : Sum (page 86413) 64 16 (-4449) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86413x1_3 : Sum (page 86413) 32 48 (-13067) := join (a:=32) (n:=32) (m:=16) (z:=(-8618)) (w:=(-4449)) p86413x1_2 p86413x2_3
private theorem p86413x0_3 : Sum (page 86413) 0 80 (-2366) := join (a:=0) (n:=32) (m:=48) (z:=10701) (w:=(-13067)) p86413x0_1 p86413x1_3
private theorem r86413 : Mixed 86413 86414 := rect_one (certify (K:=141) (blocks:=80) (s:=(-594)) (t:=(-2366)) (by decide +kernel) s86413x0_1 p86413x0_3 (by decide +kernel))
private theorem g86413 : Mixed 86414 86423 := from_sparse (skip_interval (n:=9) (w:=0x201810b202338400602) (by decide +kernel))
private theorem s86423x0_1 : Sum (candidate 86423) 1 141 (-596) := checked (by decide +kernel)
private theorem p86423x0_1 : Sum (page 86423) 0 32 10663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86423x1_2 : Sum (page 86423) 32 32 (-8575) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86423x2_3 : Sum (page 86423) 64 16 (-4452) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86423x1_3 : Sum (page 86423) 32 48 (-13027) := join (a:=32) (n:=32) (m:=16) (z:=(-8575)) (w:=(-4452)) p86423x1_2 p86423x2_3
private theorem p86423x0_3 : Sum (page 86423) 0 80 (-2364) := join (a:=0) (n:=32) (m:=48) (z:=10663) (w:=(-13027)) p86423x0_1 p86423x1_3
private theorem r86423 : Mixed 86423 86424 := rect_one (certify (K:=141) (blocks:=80) (s:=(-596)) (t:=(-2364)) (by decide +kernel) s86423x0_1 p86423x0_3 (by decide +kernel))
private theorem g86423 : Mixed 86424 86441 := from_sparse (skip_interval (n:=17) (w:=0x8018081a04028080620098080e04288083208) (by decide +kernel))
private theorem s86441x0_1 : Sum (candidate 86441) 1 141 (-646) := checked (by decide +kernel)
private theorem p86441x0_1 : Sum (page 86441) 0 32 10639 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86441x1_2 : Sum (page 86441) 32 32 (-8483) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86441x2_3 : Sum (page 86441) 64 16 (-4470) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86441x1_3 : Sum (page 86441) 32 48 (-12953) := join (a:=32) (n:=32) (m:=16) (z:=(-8483)) (w:=(-4470)) p86441x1_2 p86441x2_3
private theorem p86441x0_3 : Sum (page 86441) 0 80 (-2314) := join (a:=0) (n:=32) (m:=48) (z:=10639) (w:=(-12953)) p86441x0_1 p86441x1_3
private theorem r86441 : Mixed 86441 86442 := rect_one (certify (K:=141) (blocks:=80) (s:=(-646)) (t:=(-2314)) (by decide +kernel) s86441x0_1 p86441x0_3 (by decide +kernel))
private theorem g86441 : Mixed 86442 86453 := from_sparse (skip_interval (n:=11) (w:=0x100602058411202048100e02) (by decide +kernel))
private theorem s86453x0_1 : Sum (candidate 86453) 1 141 (-637) := checked (by decide +kernel)
private theorem p86453x0_1 : Sum (page 86453) 0 32 10641 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86453x1_2 : Sum (page 86453) 32 32 (-8492) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86453x2_3 : Sum (page 86453) 64 16 (-4472) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86453x1_3 : Sum (page 86453) 32 48 (-12964) := join (a:=32) (n:=32) (m:=16) (z:=(-8492)) (w:=(-4472)) p86453x1_2 p86453x2_3
private theorem p86453x0_3 : Sum (page 86453) 0 80 (-2323) := join (a:=0) (n:=32) (m:=48) (z:=10641) (w:=(-12964)) p86453x0_1 p86453x1_3
private theorem r86453 : Mixed 86453 86454 := rect_one (certify (K:=141) (blocks:=80) (s:=(-637)) (t:=(-2323)) (by decide +kernel) s86453x0_1 p86453x0_3 (by decide +kernel))
private theorem g86453 : Mixed 86454 86461 := from_sparse (skip_interval (n:=7) (w:=0x103e02018200a02) (by decide +kernel))
private theorem s86461x0_1 : Sum (candidate 86461) 1 141 (-606) := checked (by decide +kernel)
private theorem p86461x0_1 : Sum (page 86461) 0 32 10617 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86461x1_2 : Sum (page 86461) 32 32 (-8501) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86461x2_3 : Sum (page 86461) 64 16 (-4470) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86461x1_3 : Sum (page 86461) 32 48 (-12971) := join (a:=32) (n:=32) (m:=16) (z:=(-8501)) (w:=(-4470)) p86461x1_2 p86461x2_3
private theorem p86461x0_3 : Sum (page 86461) 0 80 (-2354) := join (a:=0) (n:=32) (m:=48) (z:=10617) (w:=(-12971)) p86461x0_1 p86461x1_3
private theorem r86461 : Mixed 86461 86462 := rect_one (certify (K:=141) (blocks:=80) (s:=(-606)) (t:=(-2354)) (by decide +kernel) s86461x0_1 p86461x0_3 (by decide +kernel))
private theorem g86461 : Mixed 86462 86467 := from_sparse (skip_interval (n:=5) (w:=0x2029001202) (by decide +kernel))
private theorem s86467x0_1 : Sum (candidate 86467) 1 141 (-589) := checked (by decide +kernel)
private theorem p86467x0_1 : Sum (page 86467) 0 32 10620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86467x1_2 : Sum (page 86467) 32 32 (-8514) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86467x2_3 : Sum (page 86467) 64 16 (-4477) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86467x1_3 : Sum (page 86467) 32 48 (-12991) := join (a:=32) (n:=32) (m:=16) (z:=(-8514)) (w:=(-4477)) p86467x1_2 p86467x2_3
private theorem p86467x0_3 : Sum (page 86467) 0 80 (-2371) := join (a:=0) (n:=32) (m:=48) (z:=10620) (w:=(-12991)) p86467x0_1 p86467x1_3
private theorem r86467 : Mixed 86467 86468 := rect_one (certify (K:=141) (blocks:=80) (s:=(-589)) (t:=(-2371)) (by decide +kernel) s86467x0_1 p86467x0_3 (by decide +kernel))
private theorem g86467 : Mixed 86468 86477 := from_sparse (skip_interval (n:=9) (w:=0x4018085608038080604) (by decide +kernel))
private theorem s86477x0_1 : Sum (candidate 86477) 1 141 (-572) := checked (by decide +kernel)
private theorem p86477x0_1 : Sum (page 86477) 0 32 10603 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86477x1_2 : Sum (page 86477) 32 32 (-8532) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86477x2_3 : Sum (page 86477) 64 16 (-4459) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86477x1_3 : Sum (page 86477) 32 48 (-12991) := join (a:=32) (n:=32) (m:=16) (z:=(-8532)) (w:=(-4459)) p86477x1_2 p86477x2_3
private theorem p86477x0_3 : Sum (page 86477) 0 80 (-2388) := join (a:=0) (n:=32) (m:=48) (z:=10603) (w:=(-12991)) p86477x0_1 p86477x1_3
private theorem r86477 : Mixed 86477 86478 := rect_one (certify (K:=141) (blocks:=80) (s:=(-572)) (t:=(-2388)) (by decide +kernel) s86477x0_1 p86477x0_3 (by decide +kernel))
private theorem g86477 : Mixed 86478 86491 := from_sparse (skip_interval (n:=13) (w:=0x2068200602028118a020d8402202) (by decide +kernel))
private theorem s86491x0_1 : Sum (candidate 86491) 1 141 (-544) := checked (by decide +kernel)
private theorem p86491x0_1 : Sum (page 86491) 0 32 10630 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86491x1_2 : Sum (page 86491) 32 32 (-8587) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86491x2_3 : Sum (page 86491) 64 16 (-4459) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86491x1_3 : Sum (page 86491) 32 48 (-13046) := join (a:=32) (n:=32) (m:=16) (z:=(-8587)) (w:=(-4459)) p86491x1_2 p86491x2_3
private theorem p86491x0_3 : Sum (page 86491) 0 80 (-2416) := join (a:=0) (n:=32) (m:=48) (z:=10630) (w:=(-13046)) p86491x0_1 p86491x1_3
private theorem r86491 : Mixed 86491 86492 := rect_one (certify (K:=141) (blocks:=80) (s:=(-544)) (t:=(-2416)) (by decide +kernel) s86491x0_1 p86491x0_3 (by decide +kernel))
private theorem g86491 : Mixed 86492 86501 := from_sparse (skip_interval (n:=9) (w:=0x4048088620028080604) (by decide +kernel))
private theorem s86501x0_1 : Sum (candidate 86501) 1 141 (-553) := checked (by decide +kernel)
private theorem p86501x0_1 : Sum (page 86501) 0 32 10634 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86501x1_2 : Sum (page 86501) 32 32 (-8572) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86501x2_3 : Sum (page 86501) 64 16 (-4469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86501x1_3 : Sum (page 86501) 32 48 (-13041) := join (a:=32) (n:=32) (m:=16) (z:=(-8572)) (w:=(-4469)) p86501x1_2 p86501x2_3
private theorem p86501x0_3 : Sum (page 86501) 0 80 (-2407) := join (a:=0) (n:=32) (m:=48) (z:=10634) (w:=(-13041)) p86501x0_1 p86501x1_3
private theorem r86501 : Mixed 86501 86502 := rect_one (certify (K:=141) (blocks:=80) (s:=(-553)) (t:=(-2407)) (by decide +kernel) s86501x0_1 p86501x0_3 (by decide +kernel))
private theorem g86501 : Mixed 86502 86509 := from_sparse (skip_interval (n:=7) (w:=0x102602018202e02) (by decide +kernel))
private theorem s86509x0_1 : Sum (candidate 86509) 1 141 (-546) := checked (by decide +kernel)
private theorem p86509x0_1 : Sum (page 86509) 0 32 10611 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86509x1_2 : Sum (page 86509) 32 32 (-8541) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86509x2_3 : Sum (page 86509) 64 16 (-4484) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86509x1_3 : Sum (page 86509) 32 48 (-13025) := join (a:=32) (n:=32) (m:=16) (z:=(-8541)) (w:=(-4484)) p86509x1_2 p86509x2_3
private theorem p86509x0_3 : Sum (page 86509) 0 80 (-2414) := join (a:=0) (n:=32) (m:=48) (z:=10611) (w:=(-13025)) p86509x0_1 p86509x1_3
private theorem r86509 : Mixed 86509 86510 := rect_one (certify (K:=141) (blocks:=80) (s:=(-546)) (t:=(-2414)) (by decide +kernel) s86509x0_1 p86509x0_3 (by decide +kernel))
private theorem g86509 : Mixed 86510 86531 := from_sparse (skip_interval (n:=21) (w:=0x201aa40e020c81006020f821e202048100a02038400602) (by decide +kernel))
private theorem s86531x0_1 : Sum (candidate 86531) 1 141 (-511) := checked (by decide +kernel)
private theorem p86531x0_1 : Sum (page 86531) 0 32 10602 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86531x1_2 : Sum (page 86531) 32 32 (-8568) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86531x2_3 : Sum (page 86531) 64 16 (-4483) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86531x1_3 : Sum (page 86531) 32 48 (-13051) := join (a:=32) (n:=32) (m:=16) (z:=(-8568)) (w:=(-4483)) p86531x1_2 p86531x2_3
private theorem p86531x0_3 : Sum (page 86531) 0 80 (-2449) := join (a:=0) (n:=32) (m:=48) (z:=10602) (w:=(-13051)) p86531x0_1 p86531x1_3
private theorem r86531 : Mixed 86531 86532 := rect_one (certify (K:=141) (blocks:=80) (s:=(-511)) (t:=(-2449)) (by decide +kernel) s86531x0_1 p86531x0_3 (by decide +kernel))
private theorem g86531 : Mixed 86532 86533 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s86533x0_1 : Sum (candidate 86533) 1 141 (-551) := checked (by decide +kernel)
private theorem p86533x0_1 : Sum (page 86533) 0 32 10620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86533x1_2 : Sum (page 86533) 32 32 (-8556) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86533x2_3 : Sum (page 86533) 64 16 (-4473) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86533x1_3 : Sum (page 86533) 32 48 (-13029) := join (a:=32) (n:=32) (m:=16) (z:=(-8556)) (w:=(-4473)) p86533x1_2 p86533x2_3
private theorem p86533x0_3 : Sum (page 86533) 0 80 (-2409) := join (a:=0) (n:=32) (m:=48) (z:=10620) (w:=(-13029)) p86533x0_1 p86533x1_3
private theorem r86533 : Mixed 86533 86534 := rect_one (certify (K:=141) (blocks:=80) (s:=(-551)) (t:=(-2409)) (by decide +kernel) s86533x0_1 p86533x0_3 (by decide +kernel))
private theorem g86533 : Mixed 86534 86539 := from_sparse (skip_interval (n:=5) (w:=0x2058203602) (by decide +kernel))
private theorem s86539x0_1 : Sum (candidate 86539) 1 141 (-564) := checked (by decide +kernel)
private theorem p86539x0_1 : Sum (page 86539) 0 32 10625 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86539x1_2 : Sum (page 86539) 32 32 (-8555) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86539x2_3 : Sum (page 86539) 64 16 (-4466) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86539x1_3 : Sum (page 86539) 32 48 (-13021) := join (a:=32) (n:=32) (m:=16) (z:=(-8555)) (w:=(-4466)) p86539x1_2 p86539x2_3
private theorem p86539x0_3 : Sum (page 86539) 0 80 (-2396) := join (a:=0) (n:=32) (m:=48) (z:=10625) (w:=(-13021)) p86539x0_1 p86539x1_3
private theorem r86539 : Mixed 86539 86540 := rect_one (certify (K:=141) (blocks:=80) (s:=(-564)) (t:=(-2396)) (by decide +kernel) s86539x0_1 p86539x0_3 (by decide +kernel))
private theorem g86539 : Mixed 86540 86561 := from_sparse (skip_interval (n:=21) (w:=0x2001808ca04028081208148082e04018080a10128080604) (by decide +kernel))
private theorem s86561x0_1 : Sum (candidate 86561) 1 141 (-591) := checked (by decide +kernel)
private theorem p86561x0_1 : Sum (page 86561) 0 32 10642 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86561x1_2 : Sum (page 86561) 32 32 (-8570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86561x2_3 : Sum (page 86561) 64 16 (-4441) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86561x1_3 : Sum (page 86561) 32 48 (-13011) := join (a:=32) (n:=32) (m:=16) (z:=(-8570)) (w:=(-4441)) p86561x1_2 p86561x2_3
private theorem p86561x0_3 : Sum (page 86561) 0 80 (-2369) := join (a:=0) (n:=32) (m:=48) (z:=10642) (w:=(-13011)) p86561x0_1 p86561x1_3
private theorem r86561 : Mixed 86561 86562 := rect_one (certify (K:=141) (blocks:=80) (s:=(-591)) (t:=(-2369)) (by decide +kernel) s86561x0_1 p86561x0_3 (by decide +kernel))
private theorem g86561 : Mixed 86562 86573 := from_sparse (skip_interval (n:=11) (w:=0x101202038201a0201810d602) (by decide +kernel))
private theorem s86573x0_1 : Sum (candidate 86573) 1 141 (-610) := checked (by decide +kernel)
private theorem p86573x0_1 : Sum (page 86573) 0 32 10631 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86573x1_2 : Sum (page 86573) 32 32 (-8551) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86573x2_3 : Sum (page 86573) 64 16 (-4430) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86573x1_3 : Sum (page 86573) 32 48 (-12981) := join (a:=32) (n:=32) (m:=16) (z:=(-8551)) (w:=(-4430)) p86573x1_2 p86573x2_3
private theorem p86573x0_3 : Sum (page 86573) 0 80 (-2350) := join (a:=0) (n:=32) (m:=48) (z:=10631) (w:=(-12981)) p86573x0_1 p86573x1_3
private theorem r86573 : Mixed 86573 86574 := rect_one (certify (K:=141) (blocks:=80) (s:=(-610)) (t:=(-2350)) (by decide +kernel) s86573x0_1 p86573x0_3 (by decide +kernel))
private theorem g86573 : Mixed 86574 86579 := from_sparse (skip_interval (n:=5) (w:=0x2018403202) (by decide +kernel))
private theorem s86579x0_1 : Sum (candidate 86579) 1 140 (-605) := checked (by decide +kernel)
private theorem p86579x0_1 : Sum (page 86579) 0 32 10620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86579x1_2 : Sum (page 86579) 32 32 (-8531) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86579x2_3 : Sum (page 86579) 64 16 (-4423) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86579x1_3 : Sum (page 86579) 32 48 (-12954) := join (a:=32) (n:=32) (m:=16) (z:=(-8531)) (w:=(-4423)) p86579x1_2 p86579x2_3
private theorem p86579x0_3 : Sum (page 86579) 0 80 (-2334) := join (a:=0) (n:=32) (m:=48) (z:=10620) (w:=(-12954)) p86579x0_1 p86579x1_3
private theorem r86579 : Mixed 86579 86580 := rect_one (certify (K:=140) (blocks:=80) (s:=(-605)) (t:=(-2334)) (by decide +kernel) s86579x0_1 p86579x0_3 (by decide +kernel))
private theorem g86579 : Mixed 86580 86587 := from_sparse (skip_interval (n:=7) (w:=0x80a08018081604) (by decide +kernel))
private theorem s86587x0_1 : Sum (candidate 86587) 1 140 (-590) := checked (by decide +kernel)
private theorem p86587x0_1 : Sum (page 86587) 0 32 10644 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86587x1_2 : Sum (page 86587) 32 32 (-8560) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86587x2_3 : Sum (page 86587) 64 16 (-4433) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86587x1_3 : Sum (page 86587) 32 48 (-12993) := join (a:=32) (n:=32) (m:=16) (z:=(-8560)) (w:=(-4433)) p86587x1_2 p86587x2_3
private theorem p86587x0_3 : Sum (page 86587) 0 80 (-2349) := join (a:=0) (n:=32) (m:=48) (z:=10644) (w:=(-12993)) p86587x0_1 p86587x1_3
private theorem r86587 : Mixed 86587 86588 := rect_one (certify (K:=140) (blocks:=80) (s:=(-590)) (t:=(-2349)) (by decide +kernel) s86587x0_1 p86587x0_3 (by decide +kernel))
private theorem g86587 : Mixed 86588 86599 := from_sparse (skip_interval (n:=11) (w:=0x80e04018081a4041808a204) (by decide +kernel))
private theorem s86599x0_1 : Sum (candidate 86599) 1 140 (-615) := checked (by decide +kernel)
private theorem p86599x0_1 : Sum (page 86599) 0 32 10658 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86599x1_2 : Sum (page 86599) 32 32 (-8575) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86599x2_3 : Sum (page 86599) 64 16 (-4407) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86599x1_3 : Sum (page 86599) 32 48 (-12982) := join (a:=32) (n:=32) (m:=16) (z:=(-8575)) (w:=(-4407)) p86599x1_2 p86599x2_3
private theorem p86599x0_3 : Sum (page 86599) 0 80 (-2324) := join (a:=0) (n:=32) (m:=48) (z:=10658) (w:=(-12982)) p86599x0_1 p86599x1_3
private theorem r86599 : Mixed 86599 86600 := rect_one (certify (K:=140) (blocks:=80) (s:=(-615)) (t:=(-2324)) (by decide +kernel) s86599x0_1 p86599x0_3 (by decide +kernel))
private theorem g86599 : Mixed 86600 86627 := from_sparse (skip_interval (n:=27) (w:=0x81220338082604018084a080280806040380a0210048080a04058080608) (by decide +kernel))
private theorem s86627x0_1 : Sum (candidate 86627) 1 140 (-617) := checked (by decide +kernel)
private theorem p86627x0_1 : Sum (page 86627) 0 32 10630 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86627x1_2 : Sum (page 86627) 32 32 (-8559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86627x2_3 : Sum (page 86627) 64 16 (-4393) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86627x1_3 : Sum (page 86627) 32 48 (-12952) := join (a:=32) (n:=32) (m:=16) (z:=(-8559)) (w:=(-4393)) p86627x1_2 p86627x2_3
private theorem p86627x0_3 : Sum (page 86627) 0 80 (-2322) := join (a:=0) (n:=32) (m:=48) (z:=10630) (w:=(-12952)) p86627x0_1 p86627x1_3
private theorem r86627 : Mixed 86627 86628 := rect_one (certify (K:=140) (blocks:=80) (s:=(-617)) (t:=(-2322)) (by decide +kernel) s86627x0_1 p86627x0_3 (by decide +kernel))
private theorem g86627 : Mixed 86628 86629 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s86629x0_1 : Sum (candidate 86629) 1 140 (-614) := checked (by decide +kernel)
private theorem p86629x0_1 : Sum (page 86629) 0 32 10623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86629x1_2 : Sum (page 86629) 32 32 (-8558) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86629x2_3 : Sum (page 86629) 64 16 (-4390) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86629x1_3 : Sum (page 86629) 32 48 (-12948) := join (a:=32) (n:=32) (m:=16) (z:=(-8558)) (w:=(-4390)) p86629x1_2 p86629x2_3
private theorem p86629x0_3 : Sum (page 86629) 0 80 (-2325) := join (a:=0) (n:=32) (m:=48) (z:=10623) (w:=(-12948)) p86629x0_1 p86629x1_3
private theorem r86629 : Mixed 86629 86630 := rect_one (certify (K:=140) (blocks:=80) (s:=(-614)) (t:=(-2325)) (by decide +kernel) s86629x0_1 p86629x0_3 (by decide +kernel))
private theorem g86629 : Mixed 86630 86677 := from_sparse (skip_interval (n:=47) (w:=0x103202018401a02058100602028209e0204810260260a0006020381092020182016020281036020b8400e02018100a02148200602) (by decide +kernel))
private theorem s86677x0_1 : Sum (candidate 86677) 1 140 (-478) := checked (by decide +kernel)
private theorem p86677x0_1 : Sum (page 86677) 0 32 10630 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86677x1_2 : Sum (page 86677) 32 32 (-8636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86677x2_3 : Sum (page 86677) 64 16 (-4455) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86677x1_3 : Sum (page 86677) 32 48 (-13091) := join (a:=32) (n:=32) (m:=16) (z:=(-8636)) (w:=(-4455)) p86677x1_2 p86677x2_3
private theorem p86677x0_3 : Sum (page 86677) 0 80 (-2461) := join (a:=0) (n:=32) (m:=48) (z:=10630) (w:=(-13091)) p86677x0_1 p86677x1_3
private theorem r86677 : Mixed 86677 86678 := rect_one (certify (K:=140) (blocks:=80) (s:=(-478)) (t:=(-2461)) (by decide +kernel) s86677x0_1 p86677x0_3 (by decide +kernel))
private theorem g86677 : Mixed 86678 86689 := from_sparse (skip_interval (n:=11) (w:=0x802e02018102202188201202) (by decide +kernel))
private theorem s86689x0_1 : Sum (candidate 86689) 1 140 (-482) := checked (by decide +kernel)
private theorem p86689x0_1 : Sum (page 86689) 0 32 10605 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86689x1_2 : Sum (page 86689) 32 32 (-8586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86689x2_3 : Sum (page 86689) 64 16 (-4476) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86689x1_3 : Sum (page 86689) 32 48 (-13062) := join (a:=32) (n:=32) (m:=16) (z:=(-8586)) (w:=(-4476)) p86689x1_2 p86689x2_3
private theorem p86689x0_3 : Sum (page 86689) 0 80 (-2457) := join (a:=0) (n:=32) (m:=48) (z:=10605) (w:=(-13062)) p86689x0_1 p86689x1_3
private theorem r86689 : Mixed 86689 86690 := rect_one (certify (K:=140) (blocks:=80) (s:=(-482)) (t:=(-2457)) (by decide +kernel) s86689x0_1 p86689x0_3 (by decide +kernel))
private theorem g86689 : Mixed 86690 86693 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s86693x0_1 : Sum (candidate 86693) 1 140 (-471) := checked (by decide +kernel)
private theorem p86693x0_1 : Sum (page 86693) 0 32 10600 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86693x1_2 : Sum (page 86693) 32 32 (-8600) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86693x2_3 : Sum (page 86693) 64 16 (-4468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86693x1_3 : Sum (page 86693) 32 48 (-13068) := join (a:=32) (n:=32) (m:=16) (z:=(-8600)) (w:=(-4468)) p86693x1_2 p86693x2_3
private theorem p86693x0_3 : Sum (page 86693) 0 80 (-2468) := join (a:=0) (n:=32) (m:=48) (z:=10600) (w:=(-13068)) p86693x0_1 p86693x1_3
private theorem r86693 : Mixed 86693 86694 := rect_one (certify (K:=140) (blocks:=80) (s:=(-471)) (t:=(-2468)) (by decide +kernel) s86693x0_1 p86693x0_3 (by decide +kernel))
private theorem g86693 : Mixed 86694 86711 := from_sparse (skip_interval (n:=17) (w:=0x2018103e020284006028a8116a020d8200a02) (by decide +kernel))
private theorem s86711x0_1 : Sum (candidate 86711) 1 140 (-500) := checked (by decide +kernel)
private theorem p86711x0_1 : Sum (page 86711) 0 32 10612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86711x1_2 : Sum (page 86711) 32 32 (-8575) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86711x2_3 : Sum (page 86711) 64 16 (-4476) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86711x1_3 : Sum (page 86711) 32 48 (-13051) := join (a:=32) (n:=32) (m:=16) (z:=(-8575)) (w:=(-4476)) p86711x1_2 p86711x2_3
private theorem p86711x0_3 : Sum (page 86711) 0 80 (-2439) := join (a:=0) (n:=32) (m:=48) (z:=10612) (w:=(-13051)) p86711x0_1 p86711x1_3
private theorem r86711 : Mixed 86711 86712 := rect_one (certify (K:=140) (blocks:=80) (s:=(-500)) (t:=(-2439)) (by decide +kernel) s86711x0_1 p86711x0_3 (by decide +kernel))
private theorem g86711 : Mixed 86712 86719 := from_sparse (skip_interval (n:=7) (w:=0x82204048081608) (by decide +kernel))
private theorem s86719x0_1 : Sum (candidate 86719) 1 140 (-486) := checked (by decide +kernel)
private theorem p86719x0_1 : Sum (page 86719) 0 32 10615 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86719x1_2 : Sum (page 86719) 32 32 (-8586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86719x2_3 : Sum (page 86719) 64 16 (-4482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86719x1_3 : Sum (page 86719) 32 48 (-13068) := join (a:=32) (n:=32) (m:=16) (z:=(-8586)) (w:=(-4482)) p86719x1_2 p86719x2_3
private theorem p86719x0_3 : Sum (page 86719) 0 80 (-2453) := join (a:=0) (n:=32) (m:=48) (z:=10615) (w:=(-13068)) p86719x0_1 p86719x1_3
private theorem r86719 : Mixed 86719 86720 := rect_one (certify (K:=140) (blocks:=80) (s:=(-486)) (t:=(-2453)) (by decide +kernel) s86719x0_1 p86719x0_3 (by decide +kernel))
private theorem g86719 : Mixed 86720 86729 := from_sparse (skip_interval (n:=9) (w:=0x8018083204038080640) (by decide +kernel))
private theorem s86729x0_1 : Sum (candidate 86729) 1 140 (-461) := checked (by decide +kernel)
private theorem p86729x0_1 : Sum (page 86729) 0 32 10575 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86729x1_2 : Sum (page 86729) 32 32 (-8563) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86729x2_3 : Sum (page 86729) 64 16 (-4490) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86729x1_3 : Sum (page 86729) 32 48 (-13053) := join (a:=32) (n:=32) (m:=16) (z:=(-8563)) (w:=(-4490)) p86729x1_2 p86729x2_3
private theorem p86729x0_3 : Sum (page 86729) 0 80 (-2478) := join (a:=0) (n:=32) (m:=48) (z:=10575) (w:=(-13053)) p86729x0_1 p86729x1_3
private theorem r86729 : Mixed 86729 86730 := rect_one (certify (K:=140) (blocks:=80) (s:=(-461)) (t:=(-2478)) (by decide +kernel) s86729x0_1 p86729x0_3 (by decide +kernel))
private theorem g86729 : Mixed 86730 86743 := from_sparse (skip_interval (n:=13) (w:=0x23f8100602038400a02048105602) (by decide +kernel))
private theorem s86743x0_1 : Sum (candidate 86743) 1 140 (-459) := checked (by decide +kernel)
private theorem p86743x0_1 : Sum (page 86743) 0 32 10615 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86743x1_2 : Sum (page 86743) 32 32 (-8577) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86743x2_3 : Sum (page 86743) 64 16 (-4518) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86743x1_3 : Sum (page 86743) 32 48 (-13095) := join (a:=32) (n:=32) (m:=16) (z:=(-8577)) (w:=(-4518)) p86743x1_2 p86743x2_3
private theorem p86743x0_3 : Sum (page 86743) 0 80 (-2480) := join (a:=0) (n:=32) (m:=48) (z:=10615) (w:=(-13095)) p86743x0_1 p86743x1_3
private theorem r86743 : Mixed 86743 86744 := rect_one (certify (K:=140) (blocks:=80) (s:=(-459)) (t:=(-2480)) (by decide +kernel) s86743x0_1 p86743x0_3 (by decide +kernel))
private theorem g86743 : Mixed 86744 86753 := from_sparse (skip_interval (n:=9) (w:=0x203b8081a046f8080608) (by decide +kernel))
private theorem s86753x0_1 : Sum (candidate 86753) 1 140 (-468) := checked (by decide +kernel)
private theorem p86753x0_1 : Sum (page 86753) 0 32 10630 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86753x1_2 : Sum (page 86753) 32 32 (-8595) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86753x2_3 : Sum (page 86753) 64 16 (-4506) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86753x1_3 : Sum (page 86753) 32 48 (-13101) := join (a:=32) (n:=32) (m:=16) (z:=(-8595)) (w:=(-4506)) p86753x1_2 p86753x2_3
private theorem p86753x0_3 : Sum (page 86753) 0 80 (-2471) := join (a:=0) (n:=32) (m:=48) (z:=10630) (w:=(-13101)) p86753x0_1 p86753x1_3
private theorem r86753 : Mixed 86753 86754 := rect_one (certify (K:=140) (blocks:=80) (s:=(-468)) (t:=(-2471)) (by decide +kernel) s86753x0_1 p86753x0_3 (by decide +kernel))
private theorem g86753 : Mixed 86754 86767 := from_sparse (skip_interval (n:=13) (w:=0x20281006021a820ca02018100a02) (by decide +kernel))
private theorem s86767x0_1 : Sum (candidate 86767) 1 140 (-462) := checked (by decide +kernel)
private theorem p86767x0_1 : Sum (page 86767) 0 32 10612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86767x1_2 : Sum (page 86767) 32 32 (-8595) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86767x2_3 : Sum (page 86767) 64 16 (-4494) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86767x1_3 : Sum (page 86767) 32 48 (-13089) := join (a:=32) (n:=32) (m:=16) (z:=(-8595)) (w:=(-4494)) p86767x1_2 p86767x2_3
private theorem p86767x0_3 : Sum (page 86767) 0 80 (-2477) := join (a:=0) (n:=32) (m:=48) (z:=10612) (w:=(-13089)) p86767x0_1 p86767x1_3
private theorem r86767 : Mixed 86767 86768 := rect_one (certify (K:=140) (blocks:=80) (s:=(-462)) (t:=(-2477)) (by decide +kernel) s86767x0_1 p86767x0_3 (by decide +kernel))
private theorem g86767 : Mixed 86768 86771 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s86771x0_1 : Sum (candidate 86771) 1 140 (-438) := checked (by decide +kernel)
private theorem p86771x0_1 : Sum (page 86771) 0 32 10602 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86771x1_2 : Sum (page 86771) 32 32 (-8616) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86771x2_3 : Sum (page 86771) 64 16 (-4487) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86771x1_3 : Sum (page 86771) 32 48 (-13103) := join (a:=32) (n:=32) (m:=16) (z:=(-8616)) (w:=(-4487)) p86771x1_2 p86771x2_3
private theorem p86771x0_3 : Sum (page 86771) 0 80 (-2501) := join (a:=0) (n:=32) (m:=48) (z:=10602) (w:=(-13103)) p86771x0_1 p86771x1_3
private theorem r86771 : Mixed 86771 86772 := rect_one (certify (K:=140) (blocks:=80) (s:=(-438)) (t:=(-2501)) (by decide +kernel) s86771x0_1 p86771x0_3 (by decide +kernel))
private theorem g86771 : Mixed 86772 86783 := from_sparse (skip_interval (n:=11) (w:=0x806047e808d608018082604) (by decide +kernel))
private theorem s86783x0_1 : Sum (candidate 86783) 1 140 (-461) := checked (by decide +kernel)
private theorem p86783x0_1 : Sum (page 86783) 0 32 10596 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86783x1_2 : Sum (page 86783) 32 32 (-8572) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86783x2_3 : Sum (page 86783) 64 16 (-4502) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86783x1_3 : Sum (page 86783) 32 48 (-13074) := join (a:=32) (n:=32) (m:=16) (z:=(-8572)) (w:=(-4502)) p86783x1_2 p86783x2_3
private theorem p86783x0_3 : Sum (page 86783) 0 80 (-2478) := join (a:=0) (n:=32) (m:=48) (z:=10596) (w:=(-13074)) p86783x0_1 p86783x1_3
private theorem r86783 : Mixed 86783 86784 := rect_one (certify (K:=140) (blocks:=80) (s:=(-461)) (t:=(-2478)) (by decide +kernel) s86783x0_1 p86783x0_3 (by decide +kernel))
private theorem g86783 : Mixed 86784 86813 := from_sparse (skip_interval (n:=29) (w:=0x4018085e080380836041e8081610018083a04028080608728087604048080b00) (by decide +kernel))
private theorem s86813x0_1 : Sum (candidate 86813) 1 140 (-431) := checked (by decide +kernel)
private theorem p86813x0_1 : Sum (page 86813) 0 32 10598 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86813x1_2 : Sum (page 86813) 32 32 (-8578) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86813x2_3 : Sum (page 86813) 64 16 (-4528) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86813x1_3 : Sum (page 86813) 32 48 (-13106) := join (a:=32) (n:=32) (m:=16) (z:=(-8578)) (w:=(-4528)) p86813x1_2 p86813x2_3
private theorem p86813x0_3 : Sum (page 86813) 0 80 (-2508) := join (a:=0) (n:=32) (m:=48) (z:=10598) (w:=(-13106)) p86813x0_1 p86813x1_3
private theorem r86813 : Mixed 86813 86814 := rect_one (certify (K:=140) (blocks:=80) (s:=(-431)) (t:=(-2508)) (by decide +kernel) s86813x0_1 p86813x0_3 (by decide +kernel))
private theorem g86813 : Mixed 86814 86837 := from_sparse (skip_interval (n:=23) (w:=0x100602238403e02018101a020c8201202038102202018800a02) (by decide +kernel))
private theorem s86837x0_1 : Sum (candidate 86837) 1 140 (-476) := checked (by decide +kernel)
private theorem p86837x0_1 : Sum (page 86837) 0 32 10583 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86837x1_2 : Sum (page 86837) 32 32 (-8530) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86837x2_3 : Sum (page 86837) 64 16 (-4516) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86837x1_3 : Sum (page 86837) 32 48 (-13046) := join (a:=32) (n:=32) (m:=16) (z:=(-8530)) (w:=(-4516)) p86837x1_2 p86837x2_3
private theorem p86837x0_3 : Sum (page 86837) 0 80 (-2463) := join (a:=0) (n:=32) (m:=48) (z:=10583) (w:=(-13046)) p86837x0_1 p86837x1_3
private theorem r86837 : Mixed 86837 86838 := rect_one (certify (K:=140) (blocks:=80) (s:=(-476)) (t:=(-2463)) (by decide +kernel) s86837x0_1 p86837x0_3 (by decide +kernel))
private theorem g86837 : Mixed 86838 86843 := from_sparse (skip_interval (n:=5) (w:=0x2048204a02) (by decide +kernel))
private theorem s86843x0_1 : Sum (candidate 86843) 1 140 (-491) := checked (by decide +kernel)
private theorem p86843x0_1 : Sum (page 86843) 0 32 10601 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86843x1_2 : Sum (page 86843) 32 32 (-8540) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86843x2_3 : Sum (page 86843) 64 16 (-4509) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86843x1_3 : Sum (page 86843) 32 48 (-13049) := join (a:=32) (n:=32) (m:=16) (z:=(-8540)) (w:=(-4509)) p86843x1_2 p86843x2_3
private theorem p86843x0_3 : Sum (page 86843) 0 80 (-2448) := join (a:=0) (n:=32) (m:=48) (z:=10601) (w:=(-13049)) p86843x0_1 p86843x1_3
private theorem r86843 : Mixed 86843 86844 := rect_one (certify (K:=140) (blocks:=80) (s:=(-491)) (t:=(-2448)) (by decide +kernel) s86843x0_1 p86843x0_3 (by decide +kernel))
private theorem g86843 : Mixed 86844 86851 := from_sparse (skip_interval (n:=7) (w:=0x80e40018080a04) (by decide +kernel))
private theorem s86851x0_1 : Sum (candidate 86851) 1 140 (-486) := checked (by decide +kernel)
private theorem p86851x0_1 : Sum (page 86851) 0 32 10575 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86851x1_2 : Sum (page 86851) 32 32 (-8520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86851x2_3 : Sum (page 86851) 64 16 (-4508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86851x1_3 : Sum (page 86851) 32 48 (-13028) := join (a:=32) (n:=32) (m:=16) (z:=(-8520)) (w:=(-4508)) p86851x1_2 p86851x2_3
private theorem p86851x0_3 : Sum (page 86851) 0 80 (-2453) := join (a:=0) (n:=32) (m:=48) (z:=10575) (w:=(-13028)) p86851x0_1 p86851x1_3
private theorem r86851 : Mixed 86851 86852 := rect_one (certify (K:=140) (blocks:=80) (s:=(-486)) (t:=(-2453)) (by decide +kernel) s86851x0_1 p86851x0_3 (by decide +kernel))
private theorem g86851 : Mixed 86852 86857 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s86857x0_1 : Sum (candidate 86857) 1 140 (-506) := checked (by decide +kernel)
private theorem p86857x0_1 : Sum (page 86857) 0 32 10595 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86857x1_2 : Sum (page 86857) 32 32 (-8519) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86857x2_3 : Sum (page 86857) 64 16 (-4509) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p86857x1_3 : Sum (page 86857) 32 48 (-13028) := join (a:=32) (n:=32) (m:=16) (z:=(-8519)) (w:=(-4509)) p86857x1_2 p86857x2_3
private theorem p86857x0_3 : Sum (page 86857) 0 80 (-2433) := join (a:=0) (n:=32) (m:=48) (z:=10595) (w:=(-13028)) p86857x0_1 p86857x1_3
private theorem r86857 : Mixed 86857 86858 := rect_one (certify (K:=140) (blocks:=80) (s:=(-506)) (t:=(-2433)) (by decide +kernel) s86857x0_1 p86857x0_3 (by decide +kernel))
private theorem g86857 : Mixed 86858 86861 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem h0_1 : Mixed 86297 86298 := r86297
private theorem h1_2 : Mixed 86298 86311 := g86297
private theorem h2_3 : Mixed 86311 86312 := r86311
private theorem h1_3 : Mixed 86298 86312 := mixed_join (b:=86311) h1_2 h2_3
private theorem h0_3 : Mixed 86297 86312 := mixed_join (b:=86298) h0_1 h1_3
private theorem h3_4 : Mixed 86312 86323 := g86311
private theorem h4_5 : Mixed 86323 86324 := r86323
private theorem h5_6 : Mixed 86324 86341 := g86323
private theorem h4_6 : Mixed 86323 86341 := mixed_join (b:=86324) h4_5 h5_6
private theorem h3_6 : Mixed 86312 86341 := mixed_join (b:=86323) h3_4 h4_6
private theorem h0_6 : Mixed 86297 86341 := mixed_join (b:=86312) h0_3 h3_6
private theorem h6_7 : Mixed 86341 86342 := r86341
private theorem h7_8 : Mixed 86342 86351 := g86341
private theorem h8_9 : Mixed 86351 86352 := r86351
private theorem h7_9 : Mixed 86342 86352 := mixed_join (b:=86351) h7_8 h8_9
private theorem h6_9 : Mixed 86341 86352 := mixed_join (b:=86342) h6_7 h7_9
private theorem h9_10 : Mixed 86352 86353 := g86351
private theorem h10_11 : Mixed 86353 86354 := r86353
private theorem h11_12 : Mixed 86354 86357 := g86353
private theorem h10_12 : Mixed 86353 86357 := mixed_join (b:=86354) h10_11 h11_12
private theorem h9_12 : Mixed 86352 86357 := mixed_join (b:=86353) h9_10 h10_12
private theorem h6_12 : Mixed 86341 86357 := mixed_join (b:=86352) h6_9 h9_12
private theorem h0_12 : Mixed 86297 86357 := mixed_join (b:=86341) h0_6 h6_12
private theorem h12_13 : Mixed 86357 86358 := r86357
private theorem h13_14 : Mixed 86358 86369 := g86357
private theorem h14_15 : Mixed 86369 86370 := r86369
private theorem h13_15 : Mixed 86358 86370 := mixed_join (b:=86369) h13_14 h14_15
private theorem h12_15 : Mixed 86357 86370 := mixed_join (b:=86358) h12_13 h13_15
private theorem h15_16 : Mixed 86370 86371 := g86369
private theorem h16_17 : Mixed 86371 86372 := r86371
private theorem h17_18 : Mixed 86372 86381 := g86371
private theorem h16_18 : Mixed 86371 86381 := mixed_join (b:=86372) h16_17 h17_18
private theorem h15_18 : Mixed 86370 86381 := mixed_join (b:=86371) h15_16 h16_18
private theorem h12_18 : Mixed 86357 86381 := mixed_join (b:=86370) h12_15 h15_18
private theorem h18_19 : Mixed 86381 86382 := r86381
private theorem h19_20 : Mixed 86382 86389 := g86381
private theorem h20_21 : Mixed 86389 86390 := r86389
private theorem h19_21 : Mixed 86382 86390 := mixed_join (b:=86389) h19_20 h20_21
private theorem h18_21 : Mixed 86381 86390 := mixed_join (b:=86382) h18_19 h19_21
private theorem h21_22 : Mixed 86390 86399 := g86389
private theorem h22_23 : Mixed 86399 86400 := r86399
private theorem h23_24 : Mixed 86400 86413 := g86399
private theorem h22_24 : Mixed 86399 86413 := mixed_join (b:=86400) h22_23 h23_24
private theorem h21_24 : Mixed 86390 86413 := mixed_join (b:=86399) h21_22 h22_24
private theorem h18_24 : Mixed 86381 86413 := mixed_join (b:=86390) h18_21 h21_24
private theorem h12_24 : Mixed 86357 86413 := mixed_join (b:=86381) h12_18 h18_24
private theorem h0_24 : Mixed 86297 86413 := mixed_join (b:=86357) h0_12 h12_24
private theorem h24_25 : Mixed 86413 86414 := r86413
private theorem h25_26 : Mixed 86414 86423 := g86413
private theorem h26_27 : Mixed 86423 86424 := r86423
private theorem h25_27 : Mixed 86414 86424 := mixed_join (b:=86423) h25_26 h26_27
private theorem h24_27 : Mixed 86413 86424 := mixed_join (b:=86414) h24_25 h25_27
private theorem h27_28 : Mixed 86424 86441 := g86423
private theorem h28_29 : Mixed 86441 86442 := r86441
private theorem h29_30 : Mixed 86442 86453 := g86441
private theorem h28_30 : Mixed 86441 86453 := mixed_join (b:=86442) h28_29 h29_30
private theorem h27_30 : Mixed 86424 86453 := mixed_join (b:=86441) h27_28 h28_30
private theorem h24_30 : Mixed 86413 86453 := mixed_join (b:=86424) h24_27 h27_30
private theorem h30_31 : Mixed 86453 86454 := r86453
private theorem h31_32 : Mixed 86454 86461 := g86453
private theorem h32_33 : Mixed 86461 86462 := r86461
private theorem h31_33 : Mixed 86454 86462 := mixed_join (b:=86461) h31_32 h32_33
private theorem h30_33 : Mixed 86453 86462 := mixed_join (b:=86454) h30_31 h31_33
private theorem h33_34 : Mixed 86462 86467 := g86461
private theorem h34_35 : Mixed 86467 86468 := r86467
private theorem h35_36 : Mixed 86468 86477 := g86467
private theorem h34_36 : Mixed 86467 86477 := mixed_join (b:=86468) h34_35 h35_36
private theorem h33_36 : Mixed 86462 86477 := mixed_join (b:=86467) h33_34 h34_36
private theorem h30_36 : Mixed 86453 86477 := mixed_join (b:=86462) h30_33 h33_36
private theorem h24_36 : Mixed 86413 86477 := mixed_join (b:=86453) h24_30 h30_36
private theorem h36_37 : Mixed 86477 86478 := r86477
private theorem h37_38 : Mixed 86478 86491 := g86477
private theorem h38_39 : Mixed 86491 86492 := r86491
private theorem h37_39 : Mixed 86478 86492 := mixed_join (b:=86491) h37_38 h38_39
private theorem h36_39 : Mixed 86477 86492 := mixed_join (b:=86478) h36_37 h37_39
private theorem h39_40 : Mixed 86492 86501 := g86491
private theorem h40_41 : Mixed 86501 86502 := r86501
private theorem h41_42 : Mixed 86502 86509 := g86501
private theorem h40_42 : Mixed 86501 86509 := mixed_join (b:=86502) h40_41 h41_42
private theorem h39_42 : Mixed 86492 86509 := mixed_join (b:=86501) h39_40 h40_42
private theorem h36_42 : Mixed 86477 86509 := mixed_join (b:=86492) h36_39 h39_42
private theorem h42_43 : Mixed 86509 86510 := r86509
private theorem h43_44 : Mixed 86510 86531 := g86509
private theorem h44_45 : Mixed 86531 86532 := r86531
private theorem h43_45 : Mixed 86510 86532 := mixed_join (b:=86531) h43_44 h44_45
private theorem h42_45 : Mixed 86509 86532 := mixed_join (b:=86510) h42_43 h43_45
private theorem h45_46 : Mixed 86532 86533 := g86531
private theorem h46_47 : Mixed 86533 86534 := r86533
private theorem h47_48 : Mixed 86534 86539 := g86533
private theorem h46_48 : Mixed 86533 86539 := mixed_join (b:=86534) h46_47 h47_48
private theorem h45_48 : Mixed 86532 86539 := mixed_join (b:=86533) h45_46 h46_48
private theorem h42_48 : Mixed 86509 86539 := mixed_join (b:=86532) h42_45 h45_48
private theorem h36_48 : Mixed 86477 86539 := mixed_join (b:=86509) h36_42 h42_48
private theorem h24_48 : Mixed 86413 86539 := mixed_join (b:=86477) h24_36 h36_48
private theorem h0_48 : Mixed 86297 86539 := mixed_join (b:=86413) h0_24 h24_48
private theorem h48_49 : Mixed 86539 86540 := r86539
private theorem h49_50 : Mixed 86540 86561 := g86539
private theorem h50_51 : Mixed 86561 86562 := r86561
private theorem h49_51 : Mixed 86540 86562 := mixed_join (b:=86561) h49_50 h50_51
private theorem h48_51 : Mixed 86539 86562 := mixed_join (b:=86540) h48_49 h49_51
private theorem h51_52 : Mixed 86562 86573 := g86561
private theorem h52_53 : Mixed 86573 86574 := r86573
private theorem h53_54 : Mixed 86574 86579 := g86573
private theorem h52_54 : Mixed 86573 86579 := mixed_join (b:=86574) h52_53 h53_54
private theorem h51_54 : Mixed 86562 86579 := mixed_join (b:=86573) h51_52 h52_54
private theorem h48_54 : Mixed 86539 86579 := mixed_join (b:=86562) h48_51 h51_54
private theorem h54_55 : Mixed 86579 86580 := r86579
private theorem h55_56 : Mixed 86580 86587 := g86579
private theorem h56_57 : Mixed 86587 86588 := r86587
private theorem h55_57 : Mixed 86580 86588 := mixed_join (b:=86587) h55_56 h56_57
private theorem h54_57 : Mixed 86579 86588 := mixed_join (b:=86580) h54_55 h55_57
private theorem h57_58 : Mixed 86588 86599 := g86587
private theorem h58_59 : Mixed 86599 86600 := r86599
private theorem h59_60 : Mixed 86600 86627 := g86599
private theorem h58_60 : Mixed 86599 86627 := mixed_join (b:=86600) h58_59 h59_60
private theorem h57_60 : Mixed 86588 86627 := mixed_join (b:=86599) h57_58 h58_60
private theorem h54_60 : Mixed 86579 86627 := mixed_join (b:=86588) h54_57 h57_60
private theorem h48_60 : Mixed 86539 86627 := mixed_join (b:=86579) h48_54 h54_60
private theorem h60_61 : Mixed 86627 86628 := r86627
private theorem h61_62 : Mixed 86628 86629 := g86627
private theorem h62_63 : Mixed 86629 86630 := r86629
private theorem h61_63 : Mixed 86628 86630 := mixed_join (b:=86629) h61_62 h62_63
private theorem h60_63 : Mixed 86627 86630 := mixed_join (b:=86628) h60_61 h61_63
private theorem h63_64 : Mixed 86630 86677 := g86629
private theorem h64_65 : Mixed 86677 86678 := r86677
private theorem h65_66 : Mixed 86678 86689 := g86677
private theorem h64_66 : Mixed 86677 86689 := mixed_join (b:=86678) h64_65 h65_66
private theorem h63_66 : Mixed 86630 86689 := mixed_join (b:=86677) h63_64 h64_66
private theorem h60_66 : Mixed 86627 86689 := mixed_join (b:=86630) h60_63 h63_66
private theorem h66_67 : Mixed 86689 86690 := r86689
private theorem h67_68 : Mixed 86690 86693 := g86689
private theorem h68_69 : Mixed 86693 86694 := r86693
private theorem h67_69 : Mixed 86690 86694 := mixed_join (b:=86693) h67_68 h68_69
private theorem h66_69 : Mixed 86689 86694 := mixed_join (b:=86690) h66_67 h67_69
private theorem h69_70 : Mixed 86694 86711 := g86693
private theorem h70_71 : Mixed 86711 86712 := r86711
private theorem h71_72 : Mixed 86712 86719 := g86711
private theorem h70_72 : Mixed 86711 86719 := mixed_join (b:=86712) h70_71 h71_72
private theorem h69_72 : Mixed 86694 86719 := mixed_join (b:=86711) h69_70 h70_72
private theorem h66_72 : Mixed 86689 86719 := mixed_join (b:=86694) h66_69 h69_72
private theorem h60_72 : Mixed 86627 86719 := mixed_join (b:=86689) h60_66 h66_72
private theorem h48_72 : Mixed 86539 86719 := mixed_join (b:=86627) h48_60 h60_72
private theorem h72_73 : Mixed 86719 86720 := r86719
private theorem h73_74 : Mixed 86720 86729 := g86719
private theorem h74_75 : Mixed 86729 86730 := r86729
private theorem h73_75 : Mixed 86720 86730 := mixed_join (b:=86729) h73_74 h74_75
private theorem h72_75 : Mixed 86719 86730 := mixed_join (b:=86720) h72_73 h73_75
private theorem h75_76 : Mixed 86730 86743 := g86729
private theorem h76_77 : Mixed 86743 86744 := r86743
private theorem h77_78 : Mixed 86744 86753 := g86743
private theorem h76_78 : Mixed 86743 86753 := mixed_join (b:=86744) h76_77 h77_78
private theorem h75_78 : Mixed 86730 86753 := mixed_join (b:=86743) h75_76 h76_78
private theorem h72_78 : Mixed 86719 86753 := mixed_join (b:=86730) h72_75 h75_78
private theorem h78_79 : Mixed 86753 86754 := r86753
private theorem h79_80 : Mixed 86754 86767 := g86753
private theorem h80_81 : Mixed 86767 86768 := r86767
private theorem h79_81 : Mixed 86754 86768 := mixed_join (b:=86767) h79_80 h80_81
private theorem h78_81 : Mixed 86753 86768 := mixed_join (b:=86754) h78_79 h79_81
private theorem h81_82 : Mixed 86768 86771 := g86767
private theorem h82_83 : Mixed 86771 86772 := r86771
private theorem h83_84 : Mixed 86772 86783 := g86771
private theorem h82_84 : Mixed 86771 86783 := mixed_join (b:=86772) h82_83 h83_84
private theorem h81_84 : Mixed 86768 86783 := mixed_join (b:=86771) h81_82 h82_84
private theorem h78_84 : Mixed 86753 86783 := mixed_join (b:=86768) h78_81 h81_84
private theorem h72_84 : Mixed 86719 86783 := mixed_join (b:=86753) h72_78 h78_84
private theorem h84_85 : Mixed 86783 86784 := r86783
private theorem h85_86 : Mixed 86784 86813 := g86783
private theorem h86_87 : Mixed 86813 86814 := r86813
private theorem h85_87 : Mixed 86784 86814 := mixed_join (b:=86813) h85_86 h86_87
private theorem h84_87 : Mixed 86783 86814 := mixed_join (b:=86784) h84_85 h85_87
private theorem h87_88 : Mixed 86814 86837 := g86813
private theorem h88_89 : Mixed 86837 86838 := r86837
private theorem h89_90 : Mixed 86838 86843 := g86837
private theorem h88_90 : Mixed 86837 86843 := mixed_join (b:=86838) h88_89 h89_90
private theorem h87_90 : Mixed 86814 86843 := mixed_join (b:=86837) h87_88 h88_90
private theorem h84_90 : Mixed 86783 86843 := mixed_join (b:=86814) h84_87 h87_90
private theorem h90_91 : Mixed 86843 86844 := r86843
private theorem h91_92 : Mixed 86844 86851 := g86843
private theorem h92_93 : Mixed 86851 86852 := r86851
private theorem h91_93 : Mixed 86844 86852 := mixed_join (b:=86851) h91_92 h92_93
private theorem h90_93 : Mixed 86843 86852 := mixed_join (b:=86844) h90_91 h91_93
private theorem h93_94 : Mixed 86852 86857 := g86851
private theorem h94_95 : Mixed 86857 86858 := r86857
private theorem h95_96 : Mixed 86858 86861 := g86857
private theorem h94_96 : Mixed 86857 86861 := mixed_join (b:=86858) h94_95 h95_96
private theorem h93_96 : Mixed 86852 86861 := mixed_join (b:=86857) h93_94 h94_96
private theorem h90_96 : Mixed 86843 86861 := mixed_join (b:=86852) h90_93 h93_96
private theorem h84_96 : Mixed 86783 86861 := mixed_join (b:=86843) h84_90 h90_96
private theorem h72_96 : Mixed 86719 86861 := mixed_join (b:=86783) h72_84 h84_96
private theorem h48_96 : Mixed 86539 86861 := mixed_join (b:=86719) h48_72 h72_96
private theorem h0_96 : Mixed 86297 86861 := mixed_join (b:=86539) h0_48 h48_96
public theorem rows : Mixed 86297 86861 := h0_96
end ButheNumeric.Rect.RectGroup177
