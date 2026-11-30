module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup125
private theorem s58391x0_1 : Sum (candidate 58391) 1 172 84 := checked (by decide +kernel)
private theorem p58391x0_1 : Sum (page 58391) 0 32 15756 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58391x1_2 : Sum (page 58391) 32 32 (-12751) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58391x0_2 : Sum (page 58391) 0 64 3005 := join (a:=0) (n:=32) (m:=32) (z:=15756) (w:=(-12751)) p58391x0_1 p58391x1_2
private theorem p58391x2_3 : Sum (page 58391) 64 32 (-16185) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58391x3_4 : Sum (page 58391) 96 1 1573 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58391x2_4 : Sum (page 58391) 64 33 (-14612) := join (a:=64) (n:=32) (m:=1) (z:=(-16185)) (w:=1573) p58391x2_3 p58391x3_4
private theorem p58391x0_4 : Sum (page 58391) 0 97 (-11607) := join (a:=0) (n:=64) (m:=33) (z:=3005) (w:=(-14612)) p58391x0_2 p58391x2_4
private theorem r58391 : Mixed 58391 58392 := rect_one (certify (K:=172) (blocks:=97) (s:=84) (t:=(-11607)) (by decide +kernel) s58391x0_1 p58391x0_4 (by decide +kernel))
private theorem g58391 : Mixed 58392 58393 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s58393x0_1 : Sum (candidate 58393) 1 172 64 := checked (by decide +kernel)
private theorem p58393x0_1 : Sum (page 58393) 0 32 15784 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58393x1_2 : Sum (page 58393) 32 32 (-12756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58393x0_2 : Sum (page 58393) 0 64 3028 := join (a:=0) (n:=32) (m:=32) (z:=15784) (w:=(-12756)) p58393x0_1 p58393x1_2
private theorem p58393x2_3 : Sum (page 58393) 64 32 (-16189) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58393x3_4 : Sum (page 58393) 96 1 1574 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58393x2_4 : Sum (page 58393) 64 33 (-14615) := join (a:=64) (n:=32) (m:=1) (z:=(-16189)) (w:=1574) p58393x2_3 p58393x3_4
private theorem p58393x0_4 : Sum (page 58393) 0 97 (-11587) := join (a:=0) (n:=64) (m:=33) (z:=3028) (w:=(-14615)) p58393x0_2 p58393x2_4
private theorem r58393 : Mixed 58393 58394 := rect_one (certify (K:=172) (blocks:=97) (s:=64) (t:=(-11587)) (by decide +kernel) s58393x0_1 p58393x0_4 (by decide +kernel))
private theorem g58393 : Mixed 58394 58403 := from_sparse (skip_interval (n:=9) (w:=0x22888016020b8100602) (by decide +kernel))
private theorem s58403x0_1 : Sum (candidate 58403) 1 172 19 := checked (by decide +kernel)
private theorem p58403x0_1 : Sum (page 58403) 0 32 15823 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58403x1_2 : Sum (page 58403) 32 32 (-12750) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58403x0_2 : Sum (page 58403) 0 64 3073 := join (a:=0) (n:=32) (m:=32) (z:=15823) (w:=(-12750)) p58403x0_1 p58403x1_2
private theorem p58403x2_3 : Sum (page 58403) 64 32 (-16189) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58403x3_4 : Sum (page 58403) 96 1 1574 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58403x2_4 : Sum (page 58403) 64 33 (-14615) := join (a:=64) (n:=32) (m:=1) (z:=(-16189)) (w:=1574) p58403x2_3 p58403x3_4
private theorem p58403x0_4 : Sum (page 58403) 0 97 (-11542) := join (a:=0) (n:=64) (m:=33) (z:=3073) (w:=(-14615)) p58403x0_2 p58403x2_4
private theorem r58403 : Mixed 58403 58404 := rect_one (certify (K:=172) (blocks:=97) (s:=19) (t:=(-11542)) (by decide +kernel) s58403x0_1 p58403x0_4 (by decide +kernel))
private theorem g58403 : Mixed 58404 58411 := from_sparse (skip_interval (n:=7) (w:=0x81a08018080a04) (by decide +kernel))
private theorem s58411x0_1 : Sum (candidate 58411) 1 172 0 := checked (by decide +kernel)
private theorem p58411x0_1 : Sum (page 58411) 0 32 15824 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58411x1_2 : Sum (page 58411) 32 32 (-12706) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58411x0_2 : Sum (page 58411) 0 64 3118 := join (a:=0) (n:=32) (m:=32) (z:=15824) (w:=(-12706)) p58411x0_1 p58411x1_2
private theorem p58411x2_3 : Sum (page 58411) 64 32 (-16209) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58411x3_4 : Sum (page 58411) 96 1 1568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58411x2_4 : Sum (page 58411) 64 33 (-14641) := join (a:=64) (n:=32) (m:=1) (z:=(-16209)) (w:=1568) p58411x2_3 p58411x3_4
private theorem p58411x0_4 : Sum (page 58411) 0 97 (-11523) := join (a:=0) (n:=64) (m:=33) (z:=3118) (w:=(-14641)) p58411x0_2 p58411x2_4
private theorem r58411 : Mixed 58411 58412 := rect_one (certify (K:=172) (blocks:=97) (s:=0) (t:=(-11523)) (by decide +kernel) s58411x0_1 p58411x0_4 (by decide +kernel))
private theorem g58411 : Mixed 58412 58417 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s58417x0_1 : Sum (candidate 58417) 1 172 5 := checked (by decide +kernel)
private theorem p58417x0_1 : Sum (page 58417) 0 32 15769 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58417x1_2 : Sum (page 58417) 32 32 (-12664) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58417x0_2 : Sum (page 58417) 0 64 3105 := join (a:=0) (n:=32) (m:=32) (z:=15769) (w:=(-12664)) p58417x0_1 p58417x1_2
private theorem p58417x2_3 : Sum (page 58417) 64 32 (-16199) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58417x3_4 : Sum (page 58417) 96 1 1566 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58417x2_4 : Sum (page 58417) 64 33 (-14633) := join (a:=64) (n:=32) (m:=1) (z:=(-16199)) (w:=1566) p58417x2_3 p58417x3_4
private theorem p58417x0_4 : Sum (page 58417) 0 97 (-11528) := join (a:=0) (n:=64) (m:=33) (z:=3105) (w:=(-14633)) p58417x0_2 p58417x2_4
private theorem r58417 : Mixed 58417 58418 := rect_one (certify (K:=172) (blocks:=97) (s:=5) (t:=(-11528)) (by decide +kernel) s58417x0_1 p58417x0_4 (by decide +kernel))
private theorem g58417 : Mixed 58418 58427 := from_sparse (skip_interval (n:=9) (w:=0x2018204a02058101202) (by decide +kernel))
private theorem s58427x0_1 : Sum (candidate 58427) 1 172 25 := checked (by decide +kernel)
private theorem p58427x0_1 : Sum (page 58427) 0 32 15741 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58427x1_2 : Sum (page 58427) 32 32 (-12679) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58427x0_2 : Sum (page 58427) 0 64 3062 := join (a:=0) (n:=32) (m:=32) (z:=15741) (w:=(-12679)) p58427x0_1 p58427x1_2
private theorem p58427x2_3 : Sum (page 58427) 64 32 (-16178) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58427x3_4 : Sum (page 58427) 96 1 1568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58427x2_4 : Sum (page 58427) 64 33 (-14610) := join (a:=64) (n:=32) (m:=1) (z:=(-16178)) (w:=1568) p58427x2_3 p58427x3_4
private theorem p58427x0_4 : Sum (page 58427) 0 97 (-11548) := join (a:=0) (n:=64) (m:=33) (z:=3062) (w:=(-14610)) p58427x0_2 p58427x2_4
private theorem r58427 : Mixed 58427 58428 := rect_one (certify (K:=172) (blocks:=97) (s:=25) (t:=(-11548)) (by decide +kernel) s58427x0_1 p58427x0_4 (by decide +kernel))
private theorem g58427 : Mixed 58428 58439 := from_sparse (skip_interval (n:=11) (w:=0x81204028088e40018080e04) (by decide +kernel))
private theorem s58439x0_1 : Sum (candidate 58439) 1 172 28 := checked (by decide +kernel)
private theorem p58439x0_1 : Sum (page 58439) 0 32 15731 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58439x1_2 : Sum (page 58439) 32 32 (-12685) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58439x0_2 : Sum (page 58439) 0 64 3046 := join (a:=0) (n:=32) (m:=32) (z:=15731) (w:=(-12685)) p58439x0_1 p58439x1_2
private theorem p58439x2_3 : Sum (page 58439) 64 32 (-16157) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58439x3_4 : Sum (page 58439) 96 1 1560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58439x2_4 : Sum (page 58439) 64 33 (-14597) := join (a:=64) (n:=32) (m:=1) (z:=(-16157)) (w:=1560) p58439x2_3 p58439x3_4
private theorem p58439x0_4 : Sum (page 58439) 0 97 (-11551) := join (a:=0) (n:=64) (m:=33) (z:=3046) (w:=(-14597)) p58439x0_2 p58439x2_4
private theorem r58439 : Mixed 58439 58440 := rect_one (certify (K:=172) (blocks:=97) (s:=28) (t:=(-11551)) (by decide +kernel) s58439x0_1 p58439x0_4 (by decide +kernel))
private theorem g58439 : Mixed 58440 58441 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s58441x0_1 : Sum (candidate 58441) 1 172 8 := checked (by decide +kernel)
private theorem p58441x0_1 : Sum (page 58441) 0 32 15744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58441x1_2 : Sum (page 58441) 32 32 (-12677) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58441x0_2 : Sum (page 58441) 0 64 3067 := join (a:=0) (n:=32) (m:=32) (z:=15744) (w:=(-12677)) p58441x0_1 p58441x1_2
private theorem p58441x2_3 : Sum (page 58441) 64 32 (-16157) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58441x3_4 : Sum (page 58441) 96 1 1559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58441x2_4 : Sum (page 58441) 64 33 (-14598) := join (a:=64) (n:=32) (m:=1) (z:=(-16157)) (w:=1559) p58441x2_3 p58441x3_4
private theorem p58441x0_4 : Sum (page 58441) 0 97 (-11531) := join (a:=0) (n:=64) (m:=33) (z:=3067) (w:=(-14598)) p58441x0_2 p58441x2_4
private theorem r58441 : Mixed 58441 58442 := rect_one (certify (K:=172) (blocks:=97) (s:=8) (t:=(-11531)) (by decide +kernel) s58441x0_1 p58441x0_4 (by decide +kernel))
private theorem g58441 : Mixed 58442 58451 := from_sparse (skip_interval (n:=9) (w:=0x201841a602028100602) (by decide +kernel))
private theorem s58451x0_1 : Sum (candidate 58451) 1 172 17 := checked (by decide +kernel)
private theorem p58451x0_1 : Sum (page 58451) 0 32 15691 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58451x1_2 : Sum (page 58451) 32 32 (-12658) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58451x0_2 : Sum (page 58451) 0 64 3033 := join (a:=0) (n:=32) (m:=32) (z:=15691) (w:=(-12658)) p58451x0_1 p58451x1_2
private theorem p58451x2_3 : Sum (page 58451) 64 32 (-16138) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58451x3_4 : Sum (page 58451) 96 1 1565 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58451x2_4 : Sum (page 58451) 64 33 (-14573) := join (a:=64) (n:=32) (m:=1) (z:=(-16138)) (w:=1565) p58451x2_3 p58451x3_4
private theorem p58451x0_4 : Sum (page 58451) 0 97 (-11540) := join (a:=0) (n:=64) (m:=33) (z:=3033) (w:=(-14573)) p58451x0_2 p58451x2_4
private theorem r58451 : Mixed 58451 58452 := rect_one (certify (K:=172) (blocks:=97) (s:=17) (t:=(-11540)) (by decide +kernel) s58451x0_1 p58451x0_4 (by decide +kernel))
private theorem g58451 : Mixed 58452 58453 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s58453x0_1 : Sum (candidate 58453) 1 172 43 := checked (by decide +kernel)
private theorem p58453x0_1 : Sum (page 58453) 0 32 15675 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58453x1_2 : Sum (page 58453) 32 32 (-12650) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58453x0_2 : Sum (page 58453) 0 64 3025 := join (a:=0) (n:=32) (m:=32) (z:=15675) (w:=(-12650)) p58453x0_1 p58453x1_2
private theorem p58453x2_3 : Sum (page 58453) 64 32 (-16156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58453x3_4 : Sum (page 58453) 96 1 1565 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58453x2_4 : Sum (page 58453) 64 33 (-14591) := join (a:=64) (n:=32) (m:=1) (z:=(-16156)) (w:=1565) p58453x2_3 p58453x3_4
private theorem p58453x0_4 : Sum (page 58453) 0 97 (-11566) := join (a:=0) (n:=64) (m:=33) (z:=3025) (w:=(-14591)) p58453x0_2 p58453x2_4
private theorem r58453 : Mixed 58453 58454 := rect_one (certify (K:=172) (blocks:=97) (s:=43) (t:=(-11566)) (by decide +kernel) s58453x0_1 p58453x0_4 (by decide +kernel))
private theorem g58453 : Mixed 58454 58477 := from_sparse (skip_interval (n:=23) (w:=0x103202048200e021d8100602028802202018106a02188203602) (by decide +kernel))
private theorem s58477x0_1 : Sum (candidate 58477) 1 172 2 := checked (by decide +kernel)
private theorem p58477x0_1 : Sum (page 58477) 0 32 15793 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58477x1_2 : Sum (page 58477) 32 32 (-12678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58477x0_2 : Sum (page 58477) 0 64 3115 := join (a:=0) (n:=32) (m:=32) (z:=15793) (w:=(-12678)) p58477x0_1 p58477x1_2
private theorem p58477x2_3 : Sum (page 58477) 64 32 (-16208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58477x3_4 : Sum (page 58477) 96 1 1568 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58477x2_4 : Sum (page 58477) 64 33 (-14640) := join (a:=64) (n:=32) (m:=1) (z:=(-16208)) (w:=1568) p58477x2_3 p58477x3_4
private theorem p58477x0_4 : Sum (page 58477) 0 97 (-11525) := join (a:=0) (n:=64) (m:=33) (z:=3115) (w:=(-14640)) p58477x0_2 p58477x2_4
private theorem r58477 : Mixed 58477 58478 := rect_one (certify (K:=172) (blocks:=97) (s:=2) (t:=(-11525)) (by decide +kernel) s58477x0_1 p58477x0_4 (by decide +kernel))
private theorem g58477 : Mixed 58478 58481 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s58481x0_1 : Sum (candidate 58481) 1 172 7 := checked (by decide +kernel)
private theorem p58481x0_1 : Sum (page 58481) 0 32 15822 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58481x1_2 : Sum (page 58481) 32 32 (-12692) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58481x0_2 : Sum (page 58481) 0 64 3130 := join (a:=0) (n:=32) (m:=32) (z:=15822) (w:=(-12692)) p58481x0_1 p58481x1_2
private theorem p58481x2_3 : Sum (page 58481) 64 32 (-16230) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58481x3_4 : Sum (page 58481) 96 1 1570 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58481x2_4 : Sum (page 58481) 64 33 (-14660) := join (a:=64) (n:=32) (m:=1) (z:=(-16230)) (w:=1570) p58481x2_3 p58481x3_4
private theorem p58481x0_4 : Sum (page 58481) 0 97 (-11530) := join (a:=0) (n:=64) (m:=33) (z:=3130) (w:=(-14660)) p58481x0_2 p58481x2_4
private theorem r58481 : Mixed 58481 58482 := rect_one (certify (K:=172) (blocks:=97) (s:=7) (t:=(-11530)) (by decide +kernel) s58481x0_1 p58481x0_4 (by decide +kernel))
private theorem g58481 : Mixed 58482 58511 := from_sparse (skip_interval (n:=29) (w:=0x20d8105202028200602098100e0201a000a020e81012020b820160201811d202) (by decide +kernel))
private theorem s58511x0_1 : Sum (candidate 58511) 1 172 63 := checked (by decide +kernel)
private theorem p58511x0_1 : Sum (page 58511) 0 32 15698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58511x1_2 : Sum (page 58511) 32 32 (-12695) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58511x0_2 : Sum (page 58511) 0 64 3003 := join (a:=0) (n:=32) (m:=32) (z:=15698) (w:=(-12695)) p58511x0_1 p58511x1_2
private theorem p58511x2_3 : Sum (page 58511) 64 32 (-16154) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58511x3_4 : Sum (page 58511) 96 1 1565 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58511x2_4 : Sum (page 58511) 64 33 (-14589) := join (a:=64) (n:=32) (m:=1) (z:=(-16154)) (w:=1565) p58511x2_3 p58511x3_4
private theorem p58511x0_4 : Sum (page 58511) 0 97 (-11586) := join (a:=0) (n:=64) (m:=33) (z:=3003) (w:=(-14589)) p58511x0_2 p58511x2_4
private theorem r58511 : Mixed 58511 58512 := rect_one (certify (K:=172) (blocks:=97) (s:=63) (t:=(-11586)) (by decide +kernel) s58511x0_1 p58511x0_4 (by decide +kernel))
private theorem g58511 : Mixed 58512 58537 := from_sparse (skip_interval (n:=25) (w:=0x802808060405808d620048083204158080608458094604018080e10) (by decide +kernel))
private theorem s58537x0_1 : Sum (candidate 58537) 1 171 123 := checked (by decide +kernel)
private theorem p58537x0_1 : Sum (page 58537) 0 32 15745 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58537x1_2 : Sum (page 58537) 32 32 (-12736) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58537x0_2 : Sum (page 58537) 0 64 3009 := join (a:=0) (n:=32) (m:=32) (z:=15745) (w:=(-12736)) p58537x0_1 p58537x1_2
private theorem p58537x2_3 : Sum (page 58537) 64 32 (-16148) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58537x3_4 : Sum (page 58537) 96 1 1560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58537x2_4 : Sum (page 58537) 64 33 (-14588) := join (a:=64) (n:=32) (m:=1) (z:=(-16148)) (w:=1560) p58537x2_3 p58537x3_4
private theorem p58537x0_4 : Sum (page 58537) 0 97 (-11579) := join (a:=0) (n:=64) (m:=33) (z:=3009) (w:=(-14588)) p58537x0_2 p58537x2_4
private theorem r58537 : Mixed 58537 58538 := rect_one (certify (K:=171) (blocks:=97) (s:=123) (t:=(-11579)) (by decide +kernel) s58537x0_1 p58537x0_4 (by decide +kernel))
private theorem g58537 : Mixed 58538 58543 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s58543x0_1 : Sum (candidate 58543) 1 171 115 := checked (by decide +kernel)
private theorem p58543x0_1 : Sum (page 58543) 0 32 15734 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58543x1_2 : Sum (page 58543) 32 32 (-12722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58543x0_2 : Sum (page 58543) 0 64 3012 := join (a:=0) (n:=32) (m:=32) (z:=15734) (w:=(-12722)) p58543x0_1 p58543x1_2
private theorem p58543x2_3 : Sum (page 58543) 64 32 (-16137) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58543x3_4 : Sum (page 58543) 96 1 1554 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58543x2_4 : Sum (page 58543) 64 33 (-14583) := join (a:=64) (n:=32) (m:=1) (z:=(-16137)) (w:=1554) p58543x2_3 p58543x3_4
private theorem p58543x0_4 : Sum (page 58543) 0 97 (-11571) := join (a:=0) (n:=64) (m:=33) (z:=3012) (w:=(-14583)) p58543x0_2 p58543x2_4
private theorem r58543 : Mixed 58543 58544 := rect_one (certify (K:=171) (blocks:=97) (s:=115) (t:=(-11571)) (by decide +kernel) s58543x0_1 p58543x0_4 (by decide +kernel))
private theorem g58543 : Mixed 58544 58549 := from_sparse (skip_interval (n:=5) (w:=0x43f8081210) (by decide +kernel))
private theorem s58549x0_1 : Sum (candidate 58549) 1 171 104 := checked (by decide +kernel)
private theorem p58549x0_1 : Sum (page 58549) 0 32 15740 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58549x1_2 : Sum (page 58549) 32 32 (-12699) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58549x0_2 : Sum (page 58549) 0 64 3041 := join (a:=0) (n:=32) (m:=32) (z:=15740) (w:=(-12699)) p58549x0_1 p58549x1_2
private theorem p58549x2_3 : Sum (page 58549) 64 32 (-16153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58549x3_4 : Sum (page 58549) 96 1 1552 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58549x2_4 : Sum (page 58549) 64 33 (-14601) := join (a:=64) (n:=32) (m:=1) (z:=(-16153)) (w:=1552) p58549x2_3 p58549x3_4
private theorem p58549x0_4 : Sum (page 58549) 0 97 (-11560) := join (a:=0) (n:=64) (m:=33) (z:=3041) (w:=(-14601)) p58549x0_2 p58549x2_4
private theorem r58549 : Mixed 58549 58550 := rect_one (certify (K:=171) (blocks:=97) (s:=104) (t:=(-11560)) (by decide +kernel) s58549x0_1 p58549x0_4 (by decide +kernel))
private theorem g58549 : Mixed 58550 58567 := from_sparse (skip_interval (n:=17) (w:=0x202811e2024e9003e02018100a02058200602) (by decide +kernel))
private theorem s58567x0_1 : Sum (candidate 58567) 1 171 35 := checked (by decide +kernel)
private theorem p58567x0_1 : Sum (page 58567) 0 32 15705 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58567x1_2 : Sum (page 58567) 32 32 (-12665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58567x0_2 : Sum (page 58567) 0 64 3040 := join (a:=0) (n:=32) (m:=32) (z:=15705) (w:=(-12665)) p58567x0_1 p58567x1_2
private theorem p58567x2_3 : Sum (page 58567) 64 32 (-16095) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58567x3_4 : Sum (page 58567) 96 1 1564 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58567x2_4 : Sum (page 58567) 64 33 (-14531) := join (a:=64) (n:=32) (m:=1) (z:=(-16095)) (w:=1564) p58567x2_3 p58567x3_4
private theorem p58567x0_4 : Sum (page 58567) 0 97 (-11491) := join (a:=0) (n:=64) (m:=33) (z:=3040) (w:=(-14531)) p58567x0_2 p58567x2_4
private theorem r58567 : Mixed 58567 58568 := rect_one (certify (K:=171) (blocks:=97) (s:=35) (t:=(-11491)) (by decide +kernel) s58567x0_1 p58567x0_4 (by decide +kernel))
private theorem g58567 : Mixed 58568 58573 := from_sparse (skip_interval (n:=5) (w:=0x4128080608) (by decide +kernel))
private theorem s58573x0_1 : Sum (candidate 58573) 1 171 21 := checked (by decide +kernel)
private theorem p58573x0_1 : Sum (page 58573) 0 32 15674 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58573x1_2 : Sum (page 58573) 32 32 (-12611) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58573x0_2 : Sum (page 58573) 0 64 3063 := join (a:=0) (n:=32) (m:=32) (z:=15674) (w:=(-12611)) p58573x0_1 p58573x1_2
private theorem p58573x2_3 : Sum (page 58573) 64 32 (-16102) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58573x3_4 : Sum (page 58573) 96 1 1562 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58573x2_4 : Sum (page 58573) 64 33 (-14540) := join (a:=64) (n:=32) (m:=1) (z:=(-16102)) (w:=1562) p58573x2_3 p58573x3_4
private theorem p58573x0_4 : Sum (page 58573) 0 97 (-11477) := join (a:=0) (n:=64) (m:=33) (z:=3063) (w:=(-14540)) p58573x0_2 p58573x2_4
private theorem r58573 : Mixed 58573 58574 := rect_one (certify (K:=171) (blocks:=97) (s:=21) (t:=(-11477)) (by decide +kernel) s58573x0_1 p58573x0_4 (by decide +kernel))
private theorem g58573 : Mixed 58574 58579 := from_sparse (skip_interval (n:=5) (w:=0x2098400602) (by decide +kernel))
private theorem s58579x0_1 : Sum (candidate 58579) 1 171 30 := checked (by decide +kernel)
private theorem p58579x0_1 : Sum (page 58579) 0 32 15701 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58579x1_2 : Sum (page 58579) 32 32 (-12655) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58579x0_2 : Sum (page 58579) 0 64 3046 := join (a:=0) (n:=32) (m:=32) (z:=15701) (w:=(-12655)) p58579x0_1 p58579x1_2
private theorem p58579x2_3 : Sum (page 58579) 64 32 (-16091) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58579x3_4 : Sum (page 58579) 96 1 1559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58579x2_4 : Sum (page 58579) 64 33 (-14532) := join (a:=64) (n:=32) (m:=1) (z:=(-16091)) (w:=1559) p58579x2_3 p58579x3_4
private theorem p58579x0_4 : Sum (page 58579) 0 97 (-11486) := join (a:=0) (n:=64) (m:=33) (z:=3046) (w:=(-14532)) p58579x0_2 p58579x2_4
private theorem r58579 : Mixed 58579 58580 := rect_one (certify (K:=171) (blocks:=97) (s:=30) (t:=(-11486)) (by decide +kernel) s58579x0_1 p58579x0_4 (by decide +kernel))
private theorem g58579 : Mixed 58580 58601 := from_sparse (skip_interval (n:=21) (w:=0x8048080e04028080620068085204018080a08038081204) (by decide +kernel))
private theorem s58601x0_1 : Sum (candidate 58601) 1 171 110 := checked (by decide +kernel)
private theorem p58601x0_1 : Sum (page 58601) 0 32 15723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58601x1_2 : Sum (page 58601) 32 32 (-12672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58601x0_2 : Sum (page 58601) 0 64 3051 := join (a:=0) (n:=32) (m:=32) (z:=15723) (w:=(-12672)) p58601x0_1 p58601x1_2
private theorem p58601x2_3 : Sum (page 58601) 64 32 (-16172) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58601x3_4 : Sum (page 58601) 96 1 1555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58601x2_4 : Sum (page 58601) 64 33 (-14617) := join (a:=64) (n:=32) (m:=1) (z:=(-16172)) (w:=1555) p58601x2_3 p58601x3_4
private theorem p58601x0_4 : Sum (page 58601) 0 97 (-11566) := join (a:=0) (n:=64) (m:=33) (z:=3051) (w:=(-14617)) p58601x0_2 p58601x2_4
private theorem r58601 : Mixed 58601 58602 := rect_one (certify (K:=171) (blocks:=97) (s:=110) (t:=(-11566)) (by decide +kernel) s58601x0_1 p58601x0_4 (by decide +kernel))
private theorem g58601 : Mixed 58602 58603 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s58603x0_1 : Sum (candidate 58603) 1 171 77 := checked (by decide +kernel)
private theorem p58603x0_1 : Sum (page 58603) 0 32 15736 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58603x1_2 : Sum (page 58603) 32 32 (-12668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58603x0_2 : Sum (page 58603) 0 64 3068 := join (a:=0) (n:=32) (m:=32) (z:=15736) (w:=(-12668)) p58603x0_1 p58603x1_2
private theorem p58603x2_3 : Sum (page 58603) 64 32 (-16156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58603x3_4 : Sum (page 58603) 96 1 1555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58603x2_4 : Sum (page 58603) 64 33 (-14601) := join (a:=64) (n:=32) (m:=1) (z:=(-16156)) (w:=1555) p58603x2_3 p58603x3_4
private theorem p58603x0_4 : Sum (page 58603) 0 97 (-11533) := join (a:=0) (n:=64) (m:=33) (z:=3068) (w:=(-14601)) p58603x0_2 p58603x2_4
private theorem r58603 : Mixed 58603 58604 := rect_one (certify (K:=171) (blocks:=97) (s:=77) (t:=(-11533)) (by decide +kernel) s58603x0_1 p58603x0_4 (by decide +kernel))
private theorem g58603 : Mixed 58604 58613 := from_sparse (skip_interval (n:=9) (w:=0x4018083a10338080604) (by decide +kernel))
private theorem s58613x0_1 : Sum (candidate 58613) 1 171 51 := checked (by decide +kernel)
private theorem p58613x0_1 : Sum (page 58613) 0 32 15760 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58613x1_2 : Sum (page 58613) 32 32 (-12648) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58613x0_2 : Sum (page 58613) 0 64 3112 := join (a:=0) (n:=32) (m:=32) (z:=15760) (w:=(-12648)) p58613x0_1 p58613x1_2
private theorem p58613x2_3 : Sum (page 58613) 64 32 (-16176) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58613x3_4 : Sum (page 58613) 96 1 1557 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58613x2_4 : Sum (page 58613) 64 33 (-14619) := join (a:=64) (n:=32) (m:=1) (z:=(-16176)) (w:=1557) p58613x2_3 p58613x3_4
private theorem p58613x0_4 : Sum (page 58613) 0 97 (-11507) := join (a:=0) (n:=64) (m:=33) (z:=3112) (w:=(-14619)) p58613x0_2 p58613x2_4
private theorem r58613 : Mixed 58613 58614 := rect_one (certify (K:=171) (blocks:=97) (s:=51) (t:=(-11507)) (by decide +kernel) s58613x0_1 p58613x0_4 (by decide +kernel))
private theorem g58613 : Mixed 58614 58631 := from_sparse (skip_interval (n:=17) (w:=0x2018102e023eb9406021e81016020d8200a02) (by decide +kernel))
private theorem s58631x0_1 : Sum (candidate 58631) 1 171 141 := checked (by decide +kernel)
private theorem p58631x0_1 : Sum (page 58631) 0 32 15661 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58631x1_2 : Sum (page 58631) 32 32 (-12637) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58631x0_2 : Sum (page 58631) 0 64 3024 := join (a:=0) (n:=32) (m:=32) (z:=15661) (w:=(-12637)) p58631x0_1 p58631x1_2
private theorem p58631x2_3 : Sum (page 58631) 64 32 (-16184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58631x3_4 : Sum (page 58631) 96 1 1563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58631x2_4 : Sum (page 58631) 64 33 (-14621) := join (a:=64) (n:=32) (m:=1) (z:=(-16184)) (w:=1563) p58631x2_3 p58631x3_4
private theorem p58631x0_4 : Sum (page 58631) 0 97 (-11597) := join (a:=0) (n:=64) (m:=33) (z:=3024) (w:=(-14621)) p58631x0_2 p58631x2_4
private theorem r58631 : Mixed 58631 58632 := rect_one (certify (K:=171) (blocks:=97) (s:=141) (t:=(-11597)) (by decide +kernel) s58631x0_1 p58631x0_4 (by decide +kernel))
private theorem g58631 : Mixed 58632 58657 := from_sparse (skip_interval (n:=25) (w:=0x200280812042c809be08018080a04548080610038097e04048082208) (by decide +kernel))
private theorem s58657x0_1 : Sum (candidate 58657) 1 171 69 := checked (by decide +kernel)
private theorem p58657x0_1 : Sum (page 58657) 0 32 15704 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58657x1_2 : Sum (page 58657) 32 32 (-12674) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58657x0_2 : Sum (page 58657) 0 64 3030 := join (a:=0) (n:=32) (m:=32) (z:=15704) (w:=(-12674)) p58657x0_1 p58657x1_2
private theorem p58657x2_3 : Sum (page 58657) 64 32 (-16125) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58657x3_4 : Sum (page 58657) 96 1 1570 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58657x2_4 : Sum (page 58657) 64 33 (-14555) := join (a:=64) (n:=32) (m:=1) (z:=(-16125)) (w:=1570) p58657x2_3 p58657x3_4
private theorem p58657x0_4 : Sum (page 58657) 0 97 (-11525) := join (a:=0) (n:=64) (m:=33) (z:=3030) (w:=(-14555)) p58657x0_2 p58657x2_4
private theorem r58657 : Mixed 58657 58658 := rect_one (certify (K:=171) (blocks:=97) (s:=69) (t:=(-11525)) (by decide +kernel) s58657x0_1 p58657x0_4 (by decide +kernel))
private theorem g58657 : Mixed 58658 58661 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s58661x0_1 : Sum (candidate 58661) 1 171 99 := checked (by decide +kernel)
private theorem p58661x0_1 : Sum (page 58661) 0 32 15700 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58661x1_2 : Sum (page 58661) 32 32 (-12691) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58661x0_2 : Sum (page 58661) 0 64 3009 := join (a:=0) (n:=32) (m:=32) (z:=15700) (w:=(-12691)) p58661x0_1 p58661x1_2
private theorem p58661x2_3 : Sum (page 58661) 64 32 (-16137) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58661x3_4 : Sum (page 58661) 96 1 1573 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58661x2_4 : Sum (page 58661) 64 33 (-14564) := join (a:=64) (n:=32) (m:=1) (z:=(-16137)) (w:=1573) p58661x2_3 p58661x3_4
private theorem p58661x0_4 : Sum (page 58661) 0 97 (-11555) := join (a:=0) (n:=64) (m:=33) (z:=3009) (w:=(-14564)) p58661x0_2 p58661x2_4
private theorem r58661 : Mixed 58661 58662 := rect_one (certify (K:=171) (blocks:=97) (s:=99) (t:=(-11555)) (by decide +kernel) s58661x0_1 p58661x0_4 (by decide +kernel))
private theorem g58661 : Mixed 58662 58679 := from_sparse (skip_interval (n:=17) (w:=0x20181032020b8403602068100e02018201602) (by decide +kernel))
private theorem s58679x0_1 : Sum (candidate 58679) 1 171 76 := checked (by decide +kernel)
private theorem p58679x0_1 : Sum (page 58679) 0 32 15658 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58679x1_2 : Sum (page 58679) 32 32 (-12643) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58679x0_2 : Sum (page 58679) 0 64 3015 := join (a:=0) (n:=32) (m:=32) (z:=15658) (w:=(-12643)) p58679x0_1 p58679x1_2
private theorem p58679x2_3 : Sum (page 58679) 64 32 (-16114) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58679x3_4 : Sum (page 58679) 96 1 1567 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58679x2_4 : Sum (page 58679) 64 33 (-14547) := join (a:=64) (n:=32) (m:=1) (z:=(-16114)) (w:=1567) p58679x2_3 p58679x3_4
private theorem p58679x0_4 : Sum (page 58679) 0 97 (-11532) := join (a:=0) (n:=64) (m:=33) (z:=3015) (w:=(-14547)) p58679x0_2 p58679x2_4
private theorem r58679 : Mixed 58679 58680 := rect_one (certify (K:=171) (blocks:=97) (s:=76) (t:=(-11532)) (by decide +kernel) s58679x0_1 p58679x0_4 (by decide +kernel))
private theorem g58679 : Mixed 58680 58687 := from_sparse (skip_interval (n:=7) (w:=0x80a04018080e08) (by decide +kernel))
private theorem s58687x0_1 : Sum (candidate 58687) 1 171 64 := checked (by decide +kernel)
private theorem p58687x0_1 : Sum (page 58687) 0 32 15703 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58687x1_2 : Sum (page 58687) 32 32 (-12665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58687x0_2 : Sum (page 58687) 0 64 3038 := join (a:=0) (n:=32) (m:=32) (z:=15703) (w:=(-12665)) p58687x0_1 p58687x1_2
private theorem p58687x2_3 : Sum (page 58687) 64 32 (-16119) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58687x3_4 : Sum (page 58687) 96 1 1561 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58687x2_4 : Sum (page 58687) 64 33 (-14558) := join (a:=64) (n:=32) (m:=1) (z:=(-16119)) (w:=1561) p58687x2_3 p58687x3_4
private theorem p58687x0_4 : Sum (page 58687) 0 97 (-11520) := join (a:=0) (n:=64) (m:=33) (z:=3038) (w:=(-14558)) p58687x0_2 p58687x2_4
private theorem r58687 : Mixed 58687 58688 := rect_one (certify (K:=171) (blocks:=97) (s:=64) (t:=(-11520)) (by decide +kernel) s58687x0_1 p58687x0_4 (by decide +kernel))
private theorem g58687 : Mixed 58688 58693 := from_sparse (skip_interval (n:=5) (w:=0x4098081240) (by decide +kernel))
private theorem s58693x0_1 : Sum (candidate 58693) 1 171 22 := checked (by decide +kernel)
private theorem p58693x0_1 : Sum (page 58693) 0 32 15708 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58693x1_2 : Sum (page 58693) 32 32 (-12651) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58693x0_2 : Sum (page 58693) 0 64 3057 := join (a:=0) (n:=32) (m:=32) (z:=15708) (w:=(-12651)) p58693x0_1 p58693x1_2
private theorem p58693x2_3 : Sum (page 58693) 64 32 (-16092) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58693x3_4 : Sum (page 58693) 96 1 1557 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58693x2_4 : Sum (page 58693) 64 33 (-14535) := join (a:=64) (n:=32) (m:=1) (z:=(-16092)) (w:=1557) p58693x2_3 p58693x3_4
private theorem p58693x0_4 : Sum (page 58693) 0 97 (-11478) := join (a:=0) (n:=64) (m:=33) (z:=3057) (w:=(-14535)) p58693x0_2 p58693x2_4
private theorem r58693 : Mixed 58693 58694 := rect_one (certify (K:=171) (blocks:=97) (s:=22) (t:=(-11478)) (by decide +kernel) s58693x0_1 p58693x0_4 (by decide +kernel))
private theorem g58693 : Mixed 58694 58699 := from_sparse (skip_interval (n:=5) (w:=0x2278200602) (by decide +kernel))
private theorem s58699x0_1 : Sum (candidate 58699) 1 171 12 := checked (by decide +kernel)
private theorem p58699x0_1 : Sum (page 58699) 0 32 15690 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58699x1_2 : Sum (page 58699) 32 32 (-12641) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58699x0_2 : Sum (page 58699) 0 64 3049 := join (a:=0) (n:=32) (m:=32) (z:=15690) (w:=(-12641)) p58699x0_1 p58699x1_2
private theorem p58699x2_3 : Sum (page 58699) 64 32 (-16081) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58699x3_4 : Sum (page 58699) 96 1 1564 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58699x2_4 : Sum (page 58699) 64 33 (-14517) := join (a:=64) (n:=32) (m:=1) (z:=(-16081)) (w:=1564) p58699x2_3 p58699x3_4
private theorem p58699x0_4 : Sum (page 58699) 0 97 (-11468) := join (a:=0) (n:=64) (m:=33) (z:=3049) (w:=(-14517)) p58699x0_2 p58699x2_4
private theorem r58699 : Mixed 58699 58700 := rect_one (certify (K:=171) (blocks:=97) (s:=12) (t:=(-11468)) (by decide +kernel) s58699x0_1 p58699x0_4 (by decide +kernel))
private theorem g58699 : Mixed 58700 58711 := from_sparse (skip_interval (n:=11) (w:=0x80e04048080a10178080604) (by decide +kernel))
private theorem s58711x0_1 : Sum (candidate 58711) 1 171 37 := checked (by decide +kernel)
private theorem p58711x0_1 : Sum (page 58711) 0 32 15703 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58711x1_2 : Sum (page 58711) 32 32 (-12652) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58711x0_2 : Sum (page 58711) 0 64 3051 := join (a:=0) (n:=32) (m:=32) (z:=15703) (w:=(-12652)) p58711x0_1 p58711x1_2
private theorem p58711x2_3 : Sum (page 58711) 64 32 (-16109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58711x3_4 : Sum (page 58711) 96 1 1565 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58711x2_4 : Sum (page 58711) 64 33 (-14544) := join (a:=64) (n:=32) (m:=1) (z:=(-16109)) (w:=1565) p58711x2_3 p58711x3_4
private theorem p58711x0_4 : Sum (page 58711) 0 97 (-11493) := join (a:=0) (n:=64) (m:=33) (z:=3051) (w:=(-14544)) p58711x0_2 p58711x2_4
private theorem r58711 : Mixed 58711 58712 := rect_one (certify (K:=171) (blocks:=97) (s:=37) (t:=(-11493)) (by decide +kernel) s58711x0_1 p58711x0_4 (by decide +kernel))
private theorem g58711 : Mixed 58712 58727 := from_sparse (skip_interval (n:=15) (w:=0x8a204038081a20018088e04028080608) (by decide +kernel))
private theorem s58727x0_1 : Sum (candidate 58727) 1 171 49 := checked (by decide +kernel)
private theorem p58727x0_1 : Sum (page 58727) 0 32 15653 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58727x1_2 : Sum (page 58727) 32 32 (-12608) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58727x0_2 : Sum (page 58727) 0 64 3045 := join (a:=0) (n:=32) (m:=32) (z:=15653) (w:=(-12608)) p58727x0_1 p58727x1_2
private theorem p58727x2_3 : Sum (page 58727) 64 32 (-16115) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58727x3_4 : Sum (page 58727) 96 1 1565 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58727x2_4 : Sum (page 58727) 64 33 (-14550) := join (a:=64) (n:=32) (m:=1) (z:=(-16115)) (w:=1565) p58727x2_3 p58727x3_4
private theorem p58727x0_4 : Sum (page 58727) 0 97 (-11505) := join (a:=0) (n:=64) (m:=33) (z:=3045) (w:=(-14550)) p58727x0_2 p58727x2_4
private theorem r58727 : Mixed 58727 58728 := rect_one (certify (K:=171) (blocks:=97) (s:=49) (t:=(-11505)) (by decide +kernel) s58727x0_1 p58727x0_4 (by decide +kernel))
private theorem g58727 : Mixed 58728 58733 := from_sparse (skip_interval (n:=5) (w:=0x4018081608) (by decide +kernel))
private theorem s58733x0_1 : Sum (candidate 58733) 1 171 45 := checked (by decide +kernel)
private theorem p58733x0_1 : Sum (page 58733) 0 32 15605 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58733x1_2 : Sum (page 58733) 32 32 (-12554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58733x0_2 : Sum (page 58733) 0 64 3051 := join (a:=0) (n:=32) (m:=32) (z:=15605) (w:=(-12554)) p58733x0_1 p58733x1_2
private theorem p58733x2_3 : Sum (page 58733) 64 32 (-16117) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58733x3_4 : Sum (page 58733) 96 1 1565 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58733x2_4 : Sum (page 58733) 64 33 (-14552) := join (a:=64) (n:=32) (m:=1) (z:=(-16117)) (w:=1565) p58733x2_3 p58733x3_4
private theorem p58733x0_4 : Sum (page 58733) 0 97 (-11501) := join (a:=0) (n:=64) (m:=33) (z:=3051) (w:=(-14552)) p58733x0_2 p58733x2_4
private theorem r58733 : Mixed 58733 58734 := rect_one (certify (K:=171) (blocks:=97) (s:=45) (t:=(-11501)) (by decide +kernel) s58733x0_1 p58733x0_4 (by decide +kernel))
private theorem g58733 : Mixed 58734 58741 := from_sparse (skip_interval (n:=7) (w:=0x112e02018400a02) (by decide +kernel))
private theorem s58741x0_1 : Sum (candidate 58741) 1 171 17 := checked (by decide +kernel)
private theorem p58741x0_1 : Sum (page 58741) 0 32 15651 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58741x1_2 : Sum (page 58741) 32 32 (-12583) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58741x0_2 : Sum (page 58741) 0 64 3068 := join (a:=0) (n:=32) (m:=32) (z:=15651) (w:=(-12583)) p58741x0_1 p58741x1_2
private theorem p58741x2_3 : Sum (page 58741) 64 32 (-16107) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58741x3_4 : Sum (page 58741) 96 1 1566 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58741x2_4 : Sum (page 58741) 64 33 (-14541) := join (a:=64) (n:=32) (m:=1) (z:=(-16107)) (w:=1566) p58741x2_3 p58741x3_4
private theorem p58741x0_4 : Sum (page 58741) 0 97 (-11473) := join (a:=0) (n:=64) (m:=33) (z:=3068) (w:=(-14541)) p58741x0_2 p58741x2_4
private theorem r58741 : Mixed 58741 58742 := rect_one (certify (K:=171) (blocks:=97) (s:=17) (t:=(-11473)) (by decide +kernel) s58741x0_1 p58741x0_4 (by decide +kernel))
private theorem g58741 : Mixed 58742 58757 := from_sparse (skip_interval (n:=15) (w:=0x10060214a006202018101a02028201202) (by decide +kernel))
private theorem s58757x0_1 : Sum (candidate 58757) 1 171 8 := checked (by decide +kernel)
private theorem p58757x0_1 : Sum (page 58757) 0 32 15653 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58757x1_2 : Sum (page 58757) 32 32 (-12572) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58757x0_2 : Sum (page 58757) 0 64 3081 := join (a:=0) (n:=32) (m:=32) (z:=15653) (w:=(-12572)) p58757x0_1 p58757x1_2
private theorem p58757x2_3 : Sum (page 58757) 64 32 (-16102) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58757x3_4 : Sum (page 58757) 96 1 1557 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58757x2_4 : Sum (page 58757) 64 33 (-14545) := join (a:=64) (n:=32) (m:=1) (z:=(-16102)) (w:=1557) p58757x2_3 p58757x3_4
private theorem p58757x0_4 : Sum (page 58757) 0 97 (-11464) := join (a:=0) (n:=64) (m:=33) (z:=3081) (w:=(-14545)) p58757x0_2 p58757x2_4
private theorem r58757 : Mixed 58757 58758 := rect_one (certify (K:=171) (blocks:=97) (s:=8) (t:=(-11464)) (by decide +kernel) s58757x0_1 p58757x0_4 (by decide +kernel))
private theorem g58757 : Mixed 58758 58763 := from_sparse (skip_interval (n:=5) (w:=0x2048208602) (by decide +kernel))
private theorem s58763x0_1 : Sum (candidate 58763) 1 171 12 := checked (by decide +kernel)
private theorem p58763x0_1 : Sum (page 58763) 0 32 15670 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58763x1_2 : Sum (page 58763) 32 32 (-12592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58763x0_2 : Sum (page 58763) 0 64 3078 := join (a:=0) (n:=32) (m:=32) (z:=15670) (w:=(-12592)) p58763x0_1 p58763x1_2
private theorem p58763x2_3 : Sum (page 58763) 64 32 (-16103) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58763x3_4 : Sum (page 58763) 96 1 1557 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58763x2_4 : Sum (page 58763) 64 33 (-14546) := join (a:=64) (n:=32) (m:=1) (z:=(-16103)) (w:=1557) p58763x2_3 p58763x3_4
private theorem p58763x0_4 : Sum (page 58763) 0 97 (-11468) := join (a:=0) (n:=64) (m:=33) (z:=3078) (w:=(-14546)) p58763x0_2 p58763x2_4
private theorem r58763 : Mixed 58763 58764 := rect_one (certify (K:=171) (blocks:=97) (s:=12) (t:=(-11468)) (by decide +kernel) s58763x0_1 p58763x0_4 (by decide +kernel))
private theorem g58763 : Mixed 58764 58771 := from_sparse (skip_interval (n:=7) (w:=0x82210018080a04) (by decide +kernel))
private theorem s58771x0_1 : Sum (candidate 58771) 1 171 17 := checked (by decide +kernel)
private theorem p58771x0_1 : Sum (page 58771) 0 32 15704 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58771x1_2 : Sum (page 58771) 32 32 (-12628) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58771x0_2 : Sum (page 58771) 0 64 3076 := join (a:=0) (n:=32) (m:=32) (z:=15704) (w:=(-12628)) p58771x0_1 p58771x1_2
private theorem p58771x2_3 : Sum (page 58771) 64 32 (-16104) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58771x3_4 : Sum (page 58771) 96 1 1555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58771x2_4 : Sum (page 58771) 64 33 (-14549) := join (a:=64) (n:=32) (m:=1) (z:=(-16104)) (w:=1555) p58771x2_3 p58771x3_4
private theorem p58771x0_4 : Sum (page 58771) 0 97 (-11473) := join (a:=0) (n:=64) (m:=33) (z:=3076) (w:=(-14549)) p58771x0_2 p58771x2_4
private theorem r58771 : Mixed 58771 58772 := rect_one (certify (K:=171) (blocks:=97) (s:=17) (t:=(-11473)) (by decide +kernel) s58771x0_1 p58771x0_4 (by decide +kernel))
private theorem g58771 : Mixed 58772 58787 := from_sparse (skip_interval (n:=15) (w:=0x806200e80856040d8086a080c8080604) (by decide +kernel))
private theorem s58787x0_1 : Sum (candidate 58787) 1 171 41 := checked (by decide +kernel)
private theorem p58787x0_1 : Sum (page 58787) 0 32 15693 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58787x1_2 : Sum (page 58787) 32 32 (-12644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58787x0_2 : Sum (page 58787) 0 64 3049 := join (a:=0) (n:=32) (m:=32) (z:=15693) (w:=(-12644)) p58787x0_1 p58787x1_2
private theorem p58787x2_3 : Sum (page 58787) 64 32 (-16100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58787x3_4 : Sum (page 58787) 96 1 1554 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58787x2_4 : Sum (page 58787) 64 33 (-14546) := join (a:=64) (n:=32) (m:=1) (z:=(-16100)) (w:=1554) p58787x2_3 p58787x3_4
private theorem p58787x0_4 : Sum (page 58787) 0 97 (-11497) := join (a:=0) (n:=64) (m:=33) (z:=3049) (w:=(-14546)) p58787x0_2 p58787x2_4
private theorem r58787 : Mixed 58787 58788 := rect_one (certify (K:=171) (blocks:=97) (s:=41) (t:=(-11497)) (by decide +kernel) s58787x0_1 p58787x0_4 (by decide +kernel))
private theorem g58787 : Mixed 58788 58789 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s58789x0_1 : Sum (candidate 58789) 1 171 26 := checked (by decide +kernel)
private theorem p58789x0_1 : Sum (page 58789) 0 32 15690 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58789x1_2 : Sum (page 58789) 32 32 (-12627) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58789x0_2 : Sum (page 58789) 0 64 3063 := join (a:=0) (n:=32) (m:=32) (z:=15690) (w:=(-12627)) p58789x0_1 p58789x1_2
private theorem p58789x2_3 : Sum (page 58789) 64 32 (-16100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58789x3_4 : Sum (page 58789) 96 1 1555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58789x2_4 : Sum (page 58789) 64 33 (-14545) := join (a:=64) (n:=32) (m:=1) (z:=(-16100)) (w:=1555) p58789x2_3 p58789x3_4
private theorem p58789x0_4 : Sum (page 58789) 0 97 (-11482) := join (a:=0) (n:=64) (m:=33) (z:=3063) (w:=(-14545)) p58789x0_2 p58789x2_4
private theorem r58789 : Mixed 58789 58790 := rect_one (certify (K:=171) (blocks:=97) (s:=26) (t:=(-11482)) (by decide +kernel) s58789x0_1 p58789x0_4 (by decide +kernel))
private theorem g58789 : Mixed 58790 58831 := from_sparse (skip_interval (n:=41) (w:=0x22c81006020c8207602018110602059001202338102e02018200e020281006023f8401a02048100a02038200602) (by decide +kernel))
private theorem s58831x0_1 : Sum (candidate 58831) 1 171 67 := checked (by decide +kernel)
private theorem p58831x0_1 : Sum (page 58831) 0 32 15686 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58831x1_2 : Sum (page 58831) 32 32 (-12697) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58831x0_2 : Sum (page 58831) 0 64 2989 := join (a:=0) (n:=32) (m:=32) (z:=15686) (w:=(-12697)) p58831x0_1 p58831x1_2
private theorem p58831x2_3 : Sum (page 58831) 64 32 (-16072) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58831x3_4 : Sum (page 58831) 96 1 1560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58831x2_4 : Sum (page 58831) 64 33 (-14512) := join (a:=64) (n:=32) (m:=1) (z:=(-16072)) (w:=1560) p58831x2_3 p58831x3_4
private theorem p58831x0_4 : Sum (page 58831) 0 97 (-11523) := join (a:=0) (n:=64) (m:=33) (z:=2989) (w:=(-14512)) p58831x0_2 p58831x2_4
private theorem r58831 : Mixed 58831 58832 := rect_one (certify (K:=171) (blocks:=97) (s:=67) (t:=(-11523)) (by decide +kernel) s58831x0_1 p58831x0_4 (by decide +kernel))
private theorem g58831 : Mixed 58832 58889 := from_sparse (skip_interval (n:=57) (w:=0x8288080a04058080673308080e0401808e208088081204158080a1001808160423808060802809ca04048086220298080604518083a08018082204028083610) (by decide +kernel))
private theorem s58889x0_1 : Sum (candidate 58889) 1 170 45 := checked (by decide +kernel)
private theorem p58889x0_1 : Sum (page 58889) 0 32 15611 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58889x1_2 : Sum (page 58889) 32 32 (-12532) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58889x0_2 : Sum (page 58889) 0 64 3079 := join (a:=0) (n:=32) (m:=32) (z:=15611) (w:=(-12532)) p58889x0_1 p58889x1_2
private theorem p58889x2_3 : Sum (page 58889) 64 32 (-16058) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58889x3_4 : Sum (page 58889) 96 1 1545 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58889x2_4 : Sum (page 58889) 64 33 (-14513) := join (a:=64) (n:=32) (m:=1) (z:=(-16058)) (w:=1545) p58889x2_3 p58889x3_4
private theorem p58889x0_4 : Sum (page 58889) 0 97 (-11434) := join (a:=0) (n:=64) (m:=33) (z:=3079) (w:=(-14513)) p58889x0_2 p58889x2_4
private theorem r58889 : Mixed 58889 58890 := rect_one (certify (K:=170) (blocks:=97) (s:=45) (t:=(-11434)) (by decide +kernel) s58889x0_1 p58889x0_4 (by decide +kernel))
private theorem g58889 : Mixed 58890 58897 := from_sparse (skip_interval (n:=7) (w:=0x400a02018100e02) (by decide +kernel))
private theorem s58897x0_1 : Sum (candidate 58897) 1 170 30 := checked (by decide +kernel)
private theorem p58897x0_1 : Sum (page 58897) 0 32 15624 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58897x1_2 : Sum (page 58897) 32 32 (-12541) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58897x0_2 : Sum (page 58897) 0 64 3083 := join (a:=0) (n:=32) (m:=32) (z:=15624) (w:=(-12541)) p58897x0_1 p58897x1_2
private theorem p58897x2_3 : Sum (page 58897) 64 32 (-16046) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58897x3_4 : Sum (page 58897) 96 1 1544 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58897x2_4 : Sum (page 58897) 64 33 (-14502) := join (a:=64) (n:=32) (m:=1) (z:=(-16046)) (w:=1544) p58897x2_3 p58897x3_4
private theorem p58897x0_4 : Sum (page 58897) 0 97 (-11419) := join (a:=0) (n:=64) (m:=33) (z:=3083) (w:=(-14502)) p58897x0_2 p58897x2_4
private theorem r58897 : Mixed 58897 58898 := rect_one (certify (K:=170) (blocks:=97) (s:=30) (t:=(-11419)) (by decide +kernel) s58897x0_1 p58897x0_4 (by decide +kernel))
private theorem g58897 : Mixed 58898 58901 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s58901x0_1 : Sum (candidate 58901) 1 170 41 := checked (by decide +kernel)
private theorem p58901x0_1 : Sum (page 58901) 0 32 15619 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58901x1_2 : Sum (page 58901) 32 32 (-12537) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58901x0_2 : Sum (page 58901) 0 64 3082 := join (a:=0) (n:=32) (m:=32) (z:=15619) (w:=(-12537)) p58901x0_1 p58901x1_2
private theorem p58901x2_3 : Sum (page 58901) 64 32 (-16064) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58901x3_4 : Sum (page 58901) 96 1 1552 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58901x2_4 : Sum (page 58901) 64 33 (-14512) := join (a:=64) (n:=32) (m:=1) (z:=(-16064)) (w:=1552) p58901x2_3 p58901x3_4
private theorem p58901x0_4 : Sum (page 58901) 0 97 (-11430) := join (a:=0) (n:=64) (m:=33) (z:=3082) (w:=(-14512)) p58901x0_2 p58901x2_4
private theorem r58901 : Mixed 58901 58902 := rect_one (certify (K:=170) (blocks:=97) (s:=41) (t:=(-11430)) (by decide +kernel) s58901x0_1 p58901x0_4 (by decide +kernel))
private theorem g58901 : Mixed 58902 58907 := from_sparse (skip_interval (n:=5) (w:=0x2048201a02) (by decide +kernel))
private theorem s58907x0_1 : Sum (candidate 58907) 1 170 97 := checked (by decide +kernel)
private theorem p58907x0_1 : Sum (page 58907) 0 32 15578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58907x1_2 : Sum (page 58907) 32 32 (-12580) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58907x0_2 : Sum (page 58907) 0 64 2998 := join (a:=0) (n:=32) (m:=32) (z:=15578) (w:=(-12580)) p58907x0_1 p58907x1_2
private theorem p58907x2_3 : Sum (page 58907) 64 32 (-16040) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58907x3_4 : Sum (page 58907) 96 1 1556 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58907x2_4 : Sum (page 58907) 64 33 (-14484) := join (a:=64) (n:=32) (m:=1) (z:=(-16040)) (w:=1556) p58907x2_3 p58907x3_4
private theorem p58907x0_4 : Sum (page 58907) 0 97 (-11486) := join (a:=0) (n:=64) (m:=33) (z:=2998) (w:=(-14484)) p58907x0_2 p58907x2_4
private theorem r58907 : Mixed 58907 58908 := rect_one (certify (K:=170) (blocks:=97) (s:=97) (t:=(-11486)) (by decide +kernel) s58907x0_1 p58907x0_4 (by decide +kernel))
private theorem g58907 : Mixed 58908 58909 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s58909x0_1 : Sum (candidate 58909) 1 170 90 := checked (by decide +kernel)
private theorem p58909x0_1 : Sum (page 58909) 0 32 15582 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58909x1_2 : Sum (page 58909) 32 32 (-12584) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58909x0_2 : Sum (page 58909) 0 64 2998 := join (a:=0) (n:=32) (m:=32) (z:=15582) (w:=(-12584)) p58909x0_1 p58909x1_2
private theorem p58909x2_3 : Sum (page 58909) 64 32 (-16031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58909x3_4 : Sum (page 58909) 96 1 1554 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58909x2_4 : Sum (page 58909) 64 33 (-14477) := join (a:=64) (n:=32) (m:=1) (z:=(-16031)) (w:=1554) p58909x2_3 p58909x3_4
private theorem p58909x0_4 : Sum (page 58909) 0 97 (-11479) := join (a:=0) (n:=64) (m:=33) (z:=2998) (w:=(-14477)) p58909x0_2 p58909x2_4
private theorem r58909 : Mixed 58909 58910 := rect_one (certify (K:=170) (blocks:=97) (s:=90) (t:=(-11479)) (by decide +kernel) s58909x0_1 p58909x0_4 (by decide +kernel))
private theorem g58909 : Mixed 58910 58913 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s58913x0_1 : Sum (candidate 58913) 1 170 82 := checked (by decide +kernel)
private theorem p58913x0_1 : Sum (page 58913) 0 32 15598 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58913x1_2 : Sum (page 58913) 32 32 (-12585) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58913x0_2 : Sum (page 58913) 0 64 3013 := join (a:=0) (n:=32) (m:=32) (z:=15598) (w:=(-12585)) p58913x0_1 p58913x1_2
private theorem p58913x2_3 : Sum (page 58913) 64 32 (-16036) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58913x3_4 : Sum (page 58913) 96 1 1552 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58913x2_4 : Sum (page 58913) 64 33 (-14484) := join (a:=64) (n:=32) (m:=1) (z:=(-16036)) (w:=1552) p58913x2_3 p58913x3_4
private theorem p58913x0_4 : Sum (page 58913) 0 97 (-11471) := join (a:=0) (n:=64) (m:=33) (z:=3013) (w:=(-14484)) p58913x0_2 p58913x2_4
private theorem r58913 : Mixed 58913 58914 := rect_one (certify (K:=170) (blocks:=97) (s:=82) (t:=(-11471)) (by decide +kernel) s58913x0_1 p58913x0_4 (by decide +kernel))
private theorem g58913 : Mixed 58914 58921 := from_sparse (skip_interval (n:=7) (w:=0x200e02018100a02) (by decide +kernel))
private theorem s58921x0_1 : Sum (candidate 58921) 1 170 45 := checked (by decide +kernel)
private theorem p58921x0_1 : Sum (page 58921) 0 32 15603 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58921x1_2 : Sum (page 58921) 32 32 (-12542) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58921x0_2 : Sum (page 58921) 0 64 3061 := join (a:=0) (n:=32) (m:=32) (z:=15603) (w:=(-12542)) p58921x0_1 p58921x1_2
private theorem p58921x2_3 : Sum (page 58921) 64 32 (-16046) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58921x3_4 : Sum (page 58921) 96 1 1551 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58921x2_4 : Sum (page 58921) 64 33 (-14495) := join (a:=64) (n:=32) (m:=1) (z:=(-16046)) (w:=1551) p58921x2_3 p58921x3_4
private theorem p58921x0_4 : Sum (page 58921) 0 97 (-11434) := join (a:=0) (n:=64) (m:=33) (z:=3061) (w:=(-14495)) p58921x0_2 p58921x2_4
private theorem r58921 : Mixed 58921 58922 := rect_one (certify (K:=170) (blocks:=97) (s:=45) (t:=(-11434)) (by decide +kernel) s58921x0_1 p58921x0_4 (by decide +kernel))
private theorem g58921 : Mixed 58922 58937 := from_sparse (skip_interval (n:=15) (w:=0x200602038103e0201840f2020c8101202) (by decide +kernel))
private theorem s58937x0_1 : Sum (candidate 58937) 1 170 51 := checked (by decide +kernel)
private theorem p58937x0_1 : Sum (page 58937) 0 32 15617 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58937x1_2 : Sum (page 58937) 32 32 (-12560) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58937x0_2 : Sum (page 58937) 0 64 3057 := join (a:=0) (n:=32) (m:=32) (z:=15617) (w:=(-12560)) p58937x0_1 p58937x1_2
private theorem p58937x2_3 : Sum (page 58937) 64 32 (-16047) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58937x3_4 : Sum (page 58937) 96 1 1550 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58937x2_4 : Sum (page 58937) 64 33 (-14497) := join (a:=64) (n:=32) (m:=1) (z:=(-16047)) (w:=1550) p58937x2_3 p58937x3_4
private theorem p58937x0_4 : Sum (page 58937) 0 97 (-11440) := join (a:=0) (n:=64) (m:=33) (z:=3057) (w:=(-14497)) p58937x0_2 p58937x2_4
private theorem r58937 : Mixed 58937 58938 := rect_one (certify (K:=170) (blocks:=97) (s:=51) (t:=(-11440)) (by decide +kernel) s58937x0_1 p58937x0_4 (by decide +kernel))
private theorem g58937 : Mixed 58938 58943 := from_sparse (skip_interval (n:=5) (w:=0x20d8102202) (by decide +kernel))
private theorem s58943x0_1 : Sum (candidate 58943) 1 170 40 := checked (by decide +kernel)
private theorem p58943x0_1 : Sum (page 58943) 0 32 15644 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58943x1_2 : Sum (page 58943) 32 32 (-12581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58943x0_2 : Sum (page 58943) 0 64 3063 := join (a:=0) (n:=32) (m:=32) (z:=15644) (w:=(-12581)) p58943x0_1 p58943x1_2
private theorem p58943x2_3 : Sum (page 58943) 64 32 (-16041) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58943x3_4 : Sum (page 58943) 96 1 1549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58943x2_4 : Sum (page 58943) 64 33 (-14492) := join (a:=64) (n:=32) (m:=1) (z:=(-16041)) (w:=1549) p58943x2_3 p58943x3_4
private theorem p58943x0_4 : Sum (page 58943) 0 97 (-11429) := join (a:=0) (n:=64) (m:=33) (z:=3063) (w:=(-14492)) p58943x0_2 p58943x2_4
private theorem r58943 : Mixed 58943 58944 := rect_one (certify (K:=170) (blocks:=97) (s:=40) (t:=(-11429)) (by decide +kernel) s58943x0_1 p58943x0_4 (by decide +kernel))
private theorem g58943 : Mixed 58944 58963 := from_sparse (skip_interval (n:=19) (w:=0x80e10048082604028080608538081604018080a40) (by decide +kernel))
private theorem h0_1 : Mixed 58391 58392 := r58391
private theorem h1_2 : Mixed 58392 58393 := g58391
private theorem h2_3 : Mixed 58393 58394 := r58393
private theorem h1_3 : Mixed 58392 58394 := mixed_join (b:=58393) h1_2 h2_3
private theorem h0_3 : Mixed 58391 58394 := mixed_join (b:=58392) h0_1 h1_3
private theorem h3_4 : Mixed 58394 58403 := g58393
private theorem h4_5 : Mixed 58403 58404 := r58403
private theorem h5_6 : Mixed 58404 58411 := g58403
private theorem h4_6 : Mixed 58403 58411 := mixed_join (b:=58404) h4_5 h5_6
private theorem h3_6 : Mixed 58394 58411 := mixed_join (b:=58403) h3_4 h4_6
private theorem h0_6 : Mixed 58391 58411 := mixed_join (b:=58394) h0_3 h3_6
private theorem h6_7 : Mixed 58411 58412 := r58411
private theorem h7_8 : Mixed 58412 58417 := g58411
private theorem h8_9 : Mixed 58417 58418 := r58417
private theorem h7_9 : Mixed 58412 58418 := mixed_join (b:=58417) h7_8 h8_9
private theorem h6_9 : Mixed 58411 58418 := mixed_join (b:=58412) h6_7 h7_9
private theorem h9_10 : Mixed 58418 58427 := g58417
private theorem h10_11 : Mixed 58427 58428 := r58427
private theorem h11_12 : Mixed 58428 58439 := g58427
private theorem h10_12 : Mixed 58427 58439 := mixed_join (b:=58428) h10_11 h11_12
private theorem h9_12 : Mixed 58418 58439 := mixed_join (b:=58427) h9_10 h10_12
private theorem h6_12 : Mixed 58411 58439 := mixed_join (b:=58418) h6_9 h9_12
private theorem h0_12 : Mixed 58391 58439 := mixed_join (b:=58411) h0_6 h6_12
private theorem h12_13 : Mixed 58439 58440 := r58439
private theorem h13_14 : Mixed 58440 58441 := g58439
private theorem h14_15 : Mixed 58441 58442 := r58441
private theorem h13_15 : Mixed 58440 58442 := mixed_join (b:=58441) h13_14 h14_15
private theorem h12_15 : Mixed 58439 58442 := mixed_join (b:=58440) h12_13 h13_15
private theorem h15_16 : Mixed 58442 58451 := g58441
private theorem h16_17 : Mixed 58451 58452 := r58451
private theorem h17_18 : Mixed 58452 58453 := g58451
private theorem h16_18 : Mixed 58451 58453 := mixed_join (b:=58452) h16_17 h17_18
private theorem h15_18 : Mixed 58442 58453 := mixed_join (b:=58451) h15_16 h16_18
private theorem h12_18 : Mixed 58439 58453 := mixed_join (b:=58442) h12_15 h15_18
private theorem h18_19 : Mixed 58453 58454 := r58453
private theorem h19_20 : Mixed 58454 58477 := g58453
private theorem h20_21 : Mixed 58477 58478 := r58477
private theorem h19_21 : Mixed 58454 58478 := mixed_join (b:=58477) h19_20 h20_21
private theorem h18_21 : Mixed 58453 58478 := mixed_join (b:=58454) h18_19 h19_21
private theorem h21_22 : Mixed 58478 58481 := g58477
private theorem h22_23 : Mixed 58481 58482 := r58481
private theorem h23_24 : Mixed 58482 58511 := g58481
private theorem h22_24 : Mixed 58481 58511 := mixed_join (b:=58482) h22_23 h23_24
private theorem h21_24 : Mixed 58478 58511 := mixed_join (b:=58481) h21_22 h22_24
private theorem h18_24 : Mixed 58453 58511 := mixed_join (b:=58478) h18_21 h21_24
private theorem h12_24 : Mixed 58439 58511 := mixed_join (b:=58453) h12_18 h18_24
private theorem h0_24 : Mixed 58391 58511 := mixed_join (b:=58439) h0_12 h12_24
private theorem h24_25 : Mixed 58511 58512 := r58511
private theorem h25_26 : Mixed 58512 58537 := g58511
private theorem h26_27 : Mixed 58537 58538 := r58537
private theorem h25_27 : Mixed 58512 58538 := mixed_join (b:=58537) h25_26 h26_27
private theorem h24_27 : Mixed 58511 58538 := mixed_join (b:=58512) h24_25 h25_27
private theorem h27_28 : Mixed 58538 58543 := g58537
private theorem h28_29 : Mixed 58543 58544 := r58543
private theorem h29_30 : Mixed 58544 58549 := g58543
private theorem h28_30 : Mixed 58543 58549 := mixed_join (b:=58544) h28_29 h29_30
private theorem h27_30 : Mixed 58538 58549 := mixed_join (b:=58543) h27_28 h28_30
private theorem h24_30 : Mixed 58511 58549 := mixed_join (b:=58538) h24_27 h27_30
private theorem h30_31 : Mixed 58549 58550 := r58549
private theorem h31_32 : Mixed 58550 58567 := g58549
private theorem h32_33 : Mixed 58567 58568 := r58567
private theorem h31_33 : Mixed 58550 58568 := mixed_join (b:=58567) h31_32 h32_33
private theorem h30_33 : Mixed 58549 58568 := mixed_join (b:=58550) h30_31 h31_33
private theorem h33_34 : Mixed 58568 58573 := g58567
private theorem h34_35 : Mixed 58573 58574 := r58573
private theorem h35_36 : Mixed 58574 58579 := g58573
private theorem h34_36 : Mixed 58573 58579 := mixed_join (b:=58574) h34_35 h35_36
private theorem h33_36 : Mixed 58568 58579 := mixed_join (b:=58573) h33_34 h34_36
private theorem h30_36 : Mixed 58549 58579 := mixed_join (b:=58568) h30_33 h33_36
private theorem h24_36 : Mixed 58511 58579 := mixed_join (b:=58549) h24_30 h30_36
private theorem h36_37 : Mixed 58579 58580 := r58579
private theorem h37_38 : Mixed 58580 58601 := g58579
private theorem h38_39 : Mixed 58601 58602 := r58601
private theorem h37_39 : Mixed 58580 58602 := mixed_join (b:=58601) h37_38 h38_39
private theorem h36_39 : Mixed 58579 58602 := mixed_join (b:=58580) h36_37 h37_39
private theorem h39_40 : Mixed 58602 58603 := g58601
private theorem h40_41 : Mixed 58603 58604 := r58603
private theorem h41_42 : Mixed 58604 58613 := g58603
private theorem h40_42 : Mixed 58603 58613 := mixed_join (b:=58604) h40_41 h41_42
private theorem h39_42 : Mixed 58602 58613 := mixed_join (b:=58603) h39_40 h40_42
private theorem h36_42 : Mixed 58579 58613 := mixed_join (b:=58602) h36_39 h39_42
private theorem h42_43 : Mixed 58613 58614 := r58613
private theorem h43_44 : Mixed 58614 58631 := g58613
private theorem h44_45 : Mixed 58631 58632 := r58631
private theorem h43_45 : Mixed 58614 58632 := mixed_join (b:=58631) h43_44 h44_45
private theorem h42_45 : Mixed 58613 58632 := mixed_join (b:=58614) h42_43 h43_45
private theorem h45_46 : Mixed 58632 58657 := g58631
private theorem h46_47 : Mixed 58657 58658 := r58657
private theorem h47_48 : Mixed 58658 58661 := g58657
private theorem h46_48 : Mixed 58657 58661 := mixed_join (b:=58658) h46_47 h47_48
private theorem h45_48 : Mixed 58632 58661 := mixed_join (b:=58657) h45_46 h46_48
private theorem h42_48 : Mixed 58613 58661 := mixed_join (b:=58632) h42_45 h45_48
private theorem h36_48 : Mixed 58579 58661 := mixed_join (b:=58613) h36_42 h42_48
private theorem h24_48 : Mixed 58511 58661 := mixed_join (b:=58579) h24_36 h36_48
private theorem h0_48 : Mixed 58391 58661 := mixed_join (b:=58511) h0_24 h24_48
private theorem h48_49 : Mixed 58661 58662 := r58661
private theorem h49_50 : Mixed 58662 58679 := g58661
private theorem h50_51 : Mixed 58679 58680 := r58679
private theorem h49_51 : Mixed 58662 58680 := mixed_join (b:=58679) h49_50 h50_51
private theorem h48_51 : Mixed 58661 58680 := mixed_join (b:=58662) h48_49 h49_51
private theorem h51_52 : Mixed 58680 58687 := g58679
private theorem h52_53 : Mixed 58687 58688 := r58687
private theorem h53_54 : Mixed 58688 58693 := g58687
private theorem h52_54 : Mixed 58687 58693 := mixed_join (b:=58688) h52_53 h53_54
private theorem h51_54 : Mixed 58680 58693 := mixed_join (b:=58687) h51_52 h52_54
private theorem h48_54 : Mixed 58661 58693 := mixed_join (b:=58680) h48_51 h51_54
private theorem h54_55 : Mixed 58693 58694 := r58693
private theorem h55_56 : Mixed 58694 58699 := g58693
private theorem h56_57 : Mixed 58699 58700 := r58699
private theorem h55_57 : Mixed 58694 58700 := mixed_join (b:=58699) h55_56 h56_57
private theorem h54_57 : Mixed 58693 58700 := mixed_join (b:=58694) h54_55 h55_57
private theorem h57_58 : Mixed 58700 58711 := g58699
private theorem h58_59 : Mixed 58711 58712 := r58711
private theorem h59_60 : Mixed 58712 58727 := g58711
private theorem h58_60 : Mixed 58711 58727 := mixed_join (b:=58712) h58_59 h59_60
private theorem h57_60 : Mixed 58700 58727 := mixed_join (b:=58711) h57_58 h58_60
private theorem h54_60 : Mixed 58693 58727 := mixed_join (b:=58700) h54_57 h57_60
private theorem h48_60 : Mixed 58661 58727 := mixed_join (b:=58693) h48_54 h54_60
private theorem h60_61 : Mixed 58727 58728 := r58727
private theorem h61_62 : Mixed 58728 58733 := g58727
private theorem h62_63 : Mixed 58733 58734 := r58733
private theorem h61_63 : Mixed 58728 58734 := mixed_join (b:=58733) h61_62 h62_63
private theorem h60_63 : Mixed 58727 58734 := mixed_join (b:=58728) h60_61 h61_63
private theorem h63_64 : Mixed 58734 58741 := g58733
private theorem h64_65 : Mixed 58741 58742 := r58741
private theorem h65_66 : Mixed 58742 58757 := g58741
private theorem h64_66 : Mixed 58741 58757 := mixed_join (b:=58742) h64_65 h65_66
private theorem h63_66 : Mixed 58734 58757 := mixed_join (b:=58741) h63_64 h64_66
private theorem h60_66 : Mixed 58727 58757 := mixed_join (b:=58734) h60_63 h63_66
private theorem h66_67 : Mixed 58757 58758 := r58757
private theorem h67_68 : Mixed 58758 58763 := g58757
private theorem h68_69 : Mixed 58763 58764 := r58763
private theorem h67_69 : Mixed 58758 58764 := mixed_join (b:=58763) h67_68 h68_69
private theorem h66_69 : Mixed 58757 58764 := mixed_join (b:=58758) h66_67 h67_69
private theorem h69_70 : Mixed 58764 58771 := g58763
private theorem h70_71 : Mixed 58771 58772 := r58771
private theorem h71_72 : Mixed 58772 58787 := g58771
private theorem h70_72 : Mixed 58771 58787 := mixed_join (b:=58772) h70_71 h71_72
private theorem h69_72 : Mixed 58764 58787 := mixed_join (b:=58771) h69_70 h70_72
private theorem h66_72 : Mixed 58757 58787 := mixed_join (b:=58764) h66_69 h69_72
private theorem h60_72 : Mixed 58727 58787 := mixed_join (b:=58757) h60_66 h66_72
private theorem h48_72 : Mixed 58661 58787 := mixed_join (b:=58727) h48_60 h60_72
private theorem h72_73 : Mixed 58787 58788 := r58787
private theorem h73_74 : Mixed 58788 58789 := g58787
private theorem h74_75 : Mixed 58789 58790 := r58789
private theorem h73_75 : Mixed 58788 58790 := mixed_join (b:=58789) h73_74 h74_75
private theorem h72_75 : Mixed 58787 58790 := mixed_join (b:=58788) h72_73 h73_75
private theorem h75_76 : Mixed 58790 58831 := g58789
private theorem h76_77 : Mixed 58831 58832 := r58831
private theorem h77_78 : Mixed 58832 58889 := g58831
private theorem h76_78 : Mixed 58831 58889 := mixed_join (b:=58832) h76_77 h77_78
private theorem h75_78 : Mixed 58790 58889 := mixed_join (b:=58831) h75_76 h76_78
private theorem h72_78 : Mixed 58787 58889 := mixed_join (b:=58790) h72_75 h75_78
private theorem h78_79 : Mixed 58889 58890 := r58889
private theorem h79_80 : Mixed 58890 58897 := g58889
private theorem h80_81 : Mixed 58897 58898 := r58897
private theorem h79_81 : Mixed 58890 58898 := mixed_join (b:=58897) h79_80 h80_81
private theorem h78_81 : Mixed 58889 58898 := mixed_join (b:=58890) h78_79 h79_81
private theorem h81_82 : Mixed 58898 58901 := g58897
private theorem h82_83 : Mixed 58901 58902 := r58901
private theorem h83_84 : Mixed 58902 58907 := g58901
private theorem h82_84 : Mixed 58901 58907 := mixed_join (b:=58902) h82_83 h83_84
private theorem h81_84 : Mixed 58898 58907 := mixed_join (b:=58901) h81_82 h82_84
private theorem h78_84 : Mixed 58889 58907 := mixed_join (b:=58898) h78_81 h81_84
private theorem h72_84 : Mixed 58787 58907 := mixed_join (b:=58889) h72_78 h78_84
private theorem h84_85 : Mixed 58907 58908 := r58907
private theorem h85_86 : Mixed 58908 58909 := g58907
private theorem h86_87 : Mixed 58909 58910 := r58909
private theorem h85_87 : Mixed 58908 58910 := mixed_join (b:=58909) h85_86 h86_87
private theorem h84_87 : Mixed 58907 58910 := mixed_join (b:=58908) h84_85 h85_87
private theorem h87_88 : Mixed 58910 58913 := g58909
private theorem h88_89 : Mixed 58913 58914 := r58913
private theorem h89_90 : Mixed 58914 58921 := g58913
private theorem h88_90 : Mixed 58913 58921 := mixed_join (b:=58914) h88_89 h89_90
private theorem h87_90 : Mixed 58910 58921 := mixed_join (b:=58913) h87_88 h88_90
private theorem h84_90 : Mixed 58907 58921 := mixed_join (b:=58910) h84_87 h87_90
private theorem h90_91 : Mixed 58921 58922 := r58921
private theorem h91_92 : Mixed 58922 58937 := g58921
private theorem h92_93 : Mixed 58937 58938 := r58937
private theorem h91_93 : Mixed 58922 58938 := mixed_join (b:=58937) h91_92 h92_93
private theorem h90_93 : Mixed 58921 58938 := mixed_join (b:=58922) h90_91 h91_93
private theorem h93_94 : Mixed 58938 58943 := g58937
private theorem h94_95 : Mixed 58943 58944 := r58943
private theorem h95_96 : Mixed 58944 58963 := g58943
private theorem h94_96 : Mixed 58943 58963 := mixed_join (b:=58944) h94_95 h95_96
private theorem h93_96 : Mixed 58938 58963 := mixed_join (b:=58943) h93_94 h94_96
private theorem h90_96 : Mixed 58921 58963 := mixed_join (b:=58938) h90_93 h93_96
private theorem h84_96 : Mixed 58907 58963 := mixed_join (b:=58921) h84_90 h90_96
private theorem h72_96 : Mixed 58787 58963 := mixed_join (b:=58907) h72_84 h84_96
private theorem h48_96 : Mixed 58661 58963 := mixed_join (b:=58787) h48_72 h72_96
private theorem h0_96 : Mixed 58391 58963 := mixed_join (b:=58661) h0_48 h48_96
public theorem rows : Mixed 58391 58963 := h0_96
end ButheNumeric.Rect.RectGroup125
