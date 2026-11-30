module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup072
private theorem s31387x0_1 : Sum (candidate 31387) 1 192 762 := checked (by decide +kernel)
private theorem s31387x1_2 : Sum (candidate 31387) 193 41 (-2433) := checked (by decide +kernel)
private theorem s31387x0_2 : Sum (candidate 31387) 1 233 (-1671) := join (a:=1) (n:=192) (m:=41) (z:=762) (w:=(-2433)) s31387x0_1 s31387x1_2
private theorem p31387x0_1 : Sum (page 31387) 0 32 29360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31387x1_2 : Sum (page 31387) 32 32 (-23649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31387x0_2 : Sum (page 31387) 0 64 5711 := join (a:=0) (n:=32) (m:=32) (z:=29360) (w:=(-23649)) p31387x0_1 p31387x1_2
private theorem p31387x2_3 : Sum (page 31387) 64 32 (-30132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31387x3_4 : Sum (page 31387) 96 32 21375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31387x4_5 : Sum (page 31387) 128 5 (-408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31387x3_5 : Sum (page 31387) 96 37 20967 := join (a:=96) (n:=32) (m:=5) (z:=21375) (w:=(-408)) p31387x3_4 p31387x4_5
private theorem p31387x2_5 : Sum (page 31387) 64 69 (-9165) := join (a:=64) (n:=32) (m:=37) (z:=(-30132)) (w:=20967) p31387x2_3 p31387x3_5
private theorem p31387x0_5 : Sum (page 31387) 0 133 (-3454) := join (a:=0) (n:=64) (m:=69) (z:=5711) (w:=(-9165)) p31387x0_2 p31387x2_5
private theorem r31387 : Mixed 31387 31388 := rect_one (certify (K:=233) (blocks:=133) (s:=(-1671)) (t:=(-3454)) (by decide +kernel) s31387x0_2 p31387x0_5 (by decide +kernel))
private theorem g31387 : Mixed 31388 31391 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s31391x0_1 : Sum (candidate 31391) 1 192 734 := checked (by decide +kernel)
private theorem s31391x1_2 : Sum (candidate 31391) 193 41 (-2424) := checked (by decide +kernel)
private theorem s31391x0_2 : Sum (candidate 31391) 1 233 (-1690) := join (a:=1) (n:=192) (m:=41) (z:=734) (w:=(-2424)) s31391x0_1 s31391x1_2
private theorem p31391x0_1 : Sum (page 31391) 0 32 29372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31391x1_2 : Sum (page 31391) 32 32 (-23700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31391x0_2 : Sum (page 31391) 0 64 5672 := join (a:=0) (n:=32) (m:=32) (z:=29372) (w:=(-23700)) p31391x0_1 p31391x1_2
private theorem p31391x2_3 : Sum (page 31391) 64 32 (-30094) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31391x3_4 : Sum (page 31391) 96 32 21399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31391x4_5 : Sum (page 31391) 128 5 (-412) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31391x3_5 : Sum (page 31391) 96 37 20987 := join (a:=96) (n:=32) (m:=5) (z:=21399) (w:=(-412)) p31391x3_4 p31391x4_5
private theorem p31391x2_5 : Sum (page 31391) 64 69 (-9107) := join (a:=64) (n:=32) (m:=37) (z:=(-30094)) (w:=20987) p31391x2_3 p31391x3_5
private theorem p31391x0_5 : Sum (page 31391) 0 133 (-3435) := join (a:=0) (n:=64) (m:=69) (z:=5672) (w:=(-9107)) p31391x0_2 p31391x2_5
private theorem r31391 : Mixed 31391 31392 := rect_one (certify (K:=233) (blocks:=133) (s:=(-1690)) (t:=(-3435)) (by decide +kernel) s31391x0_2 p31391x0_5 (by decide +kernel))
private theorem g31391 : Mixed 31392 31393 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s31393x0_1 : Sum (candidate 31393) 1 192 719 := checked (by decide +kernel)
private theorem s31393x1_2 : Sum (candidate 31393) 193 41 (-2409) := checked (by decide +kernel)
private theorem s31393x0_2 : Sum (candidate 31393) 1 233 (-1690) := join (a:=1) (n:=192) (m:=41) (z:=719) (w:=(-2409)) s31393x0_1 s31393x1_2
private theorem p31393x0_1 : Sum (page 31393) 0 32 29294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31393x1_2 : Sum (page 31393) 32 32 (-23623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31393x0_2 : Sum (page 31393) 0 64 5671 := join (a:=0) (n:=32) (m:=32) (z:=29294) (w:=(-23623)) p31393x0_1 p31393x1_2
private theorem p31393x2_3 : Sum (page 31393) 64 32 (-30095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31393x3_4 : Sum (page 31393) 96 32 21404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31393x4_5 : Sum (page 31393) 128 5 (-415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31393x3_5 : Sum (page 31393) 96 37 20989 := join (a:=96) (n:=32) (m:=5) (z:=21404) (w:=(-415)) p31393x3_4 p31393x4_5
private theorem p31393x2_5 : Sum (page 31393) 64 69 (-9106) := join (a:=64) (n:=32) (m:=37) (z:=(-30095)) (w:=20989) p31393x2_3 p31393x3_5
private theorem p31393x0_5 : Sum (page 31393) 0 133 (-3435) := join (a:=0) (n:=64) (m:=69) (z:=5671) (w:=(-9106)) p31393x0_2 p31393x2_5
private theorem r31393 : Mixed 31393 31394 := rect_one (certify (K:=233) (blocks:=133) (s:=(-1690)) (t:=(-3435)) (by decide +kernel) s31393x0_2 p31393x0_5 (by decide +kernel))
private theorem g31393 : Mixed 31394 31397 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s31397x0_1 : Sum (candidate 31397) 1 192 799 := checked (by decide +kernel)
private theorem s31397x1_2 : Sum (candidate 31397) 193 41 (-2415) := checked (by decide +kernel)
private theorem s31397x0_2 : Sum (candidate 31397) 1 233 (-1616) := join (a:=1) (n:=192) (m:=41) (z:=799) (w:=(-2415)) s31397x0_1 s31397x1_2
private theorem p31397x0_1 : Sum (page 31397) 0 32 29271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31397x1_2 : Sum (page 31397) 32 32 (-23613) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31397x0_2 : Sum (page 31397) 0 64 5658 := join (a:=0) (n:=32) (m:=32) (z:=29271) (w:=(-23613)) p31397x0_1 p31397x1_2
private theorem p31397x2_3 : Sum (page 31397) 64 32 (-30156) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31397x3_4 : Sum (page 31397) 96 32 21414 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31397x4_5 : Sum (page 31397) 128 5 (-425) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31397x3_5 : Sum (page 31397) 96 37 20989 := join (a:=96) (n:=32) (m:=5) (z:=21414) (w:=(-425)) p31397x3_4 p31397x4_5
private theorem p31397x2_5 : Sum (page 31397) 64 69 (-9167) := join (a:=64) (n:=32) (m:=37) (z:=(-30156)) (w:=20989) p31397x2_3 p31397x3_5
private theorem p31397x0_5 : Sum (page 31397) 0 133 (-3509) := join (a:=0) (n:=64) (m:=69) (z:=5658) (w:=(-9167)) p31397x0_2 p31397x2_5
private theorem r31397 : Mixed 31397 31398 := rect_one (certify (K:=233) (blocks:=133) (s:=(-1616)) (t:=(-3509)) (by decide +kernel) s31397x0_2 p31397x0_5 (by decide +kernel))
private theorem g31397 : Mixed 31398 31469 := from_sparse (skip_interval (n:=71) (w:=0x100602028209202018114602298803602238100e02018201a020281006020b8412a02048100a020882006021a8101602019000e020681012022c8200a0201810ca02188400602028103e020d8202202) (by decide +kernel))
private theorem s31469x0_1 : Sum (candidate 31469) 1 192 783 := checked (by decide +kernel)
private theorem s31469x1_2 : Sum (candidate 31469) 193 41 (-2547) := checked (by decide +kernel)
private theorem s31469x0_2 : Sum (candidate 31469) 1 233 (-1764) := join (a:=1) (n:=192) (m:=41) (z:=783) (w:=(-2547)) s31469x0_1 s31469x1_2
private theorem p31469x0_1 : Sum (page 31469) 0 32 29259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31469x1_2 : Sum (page 31469) 32 32 (-23571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31469x0_2 : Sum (page 31469) 0 64 5688 := join (a:=0) (n:=32) (m:=32) (z:=29259) (w:=(-23571)) p31469x0_1 p31469x1_2
private theorem p31469x2_3 : Sum (page 31469) 64 32 (-30053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31469x3_4 : Sum (page 31469) 96 32 21398 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31469x4_5 : Sum (page 31469) 128 5 (-394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31469x3_5 : Sum (page 31469) 96 37 21004 := join (a:=96) (n:=32) (m:=5) (z:=21398) (w:=(-394)) p31469x3_4 p31469x4_5
private theorem p31469x2_5 : Sum (page 31469) 64 69 (-9049) := join (a:=64) (n:=32) (m:=37) (z:=(-30053)) (w:=21004) p31469x2_3 p31469x3_5
private theorem p31469x0_5 : Sum (page 31469) 0 133 (-3361) := join (a:=0) (n:=64) (m:=69) (z:=5688) (w:=(-9049)) p31469x0_2 p31469x2_5
private theorem r31469 : Mixed 31469 31470 := rect_one (certify (K:=233) (blocks:=133) (s:=(-1764)) (t:=(-3361)) (by decide +kernel) s31469x0_2 p31469x0_5 (by decide +kernel))
private theorem g31469 : Mixed 31470 31477 := from_sparse (skip_interval (n:=7) (w:=0x103202048401602) (by decide +kernel))
private theorem s31477x0_1 : Sum (candidate 31477) 1 192 830 := checked (by decide +kernel)
private theorem s31477x1_2 : Sum (candidate 31477) 193 41 (-2535) := checked (by decide +kernel)
private theorem s31477x0_2 : Sum (candidate 31477) 1 233 (-1705) := join (a:=1) (n:=192) (m:=41) (z:=830) (w:=(-2535)) s31477x0_1 s31477x1_2
private theorem p31477x0_1 : Sum (page 31477) 0 32 29194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31477x1_2 : Sum (page 31477) 32 32 (-23559) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31477x0_2 : Sum (page 31477) 0 64 5635 := join (a:=0) (n:=32) (m:=32) (z:=29194) (w:=(-23559)) p31477x0_1 p31477x1_2
private theorem p31477x2_3 : Sum (page 31477) 64 32 (-30015) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31477x3_4 : Sum (page 31477) 96 32 21369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31477x4_5 : Sum (page 31477) 128 5 (-409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31477x3_5 : Sum (page 31477) 96 37 20960 := join (a:=96) (n:=32) (m:=5) (z:=21369) (w:=(-409)) p31477x3_4 p31477x4_5
private theorem p31477x2_5 : Sum (page 31477) 64 69 (-9055) := join (a:=64) (n:=32) (m:=37) (z:=(-30015)) (w:=20960) p31477x2_3 p31477x3_5
private theorem p31477x0_5 : Sum (page 31477) 0 133 (-3420) := join (a:=0) (n:=64) (m:=69) (z:=5635) (w:=(-9055)) p31477x0_2 p31477x2_5
private theorem r31477 : Mixed 31477 31478 := rect_one (certify (K:=233) (blocks:=133) (s:=(-1705)) (t:=(-3420)) (by decide +kernel) s31477x0_2 p31477x0_5 (by decide +kernel))
private theorem g31477 : Mixed 31478 31481 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s31481x0_1 : Sum (candidate 31481) 1 192 900 := checked (by decide +kernel)
private theorem s31481x1_2 : Sum (candidate 31481) 193 41 (-2541) := checked (by decide +kernel)
private theorem s31481x0_2 : Sum (candidate 31481) 1 233 (-1641) := join (a:=1) (n:=192) (m:=41) (z:=900) (w:=(-2541)) s31481x0_1 s31481x1_2
private theorem p31481x0_1 : Sum (page 31481) 0 32 29239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31481x1_2 : Sum (page 31481) 32 32 (-23612) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31481x0_2 : Sum (page 31481) 0 64 5627 := join (a:=0) (n:=32) (m:=32) (z:=29239) (w:=(-23612)) p31481x0_1 p31481x1_2
private theorem p31481x2_3 : Sum (page 31481) 64 32 (-30045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31481x3_4 : Sum (page 31481) 96 32 21341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31481x4_5 : Sum (page 31481) 128 5 (-407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31481x3_5 : Sum (page 31481) 96 37 20934 := join (a:=96) (n:=32) (m:=5) (z:=21341) (w:=(-407)) p31481x3_4 p31481x4_5
private theorem p31481x2_5 : Sum (page 31481) 64 69 (-9111) := join (a:=64) (n:=32) (m:=37) (z:=(-30045)) (w:=20934) p31481x2_3 p31481x3_5
private theorem p31481x0_5 : Sum (page 31481) 0 133 (-3484) := join (a:=0) (n:=64) (m:=69) (z:=5627) (w:=(-9111)) p31481x0_2 p31481x2_5
private theorem r31481 : Mixed 31481 31482 := rect_one (certify (K:=233) (blocks:=133) (s:=(-1641)) (t:=(-3484)) (by decide +kernel) s31481x0_2 p31481x0_5 (by decide +kernel))
private theorem g31481 : Mixed 31482 31489 := from_sparse (skip_interval (n:=7) (w:=0x1ec2e02018102602) (by decide +kernel))
private theorem s31489x0_1 : Sum (candidate 31489) 1 192 927 := checked (by decide +kernel)
private theorem s31489x1_2 : Sum (candidate 31489) 193 41 (-2533) := checked (by decide +kernel)
private theorem s31489x0_2 : Sum (candidate 31489) 1 233 (-1606) := join (a:=1) (n:=192) (m:=41) (z:=927) (w:=(-2533)) s31489x0_1 s31489x1_2
private theorem p31489x0_1 : Sum (page 31489) 0 32 29314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31489x1_2 : Sum (page 31489) 32 32 (-23624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31489x0_2 : Sum (page 31489) 0 64 5690 := join (a:=0) (n:=32) (m:=32) (z:=29314) (w:=(-23624)) p31489x0_1 p31489x1_2
private theorem p31489x2_3 : Sum (page 31489) 64 32 (-30091) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31489x3_4 : Sum (page 31489) 96 32 21286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31489x4_5 : Sum (page 31489) 128 5 (-404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31489x3_5 : Sum (page 31489) 96 37 20882 := join (a:=96) (n:=32) (m:=5) (z:=21286) (w:=(-404)) p31489x3_4 p31489x4_5
private theorem p31489x2_5 : Sum (page 31489) 64 69 (-9209) := join (a:=64) (n:=32) (m:=37) (z:=(-30091)) (w:=20882) p31489x2_3 p31489x3_5
private theorem p31489x0_5 : Sum (page 31489) 0 133 (-3519) := join (a:=0) (n:=64) (m:=69) (z:=5690) (w:=(-9209)) p31489x0_2 p31489x2_5
private theorem r31489 : Mixed 31489 31490 := rect_one (certify (K:=233) (blocks:=133) (s:=(-1606)) (t:=(-3519)) (by decide +kernel) s31489x0_2 p31489x0_5 (by decide +kernel))
private theorem g31489 : Mixed 31490 31511 := from_sparse (skip_interval (n:=21) (w:=0x2288106202028400602368101a02018200a02038101202) (by decide +kernel))
private theorem s31511x0_1 : Sum (candidate 31511) 1 192 931 := checked (by decide +kernel)
private theorem s31511x1_2 : Sum (candidate 31511) 193 41 (-2530) := checked (by decide +kernel)
private theorem s31511x0_2 : Sum (candidate 31511) 1 233 (-1599) := join (a:=1) (n:=192) (m:=41) (z:=931) (w:=(-2530)) s31511x0_1 s31511x1_2
private theorem p31511x0_1 : Sum (page 31511) 0 32 29269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31511x1_2 : Sum (page 31511) 32 32 (-23532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31511x0_2 : Sum (page 31511) 0 64 5737 := join (a:=0) (n:=32) (m:=32) (z:=29269) (w:=(-23532)) p31511x0_1 p31511x1_2
private theorem p31511x2_3 : Sum (page 31511) 64 32 (-30136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31511x3_4 : Sum (page 31511) 96 32 21269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31511x4_5 : Sum (page 31511) 128 5 (-396) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31511x3_5 : Sum (page 31511) 96 37 20873 := join (a:=96) (n:=32) (m:=5) (z:=21269) (w:=(-396)) p31511x3_4 p31511x4_5
private theorem p31511x2_5 : Sum (page 31511) 64 69 (-9263) := join (a:=64) (n:=32) (m:=37) (z:=(-30136)) (w:=20873) p31511x2_3 p31511x3_5
private theorem p31511x0_5 : Sum (page 31511) 0 133 (-3526) := join (a:=0) (n:=64) (m:=69) (z:=5737) (w:=(-9263)) p31511x0_2 p31511x2_5
private theorem r31511 : Mixed 31511 31512 := rect_one (certify (K:=233) (blocks:=133) (s:=(-1599)) (t:=(-3526)) (by decide +kernel) s31511x0_2 p31511x0_5 (by decide +kernel))
private theorem g31511 : Mixed 31512 31513 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s31513x0_1 : Sum (candidate 31513) 1 192 910 := checked (by decide +kernel)
private theorem s31513x1_2 : Sum (candidate 31513) 193 41 (-2523) := checked (by decide +kernel)
private theorem s31513x0_2 : Sum (candidate 31513) 1 233 (-1613) := join (a:=1) (n:=192) (m:=41) (z:=910) (w:=(-2523)) s31513x0_1 s31513x1_2
private theorem p31513x0_1 : Sum (page 31513) 0 32 29265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31513x1_2 : Sum (page 31513) 32 32 (-23502) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31513x0_2 : Sum (page 31513) 0 64 5763 := join (a:=0) (n:=32) (m:=32) (z:=29265) (w:=(-23502)) p31513x0_1 p31513x1_2
private theorem p31513x2_3 : Sum (page 31513) 64 32 (-30128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31513x3_4 : Sum (page 31513) 96 32 21257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31513x4_5 : Sum (page 31513) 128 5 (-404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31513x3_5 : Sum (page 31513) 96 37 20853 := join (a:=96) (n:=32) (m:=5) (z:=21257) (w:=(-404)) p31513x3_4 p31513x4_5
private theorem p31513x2_5 : Sum (page 31513) 64 69 (-9275) := join (a:=64) (n:=32) (m:=37) (z:=(-30128)) (w:=20853) p31513x2_3 p31513x3_5
private theorem p31513x0_5 : Sum (page 31513) 0 133 (-3512) := join (a:=0) (n:=64) (m:=69) (z:=5763) (w:=(-9275)) p31513x0_2 p31513x2_5
private theorem r31513 : Mixed 31513 31514 := rect_one (certify (K:=233) (blocks:=133) (s:=(-1613)) (t:=(-3512)) (by decide +kernel) s31513x0_2 p31513x0_5 (by decide +kernel))
private theorem g31513 : Mixed 31514 31517 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s31517x0_1 : Sum (candidate 31517) 1 192 950 := checked (by decide +kernel)
private theorem s31517x1_2 : Sum (candidate 31517) 193 42 (-2499) := checked (by decide +kernel)
private theorem s31517x0_2 : Sum (candidate 31517) 1 234 (-1549) := join (a:=1) (n:=192) (m:=42) (z:=950) (w:=(-2499)) s31517x0_1 s31517x1_2
private theorem p31517x0_1 : Sum (page 31517) 0 32 29272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31517x1_2 : Sum (page 31517) 32 32 (-23541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31517x0_2 : Sum (page 31517) 0 64 5731 := join (a:=0) (n:=32) (m:=32) (z:=29272) (w:=(-23541)) p31517x0_1 p31517x1_2
private theorem p31517x2_3 : Sum (page 31517) 64 32 (-30171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31517x3_4 : Sum (page 31517) 96 32 21276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31517x4_5 : Sum (page 31517) 128 4 5884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31517x3_5 : Sum (page 31517) 96 36 27160 := join (a:=96) (n:=32) (m:=4) (z:=21276) (w:=5884) p31517x3_4 p31517x4_5
private theorem p31517x2_5 : Sum (page 31517) 64 68 (-3011) := join (a:=64) (n:=32) (m:=36) (z:=(-30171)) (w:=27160) p31517x2_3 p31517x3_5
private theorem p31517x0_5 : Sum (page 31517) 0 132 2720 := join (a:=0) (n:=64) (m:=68) (z:=5731) (w:=(-3011)) p31517x0_2 p31517x2_5
private theorem r31517 : Mixed 31517 31518 := rect_one (certify (K:=234) (blocks:=132) (s:=(-1549)) (t:=2720) (by decide +kernel) s31517x0_2 p31517x0_5 (by decide +kernel))
private theorem g31517 : Mixed 31518 31531 := from_sparse (skip_interval (n:=13) (w:=0x21482012020c8103a02018805602) (by decide +kernel))
private theorem s31531x0_1 : Sum (candidate 31531) 1 192 858 := checked (by decide +kernel)
private theorem s31531x1_2 : Sum (candidate 31531) 193 42 (-2498) := checked (by decide +kernel)
private theorem s31531x0_2 : Sum (candidate 31531) 1 234 (-1640) := join (a:=1) (n:=192) (m:=42) (z:=858) (w:=(-2498)) s31531x0_1 s31531x1_2
private theorem p31531x0_1 : Sum (page 31531) 0 32 29253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31531x1_2 : Sum (page 31531) 32 32 (-23545) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31531x0_2 : Sum (page 31531) 0 64 5708 := join (a:=0) (n:=32) (m:=32) (z:=29253) (w:=(-23545)) p31531x0_1 p31531x1_2
private theorem p31531x2_3 : Sum (page 31531) 64 32 (-30030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31531x3_4 : Sum (page 31531) 96 32 21262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31531x4_5 : Sum (page 31531) 128 4 5871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31531x3_5 : Sum (page 31531) 96 36 27133 := join (a:=96) (n:=32) (m:=4) (z:=21262) (w:=5871) p31531x3_4 p31531x4_5
private theorem p31531x2_5 : Sum (page 31531) 64 68 (-2897) := join (a:=64) (n:=32) (m:=36) (z:=(-30030)) (w:=27133) p31531x2_3 p31531x3_5
private theorem p31531x0_5 : Sum (page 31531) 0 132 2811 := join (a:=0) (n:=64) (m:=68) (z:=5708) (w:=(-2897)) p31531x0_2 p31531x2_5
private theorem r31531 : Mixed 31531 31532 := rect_one (certify (K:=234) (blocks:=132) (s:=(-1640)) (t:=2811) (by decide +kernel) s31531x0_2 p31531x0_5 (by decide +kernel))
private theorem g31531 : Mixed 31532 31541 := from_sparse (skip_interval (n:=9) (w:=0x4018081610028080604) (by decide +kernel))
private theorem s31541x0_1 : Sum (candidate 31541) 1 192 734 := checked (by decide +kernel)
private theorem s31541x1_2 : Sum (candidate 31541) 193 42 (-2479) := checked (by decide +kernel)
private theorem s31541x0_2 : Sum (candidate 31541) 1 234 (-1745) := join (a:=1) (n:=192) (m:=42) (z:=734) (w:=(-2479)) s31541x0_1 s31541x1_2
private theorem p31541x0_1 : Sum (page 31541) 0 32 29191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31541x1_2 : Sum (page 31541) 32 32 (-23546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31541x0_2 : Sum (page 31541) 0 64 5645 := join (a:=0) (n:=32) (m:=32) (z:=29191) (w:=(-23546)) p31541x0_1 p31541x1_2
private theorem p31541x2_3 : Sum (page 31541) 64 32 (-29943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31541x3_4 : Sum (page 31541) 96 32 21337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31541x4_5 : Sum (page 31541) 128 4 5877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31541x3_5 : Sum (page 31541) 96 36 27214 := join (a:=96) (n:=32) (m:=4) (z:=21337) (w:=5877) p31541x3_4 p31541x4_5
private theorem p31541x2_5 : Sum (page 31541) 64 68 (-2729) := join (a:=64) (n:=32) (m:=36) (z:=(-29943)) (w:=27214) p31541x2_3 p31541x3_5
private theorem p31541x0_5 : Sum (page 31541) 0 132 2916 := join (a:=0) (n:=64) (m:=68) (z:=5645) (w:=(-2729)) p31541x0_2 p31541x2_5
private theorem r31541 : Mixed 31541 31542 := rect_one (certify (K:=234) (blocks:=132) (s:=(-1745)) (t:=2916) (by decide +kernel) s31541x0_2 p31541x0_5 (by decide +kernel))
private theorem g31541 : Mixed 31542 31543 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s31543x0_1 : Sum (candidate 31543) 1 192 744 := checked (by decide +kernel)
private theorem s31543x1_2 : Sum (candidate 31543) 193 42 (-2474) := checked (by decide +kernel)
private theorem s31543x0_2 : Sum (candidate 31543) 1 234 (-1730) := join (a:=1) (n:=192) (m:=42) (z:=744) (w:=(-2474)) s31543x0_1 s31543x1_2
private theorem p31543x0_1 : Sum (page 31543) 0 32 29208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31543x1_2 : Sum (page 31543) 32 32 (-23564) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31543x0_2 : Sum (page 31543) 0 64 5644 := join (a:=0) (n:=32) (m:=32) (z:=29208) (w:=(-23564)) p31543x0_1 p31543x1_2
private theorem p31543x2_3 : Sum (page 31543) 64 32 (-29962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31543x3_4 : Sum (page 31543) 96 32 21336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31543x4_5 : Sum (page 31543) 128 4 5883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31543x3_5 : Sum (page 31543) 96 36 27219 := join (a:=96) (n:=32) (m:=4) (z:=21336) (w:=5883) p31543x3_4 p31543x4_5
private theorem p31543x2_5 : Sum (page 31543) 64 68 (-2743) := join (a:=64) (n:=32) (m:=36) (z:=(-29962)) (w:=27219) p31543x2_3 p31543x3_5
private theorem p31543x0_5 : Sum (page 31543) 0 132 2901 := join (a:=0) (n:=64) (m:=68) (z:=5644) (w:=(-2743)) p31543x0_2 p31543x2_5
private theorem r31543 : Mixed 31543 31544 := rect_one (certify (K:=234) (blocks:=132) (s:=(-1730)) (t:=2901) (by decide +kernel) s31543x0_2 p31543x0_5 (by decide +kernel))
private theorem g31543 : Mixed 31544 31547 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s31547x0_1 : Sum (candidate 31547) 1 192 828 := checked (by decide +kernel)
private theorem s31547x1_2 : Sum (candidate 31547) 193 42 (-2509) := checked (by decide +kernel)
private theorem s31547x0_2 : Sum (candidate 31547) 1 234 (-1681) := join (a:=1) (n:=192) (m:=42) (z:=828) (w:=(-2509)) s31547x0_1 s31547x1_2
private theorem p31547x0_1 : Sum (page 31547) 0 32 29171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31547x1_2 : Sum (page 31547) 32 32 (-23538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31547x0_2 : Sum (page 31547) 0 64 5633 := join (a:=0) (n:=32) (m:=32) (z:=29171) (w:=(-23538)) p31547x0_1 p31547x1_2
private theorem p31547x2_3 : Sum (page 31547) 64 32 (-29967) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31547x3_4 : Sum (page 31547) 96 32 21321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31547x4_5 : Sum (page 31547) 128 4 5865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31547x3_5 : Sum (page 31547) 96 36 27186 := join (a:=96) (n:=32) (m:=4) (z:=21321) (w:=5865) p31547x3_4 p31547x4_5
private theorem p31547x2_5 : Sum (page 31547) 64 68 (-2781) := join (a:=64) (n:=32) (m:=36) (z:=(-29967)) (w:=27186) p31547x2_3 p31547x3_5
private theorem p31547x0_5 : Sum (page 31547) 0 132 2852 := join (a:=0) (n:=64) (m:=68) (z:=5633) (w:=(-2781)) p31547x0_2 p31547x2_5
private theorem r31547 : Mixed 31547 31548 := rect_one (certify (K:=234) (blocks:=132) (s:=(-1681)) (t:=2852) (by decide +kernel) s31547x0_2 p31547x0_5 (by decide +kernel))
private theorem g31547 : Mixed 31548 31567 := from_sparse (skip_interval (n:=19) (w:=0x80a040d8084a08058080604028091640018080e04) (by decide +kernel))
private theorem s31567x0_1 : Sum (candidate 31567) 1 192 768 := checked (by decide +kernel)
private theorem s31567x1_2 : Sum (candidate 31567) 193 42 (-2492) := checked (by decide +kernel)
private theorem s31567x0_2 : Sum (candidate 31567) 1 234 (-1724) := join (a:=1) (n:=192) (m:=42) (z:=768) (w:=(-2492)) s31567x0_1 s31567x1_2
private theorem p31567x0_1 : Sum (page 31567) 0 32 29224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31567x1_2 : Sum (page 31567) 32 32 (-23451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31567x0_2 : Sum (page 31567) 0 64 5773 := join (a:=0) (n:=32) (m:=32) (z:=29224) (w:=(-23451)) p31567x0_1 p31567x1_2
private theorem p31567x2_3 : Sum (page 31567) 64 32 (-30050) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31567x3_4 : Sum (page 31567) 96 32 21286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31567x4_5 : Sum (page 31567) 128 4 5886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31567x3_5 : Sum (page 31567) 96 36 27172 := join (a:=96) (n:=32) (m:=4) (z:=21286) (w:=5886) p31567x3_4 p31567x4_5
private theorem p31567x2_5 : Sum (page 31567) 64 68 (-2878) := join (a:=64) (n:=32) (m:=36) (z:=(-30050)) (w:=27172) p31567x2_3 p31567x3_5
private theorem p31567x0_5 : Sum (page 31567) 0 132 2895 := join (a:=0) (n:=64) (m:=68) (z:=5773) (w:=(-2878)) p31567x0_2 p31567x2_5
private theorem r31567 : Mixed 31567 31568 := rect_one (certify (K:=234) (blocks:=132) (s:=(-1724)) (t:=2895) (by decide +kernel) s31567x0_2 p31567x0_5 (by decide +kernel))
private theorem g31567 : Mixed 31568 31573 := from_sparse (skip_interval (n:=5) (w:=0x4418080610) (by decide +kernel))
private theorem s31573x0_1 : Sum (candidate 31573) 1 192 857 := checked (by decide +kernel)
private theorem s31573x1_2 : Sum (candidate 31573) 193 42 (-2505) := checked (by decide +kernel)
private theorem s31573x0_2 : Sum (candidate 31573) 1 234 (-1648) := join (a:=1) (n:=192) (m:=42) (z:=857) (w:=(-2505)) s31573x0_1 s31573x1_2
private theorem p31573x0_1 : Sum (page 31573) 0 32 29173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31573x1_2 : Sum (page 31573) 32 32 (-23510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31573x0_2 : Sum (page 31573) 0 64 5663 := join (a:=0) (n:=32) (m:=32) (z:=29173) (w:=(-23510)) p31573x0_1 p31573x1_2
private theorem p31573x2_3 : Sum (page 31573) 64 32 (-30014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31573x3_4 : Sum (page 31573) 96 32 21293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31573x4_5 : Sum (page 31573) 128 4 5877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31573x3_5 : Sum (page 31573) 96 36 27170 := join (a:=96) (n:=32) (m:=4) (z:=21293) (w:=5877) p31573x3_4 p31573x4_5
private theorem p31573x2_5 : Sum (page 31573) 64 68 (-2844) := join (a:=64) (n:=32) (m:=36) (z:=(-30014)) (w:=27170) p31573x2_3 p31573x3_5
private theorem p31573x0_5 : Sum (page 31573) 0 132 2819 := join (a:=0) (n:=64) (m:=68) (z:=5663) (w:=(-2844)) p31573x0_2 p31573x2_5
private theorem r31573 : Mixed 31573 31574 := rect_one (certify (K:=234) (blocks:=132) (s:=(-1648)) (t:=2819) (by decide +kernel) s31573x0_2 p31573x0_5 (by decide +kernel))
private theorem g31573 : Mixed 31574 31583 := from_sparse (skip_interval (n:=9) (w:=0x2048102e02038200602) (by decide +kernel))
private theorem s31583x0_1 : Sum (candidate 31583) 1 192 844 := checked (by decide +kernel)
private theorem s31583x1_2 : Sum (candidate 31583) 193 42 (-2499) := checked (by decide +kernel)
private theorem s31583x0_2 : Sum (candidate 31583) 1 234 (-1655) := join (a:=1) (n:=192) (m:=42) (z:=844) (w:=(-2499)) s31583x0_1 s31583x1_2
private theorem p31583x0_1 : Sum (page 31583) 0 32 29105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31583x1_2 : Sum (page 31583) 32 32 (-23505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31583x0_2 : Sum (page 31583) 0 64 5600 := join (a:=0) (n:=32) (m:=32) (z:=29105) (w:=(-23505)) p31583x0_1 p31583x1_2
private theorem p31583x2_3 : Sum (page 31583) 64 32 (-29982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31583x3_4 : Sum (page 31583) 96 32 21331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31583x4_5 : Sum (page 31583) 128 4 5877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31583x3_5 : Sum (page 31583) 96 36 27208 := join (a:=96) (n:=32) (m:=4) (z:=21331) (w:=5877) p31583x3_4 p31583x4_5
private theorem p31583x2_5 : Sum (page 31583) 64 68 (-2774) := join (a:=64) (n:=32) (m:=36) (z:=(-29982)) (w:=27208) p31583x2_3 p31583x3_5
private theorem p31583x0_5 : Sum (page 31583) 0 132 2826 := join (a:=0) (n:=64) (m:=68) (z:=5600) (w:=(-2774)) p31583x0_2 p31583x2_5
private theorem r31583 : Mixed 31583 31584 := rect_one (certify (K:=234) (blocks:=132) (s:=(-1655)) (t:=2826) (by decide +kernel) s31583x0_2 p31583x0_5 (by decide +kernel))
private theorem g31583 : Mixed 31584 31601 := from_sparse (skip_interval (n:=17) (w:=0x10048082604028080608038083e04018080a20) (by decide +kernel))
private theorem s31601x0_1 : Sum (candidate 31601) 1 192 886 := checked (by decide +kernel)
private theorem s31601x1_2 : Sum (candidate 31601) 193 42 (-2501) := checked (by decide +kernel)
private theorem s31601x0_2 : Sum (candidate 31601) 1 234 (-1615) := join (a:=1) (n:=192) (m:=42) (z:=886) (w:=(-2501)) s31601x0_1 s31601x1_2
private theorem p31601x0_1 : Sum (page 31601) 0 32 29117 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31601x1_2 : Sum (page 31601) 32 32 (-23477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31601x0_2 : Sum (page 31601) 0 64 5640 := join (a:=0) (n:=32) (m:=32) (z:=29117) (w:=(-23477)) p31601x0_1 p31601x1_2
private theorem p31601x2_3 : Sum (page 31601) 64 32 (-30026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31601x3_4 : Sum (page 31601) 96 32 21292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31601x4_5 : Sum (page 31601) 128 4 5880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31601x3_5 : Sum (page 31601) 96 36 27172 := join (a:=96) (n:=32) (m:=4) (z:=21292) (w:=5880) p31601x3_4 p31601x4_5
private theorem p31601x2_5 : Sum (page 31601) 64 68 (-2854) := join (a:=64) (n:=32) (m:=36) (z:=(-30026)) (w:=27172) p31601x2_3 p31601x3_5
private theorem p31601x0_5 : Sum (page 31601) 0 132 2786 := join (a:=0) (n:=64) (m:=68) (z:=5640) (w:=(-2854)) p31601x0_2 p31601x2_5
private theorem r31601 : Mixed 31601 31602 := rect_one (certify (K:=234) (blocks:=132) (s:=(-1615)) (t:=2786) (by decide +kernel) s31601x0_2 p31601x0_5 (by decide +kernel))
private theorem g31601 : Mixed 31602 31607 := from_sparse (skip_interval (n:=5) (w:=0x2018101602) (by decide +kernel))
private theorem s31607x0_1 : Sum (candidate 31607) 1 192 900 := checked (by decide +kernel)
private theorem s31607x1_2 : Sum (candidate 31607) 193 42 (-2559) := checked (by decide +kernel)
private theorem s31607x0_2 : Sum (candidate 31607) 1 234 (-1659) := join (a:=1) (n:=192) (m:=42) (z:=900) (w:=(-2559)) s31607x0_1 s31607x1_2
private theorem p31607x0_1 : Sum (page 31607) 0 32 29125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31607x1_2 : Sum (page 31607) 32 32 (-23433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31607x0_2 : Sum (page 31607) 0 64 5692 := join (a:=0) (n:=32) (m:=32) (z:=29125) (w:=(-23433)) p31607x0_1 p31607x1_2
private theorem p31607x2_3 : Sum (page 31607) 64 32 (-29970) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31607x3_4 : Sum (page 31607) 96 32 21231 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31607x4_5 : Sum (page 31607) 128 4 5877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31607x3_5 : Sum (page 31607) 96 36 27108 := join (a:=96) (n:=32) (m:=4) (z:=21231) (w:=5877) p31607x3_4 p31607x4_5
private theorem p31607x2_5 : Sum (page 31607) 64 68 (-2862) := join (a:=64) (n:=32) (m:=36) (z:=(-29970)) (w:=27108) p31607x2_3 p31607x3_5
private theorem p31607x0_5 : Sum (page 31607) 0 132 2830 := join (a:=0) (n:=64) (m:=68) (z:=5692) (w:=(-2862)) p31607x0_2 p31607x2_5
private theorem r31607 : Mixed 31607 31608 := rect_one (certify (K:=234) (blocks:=132) (s:=(-1659)) (t:=2830) (by decide +kernel) s31607x0_2 p31607x0_5 (by decide +kernel))
private theorem g31607 : Mixed 31608 31627 := from_sparse (skip_interval (n:=19) (w:=0x8fa0801808ce0403808368002808ca04018089208) (by decide +kernel))
private theorem s31627x0_1 : Sum (candidate 31627) 1 192 945 := checked (by decide +kernel)
private theorem s31627x1_2 : Sum (candidate 31627) 193 41 (-2540) := checked (by decide +kernel)
private theorem s31627x0_2 : Sum (candidate 31627) 1 233 (-1595) := join (a:=1) (n:=192) (m:=41) (z:=945) (w:=(-2540)) s31627x0_1 s31627x1_2
private theorem p31627x0_1 : Sum (page 31627) 0 32 29118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31627x1_2 : Sum (page 31627) 32 32 (-23522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31627x0_2 : Sum (page 31627) 0 64 5596 := join (a:=0) (n:=32) (m:=32) (z:=29118) (w:=(-23522)) p31627x0_1 p31627x1_2
private theorem p31627x2_3 : Sum (page 31627) 64 32 (-29915) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31627x3_4 : Sum (page 31627) 96 32 21187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31627x4_5 : Sum (page 31627) 128 4 5893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31627x3_5 : Sum (page 31627) 96 36 27080 := join (a:=96) (n:=32) (m:=4) (z:=21187) (w:=5893) p31627x3_4 p31627x4_5
private theorem p31627x2_5 : Sum (page 31627) 64 68 (-2835) := join (a:=64) (n:=32) (m:=36) (z:=(-29915)) (w:=27080) p31627x2_3 p31627x3_5
private theorem p31627x0_5 : Sum (page 31627) 0 132 2761 := join (a:=0) (n:=64) (m:=68) (z:=5596) (w:=(-2835)) p31627x0_2 p31627x2_5
private theorem r31627 : Mixed 31627 31628 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1595)) (t:=2761) (by decide +kernel) s31627x0_2 p31627x0_5 (by decide +kernel))
private theorem g31627 : Mixed 31628 31643 := from_sparse (skip_interval (n:=15) (w:=0x806080e8082204048080e10178080604) (by decide +kernel))
private theorem s31643x0_1 : Sum (candidate 31643) 1 192 892 := checked (by decide +kernel)
private theorem s31643x1_2 : Sum (candidate 31643) 193 41 (-2530) := checked (by decide +kernel)
private theorem s31643x0_2 : Sum (candidate 31643) 1 233 (-1638) := join (a:=1) (n:=192) (m:=41) (z:=892) (w:=(-2530)) s31643x0_1 s31643x1_2
private theorem p31643x0_1 : Sum (page 31643) 0 32 29151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31643x1_2 : Sum (page 31643) 32 32 (-23453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31643x0_2 : Sum (page 31643) 0 64 5698 := join (a:=0) (n:=32) (m:=32) (z:=29151) (w:=(-23453)) p31643x0_1 p31643x1_2
private theorem p31643x2_3 : Sum (page 31643) 64 32 (-29988) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31643x3_4 : Sum (page 31643) 96 32 21221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31643x4_5 : Sum (page 31643) 128 4 5873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31643x3_5 : Sum (page 31643) 96 36 27094 := join (a:=96) (n:=32) (m:=4) (z:=21221) (w:=5873) p31643x3_4 p31643x4_5
private theorem p31643x2_5 : Sum (page 31643) 64 68 (-2894) := join (a:=64) (n:=32) (m:=36) (z:=(-29988)) (w:=27094) p31643x2_3 p31643x3_5
private theorem p31643x0_5 : Sum (page 31643) 0 132 2804 := join (a:=0) (n:=64) (m:=68) (z:=5698) (w:=(-2894)) p31643x0_2 p31643x2_5
private theorem r31643 : Mixed 31643 31644 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1638)) (t:=2804) (by decide +kernel) s31643x0_2 p31643x0_5 (by decide +kernel))
private theorem g31643 : Mixed 31644 31649 := from_sparse (skip_interval (n:=5) (w:=0x20018080a04) (by decide +kernel))
private theorem s31649x0_1 : Sum (candidate 31649) 1 192 845 := checked (by decide +kernel)
private theorem s31649x1_2 : Sum (candidate 31649) 193 41 (-2522) := checked (by decide +kernel)
private theorem s31649x0_2 : Sum (candidate 31649) 1 233 (-1677) := join (a:=1) (n:=192) (m:=41) (z:=845) (w:=(-2522)) s31649x0_1 s31649x1_2
private theorem p31649x0_1 : Sum (page 31649) 0 32 29102 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31649x1_2 : Sum (page 31649) 32 32 (-23411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31649x0_2 : Sum (page 31649) 0 64 5691 := join (a:=0) (n:=32) (m:=32) (z:=29102) (w:=(-23411)) p31649x0_1 p31649x1_2
private theorem p31649x2_3 : Sum (page 31649) 64 32 (-29947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31649x3_4 : Sum (page 31649) 96 32 21245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31649x4_5 : Sum (page 31649) 128 4 5854 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31649x3_5 : Sum (page 31649) 96 36 27099 := join (a:=96) (n:=32) (m:=4) (z:=21245) (w:=5854) p31649x3_4 p31649x4_5
private theorem p31649x2_5 : Sum (page 31649) 64 68 (-2848) := join (a:=64) (n:=32) (m:=36) (z:=(-29947)) (w:=27099) p31649x2_3 p31649x3_5
private theorem p31649x0_5 : Sum (page 31649) 0 132 2843 := join (a:=0) (n:=64) (m:=68) (z:=5691) (w:=(-2848)) p31649x0_2 p31649x2_5
private theorem r31649 : Mixed 31649 31650 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1677)) (t:=2843) (by decide +kernel) s31649x0_2 p31649x0_5 (by decide +kernel))
private theorem g31649 : Mixed 31650 31657 := from_sparse (skip_interval (n:=7) (w:=0x200a02048103e02) (by decide +kernel))
private theorem s31657x0_1 : Sum (candidate 31657) 1 192 831 := checked (by decide +kernel)
private theorem s31657x1_2 : Sum (candidate 31657) 193 41 (-2483) := checked (by decide +kernel)
private theorem s31657x0_2 : Sum (candidate 31657) 1 233 (-1652) := join (a:=1) (n:=192) (m:=41) (z:=831) (w:=(-2483)) s31657x0_1 s31657x1_2
private theorem p31657x0_1 : Sum (page 31657) 0 32 29079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31657x1_2 : Sum (page 31657) 32 32 (-23457) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31657x0_2 : Sum (page 31657) 0 64 5622 := join (a:=0) (n:=32) (m:=32) (z:=29079) (w:=(-23457)) p31657x0_1 p31657x1_2
private theorem p31657x2_3 : Sum (page 31657) 64 32 (-29892) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31657x3_4 : Sum (page 31657) 96 32 21243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31657x4_5 : Sum (page 31657) 128 4 5845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31657x3_5 : Sum (page 31657) 96 36 27088 := join (a:=96) (n:=32) (m:=4) (z:=21243) (w:=5845) p31657x3_4 p31657x4_5
private theorem p31657x2_5 : Sum (page 31657) 64 68 (-2804) := join (a:=64) (n:=32) (m:=36) (z:=(-29892)) (w:=27088) p31657x2_3 p31657x3_5
private theorem p31657x0_5 : Sum (page 31657) 0 132 2818 := join (a:=0) (n:=64) (m:=68) (z:=5622) (w:=(-2804)) p31657x0_2 p31657x2_5
private theorem r31657 : Mixed 31657 31658 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1652)) (t:=2818) (by decide +kernel) s31657x0_2 p31657x0_5 (by decide +kernel))
private theorem g31657 : Mixed 31658 31663 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s31663x0_1 : Sum (candidate 31663) 1 192 834 := checked (by decide +kernel)
private theorem s31663x1_2 : Sum (candidate 31663) 193 41 (-2510) := checked (by decide +kernel)
private theorem s31663x0_2 : Sum (candidate 31663) 1 233 (-1676) := join (a:=1) (n:=192) (m:=41) (z:=834) (w:=(-2510)) s31663x0_1 s31663x1_2
private theorem p31663x0_1 : Sum (page 31663) 0 32 29066 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31663x1_2 : Sum (page 31663) 32 32 (-23451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31663x0_2 : Sum (page 31663) 0 64 5615 := join (a:=0) (n:=32) (m:=32) (z:=29066) (w:=(-23451)) p31663x0_1 p31663x1_2
private theorem p31663x2_3 : Sum (page 31663) 64 32 (-29865) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31663x3_4 : Sum (page 31663) 96 32 21239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31663x4_5 : Sum (page 31663) 128 4 5853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31663x3_5 : Sum (page 31663) 96 36 27092 := join (a:=96) (n:=32) (m:=4) (z:=21239) (w:=5853) p31663x3_4 p31663x4_5
private theorem p31663x2_5 : Sum (page 31663) 64 68 (-2773) := join (a:=64) (n:=32) (m:=36) (z:=(-29865)) (w:=27092) p31663x2_3 p31663x3_5
private theorem p31663x0_5 : Sum (page 31663) 0 132 2842 := join (a:=0) (n:=64) (m:=68) (z:=5615) (w:=(-2773)) p31663x0_2 p31663x2_5
private theorem r31663 : Mixed 31663 31664 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1676)) (t:=2842) (by decide +kernel) s31663x0_2 p31663x0_5 (by decide +kernel))
private theorem g31663 : Mixed 31664 31667 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s31667x0_1 : Sum (candidate 31667) 1 192 814 := checked (by decide +kernel)
private theorem s31667x1_2 : Sum (candidate 31667) 193 41 (-2480) := checked (by decide +kernel)
private theorem s31667x0_2 : Sum (candidate 31667) 1 233 (-1666) := join (a:=1) (n:=192) (m:=41) (z:=814) (w:=(-2480)) s31667x0_1 s31667x1_2
private theorem p31667x0_1 : Sum (page 31667) 0 32 29059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31667x1_2 : Sum (page 31667) 32 32 (-23443) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31667x0_2 : Sum (page 31667) 0 64 5616 := join (a:=0) (n:=32) (m:=32) (z:=29059) (w:=(-23443)) p31667x0_1 p31667x1_2
private theorem p31667x2_3 : Sum (page 31667) 64 32 (-29882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31667x3_4 : Sum (page 31667) 96 32 21254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31667x4_5 : Sum (page 31667) 128 4 5844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31667x3_5 : Sum (page 31667) 96 36 27098 := join (a:=96) (n:=32) (m:=4) (z:=21254) (w:=5844) p31667x3_4 p31667x4_5
private theorem p31667x2_5 : Sum (page 31667) 64 68 (-2784) := join (a:=64) (n:=32) (m:=36) (z:=(-29882)) (w:=27098) p31667x2_3 p31667x3_5
private theorem p31667x0_5 : Sum (page 31667) 0 132 2832 := join (a:=0) (n:=64) (m:=68) (z:=5616) (w:=(-2784)) p31667x0_2 p31667x2_5
private theorem r31667 : Mixed 31667 31668 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1666)) (t:=2832) (by decide +kernel) s31667x0_2 p31667x0_5 (by decide +kernel))
private theorem g31667 : Mixed 31668 31687 := from_sparse (skip_interval (n:=19) (w:=0x80a04018081a402780806040c8082608288081604) (by decide +kernel))
private theorem s31687x0_1 : Sum (candidate 31687) 1 192 833 := checked (by decide +kernel)
private theorem s31687x1_2 : Sum (candidate 31687) 193 41 (-2492) := checked (by decide +kernel)
private theorem s31687x0_2 : Sum (candidate 31687) 1 233 (-1659) := join (a:=1) (n:=192) (m:=41) (z:=833) (w:=(-2492)) s31687x0_1 s31687x1_2
private theorem p31687x0_1 : Sum (page 31687) 0 32 29094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31687x1_2 : Sum (page 31687) 32 32 (-23416) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31687x0_2 : Sum (page 31687) 0 64 5678 := join (a:=0) (n:=32) (m:=32) (z:=29094) (w:=(-23416)) p31687x0_1 p31687x1_2
private theorem p31687x2_3 : Sum (page 31687) 64 32 (-29935) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31687x3_4 : Sum (page 31687) 96 32 21234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31687x4_5 : Sum (page 31687) 128 4 5848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31687x3_5 : Sum (page 31687) 96 36 27082 := join (a:=96) (n:=32) (m:=4) (z:=21234) (w:=5848) p31687x3_4 p31687x4_5
private theorem p31687x2_5 : Sum (page 31687) 64 68 (-2853) := join (a:=64) (n:=32) (m:=36) (z:=(-29935)) (w:=27082) p31687x2_3 p31687x3_5
private theorem p31687x0_5 : Sum (page 31687) 0 132 2825 := join (a:=0) (n:=64) (m:=68) (z:=5678) (w:=(-2853)) p31687x0_2 p31687x2_5
private theorem r31687 : Mixed 31687 31688 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1659)) (t:=2825) (by decide +kernel) s31687x0_2 p31687x0_5 (by decide +kernel))
private theorem g31687 : Mixed 31688 31699 := from_sparse (skip_interval (n:=11) (w:=0x83a10018085204058081208) (by decide +kernel))
private theorem s31699x0_1 : Sum (candidate 31699) 1 192 896 := checked (by decide +kernel)
private theorem s31699x1_2 : Sum (candidate 31699) 193 41 (-2498) := checked (by decide +kernel)
private theorem s31699x0_2 : Sum (candidate 31699) 1 233 (-1602) := join (a:=1) (n:=192) (m:=41) (z:=896) (w:=(-2498)) s31699x0_1 s31699x1_2
private theorem p31699x0_1 : Sum (page 31699) 0 32 28992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31699x1_2 : Sum (page 31699) 32 32 (-23446) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31699x0_2 : Sum (page 31699) 0 64 5546 := join (a:=0) (n:=32) (m:=32) (z:=28992) (w:=(-23446)) p31699x0_1 p31699x1_2
private theorem p31699x2_3 : Sum (page 31699) 64 32 (-29885) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31699x3_4 : Sum (page 31699) 96 32 21252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31699x4_5 : Sum (page 31699) 128 4 5855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31699x3_5 : Sum (page 31699) 96 36 27107 := join (a:=96) (n:=32) (m:=4) (z:=21252) (w:=5855) p31699x3_4 p31699x4_5
private theorem p31699x2_5 : Sum (page 31699) 64 68 (-2778) := join (a:=64) (n:=32) (m:=36) (z:=(-29885)) (w:=27107) p31699x2_3 p31699x3_5
private theorem p31699x0_5 : Sum (page 31699) 0 132 2768 := join (a:=0) (n:=64) (m:=68) (z:=5546) (w:=(-2778)) p31699x0_2 p31699x2_5
private theorem r31699 : Mixed 31699 31700 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1602)) (t:=2768) (by decide +kernel) s31699x0_2 p31699x0_5 (by decide +kernel))
private theorem g31699 : Mixed 31700 31721 := from_sparse (skip_interval (n:=21) (w:=0x8018080e04028080620098084a04048080a08188080604) (by decide +kernel))
private theorem s31721x0_1 : Sum (candidate 31721) 1 192 849 := checked (by decide +kernel)
private theorem s31721x1_2 : Sum (candidate 31721) 193 41 (-2527) := checked (by decide +kernel)
private theorem s31721x0_2 : Sum (candidate 31721) 1 233 (-1678) := join (a:=1) (n:=192) (m:=41) (z:=849) (w:=(-2527)) s31721x0_1 s31721x1_2
private theorem p31721x0_1 : Sum (page 31721) 0 32 29051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31721x1_2 : Sum (page 31721) 32 32 (-23359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31721x0_2 : Sum (page 31721) 0 64 5692 := join (a:=0) (n:=32) (m:=32) (z:=29051) (w:=(-23359)) p31721x0_1 p31721x1_2
private theorem p31721x2_3 : Sum (page 31721) 64 32 (-29875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31721x3_4 : Sum (page 31721) 96 32 21174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31721x4_5 : Sum (page 31721) 128 4 5853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31721x3_5 : Sum (page 31721) 96 36 27027 := join (a:=96) (n:=32) (m:=4) (z:=21174) (w:=5853) p31721x3_4 p31721x4_5
private theorem p31721x2_5 : Sum (page 31721) 64 68 (-2848) := join (a:=64) (n:=32) (m:=36) (z:=(-29875)) (w:=27027) p31721x2_3 p31721x3_5
private theorem p31721x0_5 : Sum (page 31721) 0 132 2844 := join (a:=0) (n:=64) (m:=68) (z:=5692) (w:=(-2848)) p31721x0_2 p31721x2_5
private theorem r31721 : Mixed 31721 31722 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1678)) (t:=2844) (by decide +kernel) s31721x0_2 p31721x0_5 (by decide +kernel))
private theorem g31721 : Mixed 31722 31723 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s31723x0_1 : Sum (candidate 31723) 1 192 856 := checked (by decide +kernel)
private theorem s31723x1_2 : Sum (candidate 31723) 193 41 (-2537) := checked (by decide +kernel)
private theorem s31723x0_2 : Sum (candidate 31723) 1 233 (-1681) := join (a:=1) (n:=192) (m:=41) (z:=856) (w:=(-2537)) s31723x0_1 s31723x1_2
private theorem p31723x0_1 : Sum (page 31723) 0 32 29049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31723x1_2 : Sum (page 31723) 32 32 (-23351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31723x0_2 : Sum (page 31723) 0 64 5698 := join (a:=0) (n:=32) (m:=32) (z:=29049) (w:=(-23351)) p31723x0_1 p31723x1_2
private theorem p31723x2_3 : Sum (page 31723) 64 32 (-29854) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31723x3_4 : Sum (page 31723) 96 32 21155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31723x4_5 : Sum (page 31723) 128 4 5848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31723x3_5 : Sum (page 31723) 96 36 27003 := join (a:=96) (n:=32) (m:=4) (z:=21155) (w:=5848) p31723x3_4 p31723x4_5
private theorem p31723x2_5 : Sum (page 31723) 64 68 (-2851) := join (a:=64) (n:=32) (m:=36) (z:=(-29854)) (w:=27003) p31723x2_3 p31723x3_5
private theorem p31723x0_5 : Sum (page 31723) 0 132 2847 := join (a:=0) (n:=64) (m:=68) (z:=5698) (w:=(-2851)) p31723x0_2 p31723x2_5
private theorem r31723 : Mixed 31723 31724 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1681)) (t:=2847) (by decide +kernel) s31723x0_2 p31723x0_5 (by decide +kernel))
private theorem g31723 : Mixed 31724 31727 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s31727x0_1 : Sum (candidate 31727) 1 192 855 := checked (by decide +kernel)
private theorem s31727x1_2 : Sum (candidate 31727) 193 41 (-2505) := checked (by decide +kernel)
private theorem s31727x0_2 : Sum (candidate 31727) 1 233 (-1650) := join (a:=1) (n:=192) (m:=41) (z:=855) (w:=(-2505)) s31727x0_1 s31727x1_2
private theorem p31727x0_1 : Sum (page 31727) 0 32 28972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31727x1_2 : Sum (page 31727) 32 32 (-23309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31727x0_2 : Sum (page 31727) 0 64 5663 := join (a:=0) (n:=32) (m:=32) (z:=28972) (w:=(-23309)) p31727x0_1 p31727x1_2
private theorem p31727x2_3 : Sum (page 31727) 64 32 (-29845) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31727x3_4 : Sum (page 31727) 96 32 21142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31727x4_5 : Sum (page 31727) 128 4 5856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31727x3_5 : Sum (page 31727) 96 36 26998 := join (a:=96) (n:=32) (m:=4) (z:=21142) (w:=5856) p31727x3_4 p31727x4_5
private theorem p31727x2_5 : Sum (page 31727) 64 68 (-2847) := join (a:=64) (n:=32) (m:=36) (z:=(-29845)) (w:=26998) p31727x2_3 p31727x3_5
private theorem p31727x0_5 : Sum (page 31727) 0 132 2816 := join (a:=0) (n:=64) (m:=68) (z:=5663) (w:=(-2847)) p31727x0_2 p31727x2_5
private theorem r31727 : Mixed 31727 31728 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1650)) (t:=2816) (by decide +kernel) s31727x0_2 p31727x0_5 (by decide +kernel))
private theorem g31727 : Mixed 31728 31729 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s31729x0_1 : Sum (candidate 31729) 1 192 880 := checked (by decide +kernel)
private theorem s31729x1_2 : Sum (candidate 31729) 193 41 (-2528) := checked (by decide +kernel)
private theorem s31729x0_2 : Sum (candidate 31729) 1 233 (-1648) := join (a:=1) (n:=192) (m:=41) (z:=880) (w:=(-2528)) s31729x0_1 s31729x1_2
private theorem p31729x0_1 : Sum (page 31729) 0 32 28971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31729x1_2 : Sum (page 31729) 32 32 (-23317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31729x0_2 : Sum (page 31729) 0 64 5654 := join (a:=0) (n:=32) (m:=32) (z:=28971) (w:=(-23317)) p31729x0_1 p31729x1_2
private theorem p31729x2_3 : Sum (page 31729) 64 32 (-29813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31729x3_4 : Sum (page 31729) 96 32 21121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31729x4_5 : Sum (page 31729) 128 4 5852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31729x3_5 : Sum (page 31729) 96 36 26973 := join (a:=96) (n:=32) (m:=4) (z:=21121) (w:=5852) p31729x3_4 p31729x4_5
private theorem p31729x2_5 : Sum (page 31729) 64 68 (-2840) := join (a:=64) (n:=32) (m:=36) (z:=(-29813)) (w:=26973) p31729x2_3 p31729x3_5
private theorem p31729x0_5 : Sum (page 31729) 0 132 2814 := join (a:=0) (n:=64) (m:=68) (z:=5654) (w:=(-2840)) p31729x0_2 p31729x2_5
private theorem r31729 : Mixed 31729 31730 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1648)) (t:=2814) (by decide +kernel) s31729x0_2 p31729x0_5 (by decide +kernel))
private theorem g31729 : Mixed 31730 31741 := from_sparse (skip_interval (n:=11) (w:=0x102202018200a02068100602) (by decide +kernel))
private theorem s31741x0_1 : Sum (candidate 31741) 1 192 902 := checked (by decide +kernel)
private theorem s31741x1_2 : Sum (candidate 31741) 193 41 (-2493) := checked (by decide +kernel)
private theorem s31741x0_2 : Sum (candidate 31741) 1 233 (-1591) := join (a:=1) (n:=192) (m:=41) (z:=902) (w:=(-2493)) s31741x0_1 s31741x1_2
private theorem p31741x0_1 : Sum (page 31741) 0 32 29030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31741x1_2 : Sum (page 31741) 32 32 (-23453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31741x0_2 : Sum (page 31741) 0 64 5577 := join (a:=0) (n:=32) (m:=32) (z:=29030) (w:=(-23453)) p31741x0_1 p31741x1_2
private theorem p31741x2_3 : Sum (page 31741) 64 32 (-29810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31741x3_4 : Sum (page 31741) 96 32 21139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31741x4_5 : Sum (page 31741) 128 4 5851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31741x3_5 : Sum (page 31741) 96 36 26990 := join (a:=96) (n:=32) (m:=4) (z:=21139) (w:=5851) p31741x3_4 p31741x4_5
private theorem p31741x2_5 : Sum (page 31741) 64 68 (-2820) := join (a:=64) (n:=32) (m:=36) (z:=(-29810)) (w:=26990) p31741x2_3 p31741x3_5
private theorem p31741x0_5 : Sum (page 31741) 0 132 2757 := join (a:=0) (n:=64) (m:=68) (z:=5577) (w:=(-2820)) p31741x0_2 p31741x2_5
private theorem r31741 : Mixed 31741 31742 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1591)) (t:=2757) (by decide +kernel) s31741x0_2 p31741x0_5 (by decide +kernel))
private theorem g31741 : Mixed 31742 31751 := from_sparse (skip_interval (n:=9) (w:=0x2018106a020287c1202) (by decide +kernel))
private theorem s31751x0_1 : Sum (candidate 31751) 1 192 920 := checked (by decide +kernel)
private theorem s31751x1_2 : Sum (candidate 31751) 193 41 (-2529) := checked (by decide +kernel)
private theorem s31751x0_2 : Sum (candidate 31751) 1 233 (-1609) := join (a:=1) (n:=192) (m:=41) (z:=920) (w:=(-2529)) s31751x0_1 s31751x1_2
private theorem p31751x0_1 : Sum (page 31751) 0 32 29007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31751x1_2 : Sum (page 31751) 32 32 (-23403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31751x0_2 : Sum (page 31751) 0 64 5604 := join (a:=0) (n:=32) (m:=32) (z:=29007) (w:=(-23403)) p31751x0_1 p31751x1_2
private theorem p31751x2_3 : Sum (page 31751) 64 32 (-29792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31751x3_4 : Sum (page 31751) 96 32 21122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31751x4_5 : Sum (page 31751) 128 4 5841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31751x3_5 : Sum (page 31751) 96 36 26963 := join (a:=96) (n:=32) (m:=4) (z:=21122) (w:=5841) p31751x3_4 p31751x4_5
private theorem p31751x2_5 : Sum (page 31751) 64 68 (-2829) := join (a:=64) (n:=32) (m:=36) (z:=(-29792)) (w:=26963) p31751x2_3 p31751x3_5
private theorem p31751x0_5 : Sum (page 31751) 0 132 2775 := join (a:=0) (n:=64) (m:=68) (z:=5604) (w:=(-2829)) p31751x0_2 p31751x2_5
private theorem r31751 : Mixed 31751 31752 := rect_one (certify (K:=233) (blocks:=132) (s:=(-1609)) (t:=2775) (by decide +kernel) s31751x0_2 p31751x0_5 (by decide +kernel))
private theorem g31751 : Mixed 31752 31769 := from_sparse (skip_interval (n:=17) (w:=0x8018080a040b808121003808160401808e208) (by decide +kernel))
private theorem s31769x0_1 : Sum (candidate 31769) 1 192 812 := checked (by decide +kernel)
private theorem s31769x1_2 : Sum (candidate 31769) 193 40 (-2499) := checked (by decide +kernel)
private theorem s31769x0_2 : Sum (candidate 31769) 1 232 (-1687) := join (a:=1) (n:=192) (m:=40) (z:=812) (w:=(-2499)) s31769x0_1 s31769x1_2
private theorem p31769x0_1 : Sum (page 31769) 0 32 28992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31769x1_2 : Sum (page 31769) 32 32 (-23370) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31769x0_2 : Sum (page 31769) 0 64 5622 := join (a:=0) (n:=32) (m:=32) (z:=28992) (w:=(-23370)) p31769x0_1 p31769x1_2
private theorem p31769x2_3 : Sum (page 31769) 64 32 (-29811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31769x3_4 : Sum (page 31769) 96 32 21175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31769x4_5 : Sum (page 31769) 128 4 5862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31769x3_5 : Sum (page 31769) 96 36 27037 := join (a:=96) (n:=32) (m:=4) (z:=21175) (w:=5862) p31769x3_4 p31769x4_5
private theorem p31769x2_5 : Sum (page 31769) 64 68 (-2774) := join (a:=64) (n:=32) (m:=36) (z:=(-29811)) (w:=27037) p31769x2_3 p31769x3_5
private theorem p31769x0_5 : Sum (page 31769) 0 132 2848 := join (a:=0) (n:=64) (m:=68) (z:=5622) (w:=(-2774)) p31769x0_2 p31769x2_5
private theorem r31769 : Mixed 31769 31770 := rect_one (certify (K:=232) (blocks:=132) (s:=(-1687)) (t:=2848) (by decide +kernel) s31769x0_2 p31769x0_5 (by decide +kernel))
private theorem g31769 : Mixed 31770 31771 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s31771x0_1 : Sum (candidate 31771) 1 192 800 := checked (by decide +kernel)
private theorem s31771x1_2 : Sum (candidate 31771) 193 40 (-2497) := checked (by decide +kernel)
private theorem s31771x0_2 : Sum (candidate 31771) 1 232 (-1697) := join (a:=1) (n:=192) (m:=40) (z:=800) (w:=(-2497)) s31771x0_1 s31771x1_2
private theorem p31771x0_1 : Sum (page 31771) 0 32 28995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31771x1_2 : Sum (page 31771) 32 32 (-23349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31771x0_2 : Sum (page 31771) 0 64 5646 := join (a:=0) (n:=32) (m:=32) (z:=28995) (w:=(-23349)) p31771x0_1 p31771x1_2
private theorem p31771x2_3 : Sum (page 31771) 64 32 (-29814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31771x3_4 : Sum (page 31771) 96 32 21160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31771x4_5 : Sum (page 31771) 128 4 5866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31771x3_5 : Sum (page 31771) 96 36 27026 := join (a:=96) (n:=32) (m:=4) (z:=21160) (w:=5866) p31771x3_4 p31771x4_5
private theorem p31771x2_5 : Sum (page 31771) 64 68 (-2788) := join (a:=64) (n:=32) (m:=36) (z:=(-29814)) (w:=27026) p31771x2_3 p31771x3_5
private theorem p31771x0_5 : Sum (page 31771) 0 132 2858 := join (a:=0) (n:=64) (m:=68) (z:=5646) (w:=(-2788)) p31771x0_2 p31771x2_5
private theorem r31771 : Mixed 31771 31772 := rect_one (certify (K:=232) (blocks:=132) (s:=(-1697)) (t:=2858) (by decide +kernel) s31771x0_2 p31771x0_5 (by decide +kernel))
private theorem g31771 : Mixed 31772 31793 := from_sparse (skip_interval (n:=21) (w:=0x1001808a604038080608128087a040d80856200c8080604) (by decide +kernel))
private theorem s31793x0_1 : Sum (candidate 31793) 1 192 874 := checked (by decide +kernel)
private theorem s31793x1_2 : Sum (candidate 31793) 193 40 (-2493) := checked (by decide +kernel)
private theorem s31793x0_2 : Sum (candidate 31793) 1 232 (-1619) := join (a:=1) (n:=192) (m:=40) (z:=874) (w:=(-2493)) s31793x0_1 s31793x1_2
private theorem p31793x0_1 : Sum (page 31793) 0 32 28966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31793x1_2 : Sum (page 31793) 32 32 (-23342) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31793x0_2 : Sum (page 31793) 0 64 5624 := join (a:=0) (n:=32) (m:=32) (z:=28966) (w:=(-23342)) p31793x0_1 p31793x1_2
private theorem p31793x2_3 : Sum (page 31793) 64 32 (-29822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31793x3_4 : Sum (page 31793) 96 32 21158 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31793x4_5 : Sum (page 31793) 128 4 5820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31793x3_5 : Sum (page 31793) 96 36 26978 := join (a:=96) (n:=32) (m:=4) (z:=21158) (w:=5820) p31793x3_4 p31793x4_5
private theorem p31793x2_5 : Sum (page 31793) 64 68 (-2844) := join (a:=64) (n:=32) (m:=36) (z:=(-29822)) (w:=26978) p31793x2_3 p31793x3_5
private theorem p31793x0_5 : Sum (page 31793) 0 132 2780 := join (a:=0) (n:=64) (m:=68) (z:=5624) (w:=(-2844)) p31793x0_2 p31793x2_5
private theorem r31793 : Mixed 31793 31794 := rect_one (certify (K:=232) (blocks:=132) (s:=(-1619)) (t:=2780) (by decide +kernel) s31793x0_2 p31793x0_5 (by decide +kernel))
private theorem g31793 : Mixed 31794 31799 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s31799x0_1 : Sum (candidate 31799) 1 192 856 := checked (by decide +kernel)
private theorem s31799x1_2 : Sum (candidate 31799) 193 40 (-2504) := checked (by decide +kernel)
private theorem s31799x0_2 : Sum (candidate 31799) 1 232 (-1648) := join (a:=1) (n:=192) (m:=40) (z:=856) (w:=(-2504)) s31799x0_1 s31799x1_2
private theorem p31799x0_1 : Sum (page 31799) 0 32 28976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31799x1_2 : Sum (page 31799) 32 32 (-23333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31799x0_2 : Sum (page 31799) 0 64 5643 := join (a:=0) (n:=32) (m:=32) (z:=28976) (w:=(-23333)) p31799x0_1 p31799x1_2
private theorem p31799x2_3 : Sum (page 31799) 64 32 (-29824) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31799x3_4 : Sum (page 31799) 96 32 21155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31799x4_5 : Sum (page 31799) 128 4 5835 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31799x3_5 : Sum (page 31799) 96 36 26990 := join (a:=96) (n:=32) (m:=4) (z:=21155) (w:=5835) p31799x3_4 p31799x4_5
private theorem p31799x2_5 : Sum (page 31799) 64 68 (-2834) := join (a:=64) (n:=32) (m:=36) (z:=(-29824)) (w:=26990) p31799x2_3 p31799x3_5
private theorem p31799x0_5 : Sum (page 31799) 0 132 2809 := join (a:=0) (n:=64) (m:=68) (z:=5643) (w:=(-2834)) p31799x0_2 p31799x2_5
private theorem r31799 : Mixed 31799 31800 := rect_one (certify (K:=232) (blocks:=132) (s:=(-1648)) (t:=2809) (by decide +kernel) s31799x0_2 p31799x0_5 (by decide +kernel))
private theorem g31799 : Mixed 31800 31817 := from_sparse (skip_interval (n:=17) (w:=0x8048083a04068080640088080a04018086208) (by decide +kernel))
private theorem s31817x0_1 : Sum (candidate 31817) 1 192 882 := checked (by decide +kernel)
private theorem s31817x1_2 : Sum (candidate 31817) 193 40 (-2504) := checked (by decide +kernel)
private theorem s31817x0_2 : Sum (candidate 31817) 1 232 (-1622) := join (a:=1) (n:=192) (m:=40) (z:=882) (w:=(-2504)) s31817x0_1 s31817x1_2
private theorem p31817x0_1 : Sum (page 31817) 0 32 28928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31817x1_2 : Sum (page 31817) 32 32 (-23390) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31817x0_2 : Sum (page 31817) 0 64 5538 := join (a:=0) (n:=32) (m:=32) (z:=28928) (w:=(-23390)) p31817x0_1 p31817x1_2
private theorem p31817x2_3 : Sum (page 31817) 64 32 (-29737) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31817x3_4 : Sum (page 31817) 96 32 21160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31817x4_5 : Sum (page 31817) 128 4 5822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31817x3_5 : Sum (page 31817) 96 36 26982 := join (a:=96) (n:=32) (m:=4) (z:=21160) (w:=5822) p31817x3_4 p31817x4_5
private theorem p31817x2_5 : Sum (page 31817) 64 68 (-2755) := join (a:=64) (n:=32) (m:=36) (z:=(-29737)) (w:=26982) p31817x2_3 p31817x3_5
private theorem p31817x0_5 : Sum (page 31817) 0 132 2783 := join (a:=0) (n:=64) (m:=68) (z:=5538) (w:=(-2755)) p31817x0_2 p31817x2_5
private theorem r31817 : Mixed 31817 31818 := rect_one (certify (K:=232) (blocks:=132) (s:=(-1622)) (t:=2783) (by decide +kernel) s31817x0_2 p31817x0_5 (by decide +kernel))
private theorem g31817 : Mixed 31818 31847 := from_sparse (skip_interval (n:=29) (w:=0x2018100e02088800602068100a024182116020381006020c840f202018105e02) (by decide +kernel))
private theorem s31847x0_1 : Sum (candidate 31847) 1 192 877 := checked (by decide +kernel)
private theorem s31847x1_2 : Sum (candidate 31847) 193 40 (-2481) := checked (by decide +kernel)
private theorem s31847x0_2 : Sum (candidate 31847) 1 232 (-1604) := join (a:=1) (n:=192) (m:=40) (z:=877) (w:=(-2481)) s31847x0_1 s31847x1_2
private theorem p31847x0_1 : Sum (page 31847) 0 32 28876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31847x1_2 : Sum (page 31847) 32 32 (-23250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31847x0_2 : Sum (page 31847) 0 64 5626 := join (a:=0) (n:=32) (m:=32) (z:=28876) (w:=(-23250)) p31847x0_1 p31847x1_2
private theorem p31847x2_3 : Sum (page 31847) 64 32 (-29768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31847x3_4 : Sum (page 31847) 96 32 21075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31847x4_5 : Sum (page 31847) 128 4 5832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31847x3_5 : Sum (page 31847) 96 36 26907 := join (a:=96) (n:=32) (m:=4) (z:=21075) (w:=5832) p31847x3_4 p31847x4_5
private theorem p31847x2_5 : Sum (page 31847) 64 68 (-2861) := join (a:=64) (n:=32) (m:=36) (z:=(-29768)) (w:=26907) p31847x2_3 p31847x3_5
private theorem p31847x0_5 : Sum (page 31847) 0 132 2765 := join (a:=0) (n:=64) (m:=68) (z:=5626) (w:=(-2861)) p31847x0_2 p31847x2_5
private theorem r31847 : Mixed 31847 31848 := rect_one (certify (K:=232) (blocks:=132) (s:=(-1604)) (t:=2765) (by decide +kernel) s31847x0_2 p31847x0_5 (by decide +kernel))
private theorem g31847 : Mixed 31848 31849 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s31849x0_1 : Sum (candidate 31849) 1 192 877 := checked (by decide +kernel)
private theorem s31849x1_2 : Sum (candidate 31849) 193 40 (-2519) := checked (by decide +kernel)
private theorem s31849x0_2 : Sum (candidate 31849) 1 232 (-1642) := join (a:=1) (n:=192) (m:=40) (z:=877) (w:=(-2519)) s31849x0_1 s31849x1_2
private theorem p31849x0_1 : Sum (page 31849) 0 32 28950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31849x1_2 : Sum (page 31849) 32 32 (-23280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31849x0_2 : Sum (page 31849) 0 64 5670 := join (a:=0) (n:=32) (m:=32) (z:=28950) (w:=(-23280)) p31849x0_1 p31849x1_2
private theorem p31849x2_3 : Sum (page 31849) 64 32 (-29754) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31849x3_4 : Sum (page 31849) 96 32 21060 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31849x4_5 : Sum (page 31849) 128 4 5827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31849x3_5 : Sum (page 31849) 96 36 26887 := join (a:=96) (n:=32) (m:=4) (z:=21060) (w:=5827) p31849x3_4 p31849x4_5
private theorem p31849x2_5 : Sum (page 31849) 64 68 (-2867) := join (a:=64) (n:=32) (m:=36) (z:=(-29754)) (w:=26887) p31849x2_3 p31849x3_5
private theorem p31849x0_5 : Sum (page 31849) 0 132 2803 := join (a:=0) (n:=64) (m:=68) (z:=5670) (w:=(-2867)) p31849x0_2 p31849x2_5
private theorem r31849 : Mixed 31849 31850 := rect_one (certify (K:=232) (blocks:=132) (s:=(-1642)) (t:=2803) (by decide +kernel) s31849x0_2 p31849x0_5 (by decide +kernel))
private theorem g31849 : Mixed 31850 31859 := from_sparse (skip_interval (n:=9) (w:=0x2018400a021a8101202) (by decide +kernel))
private theorem s31859x0_1 : Sum (candidate 31859) 1 192 948 := checked (by decide +kernel)
private theorem s31859x1_2 : Sum (candidate 31859) 193 40 (-2494) := checked (by decide +kernel)
private theorem s31859x0_2 : Sum (candidate 31859) 1 232 (-1546) := join (a:=1) (n:=192) (m:=40) (z:=948) (w:=(-2494)) s31859x0_1 s31859x1_2
private theorem p31859x0_1 : Sum (page 31859) 0 32 28839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31859x1_2 : Sum (page 31859) 32 32 (-23327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31859x0_2 : Sum (page 31859) 0 64 5512 := join (a:=0) (n:=32) (m:=32) (z:=28839) (w:=(-23327)) p31859x0_1 p31859x1_2
private theorem p31859x2_3 : Sum (page 31859) 64 32 (-29717) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31859x3_4 : Sum (page 31859) 96 32 21083 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31859x4_5 : Sum (page 31859) 128 4 5829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31859x3_5 : Sum (page 31859) 96 36 26912 := join (a:=96) (n:=32) (m:=4) (z:=21083) (w:=5829) p31859x3_4 p31859x4_5
private theorem p31859x2_5 : Sum (page 31859) 64 68 (-2805) := join (a:=64) (n:=32) (m:=36) (z:=(-29717)) (w:=26912) p31859x2_3 p31859x3_5
private theorem p31859x0_5 : Sum (page 31859) 0 132 2707 := join (a:=0) (n:=64) (m:=68) (z:=5512) (w:=(-2805)) p31859x0_2 p31859x2_5
private theorem r31859 : Mixed 31859 31860 := rect_one (certify (K:=232) (blocks:=132) (s:=(-1546)) (t:=2707) (by decide +kernel) s31859x0_2 p31859x0_5 (by decide +kernel))
private theorem g31859 : Mixed 31860 31873 := from_sparse (skip_interval (n:=13) (w:=0x80038081204058080a08018092e04) (by decide +kernel))
private theorem s31873x0_1 : Sum (candidate 31873) 1 192 956 := checked (by decide +kernel)
private theorem s31873x1_2 : Sum (candidate 31873) 193 40 (-2538) := checked (by decide +kernel)
private theorem s31873x0_2 : Sum (candidate 31873) 1 232 (-1582) := join (a:=1) (n:=192) (m:=40) (z:=956) (w:=(-2538)) s31873x0_1 s31873x1_2
private theorem p31873x0_1 : Sum (page 31873) 0 32 28906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31873x1_2 : Sum (page 31873) 32 32 (-23290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31873x0_2 : Sum (page 31873) 0 64 5616 := join (a:=0) (n:=32) (m:=32) (z:=28906) (w:=(-23290)) p31873x0_1 p31873x1_2
private theorem p31873x2_3 : Sum (page 31873) 64 32 (-29762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31873x3_4 : Sum (page 31873) 96 32 21061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31873x4_5 : Sum (page 31873) 128 4 5828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31873x3_5 : Sum (page 31873) 96 36 26889 := join (a:=96) (n:=32) (m:=4) (z:=21061) (w:=5828) p31873x3_4 p31873x4_5
private theorem p31873x2_5 : Sum (page 31873) 64 68 (-2873) := join (a:=64) (n:=32) (m:=36) (z:=(-29762)) (w:=26889) p31873x2_3 p31873x3_5
private theorem p31873x0_5 : Sum (page 31873) 0 132 2743 := join (a:=0) (n:=64) (m:=68) (z:=5616) (w:=(-2873)) p31873x0_2 p31873x2_5
private theorem r31873 : Mixed 31873 31874 := rect_one (certify (K:=232) (blocks:=132) (s:=(-1582)) (t:=2743) (by decide +kernel) s31873x0_2 p31873x0_5 (by decide +kernel))
private theorem g31873 : Mixed 31874 31883 := from_sparse (skip_interval (n:=9) (w:=0x2018208e023f8100602) (by decide +kernel))
private theorem s31883x0_1 : Sum (candidate 31883) 1 192 942 := checked (by decide +kernel)
private theorem s31883x1_2 : Sum (candidate 31883) 193 40 (-2502) := checked (by decide +kernel)
private theorem s31883x0_2 : Sum (candidate 31883) 1 232 (-1560) := join (a:=1) (n:=192) (m:=40) (z:=942) (w:=(-2502)) s31883x0_1 s31883x1_2
private theorem p31883x0_1 : Sum (page 31883) 0 32 28891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31883x1_2 : Sum (page 31883) 32 32 (-23296) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31883x0_2 : Sum (page 31883) 0 64 5595 := join (a:=0) (n:=32) (m:=32) (z:=28891) (w:=(-23296)) p31883x0_1 p31883x1_2
private theorem p31883x2_3 : Sum (page 31883) 64 32 (-29735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31883x3_4 : Sum (page 31883) 96 32 21045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31883x4_5 : Sum (page 31883) 128 4 5816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31883x3_5 : Sum (page 31883) 96 36 26861 := join (a:=96) (n:=32) (m:=4) (z:=21045) (w:=5816) p31883x3_4 p31883x4_5
private theorem p31883x2_5 : Sum (page 31883) 64 68 (-2874) := join (a:=64) (n:=32) (m:=36) (z:=(-29735)) (w:=26861) p31883x2_3 p31883x3_5
private theorem p31883x0_5 : Sum (page 31883) 0 132 2721 := join (a:=0) (n:=64) (m:=68) (z:=5595) (w:=(-2874)) p31883x0_2 p31883x2_5
private theorem r31883 : Mixed 31883 31884 := rect_one (certify (K:=232) (blocks:=132) (s:=(-1560)) (t:=2721) (by decide +kernel) s31883x0_2 p31883x0_5 (by decide +kernel))
private theorem g31883 : Mixed 31884 31891 := from_sparse (skip_interval (n:=7) (w:=0x816100d8080a04) (by decide +kernel))
private theorem s31891x0_1 : Sum (candidate 31891) 1 192 858 := checked (by decide +kernel)
private theorem s31891x1_2 : Sum (candidate 31891) 193 39 (-2533) := checked (by decide +kernel)
private theorem s31891x0_2 : Sum (candidate 31891) 1 231 (-1675) := join (a:=1) (n:=192) (m:=39) (z:=858) (w:=(-2533)) s31891x0_1 s31891x1_2
private theorem p31891x0_1 : Sum (page 31891) 0 32 28855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31891x1_2 : Sum (page 31891) 32 32 (-23242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31891x0_2 : Sum (page 31891) 0 64 5613 := join (a:=0) (n:=32) (m:=32) (z:=28855) (w:=(-23242)) p31891x0_1 p31891x1_2
private theorem p31891x2_3 : Sum (page 31891) 64 32 (-29697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31891x3_4 : Sum (page 31891) 96 32 21082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31891x4_5 : Sum (page 31891) 128 4 5833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31891x3_5 : Sum (page 31891) 96 36 26915 := join (a:=96) (n:=32) (m:=4) (z:=21082) (w:=5833) p31891x3_4 p31891x4_5
private theorem p31891x2_5 : Sum (page 31891) 64 68 (-2782) := join (a:=64) (n:=32) (m:=36) (z:=(-29697)) (w:=26915) p31891x2_3 p31891x3_5
private theorem p31891x0_5 : Sum (page 31891) 0 132 2831 := join (a:=0) (n:=64) (m:=68) (z:=5613) (w:=(-2782)) p31891x0_2 p31891x2_5
private theorem r31891 : Mixed 31891 31892 := rect_one (certify (K:=231) (blocks:=132) (s:=(-1675)) (t:=2831) (by decide +kernel) s31891x0_2 p31891x0_5 (by decide +kernel))
private theorem g31891 : Mixed 31892 31907 := from_sparse (skip_interval (n:=15) (w:=0x812201e8082604018094e08028080604) (by decide +kernel))
private theorem s31907x0_1 : Sum (candidate 31907) 1 192 746 := checked (by decide +kernel)
private theorem s31907x1_2 : Sum (candidate 31907) 193 39 (-2507) := checked (by decide +kernel)
private theorem s31907x0_2 : Sum (candidate 31907) 1 231 (-1761) := join (a:=1) (n:=192) (m:=39) (z:=746) (w:=(-2507)) s31907x0_1 s31907x1_2
private theorem p31907x0_1 : Sum (page 31907) 0 32 28908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31907x1_2 : Sum (page 31907) 32 32 (-23238) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31907x0_2 : Sum (page 31907) 0 64 5670 := join (a:=0) (n:=32) (m:=32) (z:=28908) (w:=(-23238)) p31907x0_1 p31907x1_2
private theorem p31907x2_3 : Sum (page 31907) 64 32 (-29664) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31907x3_4 : Sum (page 31907) 96 32 21080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31907x4_5 : Sum (page 31907) 128 4 5831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31907x3_5 : Sum (page 31907) 96 36 26911 := join (a:=96) (n:=32) (m:=4) (z:=21080) (w:=5831) p31907x3_4 p31907x4_5
private theorem p31907x2_5 : Sum (page 31907) 64 68 (-2753) := join (a:=64) (n:=32) (m:=36) (z:=(-29664)) (w:=26911) p31907x2_3 p31907x3_5
private theorem p31907x0_5 : Sum (page 31907) 0 132 2917 := join (a:=0) (n:=64) (m:=68) (z:=5670) (w:=(-2753)) p31907x0_2 p31907x2_5
private theorem r31907 : Mixed 31907 31908 := rect_one (certify (K:=231) (blocks:=132) (s:=(-1761)) (t:=2917) (by decide +kernel) s31907x0_2 p31907x0_5 (by decide +kernel))
private theorem g31907 : Mixed 31908 31957 := from_sparse (skip_interval (n:=49) (w:=0x40280806102c8085604018080a0808808360409808da400180816041280806080380832040480912101d8080604028080e08018082204) (by decide +kernel))
private theorem s31957x0_1 : Sum (candidate 31957) 1 192 749 := checked (by decide +kernel)
private theorem s31957x1_2 : Sum (candidate 31957) 193 39 (-2470) := checked (by decide +kernel)
private theorem s31957x0_2 : Sum (candidate 31957) 1 231 (-1721) := join (a:=1) (n:=192) (m:=39) (z:=749) (w:=(-2470)) s31957x0_1 s31957x1_2
private theorem p31957x0_1 : Sum (page 31957) 0 32 28831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31957x1_2 : Sum (page 31957) 32 32 (-23151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31957x0_2 : Sum (page 31957) 0 64 5680 := join (a:=0) (n:=32) (m:=32) (z:=28831) (w:=(-23151)) p31957x0_1 p31957x1_2
private theorem p31957x2_3 : Sum (page 31957) 64 32 (-29625) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31957x3_4 : Sum (page 31957) 96 32 21023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31957x4_5 : Sum (page 31957) 128 4 5799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31957x3_5 : Sum (page 31957) 96 36 26822 := join (a:=96) (n:=32) (m:=4) (z:=21023) (w:=5799) p31957x3_4 p31957x4_5
private theorem p31957x2_5 : Sum (page 31957) 64 68 (-2803) := join (a:=64) (n:=32) (m:=36) (z:=(-29625)) (w:=26822) p31957x2_3 p31957x3_5
private theorem p31957x0_5 : Sum (page 31957) 0 132 2877 := join (a:=0) (n:=64) (m:=68) (z:=5680) (w:=(-2803)) p31957x0_2 p31957x2_5
private theorem r31957 : Mixed 31957 31958 := rect_one (certify (K:=231) (blocks:=132) (s:=(-1721)) (t:=2877) (by decide +kernel) s31957x0_2 p31957x0_5 (by decide +kernel))
private theorem g31957 : Mixed 31958 31963 := from_sparse (skip_interval (n:=5) (w:=0x20f8201202) (by decide +kernel))
private theorem s31963x0_1 : Sum (candidate 31963) 1 192 812 := checked (by decide +kernel)
private theorem s31963x1_2 : Sum (candidate 31963) 193 39 (-2481) := checked (by decide +kernel)
private theorem s31963x0_2 : Sum (candidate 31963) 1 231 (-1669) := join (a:=1) (n:=192) (m:=39) (z:=812) (w:=(-2481)) s31963x0_1 s31963x1_2
private theorem p31963x0_1 : Sum (page 31963) 0 32 28873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31963x1_2 : Sum (page 31963) 32 32 (-23197) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31963x0_2 : Sum (page 31963) 0 64 5676 := join (a:=0) (n:=32) (m:=32) (z:=28873) (w:=(-23197)) p31963x0_1 p31963x1_2
private theorem p31963x2_3 : Sum (page 31963) 64 32 (-29661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31963x3_4 : Sum (page 31963) 96 32 21016 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31963x4_5 : Sum (page 31963) 128 4 5794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p31963x3_5 : Sum (page 31963) 96 36 26810 := join (a:=96) (n:=32) (m:=4) (z:=21016) (w:=5794) p31963x3_4 p31963x4_5
private theorem p31963x2_5 : Sum (page 31963) 64 68 (-2851) := join (a:=64) (n:=32) (m:=36) (z:=(-29661)) (w:=26810) p31963x2_3 p31963x3_5
private theorem p31963x0_5 : Sum (page 31963) 0 132 2825 := join (a:=0) (n:=64) (m:=68) (z:=5676) (w:=(-2851)) p31963x0_2 p31963x2_5
private theorem r31963 : Mixed 31963 31964 := rect_one (certify (K:=231) (blocks:=132) (s:=(-1669)) (t:=2825) (by decide +kernel) s31963x0_2 p31963x0_5 (by decide +kernel))
private theorem g31963 : Mixed 31964 31973 := from_sparse (skip_interval (n:=9) (w:=0x4018080e20068080604) (by decide +kernel))
private theorem h0_1 : Mixed 31387 31388 := r31387
private theorem h1_2 : Mixed 31388 31391 := g31387
private theorem h2_3 : Mixed 31391 31392 := r31391
private theorem h1_3 : Mixed 31388 31392 := mixed_join (b:=31391) h1_2 h2_3
private theorem h0_3 : Mixed 31387 31392 := mixed_join (b:=31388) h0_1 h1_3
private theorem h3_4 : Mixed 31392 31393 := g31391
private theorem h4_5 : Mixed 31393 31394 := r31393
private theorem h5_6 : Mixed 31394 31397 := g31393
private theorem h4_6 : Mixed 31393 31397 := mixed_join (b:=31394) h4_5 h5_6
private theorem h3_6 : Mixed 31392 31397 := mixed_join (b:=31393) h3_4 h4_6
private theorem h0_6 : Mixed 31387 31397 := mixed_join (b:=31392) h0_3 h3_6
private theorem h6_7 : Mixed 31397 31398 := r31397
private theorem h7_8 : Mixed 31398 31469 := g31397
private theorem h8_9 : Mixed 31469 31470 := r31469
private theorem h7_9 : Mixed 31398 31470 := mixed_join (b:=31469) h7_8 h8_9
private theorem h6_9 : Mixed 31397 31470 := mixed_join (b:=31398) h6_7 h7_9
private theorem h9_10 : Mixed 31470 31477 := g31469
private theorem h10_11 : Mixed 31477 31478 := r31477
private theorem h11_12 : Mixed 31478 31481 := g31477
private theorem h10_12 : Mixed 31477 31481 := mixed_join (b:=31478) h10_11 h11_12
private theorem h9_12 : Mixed 31470 31481 := mixed_join (b:=31477) h9_10 h10_12
private theorem h6_12 : Mixed 31397 31481 := mixed_join (b:=31470) h6_9 h9_12
private theorem h0_12 : Mixed 31387 31481 := mixed_join (b:=31397) h0_6 h6_12
private theorem h12_13 : Mixed 31481 31482 := r31481
private theorem h13_14 : Mixed 31482 31489 := g31481
private theorem h14_15 : Mixed 31489 31490 := r31489
private theorem h13_15 : Mixed 31482 31490 := mixed_join (b:=31489) h13_14 h14_15
private theorem h12_15 : Mixed 31481 31490 := mixed_join (b:=31482) h12_13 h13_15
private theorem h15_16 : Mixed 31490 31511 := g31489
private theorem h16_17 : Mixed 31511 31512 := r31511
private theorem h17_18 : Mixed 31512 31513 := g31511
private theorem h16_18 : Mixed 31511 31513 := mixed_join (b:=31512) h16_17 h17_18
private theorem h15_18 : Mixed 31490 31513 := mixed_join (b:=31511) h15_16 h16_18
private theorem h12_18 : Mixed 31481 31513 := mixed_join (b:=31490) h12_15 h15_18
private theorem h18_19 : Mixed 31513 31514 := r31513
private theorem h19_20 : Mixed 31514 31517 := g31513
private theorem h20_21 : Mixed 31517 31518 := r31517
private theorem h19_21 : Mixed 31514 31518 := mixed_join (b:=31517) h19_20 h20_21
private theorem h18_21 : Mixed 31513 31518 := mixed_join (b:=31514) h18_19 h19_21
private theorem h21_22 : Mixed 31518 31531 := g31517
private theorem h22_23 : Mixed 31531 31532 := r31531
private theorem h23_24 : Mixed 31532 31541 := g31531
private theorem h22_24 : Mixed 31531 31541 := mixed_join (b:=31532) h22_23 h23_24
private theorem h21_24 : Mixed 31518 31541 := mixed_join (b:=31531) h21_22 h22_24
private theorem h18_24 : Mixed 31513 31541 := mixed_join (b:=31518) h18_21 h21_24
private theorem h12_24 : Mixed 31481 31541 := mixed_join (b:=31513) h12_18 h18_24
private theorem h0_24 : Mixed 31387 31541 := mixed_join (b:=31481) h0_12 h12_24
private theorem h24_25 : Mixed 31541 31542 := r31541
private theorem h25_26 : Mixed 31542 31543 := g31541
private theorem h26_27 : Mixed 31543 31544 := r31543
private theorem h25_27 : Mixed 31542 31544 := mixed_join (b:=31543) h25_26 h26_27
private theorem h24_27 : Mixed 31541 31544 := mixed_join (b:=31542) h24_25 h25_27
private theorem h27_28 : Mixed 31544 31547 := g31543
private theorem h28_29 : Mixed 31547 31548 := r31547
private theorem h29_30 : Mixed 31548 31567 := g31547
private theorem h28_30 : Mixed 31547 31567 := mixed_join (b:=31548) h28_29 h29_30
private theorem h27_30 : Mixed 31544 31567 := mixed_join (b:=31547) h27_28 h28_30
private theorem h24_30 : Mixed 31541 31567 := mixed_join (b:=31544) h24_27 h27_30
private theorem h30_31 : Mixed 31567 31568 := r31567
private theorem h31_32 : Mixed 31568 31573 := g31567
private theorem h32_33 : Mixed 31573 31574 := r31573
private theorem h31_33 : Mixed 31568 31574 := mixed_join (b:=31573) h31_32 h32_33
private theorem h30_33 : Mixed 31567 31574 := mixed_join (b:=31568) h30_31 h31_33
private theorem h33_34 : Mixed 31574 31583 := g31573
private theorem h34_35 : Mixed 31583 31584 := r31583
private theorem h35_36 : Mixed 31584 31601 := g31583
private theorem h34_36 : Mixed 31583 31601 := mixed_join (b:=31584) h34_35 h35_36
private theorem h33_36 : Mixed 31574 31601 := mixed_join (b:=31583) h33_34 h34_36
private theorem h30_36 : Mixed 31567 31601 := mixed_join (b:=31574) h30_33 h33_36
private theorem h24_36 : Mixed 31541 31601 := mixed_join (b:=31567) h24_30 h30_36
private theorem h36_37 : Mixed 31601 31602 := r31601
private theorem h37_38 : Mixed 31602 31607 := g31601
private theorem h38_39 : Mixed 31607 31608 := r31607
private theorem h37_39 : Mixed 31602 31608 := mixed_join (b:=31607) h37_38 h38_39
private theorem h36_39 : Mixed 31601 31608 := mixed_join (b:=31602) h36_37 h37_39
private theorem h39_40 : Mixed 31608 31627 := g31607
private theorem h40_41 : Mixed 31627 31628 := r31627
private theorem h41_42 : Mixed 31628 31643 := g31627
private theorem h40_42 : Mixed 31627 31643 := mixed_join (b:=31628) h40_41 h41_42
private theorem h39_42 : Mixed 31608 31643 := mixed_join (b:=31627) h39_40 h40_42
private theorem h36_42 : Mixed 31601 31643 := mixed_join (b:=31608) h36_39 h39_42
private theorem h42_43 : Mixed 31643 31644 := r31643
private theorem h43_44 : Mixed 31644 31649 := g31643
private theorem h44_45 : Mixed 31649 31650 := r31649
private theorem h43_45 : Mixed 31644 31650 := mixed_join (b:=31649) h43_44 h44_45
private theorem h42_45 : Mixed 31643 31650 := mixed_join (b:=31644) h42_43 h43_45
private theorem h45_46 : Mixed 31650 31657 := g31649
private theorem h46_47 : Mixed 31657 31658 := r31657
private theorem h47_48 : Mixed 31658 31663 := g31657
private theorem h46_48 : Mixed 31657 31663 := mixed_join (b:=31658) h46_47 h47_48
private theorem h45_48 : Mixed 31650 31663 := mixed_join (b:=31657) h45_46 h46_48
private theorem h42_48 : Mixed 31643 31663 := mixed_join (b:=31650) h42_45 h45_48
private theorem h36_48 : Mixed 31601 31663 := mixed_join (b:=31643) h36_42 h42_48
private theorem h24_48 : Mixed 31541 31663 := mixed_join (b:=31601) h24_36 h36_48
private theorem h0_48 : Mixed 31387 31663 := mixed_join (b:=31541) h0_24 h24_48
private theorem h48_49 : Mixed 31663 31664 := r31663
private theorem h49_50 : Mixed 31664 31667 := g31663
private theorem h50_51 : Mixed 31667 31668 := r31667
private theorem h49_51 : Mixed 31664 31668 := mixed_join (b:=31667) h49_50 h50_51
private theorem h48_51 : Mixed 31663 31668 := mixed_join (b:=31664) h48_49 h49_51
private theorem h51_52 : Mixed 31668 31687 := g31667
private theorem h52_53 : Mixed 31687 31688 := r31687
private theorem h53_54 : Mixed 31688 31699 := g31687
private theorem h52_54 : Mixed 31687 31699 := mixed_join (b:=31688) h52_53 h53_54
private theorem h51_54 : Mixed 31668 31699 := mixed_join (b:=31687) h51_52 h52_54
private theorem h48_54 : Mixed 31663 31699 := mixed_join (b:=31668) h48_51 h51_54
private theorem h54_55 : Mixed 31699 31700 := r31699
private theorem h55_56 : Mixed 31700 31721 := g31699
private theorem h56_57 : Mixed 31721 31722 := r31721
private theorem h55_57 : Mixed 31700 31722 := mixed_join (b:=31721) h55_56 h56_57
private theorem h54_57 : Mixed 31699 31722 := mixed_join (b:=31700) h54_55 h55_57
private theorem h57_58 : Mixed 31722 31723 := g31721
private theorem h58_59 : Mixed 31723 31724 := r31723
private theorem h59_60 : Mixed 31724 31727 := g31723
private theorem h58_60 : Mixed 31723 31727 := mixed_join (b:=31724) h58_59 h59_60
private theorem h57_60 : Mixed 31722 31727 := mixed_join (b:=31723) h57_58 h58_60
private theorem h54_60 : Mixed 31699 31727 := mixed_join (b:=31722) h54_57 h57_60
private theorem h48_60 : Mixed 31663 31727 := mixed_join (b:=31699) h48_54 h54_60
private theorem h60_61 : Mixed 31727 31728 := r31727
private theorem h61_62 : Mixed 31728 31729 := g31727
private theorem h62_63 : Mixed 31729 31730 := r31729
private theorem h61_63 : Mixed 31728 31730 := mixed_join (b:=31729) h61_62 h62_63
private theorem h60_63 : Mixed 31727 31730 := mixed_join (b:=31728) h60_61 h61_63
private theorem h63_64 : Mixed 31730 31741 := g31729
private theorem h64_65 : Mixed 31741 31742 := r31741
private theorem h65_66 : Mixed 31742 31751 := g31741
private theorem h64_66 : Mixed 31741 31751 := mixed_join (b:=31742) h64_65 h65_66
private theorem h63_66 : Mixed 31730 31751 := mixed_join (b:=31741) h63_64 h64_66
private theorem h60_66 : Mixed 31727 31751 := mixed_join (b:=31730) h60_63 h63_66
private theorem h66_67 : Mixed 31751 31752 := r31751
private theorem h67_68 : Mixed 31752 31769 := g31751
private theorem h68_69 : Mixed 31769 31770 := r31769
private theorem h67_69 : Mixed 31752 31770 := mixed_join (b:=31769) h67_68 h68_69
private theorem h66_69 : Mixed 31751 31770 := mixed_join (b:=31752) h66_67 h67_69
private theorem h69_70 : Mixed 31770 31771 := g31769
private theorem h70_71 : Mixed 31771 31772 := r31771
private theorem h71_72 : Mixed 31772 31793 := g31771
private theorem h70_72 : Mixed 31771 31793 := mixed_join (b:=31772) h70_71 h71_72
private theorem h69_72 : Mixed 31770 31793 := mixed_join (b:=31771) h69_70 h70_72
private theorem h66_72 : Mixed 31751 31793 := mixed_join (b:=31770) h66_69 h69_72
private theorem h60_72 : Mixed 31727 31793 := mixed_join (b:=31751) h60_66 h66_72
private theorem h48_72 : Mixed 31663 31793 := mixed_join (b:=31727) h48_60 h60_72
private theorem h72_73 : Mixed 31793 31794 := r31793
private theorem h73_74 : Mixed 31794 31799 := g31793
private theorem h74_75 : Mixed 31799 31800 := r31799
private theorem h73_75 : Mixed 31794 31800 := mixed_join (b:=31799) h73_74 h74_75
private theorem h72_75 : Mixed 31793 31800 := mixed_join (b:=31794) h72_73 h73_75
private theorem h75_76 : Mixed 31800 31817 := g31799
private theorem h76_77 : Mixed 31817 31818 := r31817
private theorem h77_78 : Mixed 31818 31847 := g31817
private theorem h76_78 : Mixed 31817 31847 := mixed_join (b:=31818) h76_77 h77_78
private theorem h75_78 : Mixed 31800 31847 := mixed_join (b:=31817) h75_76 h76_78
private theorem h72_78 : Mixed 31793 31847 := mixed_join (b:=31800) h72_75 h75_78
private theorem h78_79 : Mixed 31847 31848 := r31847
private theorem h79_80 : Mixed 31848 31849 := g31847
private theorem h80_81 : Mixed 31849 31850 := r31849
private theorem h79_81 : Mixed 31848 31850 := mixed_join (b:=31849) h79_80 h80_81
private theorem h78_81 : Mixed 31847 31850 := mixed_join (b:=31848) h78_79 h79_81
private theorem h81_82 : Mixed 31850 31859 := g31849
private theorem h82_83 : Mixed 31859 31860 := r31859
private theorem h83_84 : Mixed 31860 31873 := g31859
private theorem h82_84 : Mixed 31859 31873 := mixed_join (b:=31860) h82_83 h83_84
private theorem h81_84 : Mixed 31850 31873 := mixed_join (b:=31859) h81_82 h82_84
private theorem h78_84 : Mixed 31847 31873 := mixed_join (b:=31850) h78_81 h81_84
private theorem h72_84 : Mixed 31793 31873 := mixed_join (b:=31847) h72_78 h78_84
private theorem h84_85 : Mixed 31873 31874 := r31873
private theorem h85_86 : Mixed 31874 31883 := g31873
private theorem h86_87 : Mixed 31883 31884 := r31883
private theorem h85_87 : Mixed 31874 31884 := mixed_join (b:=31883) h85_86 h86_87
private theorem h84_87 : Mixed 31873 31884 := mixed_join (b:=31874) h84_85 h85_87
private theorem h87_88 : Mixed 31884 31891 := g31883
private theorem h88_89 : Mixed 31891 31892 := r31891
private theorem h89_90 : Mixed 31892 31907 := g31891
private theorem h88_90 : Mixed 31891 31907 := mixed_join (b:=31892) h88_89 h89_90
private theorem h87_90 : Mixed 31884 31907 := mixed_join (b:=31891) h87_88 h88_90
private theorem h84_90 : Mixed 31873 31907 := mixed_join (b:=31884) h84_87 h87_90
private theorem h90_91 : Mixed 31907 31908 := r31907
private theorem h91_92 : Mixed 31908 31957 := g31907
private theorem h92_93 : Mixed 31957 31958 := r31957
private theorem h91_93 : Mixed 31908 31958 := mixed_join (b:=31957) h91_92 h92_93
private theorem h90_93 : Mixed 31907 31958 := mixed_join (b:=31908) h90_91 h91_93
private theorem h93_94 : Mixed 31958 31963 := g31957
private theorem h94_95 : Mixed 31963 31964 := r31963
private theorem h95_96 : Mixed 31964 31973 := g31963
private theorem h94_96 : Mixed 31963 31973 := mixed_join (b:=31964) h94_95 h95_96
private theorem h93_96 : Mixed 31958 31973 := mixed_join (b:=31963) h93_94 h94_96
private theorem h90_96 : Mixed 31907 31973 := mixed_join (b:=31958) h90_93 h93_96
private theorem h84_96 : Mixed 31873 31973 := mixed_join (b:=31907) h84_90 h90_96
private theorem h72_96 : Mixed 31793 31973 := mixed_join (b:=31873) h72_84 h84_96
private theorem h48_96 : Mixed 31663 31973 := mixed_join (b:=31793) h48_72 h72_96
private theorem h0_96 : Mixed 31387 31973 := mixed_join (b:=31663) h0_48 h48_96
public theorem rows : Mixed 31387 31973 := h0_96
end ButheNumeric.Rect.RectGroup072
