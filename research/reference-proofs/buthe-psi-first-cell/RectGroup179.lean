module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup179
private theorem s87433x0_1 : Sum (candidate 87433) 1 139 (-431) := checked (by decide +kernel)
private theorem p87433x0_1 : Sum (page 87433) 0 32 10496 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87433x1_2 : Sum (page 87433) 32 32 (-8494) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87433x2_3 : Sum (page 87433) 64 16 (-4489) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87433x1_3 : Sum (page 87433) 32 48 (-12983) := join (a:=32) (n:=32) (m:=16) (z:=(-8494)) (w:=(-4489)) p87433x1_2 p87433x2_3
private theorem p87433x0_3 : Sum (page 87433) 0 80 (-2487) := join (a:=0) (n:=32) (m:=48) (z:=10496) (w:=(-12983)) p87433x0_1 p87433x1_3
private theorem r87433 : Mixed 87433 87434 := rect_one (certify (K:=139) (blocks:=80) (s:=(-431)) (t:=(-2487)) (by decide +kernel) s87433x0_1 p87433x0_3 (by decide +kernel))
private theorem g87433 : Mixed 87434 87443 := from_sparse (skip_interval (n:=9) (w:=0x2018401602038101202) (by decide +kernel))
private theorem s87443x0_1 : Sum (candidate 87443) 1 139 (-464) := checked (by decide +kernel)
private theorem p87443x0_1 : Sum (page 87443) 0 32 10502 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87443x1_2 : Sum (page 87443) 32 32 (-8492) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87443x2_3 : Sum (page 87443) 64 16 (-4464) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87443x1_3 : Sum (page 87443) 32 48 (-12956) := join (a:=32) (n:=32) (m:=16) (z:=(-8492)) (w:=(-4464)) p87443x1_2 p87443x2_3
private theorem p87443x0_3 : Sum (page 87443) 0 80 (-2454) := join (a:=0) (n:=32) (m:=48) (z:=10502) (w:=(-12956)) p87443x0_1 p87443x1_3
private theorem r87443 : Mixed 87443 87444 := rect_one (certify (K:=139) (blocks:=80) (s:=(-464)) (t:=(-2454)) (by decide +kernel) s87443x0_1 p87443x0_3 (by decide +kernel))
private theorem g87443 : Mixed 87444 87473 := from_sparse (skip_interval (n:=29) (w:=0x10048082e041780806084a8081604018082620028083604038093a08018080a04) (by decide +kernel))
private theorem s87473x0_1 : Sum (candidate 87473) 1 139 (-523) := checked (by decide +kernel)
private theorem p87473x0_1 : Sum (page 87473) 0 32 10508 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87473x1_2 : Sum (page 87473) 32 32 (-8472) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87473x2_3 : Sum (page 87473) 64 16 (-4431) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87473x1_3 : Sum (page 87473) 32 48 (-12903) := join (a:=32) (n:=32) (m:=16) (z:=(-8472)) (w:=(-4431)) p87473x1_2 p87473x2_3
private theorem p87473x0_3 : Sum (page 87473) 0 80 (-2395) := join (a:=0) (n:=32) (m:=48) (z:=10508) (w:=(-12903)) p87473x0_1 p87473x1_3
private theorem r87473 : Mixed 87473 87474 := rect_one (certify (K:=139) (blocks:=80) (s:=(-523)) (t:=(-2395)) (by decide +kernel) s87473x0_1 p87473x0_3 (by decide +kernel))
private theorem g87473 : Mixed 87474 87481 := from_sparse (skip_interval (n:=7) (w:=0x200e02018103202) (by decide +kernel))
private theorem s87481x0_1 : Sum (candidate 87481) 1 139 (-539) := checked (by decide +kernel)
private theorem p87481x0_1 : Sum (page 87481) 0 32 10496 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87481x1_2 : Sum (page 87481) 32 32 (-8469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87481x2_3 : Sum (page 87481) 64 16 (-4406) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87481x1_3 : Sum (page 87481) 32 48 (-12875) := join (a:=32) (n:=32) (m:=16) (z:=(-8469)) (w:=(-4406)) p87481x1_2 p87481x2_3
private theorem p87481x0_3 : Sum (page 87481) 0 80 (-2379) := join (a:=0) (n:=32) (m:=48) (z:=10496) (w:=(-12875)) p87481x0_1 p87481x1_3
private theorem r87481 : Mixed 87481 87482 := rect_one (certify (K:=139) (blocks:=80) (s:=(-539)) (t:=(-2379)) (by decide +kernel) s87481x0_1 p87481x0_3 (by decide +kernel))
private theorem g87481 : Mixed 87482 87491 := from_sparse (skip_interval (n:=9) (w:=0x204900b202028100602) (by decide +kernel))
private theorem s87491x0_1 : Sum (candidate 87491) 1 139 (-546) := checked (by decide +kernel)
private theorem p87491x0_1 : Sum (page 87491) 0 32 10501 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87491x1_2 : Sum (page 87491) 32 32 (-8477) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87491x2_3 : Sum (page 87491) 64 16 (-4396) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87491x1_3 : Sum (page 87491) 32 48 (-12873) := join (a:=32) (n:=32) (m:=16) (z:=(-8477)) (w:=(-4396)) p87491x1_2 p87491x2_3
private theorem p87491x0_3 : Sum (page 87491) 0 80 (-2372) := join (a:=0) (n:=32) (m:=48) (z:=10501) (w:=(-12873)) p87491x0_1 p87491x1_3
private theorem r87491 : Mixed 87491 87492 := rect_one (certify (K:=139) (blocks:=80) (s:=(-546)) (t:=(-2372)) (by decide +kernel) s87491x0_1 p87491x0_3 (by decide +kernel))
private theorem g87491 : Mixed 87492 87509 := from_sparse (skip_interval (n:=17) (w:=0x40d8080a10068080604088087608018080e04) (by decide +kernel))
private theorem s87509x0_1 : Sum (candidate 87509) 1 139 (-592) := checked (by decide +kernel)
private theorem p87509x0_1 : Sum (page 87509) 0 32 10512 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87509x1_2 : Sum (page 87509) 32 32 (-8424) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87509x2_3 : Sum (page 87509) 64 16 (-4414) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87509x1_3 : Sum (page 87509) 32 48 (-12838) := join (a:=32) (n:=32) (m:=16) (z:=(-8424)) (w:=(-4414)) p87509x1_2 p87509x2_3
private theorem p87509x0_3 : Sum (page 87509) 0 80 (-2326) := join (a:=0) (n:=32) (m:=48) (z:=10512) (w:=(-12838)) p87509x0_1 p87509x1_3
private theorem r87509 : Mixed 87509 87510 := rect_one (certify (K:=139) (blocks:=80) (s:=(-592)) (t:=(-2326)) (by decide +kernel) s87509x0_1 p87509x0_3 (by decide +kernel))
private theorem g87509 : Mixed 87510 87511 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s87511x0_1 : Sum (candidate 87511) 1 139 (-576) := checked (by decide +kernel)
private theorem p87511x0_1 : Sum (page 87511) 0 32 10515 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87511x1_2 : Sum (page 87511) 32 32 (-8442) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87511x2_3 : Sum (page 87511) 64 16 (-4415) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87511x1_3 : Sum (page 87511) 32 48 (-12857) := join (a:=32) (n:=32) (m:=16) (z:=(-8442)) (w:=(-4415)) p87511x1_2 p87511x2_3
private theorem p87511x0_3 : Sum (page 87511) 0 80 (-2342) := join (a:=0) (n:=32) (m:=48) (z:=10515) (w:=(-12857)) p87511x0_1 p87511x1_3
private theorem r87511 : Mixed 87511 87512 := rect_one (certify (K:=139) (blocks:=80) (s:=(-576)) (t:=(-2342)) (by decide +kernel) s87511x0_1 p87511x0_3 (by decide +kernel))
private theorem g87511 : Mixed 87512 87517 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s87517x0_1 : Sum (candidate 87517) 1 139 (-580) := checked (by decide +kernel)
private theorem p87517x0_1 : Sum (page 87517) 0 32 10529 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87517x1_2 : Sum (page 87517) 32 32 (-8447) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87517x2_3 : Sum (page 87517) 64 16 (-4420) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87517x1_3 : Sum (page 87517) 32 48 (-12867) := join (a:=32) (n:=32) (m:=16) (z:=(-8447)) (w:=(-4420)) p87517x1_2 p87517x2_3
private theorem p87517x0_3 : Sum (page 87517) 0 80 (-2338) := join (a:=0) (n:=32) (m:=48) (z:=10529) (w:=(-12867)) p87517x0_1 p87517x1_3
private theorem r87517 : Mixed 87517 87518 := rect_one (certify (K:=139) (blocks:=80) (s:=(-580)) (t:=(-2338)) (by decide +kernel) s87517x0_1 p87517x0_3 (by decide +kernel))
private theorem g87517 : Mixed 87518 87523 := from_sparse (skip_interval (n:=5) (w:=0x2038800602) (by decide +kernel))
private theorem s87523x0_1 : Sum (candidate 87523) 1 139 (-593) := checked (by decide +kernel)
private theorem p87523x0_1 : Sum (page 87523) 0 32 10538 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87523x1_2 : Sum (page 87523) 32 32 (-8457) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87523x2_3 : Sum (page 87523) 64 16 (-4406) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87523x1_3 : Sum (page 87523) 32 48 (-12863) := join (a:=32) (n:=32) (m:=16) (z:=(-8457)) (w:=(-4406)) p87523x1_2 p87523x2_3
private theorem p87523x0_3 : Sum (page 87523) 0 80 (-2325) := join (a:=0) (n:=32) (m:=48) (z:=10538) (w:=(-12863)) p87523x0_1 p87523x1_3
private theorem r87523 : Mixed 87523 87524 := rect_one (certify (K:=139) (blocks:=80) (s:=(-593)) (t:=(-2325)) (by decide +kernel) s87523x0_1 p87523x0_3 (by decide +kernel))
private theorem g87523 : Mixed 87524 87539 := from_sparse (skip_interval (n:=15) (w:=0x80610028082204018081a08058081204) (by decide +kernel))
private theorem s87539x0_1 : Sum (candidate 87539) 1 139 (-576) := checked (by decide +kernel)
private theorem p87539x0_1 : Sum (page 87539) 0 32 10539 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87539x1_2 : Sum (page 87539) 32 32 (-8494) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87539x2_3 : Sum (page 87539) 64 16 (-4387) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87539x1_3 : Sum (page 87539) 32 48 (-12881) := join (a:=32) (n:=32) (m:=16) (z:=(-8494)) (w:=(-4387)) p87539x1_2 p87539x2_3
private theorem p87539x0_3 : Sum (page 87539) 0 80 (-2342) := join (a:=0) (n:=32) (m:=48) (z:=10539) (w:=(-12881)) p87539x0_1 p87539x1_3
private theorem r87539 : Mixed 87539 87540 := rect_one (certify (K:=139) (blocks:=80) (s:=(-576)) (t:=(-2342)) (by decide +kernel) s87539x0_1 p87539x0_3 (by decide +kernel))
private theorem g87539 : Mixed 87540 87541 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s87541x0_1 : Sum (candidate 87541) 1 139 (-589) := checked (by decide +kernel)
private theorem p87541x0_1 : Sum (page 87541) 0 32 10539 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87541x1_2 : Sum (page 87541) 32 32 (-8485) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87541x2_3 : Sum (page 87541) 64 16 (-4383) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87541x1_3 : Sum (page 87541) 32 48 (-12868) := join (a:=32) (n:=32) (m:=16) (z:=(-8485)) (w:=(-4383)) p87541x1_2 p87541x2_3
private theorem p87541x0_3 : Sum (page 87541) 0 80 (-2329) := join (a:=0) (n:=32) (m:=48) (z:=10539) (w:=(-12868)) p87541x0_1 p87541x1_3
private theorem r87541 : Mixed 87541 87542 := rect_one (certify (K:=139) (blocks:=80) (s:=(-589)) (t:=(-2329)) (by decide +kernel) s87541x0_1 p87541x0_3 (by decide +kernel))
private theorem g87541 : Mixed 87542 87547 := from_sparse (skip_interval (n:=5) (w:=0x2028201202) (by decide +kernel))
private theorem s87547x0_1 : Sum (candidate 87547) 1 139 (-587) := checked (by decide +kernel)
private theorem p87547x0_1 : Sum (page 87547) 0 32 10524 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87547x1_2 : Sum (page 87547) 32 32 (-8472) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87547x2_3 : Sum (page 87547) 64 16 (-4383) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87547x1_3 : Sum (page 87547) 32 48 (-12855) := join (a:=32) (n:=32) (m:=16) (z:=(-8472)) (w:=(-4383)) p87547x1_2 p87547x2_3
private theorem p87547x0_3 : Sum (page 87547) 0 80 (-2331) := join (a:=0) (n:=32) (m:=48) (z:=10524) (w:=(-12855)) p87547x0_1 p87547x1_3
private theorem r87547 : Mixed 87547 87548 := rect_one (certify (K:=139) (blocks:=80) (s:=(-587)) (t:=(-2331)) (by decide +kernel) s87547x0_1 p87547x0_3 (by decide +kernel))
private theorem g87547 : Mixed 87548 87553 := from_sparse (skip_interval (n:=5) (w:=0xab0e8080604) (by decide +kernel))
private theorem s87553x0_1 : Sum (candidate 87553) 1 139 (-604) := checked (by decide +kernel)
private theorem p87553x0_1 : Sum (page 87553) 0 32 10532 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87553x1_2 : Sum (page 87553) 32 32 (-8478) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87553x2_3 : Sum (page 87553) 64 16 (-4368) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87553x1_3 : Sum (page 87553) 32 48 (-12846) := join (a:=32) (n:=32) (m:=16) (z:=(-8478)) (w:=(-4368)) p87553x1_2 p87553x2_3
private theorem p87553x0_3 : Sum (page 87553) 0 80 (-2314) := join (a:=0) (n:=32) (m:=48) (z:=10532) (w:=(-12846)) p87553x0_1 p87553x1_3
private theorem r87553 : Mixed 87553 87554 := rect_one (certify (K:=139) (blocks:=80) (s:=(-604)) (t:=(-2314)) (by decide +kernel) s87553x0_1 p87553x0_3 (by decide +kernel))
private theorem g87553 : Mixed 87554 87557 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s87557x0_1 : Sum (candidate 87557) 1 139 (-605) := checked (by decide +kernel)
private theorem p87557x0_1 : Sum (page 87557) 0 32 10533 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87557x1_2 : Sum (page 87557) 32 32 (-8475) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87557x2_3 : Sum (page 87557) 64 16 (-4371) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87557x1_3 : Sum (page 87557) 32 48 (-12846) := join (a:=32) (n:=32) (m:=16) (z:=(-8475)) (w:=(-4371)) p87557x1_2 p87557x2_3
private theorem p87557x0_3 : Sum (page 87557) 0 80 (-2313) := join (a:=0) (n:=32) (m:=48) (z:=10533) (w:=(-12846)) p87557x0_1 p87557x1_3
private theorem r87557 : Mixed 87557 87558 := rect_one (certify (K:=139) (blocks:=80) (s:=(-605)) (t:=(-2313)) (by decide +kernel) s87557x0_1 p87557x0_3 (by decide +kernel))
private theorem g87557 : Mixed 87558 87559 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s87559x0_1 : Sum (candidate 87559) 1 139 (-611) := checked (by decide +kernel)
private theorem p87559x0_1 : Sum (page 87559) 0 32 10535 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87559x1_2 : Sum (page 87559) 32 32 (-8473) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87559x2_3 : Sum (page 87559) 64 16 (-4369) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87559x1_3 : Sum (page 87559) 32 48 (-12842) := join (a:=32) (n:=32) (m:=16) (z:=(-8473)) (w:=(-4369)) p87559x1_2 p87559x2_3
private theorem p87559x0_3 : Sum (page 87559) 0 80 (-2307) := join (a:=0) (n:=32) (m:=48) (z:=10535) (w:=(-12842)) p87559x0_1 p87559x1_3
private theorem r87559 : Mixed 87559 87560 := rect_one (certify (K:=139) (blocks:=80) (s:=(-611)) (t:=(-2307)) (by decide +kernel) s87559x0_1 p87559x0_3 (by decide +kernel))
private theorem g87559 : Mixed 87560 87583 := from_sparse (skip_interval (n:=23) (w:=0x81a04048080e080c8080604058088610018080a0418808a208) (by decide +kernel))
private theorem s87583x0_1 : Sum (candidate 87583) 1 139 (-564) := checked (by decide +kernel)
private theorem p87583x0_1 : Sum (page 87583) 0 32 10483 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87583x1_2 : Sum (page 87583) 32 32 (-8466) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87583x2_3 : Sum (page 87583) 64 16 (-4371) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87583x1_3 : Sum (page 87583) 32 48 (-12837) := join (a:=32) (n:=32) (m:=16) (z:=(-8466)) (w:=(-4371)) p87583x1_2 p87583x2_3
private theorem p87583x0_3 : Sum (page 87583) 0 80 (-2354) := join (a:=0) (n:=32) (m:=48) (z:=10483) (w:=(-12837)) p87583x0_1 p87583x1_3
private theorem r87583 : Mixed 87583 87584 := rect_one (certify (K:=139) (blocks:=80) (s:=(-564)) (t:=(-2354)) (by decide +kernel) s87583x0_1 p87583x0_3 (by decide +kernel))
private theorem g87583 : Mixed 87584 87587 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s87587x0_1 : Sum (candidate 87587) 1 139 (-566) := checked (by decide +kernel)
private theorem p87587x0_1 : Sum (page 87587) 0 32 10489 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87587x1_2 : Sum (page 87587) 32 32 (-8474) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87587x2_3 : Sum (page 87587) 64 16 (-4367) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87587x1_3 : Sum (page 87587) 32 48 (-12841) := join (a:=32) (n:=32) (m:=16) (z:=(-8474)) (w:=(-4367)) p87587x1_2 p87587x2_3
private theorem p87587x0_3 : Sum (page 87587) 0 80 (-2352) := join (a:=0) (n:=32) (m:=48) (z:=10489) (w:=(-12841)) p87587x0_1 p87587x1_3
private theorem r87587 : Mixed 87587 87588 := rect_one (certify (K:=139) (blocks:=80) (s:=(-566)) (t:=(-2352)) (by decide +kernel) s87587x0_1 p87587x0_3 (by decide +kernel))
private theorem g87587 : Mixed 87588 87589 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s87589x0_1 : Sum (candidate 87589) 1 139 (-559) := checked (by decide +kernel)
private theorem p87589x0_1 : Sum (page 87589) 0 32 10503 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87589x1_2 : Sum (page 87589) 32 32 (-8494) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87589x2_3 : Sum (page 87589) 64 16 (-4368) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87589x1_3 : Sum (page 87589) 32 48 (-12862) := join (a:=32) (n:=32) (m:=16) (z:=(-8494)) (w:=(-4368)) p87589x1_2 p87589x2_3
private theorem p87589x0_3 : Sum (page 87589) 0 80 (-2359) := join (a:=0) (n:=32) (m:=48) (z:=10503) (w:=(-12862)) p87589x0_1 p87589x1_3
private theorem r87589 : Mixed 87589 87590 := rect_one (certify (K:=139) (blocks:=80) (s:=(-559)) (t:=(-2359)) (by decide +kernel) s87589x0_1 p87589x0_3 (by decide +kernel))
private theorem g87589 : Mixed 87590 87613 := from_sparse (skip_interval (n:=23) (w:=0x109e02018201a0202810060208841f602048100a02058200602) (by decide +kernel))
private theorem s87613x0_1 : Sum (candidate 87613) 1 139 (-582) := checked (by decide +kernel)
private theorem p87613x0_1 : Sum (page 87613) 0 32 10505 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87613x1_2 : Sum (page 87613) 32 32 (-8449) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87613x2_3 : Sum (page 87613) 64 16 (-4392) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87613x1_3 : Sum (page 87613) 32 48 (-12841) := join (a:=32) (n:=32) (m:=16) (z:=(-8449)) (w:=(-4392)) p87613x1_2 p87613x2_3
private theorem p87613x0_3 : Sum (page 87613) 0 80 (-2336) := join (a:=0) (n:=32) (m:=48) (z:=10505) (w:=(-12841)) p87613x0_1 p87613x1_3
private theorem r87613 : Mixed 87613 87614 := rect_one (certify (K:=139) (blocks:=80) (s:=(-582)) (t:=(-2336)) (by decide +kernel) s87613x0_1 p87613x0_3 (by decide +kernel))
private theorem g87613 : Mixed 87614 87623 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02149003602) (by decide +kernel))
private theorem s87623x0_1 : Sum (candidate 87623) 1 139 (-554) := checked (by decide +kernel)
private theorem p87623x0_1 : Sum (page 87623) 0 32 10485 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87623x1_2 : Sum (page 87623) 32 32 (-8457) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87623x2_3 : Sum (page 87623) 64 16 (-4392) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87623x1_3 : Sum (page 87623) 32 48 (-12849) := join (a:=32) (n:=32) (m:=16) (z:=(-8457)) (w:=(-4392)) p87623x1_2 p87623x2_3
private theorem p87623x0_3 : Sum (page 87623) 0 80 (-2364) := join (a:=0) (n:=32) (m:=48) (z:=10485) (w:=(-12849)) p87623x0_1 p87623x1_3
private theorem r87623 : Mixed 87623 87624 := rect_one (certify (K:=139) (blocks:=80) (s:=(-554)) (t:=(-2364)) (by decide +kernel) s87623x0_1 p87623x0_3 (by decide +kernel))
private theorem g87623 : Mixed 87624 87629 := from_sparse (skip_interval (n:=5) (w:=0x401808fa08) (by decide +kernel))
private theorem s87629x0_1 : Sum (candidate 87629) 1 139 (-545) := checked (by decide +kernel)
private theorem p87629x0_1 : Sum (page 87629) 0 32 10486 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87629x1_2 : Sum (page 87629) 32 32 (-8464) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87629x2_3 : Sum (page 87629) 64 16 (-4395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87629x1_3 : Sum (page 87629) 32 48 (-12859) := join (a:=32) (n:=32) (m:=16) (z:=(-8464)) (w:=(-4395)) p87629x1_2 p87629x2_3
private theorem p87629x0_3 : Sum (page 87629) 0 80 (-2373) := join (a:=0) (n:=32) (m:=48) (z:=10486) (w:=(-12859)) p87629x0_1 p87629x1_3
private theorem r87629 : Mixed 87629 87630 := rect_one (certify (K:=139) (blocks:=80) (s:=(-545)) (t:=(-2373)) (by decide +kernel) s87629x0_1 p87629x0_3 (by decide +kernel))
private theorem g87629 : Mixed 87630 87631 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s87631x0_1 : Sum (candidate 87631) 1 139 (-557) := checked (by decide +kernel)
private theorem p87631x0_1 : Sum (page 87631) 0 32 10505 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87631x1_2 : Sum (page 87631) 32 32 (-8472) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87631x2_3 : Sum (page 87631) 64 16 (-4394) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87631x1_3 : Sum (page 87631) 32 48 (-12866) := join (a:=32) (n:=32) (m:=16) (z:=(-8472)) (w:=(-4394)) p87631x1_2 p87631x2_3
private theorem p87631x0_3 : Sum (page 87631) 0 80 (-2361) := join (a:=0) (n:=32) (m:=48) (z:=10505) (w:=(-12866)) p87631x0_1 p87631x1_3
private theorem r87631 : Mixed 87631 87632 := rect_one (certify (K:=139) (blocks:=80) (s:=(-557)) (t:=(-2361)) (by decide +kernel) s87631x0_1 p87631x0_3 (by decide +kernel))
private theorem g87631 : Mixed 87632 87641 := from_sparse (skip_interval (n:=9) (w:=0x8018081604028081210) (by decide +kernel))
private theorem s87641x0_1 : Sum (candidate 87641) 1 139 (-546) := checked (by decide +kernel)
private theorem p87641x0_1 : Sum (page 87641) 0 32 10504 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87641x1_2 : Sum (page 87641) 32 32 (-8500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87641x2_3 : Sum (page 87641) 64 16 (-4376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87641x1_3 : Sum (page 87641) 32 48 (-12876) := join (a:=32) (n:=32) (m:=16) (z:=(-8500)) (w:=(-4376)) p87641x1_2 p87641x2_3
private theorem p87641x0_3 : Sum (page 87641) 0 80 (-2372) := join (a:=0) (n:=32) (m:=48) (z:=10504) (w:=(-12876)) p87641x0_1 p87641x1_3
private theorem r87641 : Mixed 87641 87642 := rect_one (certify (K:=139) (blocks:=80) (s:=(-546)) (t:=(-2372)) (by decide +kernel) s87641x0_1 p87641x0_3 (by decide +kernel))
private theorem g87641 : Mixed 87642 87643 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s87643x0_1 : Sum (candidate 87643) 1 139 (-559) := checked (by decide +kernel)
private theorem p87643x0_1 : Sum (page 87643) 0 32 10511 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87643x1_2 : Sum (page 87643) 32 32 (-8506) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87643x2_3 : Sum (page 87643) 64 16 (-4364) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87643x1_3 : Sum (page 87643) 32 48 (-12870) := join (a:=32) (n:=32) (m:=16) (z:=(-8506)) (w:=(-4364)) p87643x1_2 p87643x2_3
private theorem p87643x0_3 : Sum (page 87643) 0 80 (-2359) := join (a:=0) (n:=32) (m:=48) (z:=10511) (w:=(-12870)) p87643x0_1 p87643x1_3
private theorem r87643 : Mixed 87643 87644 := rect_one (certify (K:=139) (blocks:=80) (s:=(-559)) (t:=(-2359)) (by decide +kernel) s87643x0_1 p87643x0_3 (by decide +kernel))
private theorem g87643 : Mixed 87644 87649 := from_sparse (skip_interval (n:=5) (w:=0x20038080604) (by decide +kernel))
private theorem s87649x0_1 : Sum (candidate 87649) 1 139 (-567) := checked (by decide +kernel)
private theorem p87649x0_1 : Sum (page 87649) 0 32 10511 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87649x1_2 : Sum (page 87649) 32 32 (-8483) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87649x2_3 : Sum (page 87649) 64 16 (-4379) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87649x1_3 : Sum (page 87649) 32 48 (-12862) := join (a:=32) (n:=32) (m:=16) (z:=(-8483)) (w:=(-4379)) p87649x1_2 p87649x2_3
private theorem p87649x0_3 : Sum (page 87649) 0 80 (-2351) := join (a:=0) (n:=32) (m:=48) (z:=10511) (w:=(-12862)) p87649x0_1 p87649x1_3
private theorem r87649 : Mixed 87649 87650 := rect_one (certify (K:=139) (blocks:=80) (s:=(-567)) (t:=(-2351)) (by decide +kernel) s87649x0_1 p87649x0_3 (by decide +kernel))
private theorem g87649 : Mixed 87650 87671 := from_sparse (skip_interval (n:=21) (w:=0x20d8103a02028400602188101602018200a020b8101202) (by decide +kernel))
private theorem s87671x0_1 : Sum (candidate 87671) 1 139 (-568) := checked (by decide +kernel)
private theorem p87671x0_1 : Sum (page 87671) 0 32 10487 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87671x1_2 : Sum (page 87671) 32 32 (-8438) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87671x2_3 : Sum (page 87671) 64 16 (-4399) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87671x1_3 : Sum (page 87671) 32 48 (-12837) := join (a:=32) (n:=32) (m:=16) (z:=(-8438)) (w:=(-4399)) p87671x1_2 p87671x2_3
private theorem p87671x0_3 : Sum (page 87671) 0 80 (-2350) := join (a:=0) (n:=32) (m:=48) (z:=10487) (w:=(-12837)) p87671x0_1 p87671x1_3
private theorem r87671 : Mixed 87671 87672 := rect_one (certify (K:=139) (blocks:=80) (s:=(-568)) (t:=(-2350)) (by decide +kernel) s87671x0_1 p87671x0_3 (by decide +kernel))
private theorem g87671 : Mixed 87672 87679 := from_sparse (skip_interval (n:=7) (w:=0x85604018089208) (by decide +kernel))
private theorem s87679x0_1 : Sum (candidate 87679) 1 139 (-541) := checked (by decide +kernel)
private theorem p87679x0_1 : Sum (page 87679) 0 32 10494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87679x1_2 : Sum (page 87679) 32 32 (-8477) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87679x2_3 : Sum (page 87679) 64 16 (-4394) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87679x1_3 : Sum (page 87679) 32 48 (-12871) := join (a:=32) (n:=32) (m:=16) (z:=(-8477)) (w:=(-4394)) p87679x1_2 p87679x2_3
private theorem p87679x0_3 : Sum (page 87679) 0 80 (-2377) := join (a:=0) (n:=32) (m:=48) (z:=10494) (w:=(-12871)) p87679x0_1 p87679x1_3
private theorem r87679 : Mixed 87679 87680 := rect_one (certify (K:=139) (blocks:=80) (s:=(-541)) (t:=(-2377)) (by decide +kernel) s87679x0_1 p87679x0_3 (by decide +kernel))
private theorem g87679 : Mixed 87680 87683 := from_sparse (skip_interval (n:=3) (w:=0x80680) (by decide +kernel))
private theorem s87683x0_1 : Sum (candidate 87683) 1 139 (-526) := checked (by decide +kernel)
private theorem p87683x0_1 : Sum (page 87683) 0 32 10487 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87683x1_2 : Sum (page 87683) 32 32 (-8476) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87683x2_3 : Sum (page 87683) 64 16 (-4403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87683x1_3 : Sum (page 87683) 32 48 (-12879) := join (a:=32) (n:=32) (m:=16) (z:=(-8476)) (w:=(-4403)) p87683x1_2 p87683x2_3
private theorem p87683x0_3 : Sum (page 87683) 0 80 (-2392) := join (a:=0) (n:=32) (m:=48) (z:=10487) (w:=(-12879)) p87683x0_1 p87683x1_3
private theorem r87683 : Mixed 87683 87684 := rect_one (certify (K:=139) (blocks:=80) (s:=(-526)) (t:=(-2392)) (by decide +kernel) s87683x0_1 p87683x0_3 (by decide +kernel))
private theorem g87683 : Mixed 87684 87691 := from_sparse (skip_interval (n:=7) (w:=0x80e08048080a04) (by decide +kernel))
private theorem s87691x0_1 : Sum (candidate 87691) 1 139 (-552) := checked (by decide +kernel)
private theorem p87691x0_1 : Sum (page 87691) 0 32 10494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87691x1_2 : Sum (page 87691) 32 32 (-8469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87691x2_3 : Sum (page 87691) 64 16 (-4391) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87691x1_3 : Sum (page 87691) 32 48 (-12860) := join (a:=32) (n:=32) (m:=16) (z:=(-8469)) (w:=(-4391)) p87691x1_2 p87691x2_3
private theorem p87691x0_3 : Sum (page 87691) 0 80 (-2366) := join (a:=0) (n:=32) (m:=48) (z:=10494) (w:=(-12860)) p87691x0_1 p87691x1_3
private theorem r87691 : Mixed 87691 87692 := rect_one (certify (K:=139) (blocks:=80) (s:=(-552)) (t:=(-2366)) (by decide +kernel) s87691x0_1 p87691x0_3 (by decide +kernel))
private theorem g87691 : Mixed 87692 87697 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s87697x0_1 : Sum (candidate 87697) 1 139 (-573) := checked (by decide +kernel)
private theorem p87697x0_1 : Sum (page 87697) 0 32 10512 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87697x1_2 : Sum (page 87697) 32 32 (-8469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87697x2_3 : Sum (page 87697) 64 16 (-4388) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87697x1_3 : Sum (page 87697) 32 48 (-12857) := join (a:=32) (n:=32) (m:=16) (z:=(-8469)) (w:=(-4388)) p87697x1_2 p87697x2_3
private theorem p87697x0_3 : Sum (page 87697) 0 80 (-2345) := join (a:=0) (n:=32) (m:=48) (z:=10512) (w:=(-12857)) p87697x0_1 p87697x1_3
private theorem r87697 : Mixed 87697 87698 := rect_one (certify (K:=139) (blocks:=80) (s:=(-573)) (t:=(-2345)) (by decide +kernel) s87697x0_1 p87697x0_3 (by decide +kernel))
private theorem g87697 : Mixed 87698 87701 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s87701x0_1 : Sum (candidate 87701) 1 139 (-561) := checked (by decide +kernel)
private theorem p87701x0_1 : Sum (page 87701) 0 32 10502 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87701x1_2 : Sum (page 87701) 32 32 (-8480) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87701x2_3 : Sum (page 87701) 64 16 (-4379) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87701x1_3 : Sum (page 87701) 32 48 (-12859) := join (a:=32) (n:=32) (m:=16) (z:=(-8480)) (w:=(-4379)) p87701x1_2 p87701x2_3
private theorem p87701x0_3 : Sum (page 87701) 0 80 (-2357) := join (a:=0) (n:=32) (m:=48) (z:=10502) (w:=(-12859)) p87701x0_1 p87701x1_3
private theorem r87701 : Mixed 87701 87702 := rect_one (certify (K:=139) (blocks:=80) (s:=(-561)) (t:=(-2357)) (by decide +kernel) s87701x0_1 p87701x0_3 (by decide +kernel))
private theorem g87701 : Mixed 87702 87719 := from_sparse (skip_interval (n:=17) (w:=0x2018100a0277880060245811ca02048200e02) (by decide +kernel))
private theorem s87719x0_1 : Sum (candidate 87719) 1 139 (-542) := checked (by decide +kernel)
private theorem p87719x0_1 : Sum (page 87719) 0 32 10483 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87719x1_2 : Sum (page 87719) 32 32 (-8456) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87719x2_3 : Sum (page 87719) 64 16 (-4403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87719x1_3 : Sum (page 87719) 32 48 (-12859) := join (a:=32) (n:=32) (m:=16) (z:=(-8456)) (w:=(-4403)) p87719x1_2 p87719x2_3
private theorem p87719x0_3 : Sum (page 87719) 0 80 (-2376) := join (a:=0) (n:=32) (m:=48) (z:=10483) (w:=(-12859)) p87719x0_1 p87719x1_3
private theorem r87719 : Mixed 87719 87720 := rect_one (certify (K:=139) (blocks:=80) (s:=(-542)) (t:=(-2376)) (by decide +kernel) s87719x0_1 p87719x0_3 (by decide +kernel))
private theorem g87719 : Mixed 87720 87721 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s87721x0_1 : Sum (candidate 87721) 1 139 (-532) := checked (by decide +kernel)
private theorem p87721x0_1 : Sum (page 87721) 0 32 10491 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87721x1_2 : Sum (page 87721) 32 32 (-8467) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87721x2_3 : Sum (page 87721) 64 16 (-4410) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87721x1_3 : Sum (page 87721) 32 48 (-12877) := join (a:=32) (n:=32) (m:=16) (z:=(-8467)) (w:=(-4410)) p87721x1_2 p87721x2_3
private theorem p87721x0_3 : Sum (page 87721) 0 80 (-2386) := join (a:=0) (n:=32) (m:=48) (z:=10491) (w:=(-12877)) p87721x0_1 p87721x1_3
private theorem r87721 : Mixed 87721 87722 := rect_one (certify (K:=139) (blocks:=80) (s:=(-532)) (t:=(-2386)) (by decide +kernel) s87721x0_1 p87721x0_3 (by decide +kernel))
private theorem g87721 : Mixed 87722 87739 := from_sparse (skip_interval (n:=17) (w:=0x20682006021d8100e02018404a020c811e602) (by decide +kernel))
private theorem s87739x0_1 : Sum (candidate 87739) 1 139 (-558) := checked (by decide +kernel)
private theorem p87739x0_1 : Sum (page 87739) 0 32 10487 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87739x1_2 : Sum (page 87739) 32 32 (-8431) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87739x2_3 : Sum (page 87739) 64 16 (-4416) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87739x1_3 : Sum (page 87739) 32 48 (-12847) := join (a:=32) (n:=32) (m:=16) (z:=(-8431)) (w:=(-4416)) p87739x1_2 p87739x2_3
private theorem p87739x0_3 : Sum (page 87739) 0 80 (-2360) := join (a:=0) (n:=32) (m:=48) (z:=10487) (w:=(-12847)) p87739x0_1 p87739x1_3
private theorem r87739 : Mixed 87739 87740 := rect_one (certify (K:=139) (blocks:=80) (s:=(-558)) (t:=(-2360)) (by decide +kernel) s87739x0_1 p87739x0_3 (by decide +kernel))
private theorem g87739 : Mixed 87740 87743 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s87743x0_1 : Sum (candidate 87743) 1 139 (-519) := checked (by decide +kernel)
private theorem p87743x0_1 : Sum (page 87743) 0 32 10491 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87743x1_2 : Sum (page 87743) 32 32 (-8468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87743x2_3 : Sum (page 87743) 64 16 (-4422) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87743x1_3 : Sum (page 87743) 32 48 (-12890) := join (a:=32) (n:=32) (m:=16) (z:=(-8468)) (w:=(-4422)) p87743x1_2 p87743x2_3
private theorem p87743x0_3 : Sum (page 87743) 0 80 (-2399) := join (a:=0) (n:=32) (m:=48) (z:=10491) (w:=(-12890)) p87743x0_1 p87743x1_3
private theorem r87743 : Mixed 87743 87744 := rect_one (certify (K:=139) (blocks:=80) (s:=(-519)) (t:=(-2399)) (by decide +kernel) s87743x0_1 p87743x0_3 (by decide +kernel))
private theorem g87743 : Mixed 87744 87751 := from_sparse (skip_interval (n:=7) (w:=0x85e04018080a40) (by decide +kernel))
private theorem s87751x0_1 : Sum (candidate 87751) 1 139 (-552) := checked (by decide +kernel)
private theorem p87751x0_1 : Sum (page 87751) 0 32 10521 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87751x1_2 : Sum (page 87751) 32 32 (-8474) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87751x2_3 : Sum (page 87751) 64 16 (-4413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87751x1_3 : Sum (page 87751) 32 48 (-12887) := join (a:=32) (n:=32) (m:=16) (z:=(-8474)) (w:=(-4413)) p87751x1_2 p87751x2_3
private theorem p87751x0_3 : Sum (page 87751) 0 80 (-2366) := join (a:=0) (n:=32) (m:=48) (z:=10521) (w:=(-12887)) p87751x0_1 p87751x1_3
private theorem r87751 : Mixed 87751 87752 := rect_one (certify (K:=139) (blocks:=80) (s:=(-552)) (t:=(-2366)) (by decide +kernel) s87751x0_1 p87751x0_3 (by decide +kernel))
private theorem g87751 : Mixed 87752 87767 := from_sparse (skip_interval (n:=15) (w:=0x8060406808261004808fe04028080608) (by decide +kernel))
private theorem s87767x0_1 : Sum (candidate 87767) 1 139 (-583) := checked (by decide +kernel)
private theorem p87767x0_1 : Sum (page 87767) 0 32 10504 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87767x1_2 : Sum (page 87767) 32 32 (-8409) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87767x2_3 : Sum (page 87767) 64 16 (-4430) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87767x1_3 : Sum (page 87767) 32 48 (-12839) := join (a:=32) (n:=32) (m:=16) (z:=(-8409)) (w:=(-4430)) p87767x1_2 p87767x2_3
private theorem p87767x0_3 : Sum (page 87767) 0 80 (-2335) := join (a:=0) (n:=32) (m:=48) (z:=10504) (w:=(-12839)) p87767x0_1 p87767x1_3
private theorem r87767 : Mixed 87767 87768 := rect_one (certify (K:=139) (blocks:=80) (s:=(-583)) (t:=(-2335)) (by decide +kernel) s87767x0_1 p87767x0_3 (by decide +kernel))
private theorem g87767 : Mixed 87768 87793 := from_sparse (skip_interval (n:=25) (w:=0x10058080604038080a080180852041e80836200c8080e04018081608) (by decide +kernel))
private theorem s87793x0_1 : Sum (candidate 87793) 1 139 (-499) := checked (by decide +kernel)
private theorem p87793x0_1 : Sum (page 87793) 0 32 10463 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87793x1_2 : Sum (page 87793) 32 32 (-8479) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87793x2_3 : Sum (page 87793) 64 16 (-4403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87793x1_3 : Sum (page 87793) 32 48 (-12882) := join (a:=32) (n:=32) (m:=16) (z:=(-8479)) (w:=(-4403)) p87793x1_2 p87793x2_3
private theorem p87793x0_3 : Sum (page 87793) 0 80 (-2419) := join (a:=0) (n:=32) (m:=48) (z:=10463) (w:=(-12882)) p87793x0_1 p87793x1_3
private theorem r87793 : Mixed 87793 87794 := rect_one (certify (K:=139) (blocks:=80) (s:=(-499)) (t:=(-2419)) (by decide +kernel) s87793x0_1 p87793x0_3 (by decide +kernel))
private theorem g87793 : Mixed 87794 87797 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s87797x0_1 : Sum (candidate 87797) 1 139 (-527) := checked (by decide +kernel)
private theorem p87797x0_1 : Sum (page 87797) 0 32 10481 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87797x1_2 : Sum (page 87797) 32 32 (-8462) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87797x2_3 : Sum (page 87797) 64 16 (-4410) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87797x1_3 : Sum (page 87797) 32 48 (-12872) := join (a:=32) (n:=32) (m:=16) (z:=(-8462)) (w:=(-4410)) p87797x1_2 p87797x2_3
private theorem p87797x0_3 : Sum (page 87797) 0 80 (-2391) := join (a:=0) (n:=32) (m:=48) (z:=10481) (w:=(-12872)) p87797x0_1 p87797x1_3
private theorem r87797 : Mixed 87797 87798 := rect_one (certify (K:=139) (blocks:=80) (s:=(-527)) (t:=(-2391)) (by decide +kernel) s87797x0_1 p87797x0_3 (by decide +kernel))
private theorem g87797 : Mixed 87798 87803 := from_sparse (skip_interval (n:=5) (w:=0x2018202602) (by decide +kernel))
private theorem s87803x0_1 : Sum (candidate 87803) 1 139 (-508) := checked (by decide +kernel)
private theorem p87803x0_1 : Sum (page 87803) 0 32 10462 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87803x1_2 : Sum (page 87803) 32 32 (-8457) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87803x2_3 : Sum (page 87803) 64 16 (-4415) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87803x1_3 : Sum (page 87803) 32 48 (-12872) := join (a:=32) (n:=32) (m:=16) (z:=(-8457)) (w:=(-4415)) p87803x1_2 p87803x2_3
private theorem p87803x0_3 : Sum (page 87803) 0 80 (-2410) := join (a:=0) (n:=32) (m:=48) (z:=10462) (w:=(-12872)) p87803x0_1 p87803x1_3
private theorem r87803 : Mixed 87803 87804 := rect_one (certify (K:=139) (blocks:=80) (s:=(-508)) (t:=(-2410)) (by decide +kernel) s87803x0_1 p87803x0_3 (by decide +kernel))
private theorem g87803 : Mixed 87804 87811 := from_sparse (skip_interval (n:=7) (w:=0xa2b00018080a04) (by decide +kernel))
private theorem s87811x0_1 : Sum (candidate 87811) 1 139 (-484) := checked (by decide +kernel)
private theorem p87811x0_1 : Sum (page 87811) 0 32 10449 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87811x1_2 : Sum (page 87811) 32 32 (-8460) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87811x2_3 : Sum (page 87811) 64 16 (-4423) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87811x1_3 : Sum (page 87811) 32 48 (-12883) := join (a:=32) (n:=32) (m:=16) (z:=(-8460)) (w:=(-4423)) p87811x1_2 p87811x2_3
private theorem p87811x0_3 : Sum (page 87811) 0 80 (-2434) := join (a:=0) (n:=32) (m:=48) (z:=10449) (w:=(-12883)) p87811x0_1 p87811x1_3
private theorem r87811 : Mixed 87811 87812 := rect_one (certify (K:=139) (blocks:=80) (s:=(-484)) (t:=(-2434)) (by decide +kernel) s87811x0_1 p87811x0_3 (by decide +kernel))
private theorem g87811 : Mixed 87812 87833 := from_sparse (skip_interval (n:=21) (w:=0x80d8080e042380806100f8086a04018091208028081204) (by decide +kernel))
private theorem s87833x0_1 : Sum (candidate 87833) 1 138 (-467) := checked (by decide +kernel)
private theorem p87833x0_1 : Sum (page 87833) 0 32 10431 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87833x1_2 : Sum (page 87833) 32 32 (-8445) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87833x2_3 : Sum (page 87833) 64 16 (-4416) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87833x1_3 : Sum (page 87833) 32 48 (-12861) := join (a:=32) (n:=32) (m:=16) (z:=(-8445)) (w:=(-4416)) p87833x1_2 p87833x2_3
private theorem p87833x0_3 : Sum (page 87833) 0 80 (-2430) := join (a:=0) (n:=32) (m:=48) (z:=10431) (w:=(-12861)) p87833x0_1 p87833x1_3
private theorem r87833 : Mixed 87833 87834 := rect_one (certify (K:=138) (blocks:=80) (s:=(-467)) (t:=(-2430)) (by decide +kernel) s87833x0_1 p87833x0_3 (by decide +kernel))
private theorem g87833 : Mixed 87834 87853 := from_sparse (skip_interval (n:=19) (w:=0x10760204820d602028100602068802202018100a02) (by decide +kernel))
private theorem s87853x0_1 : Sum (candidate 87853) 1 138 (-519) := checked (by decide +kernel)
private theorem p87853x0_1 : Sum (page 87853) 0 32 10482 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87853x1_2 : Sum (page 87853) 32 32 (-8455) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87853x2_3 : Sum (page 87853) 64 16 (-4405) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87853x1_3 : Sum (page 87853) 32 48 (-12860) := join (a:=32) (n:=32) (m:=16) (z:=(-8455)) (w:=(-4405)) p87853x1_2 p87853x2_3
private theorem p87853x0_3 : Sum (page 87853) 0 80 (-2378) := join (a:=0) (n:=32) (m:=48) (z:=10482) (w:=(-12860)) p87853x0_1 p87853x1_3
private theorem r87853 : Mixed 87853 87854 := rect_one (certify (K:=138) (blocks:=80) (s:=(-519)) (t:=(-2378)) (by decide +kernel) s87853x0_1 p87853x0_3 (by decide +kernel))
private theorem g87853 : Mixed 87854 87869 := from_sparse (skip_interval (n:=15) (w:=0x10120202820520201810ce02188400602) (by decide +kernel))
private theorem s87869x0_1 : Sum (candidate 87869) 1 138 (-532) := checked (by decide +kernel)
private theorem p87869x0_1 : Sum (page 87869) 0 32 10508 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87869x1_2 : Sum (page 87869) 32 32 (-8464) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87869x2_3 : Sum (page 87869) 64 16 (-4409) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87869x1_3 : Sum (page 87869) 32 48 (-12873) := join (a:=32) (n:=32) (m:=16) (z:=(-8464)) (w:=(-4409)) p87869x1_2 p87869x2_3
private theorem p87869x0_3 : Sum (page 87869) 0 80 (-2365) := join (a:=0) (n:=32) (m:=48) (z:=10508) (w:=(-12873)) p87869x0_1 p87869x1_3
private theorem r87869 : Mixed 87869 87870 := rect_one (certify (K:=138) (blocks:=80) (s:=(-532)) (t:=(-2365)) (by decide +kernel) s87869x0_1 p87869x0_3 (by decide +kernel))
private theorem g87869 : Mixed 87870 87877 := from_sparse (skip_interval (n:=7) (w:=0x10fa02019000e02) (by decide +kernel))
private theorem s87877x0_1 : Sum (candidate 87877) 1 138 (-526) := checked (by decide +kernel)
private theorem p87877x0_1 : Sum (page 87877) 0 32 10508 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87877x1_2 : Sum (page 87877) 32 32 (-8462) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87877x2_3 : Sum (page 87877) 64 16 (-4417) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87877x1_3 : Sum (page 87877) 32 48 (-12879) := join (a:=32) (n:=32) (m:=16) (z:=(-8462)) (w:=(-4417)) p87877x1_2 p87877x2_3
private theorem p87877x0_3 : Sum (page 87877) 0 80 (-2371) := join (a:=0) (n:=32) (m:=48) (z:=10508) (w:=(-12879)) p87877x0_1 p87877x1_3
private theorem r87877 : Mixed 87877 87878 := rect_one (certify (K:=138) (blocks:=80) (s:=(-526)) (t:=(-2371)) (by decide +kernel) s87877x0_1 p87877x0_3 (by decide +kernel))
private theorem g87877 : Mixed 87878 87881 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s87881x0_1 : Sum (candidate 87881) 1 138 (-510) := checked (by decide +kernel)
private theorem p87881x0_1 : Sum (page 87881) 0 32 10508 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87881x1_2 : Sum (page 87881) 32 32 (-8468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87881x2_3 : Sum (page 87881) 64 16 (-4427) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87881x1_3 : Sum (page 87881) 32 48 (-12895) := join (a:=32) (n:=32) (m:=16) (z:=(-8468)) (w:=(-4427)) p87881x1_2 p87881x2_3
private theorem p87881x0_3 : Sum (page 87881) 0 80 (-2387) := join (a:=0) (n:=32) (m:=48) (z:=10508) (w:=(-12895)) p87881x0_1 p87881x1_3
private theorem r87881 : Mixed 87881 87882 := rect_one (certify (K:=138) (blocks:=80) (s:=(-510)) (t:=(-2387)) (by decide +kernel) s87881x0_1 p87881x0_3 (by decide +kernel))
private theorem g87881 : Mixed 87882 87887 := from_sparse (skip_interval (n:=5) (w:=0x2288102e02) (by decide +kernel))
private theorem s87887x0_1 : Sum (candidate 87887) 1 138 (-517) := checked (by decide +kernel)
private theorem p87887x0_1 : Sum (page 87887) 0 32 10502 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87887x1_2 : Sum (page 87887) 32 32 (-8447) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87887x2_3 : Sum (page 87887) 64 16 (-4435) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87887x1_3 : Sum (page 87887) 32 48 (-12882) := join (a:=32) (n:=32) (m:=16) (z:=(-8447)) (w:=(-4435)) p87887x1_2 p87887x2_3
private theorem p87887x0_3 : Sum (page 87887) 0 80 (-2380) := join (a:=0) (n:=32) (m:=48) (z:=10502) (w:=(-12882)) p87887x0_1 p87887x1_3
private theorem r87887 : Mixed 87887 87888 := rect_one (certify (K:=138) (blocks:=80) (s:=(-517)) (t:=(-2380)) (by decide +kernel) s87887x0_1 p87887x0_3 (by decide +kernel))
private theorem g87887 : Mixed 87888 87911 := from_sparse (skip_interval (n:=23) (w:=0x80604088080a20048081604038080608028081a04018096610) (by decide +kernel))
private theorem s87911x0_1 : Sum (candidate 87911) 1 138 (-496) := checked (by decide +kernel)
private theorem p87911x0_1 : Sum (page 87911) 0 32 10486 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87911x1_2 : Sum (page 87911) 32 32 (-8439) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87911x2_3 : Sum (page 87911) 64 16 (-4448) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p87911x1_3 : Sum (page 87911) 32 48 (-12887) := join (a:=32) (n:=32) (m:=16) (z:=(-8439)) (w:=(-4448)) p87911x1_2 p87911x2_3
private theorem p87911x0_3 : Sum (page 87911) 0 80 (-2401) := join (a:=0) (n:=32) (m:=48) (z:=10486) (w:=(-12887)) p87911x0_1 p87911x1_3
private theorem r87911 : Mixed 87911 87912 := rect_one (certify (K:=138) (blocks:=80) (s:=(-496)) (t:=(-2401)) (by decide +kernel) s87911x0_1 p87911x0_3 (by decide +kernel))
private theorem g87911 : Mixed 87912 87917 := from_sparse (skip_interval (n:=5) (w:=0x4018080e08) (by decide +kernel))
private theorem h0_1 : Mixed 87433 87434 := r87433
private theorem h1_2 : Mixed 87434 87443 := g87433
private theorem h2_3 : Mixed 87443 87444 := r87443
private theorem h1_3 : Mixed 87434 87444 := mixed_join (b:=87443) h1_2 h2_3
private theorem h0_3 : Mixed 87433 87444 := mixed_join (b:=87434) h0_1 h1_3
private theorem h3_4 : Mixed 87444 87473 := g87443
private theorem h4_5 : Mixed 87473 87474 := r87473
private theorem h5_6 : Mixed 87474 87481 := g87473
private theorem h4_6 : Mixed 87473 87481 := mixed_join (b:=87474) h4_5 h5_6
private theorem h3_6 : Mixed 87444 87481 := mixed_join (b:=87473) h3_4 h4_6
private theorem h0_6 : Mixed 87433 87481 := mixed_join (b:=87444) h0_3 h3_6
private theorem h6_7 : Mixed 87481 87482 := r87481
private theorem h7_8 : Mixed 87482 87491 := g87481
private theorem h8_9 : Mixed 87491 87492 := r87491
private theorem h7_9 : Mixed 87482 87492 := mixed_join (b:=87491) h7_8 h8_9
private theorem h6_9 : Mixed 87481 87492 := mixed_join (b:=87482) h6_7 h7_9
private theorem h9_10 : Mixed 87492 87509 := g87491
private theorem h10_11 : Mixed 87509 87510 := r87509
private theorem h11_12 : Mixed 87510 87511 := g87509
private theorem h10_12 : Mixed 87509 87511 := mixed_join (b:=87510) h10_11 h11_12
private theorem h9_12 : Mixed 87492 87511 := mixed_join (b:=87509) h9_10 h10_12
private theorem h6_12 : Mixed 87481 87511 := mixed_join (b:=87492) h6_9 h9_12
private theorem h0_12 : Mixed 87433 87511 := mixed_join (b:=87481) h0_6 h6_12
private theorem h12_13 : Mixed 87511 87512 := r87511
private theorem h13_14 : Mixed 87512 87517 := g87511
private theorem h14_15 : Mixed 87517 87518 := r87517
private theorem h13_15 : Mixed 87512 87518 := mixed_join (b:=87517) h13_14 h14_15
private theorem h12_15 : Mixed 87511 87518 := mixed_join (b:=87512) h12_13 h13_15
private theorem h15_16 : Mixed 87518 87523 := g87517
private theorem h16_17 : Mixed 87523 87524 := r87523
private theorem h17_18 : Mixed 87524 87539 := g87523
private theorem h16_18 : Mixed 87523 87539 := mixed_join (b:=87524) h16_17 h17_18
private theorem h15_18 : Mixed 87518 87539 := mixed_join (b:=87523) h15_16 h16_18
private theorem h12_18 : Mixed 87511 87539 := mixed_join (b:=87518) h12_15 h15_18
private theorem h18_19 : Mixed 87539 87540 := r87539
private theorem h19_20 : Mixed 87540 87541 := g87539
private theorem h20_21 : Mixed 87541 87542 := r87541
private theorem h19_21 : Mixed 87540 87542 := mixed_join (b:=87541) h19_20 h20_21
private theorem h18_21 : Mixed 87539 87542 := mixed_join (b:=87540) h18_19 h19_21
private theorem h21_22 : Mixed 87542 87547 := g87541
private theorem h22_23 : Mixed 87547 87548 := r87547
private theorem h23_24 : Mixed 87548 87553 := g87547
private theorem h22_24 : Mixed 87547 87553 := mixed_join (b:=87548) h22_23 h23_24
private theorem h21_24 : Mixed 87542 87553 := mixed_join (b:=87547) h21_22 h22_24
private theorem h18_24 : Mixed 87539 87553 := mixed_join (b:=87542) h18_21 h21_24
private theorem h12_24 : Mixed 87511 87553 := mixed_join (b:=87539) h12_18 h18_24
private theorem h0_24 : Mixed 87433 87553 := mixed_join (b:=87511) h0_12 h12_24
private theorem h24_25 : Mixed 87553 87554 := r87553
private theorem h25_26 : Mixed 87554 87557 := g87553
private theorem h26_27 : Mixed 87557 87558 := r87557
private theorem h25_27 : Mixed 87554 87558 := mixed_join (b:=87557) h25_26 h26_27
private theorem h24_27 : Mixed 87553 87558 := mixed_join (b:=87554) h24_25 h25_27
private theorem h27_28 : Mixed 87558 87559 := g87557
private theorem h28_29 : Mixed 87559 87560 := r87559
private theorem h29_30 : Mixed 87560 87583 := g87559
private theorem h28_30 : Mixed 87559 87583 := mixed_join (b:=87560) h28_29 h29_30
private theorem h27_30 : Mixed 87558 87583 := mixed_join (b:=87559) h27_28 h28_30
private theorem h24_30 : Mixed 87553 87583 := mixed_join (b:=87558) h24_27 h27_30
private theorem h30_31 : Mixed 87583 87584 := r87583
private theorem h31_32 : Mixed 87584 87587 := g87583
private theorem h32_33 : Mixed 87587 87588 := r87587
private theorem h31_33 : Mixed 87584 87588 := mixed_join (b:=87587) h31_32 h32_33
private theorem h30_33 : Mixed 87583 87588 := mixed_join (b:=87584) h30_31 h31_33
private theorem h33_34 : Mixed 87588 87589 := g87587
private theorem h34_35 : Mixed 87589 87590 := r87589
private theorem h35_36 : Mixed 87590 87613 := g87589
private theorem h34_36 : Mixed 87589 87613 := mixed_join (b:=87590) h34_35 h35_36
private theorem h33_36 : Mixed 87588 87613 := mixed_join (b:=87589) h33_34 h34_36
private theorem h30_36 : Mixed 87583 87613 := mixed_join (b:=87588) h30_33 h33_36
private theorem h24_36 : Mixed 87553 87613 := mixed_join (b:=87583) h24_30 h30_36
private theorem h36_37 : Mixed 87613 87614 := r87613
private theorem h37_38 : Mixed 87614 87623 := g87613
private theorem h38_39 : Mixed 87623 87624 := r87623
private theorem h37_39 : Mixed 87614 87624 := mixed_join (b:=87623) h37_38 h38_39
private theorem h36_39 : Mixed 87613 87624 := mixed_join (b:=87614) h36_37 h37_39
private theorem h39_40 : Mixed 87624 87629 := g87623
private theorem h40_41 : Mixed 87629 87630 := r87629
private theorem h41_42 : Mixed 87630 87631 := g87629
private theorem h40_42 : Mixed 87629 87631 := mixed_join (b:=87630) h40_41 h41_42
private theorem h39_42 : Mixed 87624 87631 := mixed_join (b:=87629) h39_40 h40_42
private theorem h36_42 : Mixed 87613 87631 := mixed_join (b:=87624) h36_39 h39_42
private theorem h42_43 : Mixed 87631 87632 := r87631
private theorem h43_44 : Mixed 87632 87641 := g87631
private theorem h44_45 : Mixed 87641 87642 := r87641
private theorem h43_45 : Mixed 87632 87642 := mixed_join (b:=87641) h43_44 h44_45
private theorem h42_45 : Mixed 87631 87642 := mixed_join (b:=87632) h42_43 h43_45
private theorem h45_46 : Mixed 87642 87643 := g87641
private theorem h46_47 : Mixed 87643 87644 := r87643
private theorem h47_48 : Mixed 87644 87649 := g87643
private theorem h46_48 : Mixed 87643 87649 := mixed_join (b:=87644) h46_47 h47_48
private theorem h45_48 : Mixed 87642 87649 := mixed_join (b:=87643) h45_46 h46_48
private theorem h42_48 : Mixed 87631 87649 := mixed_join (b:=87642) h42_45 h45_48
private theorem h36_48 : Mixed 87613 87649 := mixed_join (b:=87631) h36_42 h42_48
private theorem h24_48 : Mixed 87553 87649 := mixed_join (b:=87613) h24_36 h36_48
private theorem h0_48 : Mixed 87433 87649 := mixed_join (b:=87553) h0_24 h24_48
private theorem h48_49 : Mixed 87649 87650 := r87649
private theorem h49_50 : Mixed 87650 87671 := g87649
private theorem h50_51 : Mixed 87671 87672 := r87671
private theorem h49_51 : Mixed 87650 87672 := mixed_join (b:=87671) h49_50 h50_51
private theorem h48_51 : Mixed 87649 87672 := mixed_join (b:=87650) h48_49 h49_51
private theorem h51_52 : Mixed 87672 87679 := g87671
private theorem h52_53 : Mixed 87679 87680 := r87679
private theorem h53_54 : Mixed 87680 87683 := g87679
private theorem h52_54 : Mixed 87679 87683 := mixed_join (b:=87680) h52_53 h53_54
private theorem h51_54 : Mixed 87672 87683 := mixed_join (b:=87679) h51_52 h52_54
private theorem h48_54 : Mixed 87649 87683 := mixed_join (b:=87672) h48_51 h51_54
private theorem h54_55 : Mixed 87683 87684 := r87683
private theorem h55_56 : Mixed 87684 87691 := g87683
private theorem h56_57 : Mixed 87691 87692 := r87691
private theorem h55_57 : Mixed 87684 87692 := mixed_join (b:=87691) h55_56 h56_57
private theorem h54_57 : Mixed 87683 87692 := mixed_join (b:=87684) h54_55 h55_57
private theorem h57_58 : Mixed 87692 87697 := g87691
private theorem h58_59 : Mixed 87697 87698 := r87697
private theorem h59_60 : Mixed 87698 87701 := g87697
private theorem h58_60 : Mixed 87697 87701 := mixed_join (b:=87698) h58_59 h59_60
private theorem h57_60 : Mixed 87692 87701 := mixed_join (b:=87697) h57_58 h58_60
private theorem h54_60 : Mixed 87683 87701 := mixed_join (b:=87692) h54_57 h57_60
private theorem h48_60 : Mixed 87649 87701 := mixed_join (b:=87683) h48_54 h54_60
private theorem h60_61 : Mixed 87701 87702 := r87701
private theorem h61_62 : Mixed 87702 87719 := g87701
private theorem h62_63 : Mixed 87719 87720 := r87719
private theorem h61_63 : Mixed 87702 87720 := mixed_join (b:=87719) h61_62 h62_63
private theorem h60_63 : Mixed 87701 87720 := mixed_join (b:=87702) h60_61 h61_63
private theorem h63_64 : Mixed 87720 87721 := g87719
private theorem h64_65 : Mixed 87721 87722 := r87721
private theorem h65_66 : Mixed 87722 87739 := g87721
private theorem h64_66 : Mixed 87721 87739 := mixed_join (b:=87722) h64_65 h65_66
private theorem h63_66 : Mixed 87720 87739 := mixed_join (b:=87721) h63_64 h64_66
private theorem h60_66 : Mixed 87701 87739 := mixed_join (b:=87720) h60_63 h63_66
private theorem h66_67 : Mixed 87739 87740 := r87739
private theorem h67_68 : Mixed 87740 87743 := g87739
private theorem h68_69 : Mixed 87743 87744 := r87743
private theorem h67_69 : Mixed 87740 87744 := mixed_join (b:=87743) h67_68 h68_69
private theorem h66_69 : Mixed 87739 87744 := mixed_join (b:=87740) h66_67 h67_69
private theorem h69_70 : Mixed 87744 87751 := g87743
private theorem h70_71 : Mixed 87751 87752 := r87751
private theorem h71_72 : Mixed 87752 87767 := g87751
private theorem h70_72 : Mixed 87751 87767 := mixed_join (b:=87752) h70_71 h71_72
private theorem h69_72 : Mixed 87744 87767 := mixed_join (b:=87751) h69_70 h70_72
private theorem h66_72 : Mixed 87739 87767 := mixed_join (b:=87744) h66_69 h69_72
private theorem h60_72 : Mixed 87701 87767 := mixed_join (b:=87739) h60_66 h66_72
private theorem h48_72 : Mixed 87649 87767 := mixed_join (b:=87701) h48_60 h60_72
private theorem h72_73 : Mixed 87767 87768 := r87767
private theorem h73_74 : Mixed 87768 87793 := g87767
private theorem h74_75 : Mixed 87793 87794 := r87793
private theorem h73_75 : Mixed 87768 87794 := mixed_join (b:=87793) h73_74 h74_75
private theorem h72_75 : Mixed 87767 87794 := mixed_join (b:=87768) h72_73 h73_75
private theorem h75_76 : Mixed 87794 87797 := g87793
private theorem h76_77 : Mixed 87797 87798 := r87797
private theorem h77_78 : Mixed 87798 87803 := g87797
private theorem h76_78 : Mixed 87797 87803 := mixed_join (b:=87798) h76_77 h77_78
private theorem h75_78 : Mixed 87794 87803 := mixed_join (b:=87797) h75_76 h76_78
private theorem h72_78 : Mixed 87767 87803 := mixed_join (b:=87794) h72_75 h75_78
private theorem h78_79 : Mixed 87803 87804 := r87803
private theorem h79_80 : Mixed 87804 87811 := g87803
private theorem h80_81 : Mixed 87811 87812 := r87811
private theorem h79_81 : Mixed 87804 87812 := mixed_join (b:=87811) h79_80 h80_81
private theorem h78_81 : Mixed 87803 87812 := mixed_join (b:=87804) h78_79 h79_81
private theorem h81_82 : Mixed 87812 87833 := g87811
private theorem h82_83 : Mixed 87833 87834 := r87833
private theorem h83_84 : Mixed 87834 87853 := g87833
private theorem h82_84 : Mixed 87833 87853 := mixed_join (b:=87834) h82_83 h83_84
private theorem h81_84 : Mixed 87812 87853 := mixed_join (b:=87833) h81_82 h82_84
private theorem h78_84 : Mixed 87803 87853 := mixed_join (b:=87812) h78_81 h81_84
private theorem h72_84 : Mixed 87767 87853 := mixed_join (b:=87803) h72_78 h78_84
private theorem h84_85 : Mixed 87853 87854 := r87853
private theorem h85_86 : Mixed 87854 87869 := g87853
private theorem h86_87 : Mixed 87869 87870 := r87869
private theorem h85_87 : Mixed 87854 87870 := mixed_join (b:=87869) h85_86 h86_87
private theorem h84_87 : Mixed 87853 87870 := mixed_join (b:=87854) h84_85 h85_87
private theorem h87_88 : Mixed 87870 87877 := g87869
private theorem h88_89 : Mixed 87877 87878 := r87877
private theorem h89_90 : Mixed 87878 87881 := g87877
private theorem h88_90 : Mixed 87877 87881 := mixed_join (b:=87878) h88_89 h89_90
private theorem h87_90 : Mixed 87870 87881 := mixed_join (b:=87877) h87_88 h88_90
private theorem h84_90 : Mixed 87853 87881 := mixed_join (b:=87870) h84_87 h87_90
private theorem h90_91 : Mixed 87881 87882 := r87881
private theorem h91_92 : Mixed 87882 87887 := g87881
private theorem h92_93 : Mixed 87887 87888 := r87887
private theorem h91_93 : Mixed 87882 87888 := mixed_join (b:=87887) h91_92 h92_93
private theorem h90_93 : Mixed 87881 87888 := mixed_join (b:=87882) h90_91 h91_93
private theorem h93_94 : Mixed 87888 87911 := g87887
private theorem h94_95 : Mixed 87911 87912 := r87911
private theorem h95_96 : Mixed 87912 87917 := g87911
private theorem h94_96 : Mixed 87911 87917 := mixed_join (b:=87912) h94_95 h95_96
private theorem h93_96 : Mixed 87888 87917 := mixed_join (b:=87911) h93_94 h94_96
private theorem h90_96 : Mixed 87881 87917 := mixed_join (b:=87888) h90_93 h93_96
private theorem h84_96 : Mixed 87853 87917 := mixed_join (b:=87881) h84_90 h90_96
private theorem h72_96 : Mixed 87767 87917 := mixed_join (b:=87853) h72_84 h84_96
private theorem h48_96 : Mixed 87649 87917 := mixed_join (b:=87767) h48_72 h72_96
private theorem h0_96 : Mixed 87433 87917 := mixed_join (b:=87649) h0_48 h48_96
public theorem rows : Mixed 87433 87917 := h0_96
end ButheNumeric.Rect.RectGroup179
