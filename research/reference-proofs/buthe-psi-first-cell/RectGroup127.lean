module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup127
private theorem s59407x0_1 : Sum (candidate 59407) 1 169 83 := checked (by decide +kernel)
private theorem p59407x0_1 : Sum (page 59407) 0 32 15443 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59407x1_2 : Sum (page 59407) 32 32 (-12457) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59407x0_2 : Sum (page 59407) 0 64 2986 := join (a:=0) (n:=32) (m:=32) (z:=15443) (w:=(-12457)) p59407x0_1 p59407x1_2
private theorem p59407x2_3 : Sum (page 59407) 64 32 (-15937) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59407x3_4 : Sum (page 59407) 96 1 1546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59407x2_4 : Sum (page 59407) 64 33 (-14391) := join (a:=64) (n:=32) (m:=1) (z:=(-15937)) (w:=1546) p59407x2_3 p59407x3_4
private theorem p59407x0_4 : Sum (page 59407) 0 97 (-11405) := join (a:=0) (n:=64) (m:=33) (z:=2986) (w:=(-14391)) p59407x0_2 p59407x2_4
private theorem r59407 : Mixed 59407 59408 := rect_one (certify (K:=169) (blocks:=97) (s:=83) (t:=(-11405)) (by decide +kernel) s59407x0_1 p59407x0_4 (by decide +kernel))
private theorem g59407 : Mixed 59408 59417 := from_sparse (skip_interval (n:=9) (w:=0x80180826043c8081210) (by decide +kernel))
private theorem s59417x0_1 : Sum (candidate 59417) 1 169 116 := checked (by decide +kernel)
private theorem p59417x0_1 : Sum (page 59417) 0 32 15446 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59417x1_2 : Sum (page 59417) 32 32 (-12511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59417x0_2 : Sum (page 59417) 0 64 2935 := join (a:=0) (n:=32) (m:=32) (z:=15446) (w:=(-12511)) p59417x0_1 p59417x1_2
private theorem p59417x2_3 : Sum (page 59417) 64 32 (-15922) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59417x3_4 : Sum (page 59417) 96 1 1549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59417x2_4 : Sum (page 59417) 64 33 (-14373) := join (a:=64) (n:=32) (m:=1) (z:=(-15922)) (w:=1549) p59417x2_3 p59417x3_4
private theorem p59417x0_4 : Sum (page 59417) 0 97 (-11438) := join (a:=0) (n:=64) (m:=33) (z:=2935) (w:=(-14373)) p59417x0_2 p59417x2_4
private theorem r59417 : Mixed 59417 59418 := rect_one (certify (K:=169) (blocks:=97) (s:=116) (t:=(-11438)) (by decide +kernel) s59417x0_1 p59417x0_4 (by decide +kernel))
private theorem g59417 : Mixed 59418 59419 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s59419x0_1 : Sum (candidate 59419) 1 169 124 := checked (by decide +kernel)
private theorem p59419x0_1 : Sum (page 59419) 0 32 15444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59419x1_2 : Sum (page 59419) 32 32 (-12522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59419x0_2 : Sum (page 59419) 0 64 2922 := join (a:=0) (n:=32) (m:=32) (z:=15444) (w:=(-12522)) p59419x0_1 p59419x1_2
private theorem p59419x2_3 : Sum (page 59419) 64 32 (-15917) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59419x3_4 : Sum (page 59419) 96 1 1549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59419x2_4 : Sum (page 59419) 64 33 (-14368) := join (a:=64) (n:=32) (m:=1) (z:=(-15917)) (w:=1549) p59419x2_3 p59419x3_4
private theorem p59419x0_4 : Sum (page 59419) 0 97 (-11446) := join (a:=0) (n:=64) (m:=33) (z:=2922) (w:=(-14368)) p59419x0_2 p59419x2_4
private theorem r59419 : Mixed 59419 59420 := rect_one (certify (K:=169) (blocks:=97) (s:=124) (t:=(-11446)) (by decide +kernel) s59419x0_1 p59419x0_4 (by decide +kernel))
private theorem g59419 : Mixed 59420 59441 := from_sparse (skip_interval (n:=21) (w:=0x100180862040280806083380886040d8083220038080604) (by decide +kernel))
private theorem s59441x0_1 : Sum (candidate 59441) 1 169 (-15) := checked (by decide +kernel)
private theorem p59441x0_1 : Sum (page 59441) 0 32 15531 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59441x1_2 : Sum (page 59441) 32 32 (-12526) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59441x0_2 : Sum (page 59441) 0 64 3005 := join (a:=0) (n:=32) (m:=32) (z:=15531) (w:=(-12526)) p59441x0_1 p59441x1_2
private theorem p59441x2_3 : Sum (page 59441) 64 32 (-15853) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59441x3_4 : Sum (page 59441) 96 1 1541 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59441x2_4 : Sum (page 59441) 64 33 (-14312) := join (a:=64) (n:=32) (m:=1) (z:=(-15853)) (w:=1541) p59441x2_3 p59441x3_4
private theorem p59441x0_4 : Sum (page 59441) 0 97 (-11307) := join (a:=0) (n:=64) (m:=33) (z:=3005) (w:=(-14312)) p59441x0_2 p59441x2_4
private theorem r59441 : Mixed 59441 59442 := rect_one (certify (K:=169) (blocks:=97) (s:=(-15)) (t:=(-11307)) (by decide +kernel) s59441x0_1 p59441x0_4 (by decide +kernel))
private theorem g59441 : Mixed 59442 59443 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s59443x0_1 : Sum (candidate 59443) 1 169 (-21) := checked (by decide +kernel)
private theorem p59443x0_1 : Sum (page 59443) 0 32 15534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59443x1_2 : Sum (page 59443) 32 32 (-12527) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59443x0_2 : Sum (page 59443) 0 64 3007 := join (a:=0) (n:=32) (m:=32) (z:=15534) (w:=(-12527)) p59443x0_1 p59443x1_2
private theorem p59443x2_3 : Sum (page 59443) 64 32 (-15848) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59443x3_4 : Sum (page 59443) 96 1 1540 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59443x2_4 : Sum (page 59443) 64 33 (-14308) := join (a:=64) (n:=32) (m:=1) (z:=(-15848)) (w:=1540) p59443x2_3 p59443x3_4
private theorem p59443x0_4 : Sum (page 59443) 0 97 (-11301) := join (a:=0) (n:=64) (m:=33) (z:=3007) (w:=(-14308)) p59443x0_2 p59443x2_4
private theorem r59443 : Mixed 59443 59444 := rect_one (certify (K:=169) (blocks:=97) (s:=(-21)) (t:=(-11301)) (by decide +kernel) s59443x0_1 p59443x0_4 (by decide +kernel))
private theorem g59443 : Mixed 59444 59447 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s59447x0_1 : Sum (candidate 59447) 1 169 (-39) := checked (by decide +kernel)
private theorem p59447x0_1 : Sum (page 59447) 0 32 15505 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59447x1_2 : Sum (page 59447) 32 32 (-12483) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59447x0_2 : Sum (page 59447) 0 64 3022 := join (a:=0) (n:=32) (m:=32) (z:=15505) (w:=(-12483)) p59447x0_1 p59447x1_2
private theorem p59447x2_3 : Sum (page 59447) 64 32 (-15847) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59447x3_4 : Sum (page 59447) 96 1 1542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59447x2_4 : Sum (page 59447) 64 33 (-14305) := join (a:=64) (n:=32) (m:=1) (z:=(-15847)) (w:=1542) p59447x2_3 p59447x3_4
private theorem p59447x0_4 : Sum (page 59447) 0 97 (-11283) := join (a:=0) (n:=64) (m:=33) (z:=3022) (w:=(-14305)) p59447x0_2 p59447x2_4
private theorem r59447 : Mixed 59447 59448 := rect_one (certify (K:=169) (blocks:=97) (s:=(-39)) (t:=(-11283)) (by decide +kernel) s59447x0_1 p59447x0_4 (by decide +kernel))
private theorem g59447 : Mixed 59448 59453 := from_sparse (skip_interval (n:=5) (w:=0x4018081a08) (by decide +kernel))
private theorem s59453x0_1 : Sum (candidate 59453) 1 169 (-25) := checked (by decide +kernel)
private theorem p59453x0_1 : Sum (page 59453) 0 32 15492 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59453x1_2 : Sum (page 59453) 32 32 (-12490) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59453x0_2 : Sum (page 59453) 0 64 3002 := join (a:=0) (n:=32) (m:=32) (z:=15492) (w:=(-12490)) p59453x0_1 p59453x1_2
private theorem p59453x2_3 : Sum (page 59453) 64 32 (-15841) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59453x3_4 : Sum (page 59453) 96 1 1542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59453x2_4 : Sum (page 59453) 64 33 (-14299) := join (a:=64) (n:=32) (m:=1) (z:=(-15841)) (w:=1542) p59453x2_3 p59453x3_4
private theorem p59453x0_4 : Sum (page 59453) 0 97 (-11297) := join (a:=0) (n:=64) (m:=33) (z:=3002) (w:=(-14299)) p59453x0_2 p59453x2_4
private theorem r59453 : Mixed 59453 59454 := rect_one (certify (K:=169) (blocks:=97) (s:=(-25)) (t:=(-11297)) (by decide +kernel) s59453x0_1 p59453x0_4 (by decide +kernel))
private theorem g59453 : Mixed 59454 59467 := from_sparse (skip_interval (n:=13) (w:=0x2028201202308104a02019000a02) (by decide +kernel))
private theorem s59467x0_1 : Sum (candidate 59467) 1 169 45 := checked (by decide +kernel)
private theorem p59467x0_1 : Sum (page 59467) 0 32 15492 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59467x1_2 : Sum (page 59467) 32 32 (-12484) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59467x0_2 : Sum (page 59467) 0 64 3008 := join (a:=0) (n:=32) (m:=32) (z:=15492) (w:=(-12484)) p59467x0_1 p59467x1_2
private theorem p59467x2_3 : Sum (page 59467) 64 32 (-15905) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59467x3_4 : Sum (page 59467) 96 1 1530 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59467x2_4 : Sum (page 59467) 64 33 (-14375) := join (a:=64) (n:=32) (m:=1) (z:=(-15905)) (w:=1530) p59467x2_3 p59467x3_4
private theorem p59467x0_4 : Sum (page 59467) 0 97 (-11367) := join (a:=0) (n:=64) (m:=33) (z:=3008) (w:=(-14375)) p59467x0_2 p59467x2_4
private theorem r59467 : Mixed 59467 59468 := rect_one (certify (K:=169) (blocks:=97) (s:=45) (t:=(-11367)) (by decide +kernel) s59467x0_1 p59467x0_4 (by decide +kernel))
private theorem g59467 : Mixed 59468 59471 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s59471x0_1 : Sum (candidate 59471) 1 169 59 := checked (by decide +kernel)
private theorem p59471x0_1 : Sum (page 59471) 0 32 15492 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59471x1_2 : Sum (page 59471) 32 32 (-12472) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59471x0_2 : Sum (page 59471) 0 64 3020 := join (a:=0) (n:=32) (m:=32) (z:=15492) (w:=(-12472)) p59471x0_1 p59471x1_2
private theorem p59471x2_3 : Sum (page 59471) 64 32 (-15929) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59471x3_4 : Sum (page 59471) 96 1 1528 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59471x2_4 : Sum (page 59471) 64 33 (-14401) := join (a:=64) (n:=32) (m:=1) (z:=(-15929)) (w:=1528) p59471x2_3 p59471x3_4
private theorem p59471x0_4 : Sum (page 59471) 0 97 (-11381) := join (a:=0) (n:=64) (m:=33) (z:=3020) (w:=(-14401)) p59471x0_2 p59471x2_4
private theorem r59471 : Mixed 59471 59472 := rect_one (certify (K:=169) (blocks:=97) (s:=59) (t:=(-11381)) (by decide +kernel) s59471x0_1 p59471x0_4 (by decide +kernel))
private theorem g59471 : Mixed 59472 59473 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s59473x0_1 : Sum (candidate 59473) 1 169 48 := checked (by decide +kernel)
private theorem p59473x0_1 : Sum (page 59473) 0 32 15504 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59473x1_2 : Sum (page 59473) 32 32 (-12474) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59473x0_2 : Sum (page 59473) 0 64 3030 := join (a:=0) (n:=32) (m:=32) (z:=15504) (w:=(-12474)) p59473x0_1 p59473x1_2
private theorem p59473x2_3 : Sum (page 59473) 64 32 (-15932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59473x3_4 : Sum (page 59473) 96 1 1532 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59473x2_4 : Sum (page 59473) 64 33 (-14400) := join (a:=64) (n:=32) (m:=1) (z:=(-15932)) (w:=1532) p59473x2_3 p59473x3_4
private theorem p59473x0_4 : Sum (page 59473) 0 97 (-11370) := join (a:=0) (n:=64) (m:=33) (z:=3030) (w:=(-14400)) p59473x0_2 p59473x2_4
private theorem r59473 : Mixed 59473 59474 := rect_one (certify (K:=169) (blocks:=97) (s:=48) (t:=(-11370)) (by decide +kernel) s59473x0_1 p59473x0_4 (by decide +kernel))
private theorem g59473 : Mixed 59474 59497 := from_sparse (skip_interval (n:=23) (w:=0x200a020181052020988006020281022020d8200e02058100602) (by decide +kernel))
private theorem s59497x0_1 : Sum (candidate 59497) 1 169 72 := checked (by decide +kernel)
private theorem p59497x0_1 : Sum (page 59497) 0 32 15469 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59497x1_2 : Sum (page 59497) 32 32 (-12478) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59497x0_2 : Sum (page 59497) 0 64 2991 := join (a:=0) (n:=32) (m:=32) (z:=15469) (w:=(-12478)) p59497x0_1 p59497x1_2
private theorem p59497x2_3 : Sum (page 59497) 64 32 (-15924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59497x3_4 : Sum (page 59497) 96 1 1539 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59497x2_4 : Sum (page 59497) 64 33 (-14385) := join (a:=64) (n:=32) (m:=1) (z:=(-15924)) (w:=1539) p59497x2_3 p59497x3_4
private theorem p59497x0_4 : Sum (page 59497) 0 97 (-11394) := join (a:=0) (n:=64) (m:=33) (z:=2991) (w:=(-14385)) p59497x0_2 p59497x2_4
private theorem r59497 : Mixed 59497 59498 := rect_one (certify (K:=169) (blocks:=97) (s:=72) (t:=(-11394)) (by decide +kernel) s59497x0_1 p59497x0_4 (by decide +kernel))
private theorem g59497 : Mixed 59498 59509 := from_sparse (skip_interval (n:=11) (w:=0x100e02018413a02068101202) (by decide +kernel))
private theorem s59509x0_1 : Sum (candidate 59509) 1 169 88 := checked (by decide +kernel)
private theorem p59509x0_1 : Sum (page 59509) 0 32 15439 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59509x1_2 : Sum (page 59509) 32 32 (-12469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59509x0_2 : Sum (page 59509) 0 64 2970 := join (a:=0) (n:=32) (m:=32) (z:=15439) (w:=(-12469)) p59509x0_1 p59509x1_2
private theorem p59509x2_3 : Sum (page 59509) 64 32 (-15921) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59509x3_4 : Sum (page 59509) 96 1 1541 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59509x2_4 : Sum (page 59509) 64 33 (-14380) := join (a:=64) (n:=32) (m:=1) (z:=(-15921)) (w:=1541) p59509x2_3 p59509x3_4
private theorem p59509x0_4 : Sum (page 59509) 0 97 (-11410) := join (a:=0) (n:=64) (m:=33) (z:=2970) (w:=(-14380)) p59509x0_2 p59509x2_4
private theorem r59509 : Mixed 59509 59510 := rect_one (certify (K:=169) (blocks:=97) (s:=88) (t:=(-11410)) (by decide +kernel) s59509x0_1 p59509x0_4 (by decide +kernel))
private theorem g59509 : Mixed 59510 59513 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s59513x0_1 : Sum (candidate 59513) 1 169 61 := checked (by decide +kernel)
private theorem p59513x0_1 : Sum (page 59513) 0 32 15471 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59513x1_2 : Sum (page 59513) 32 32 (-12468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59513x0_2 : Sum (page 59513) 0 64 3003 := join (a:=0) (n:=32) (m:=32) (z:=15471) (w:=(-12468)) p59513x0_1 p59513x1_2
private theorem p59513x2_3 : Sum (page 59513) 64 32 (-15929) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59513x3_4 : Sum (page 59513) 96 1 1543 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59513x2_4 : Sum (page 59513) 64 33 (-14386) := join (a:=64) (n:=32) (m:=1) (z:=(-15929)) (w:=1543) p59513x2_3 p59513x3_4
private theorem p59513x0_4 : Sum (page 59513) 0 97 (-11383) := join (a:=0) (n:=64) (m:=33) (z:=3003) (w:=(-14386)) p59513x0_2 p59513x2_4
private theorem r59513 : Mixed 59513 59514 := rect_one (certify (K:=169) (blocks:=97) (s:=61) (t:=(-11383)) (by decide +kernel) s59513x0_1 p59513x0_4 (by decide +kernel))
private theorem g59513 : Mixed 59514 59539 := from_sparse (skip_interval (n:=25) (w:=0x20e841e602128107602018201a020c810060203a006a02048100a02) (by decide +kernel))
private theorem s59539x0_1 : Sum (candidate 59539) 1 169 6 := checked (by decide +kernel)
private theorem p59539x0_1 : Sum (page 59539) 0 32 15493 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59539x1_2 : Sum (page 59539) 32 32 (-12483) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59539x0_2 : Sum (page 59539) 0 64 3010 := join (a:=0) (n:=32) (m:=32) (z:=15493) (w:=(-12483)) p59539x0_1 p59539x1_2
private theorem p59539x2_3 : Sum (page 59539) 64 32 (-15875) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59539x3_4 : Sum (page 59539) 96 1 1537 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59539x2_4 : Sum (page 59539) 64 33 (-14338) := join (a:=64) (n:=32) (m:=1) (z:=(-15875)) (w:=1537) p59539x2_3 p59539x3_4
private theorem p59539x0_4 : Sum (page 59539) 0 97 (-11328) := join (a:=0) (n:=64) (m:=33) (z:=3010) (w:=(-14338)) p59539x0_2 p59539x2_4
private theorem r59539 : Mixed 59539 59540 := rect_one (certify (K:=169) (blocks:=97) (s:=6) (t:=(-11328)) (by decide +kernel) s59539x0_1 p59539x0_4 (by decide +kernel))
private theorem g59539 : Mixed 59540 59557 := from_sparse (skip_interval (n:=17) (w:=0x4028081220088080e04018080a08058080604) (by decide +kernel))
private theorem s59557x0_1 : Sum (candidate 59557) 1 169 46 := checked (by decide +kernel)
private theorem p59557x0_1 : Sum (page 59557) 0 32 15499 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59557x1_2 : Sum (page 59557) 32 32 (-12508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59557x0_2 : Sum (page 59557) 0 64 2991 := join (a:=0) (n:=32) (m:=32) (z:=15499) (w:=(-12508)) p59557x0_1 p59557x1_2
private theorem p59557x2_3 : Sum (page 59557) 64 32 (-15895) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59557x3_4 : Sum (page 59557) 96 1 1536 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59557x2_4 : Sum (page 59557) 64 33 (-14359) := join (a:=64) (n:=32) (m:=1) (z:=(-15895)) (w:=1536) p59557x2_3 p59557x3_4
private theorem p59557x0_4 : Sum (page 59557) 0 97 (-11368) := join (a:=0) (n:=64) (m:=33) (z:=2991) (w:=(-14359)) p59557x0_2 p59557x2_4
private theorem r59557 : Mixed 59557 59558 := rect_one (certify (K:=169) (blocks:=97) (s:=46) (t:=(-11368)) (by decide +kernel) s59557x0_1 p59557x0_4 (by decide +kernel))
private theorem g59557 : Mixed 59558 59561 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s59561x0_1 : Sum (candidate 59561) 1 169 76 := checked (by decide +kernel)
private theorem p59561x0_1 : Sum (page 59561) 0 32 15494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59561x1_2 : Sum (page 59561) 32 32 (-12532) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59561x0_2 : Sum (page 59561) 0 64 2962 := join (a:=0) (n:=32) (m:=32) (z:=15494) (w:=(-12532)) p59561x0_1 p59561x1_2
private theorem p59561x2_3 : Sum (page 59561) 64 32 (-15894) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59561x3_4 : Sum (page 59561) 96 1 1534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59561x2_4 : Sum (page 59561) 64 33 (-14360) := join (a:=64) (n:=32) (m:=1) (z:=(-15894)) (w:=1534) p59561x2_3 p59561x3_4
private theorem p59561x0_4 : Sum (page 59561) 0 97 (-11398) := join (a:=0) (n:=64) (m:=33) (z:=2962) (w:=(-14360)) p59561x0_2 p59561x2_4
private theorem r59561 : Mixed 59561 59562 := rect_one (certify (K:=169) (blocks:=97) (s:=76) (t:=(-11398)) (by decide +kernel) s59561x0_1 p59561x0_4 (by decide +kernel))
private theorem g59561 : Mixed 59562 59567 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s59567x0_1 : Sum (candidate 59567) 1 169 44 := checked (by decide +kernel)
private theorem p59567x0_1 : Sum (page 59567) 0 32 15453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59567x1_2 : Sum (page 59567) 32 32 (-12456) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59567x0_2 : Sum (page 59567) 0 64 2997 := join (a:=0) (n:=32) (m:=32) (z:=15453) (w:=(-12456)) p59567x0_1 p59567x1_2
private theorem p59567x2_3 : Sum (page 59567) 64 32 (-15896) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59567x3_4 : Sum (page 59567) 96 1 1533 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59567x2_4 : Sum (page 59567) 64 33 (-14363) := join (a:=64) (n:=32) (m:=1) (z:=(-15896)) (w:=1533) p59567x2_3 p59567x3_4
private theorem p59567x0_4 : Sum (page 59567) 0 97 (-11366) := join (a:=0) (n:=64) (m:=33) (z:=2997) (w:=(-14363)) p59567x0_2 p59567x2_4
private theorem r59567 : Mixed 59567 59568 := rect_one (certify (K:=169) (blocks:=97) (s:=44) (t:=(-11366)) (by decide +kernel) s59567x0_1 p59567x0_4 (by decide +kernel))
private theorem g59567 : Mixed 59568 59581 := from_sparse (skip_interval (n:=13) (w:=0x40680806080c8085204048088e10) (by decide +kernel))
private theorem s59581x0_1 : Sum (candidate 59581) 1 170 (-83) := checked (by decide +kernel)
private theorem p59581x0_1 : Sum (page 59581) 0 32 15407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59581x1_2 : Sum (page 59581) 32 32 (-12402) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59581x2_3 : Sum (page 59581) 64 32 (-15841) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59581x1_3 : Sum (page 59581) 32 64 (-28243) := join (a:=32) (n:=32) (m:=32) (z:=(-12402)) (w:=(-15841)) p59581x1_2 p59581x2_3
private theorem p59581x0_3 : Sum (page 59581) 0 96 (-12836) := join (a:=0) (n:=32) (m:=64) (z:=15407) (w:=(-28243)) p59581x0_1 p59581x1_3
private theorem r59581 : Mixed 59581 59582 := rect_one (certify (K:=170) (blocks:=96) (s:=(-83)) (t:=(-12836)) (by decide +kernel) s59581x0_1 p59581x0_3 (by decide +kernel))
private theorem g59581 : Mixed 59582 59611 := from_sparse (skip_interval (n:=29) (w:=0x205820120202810260201840d6021e81006020b8200e020d8101602029000602) (by decide +kernel))
private theorem s59611x0_1 : Sum (candidate 59611) 1 170 (-120) := checked (by decide +kernel)
private theorem p59611x0_1 : Sum (page 59611) 0 32 15410 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59611x1_2 : Sum (page 59611) 32 32 (-12389) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59611x2_3 : Sum (page 59611) 64 32 (-15820) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59611x1_3 : Sum (page 59611) 32 64 (-28209) := join (a:=32) (n:=32) (m:=32) (z:=(-12389)) (w:=(-15820)) p59611x1_2 p59611x2_3
private theorem p59611x0_3 : Sum (page 59611) 0 96 (-12799) := join (a:=0) (n:=32) (m:=64) (z:=15410) (w:=(-28209)) p59611x0_1 p59611x1_3
private theorem r59611 : Mixed 59611 59612 := rect_one (certify (K:=170) (blocks:=96) (s:=(-120)) (t:=(-12799)) (by decide +kernel) s59611x0_1 p59611x0_3 (by decide +kernel))
private theorem g59611 : Mixed 59612 59617 := from_sparse (skip_interval (n:=5) (w:=0x20028080604) (by decide +kernel))
private theorem s59617x0_1 : Sum (candidate 59617) 1 170 (-82) := checked (by decide +kernel)
private theorem p59617x0_1 : Sum (page 59617) 0 32 15435 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59617x1_2 : Sum (page 59617) 32 32 (-12422) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59617x2_3 : Sum (page 59617) 64 32 (-15850) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59617x1_3 : Sum (page 59617) 32 64 (-28272) := join (a:=32) (n:=32) (m:=32) (z:=(-12422)) (w:=(-15850)) p59617x1_2 p59617x2_3
private theorem p59617x0_3 : Sum (page 59617) 0 96 (-12837) := join (a:=0) (n:=32) (m:=64) (z:=15435) (w:=(-28272)) p59617x0_1 p59617x1_3
private theorem r59617 : Mixed 59617 59618 := rect_one (certify (K:=170) (blocks:=96) (s:=(-82)) (t:=(-12837)) (by decide +kernel) s59617x0_1 p59617x0_3 (by decide +kernel))
private theorem g59617 : Mixed 59618 59621 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s59621x0_1 : Sum (candidate 59621) 1 170 (-70) := checked (by decide +kernel)
private theorem p59621x0_1 : Sum (page 59621) 0 32 15443 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59621x1_2 : Sum (page 59621) 32 32 (-12424) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59621x2_3 : Sum (page 59621) 64 32 (-15868) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59621x1_3 : Sum (page 59621) 32 64 (-28292) := join (a:=32) (n:=32) (m:=32) (z:=(-12424)) (w:=(-15868)) p59621x1_2 p59621x2_3
private theorem p59621x0_3 : Sum (page 59621) 0 96 (-12849) := join (a:=0) (n:=32) (m:=64) (z:=15443) (w:=(-28292)) p59621x0_1 p59621x1_3
private theorem r59621 : Mixed 59621 59622 := rect_one (certify (K:=170) (blocks:=96) (s:=(-70)) (t:=(-12849)) (by decide +kernel) s59621x0_1 p59621x0_3 (by decide +kernel))
private theorem g59621 : Mixed 59622 59627 := from_sparse (skip_interval (n:=5) (w:=0x204820da02) (by decide +kernel))
private theorem s59627x0_1 : Sum (candidate 59627) 1 170 (-68) := checked (by decide +kernel)
private theorem p59627x0_1 : Sum (page 59627) 0 32 15444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59627x1_2 : Sum (page 59627) 32 32 (-12396) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59627x2_3 : Sum (page 59627) 64 32 (-15899) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59627x1_3 : Sum (page 59627) 32 64 (-28295) := join (a:=32) (n:=32) (m:=32) (z:=(-12396)) (w:=(-15899)) p59627x1_2 p59627x2_3
private theorem p59627x0_3 : Sum (page 59627) 0 96 (-12851) := join (a:=0) (n:=32) (m:=64) (z:=15444) (w:=(-28295)) p59627x0_1 p59627x1_3
private theorem r59627 : Mixed 59627 59628 := rect_one (certify (K:=170) (blocks:=96) (s:=(-68)) (t:=(-12851)) (by decide +kernel) s59627x0_1 p59627x0_3 (by decide +kernel))
private theorem g59627 : Mixed 59628 59629 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s59629x0_1 : Sum (candidate 59629) 1 170 (-50) := checked (by decide +kernel)
private theorem p59629x0_1 : Sum (page 59629) 0 32 15440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59629x1_2 : Sum (page 59629) 32 32 (-12396) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59629x2_3 : Sum (page 59629) 64 32 (-15913) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59629x1_3 : Sum (page 59629) 32 64 (-28309) := join (a:=32) (n:=32) (m:=32) (z:=(-12396)) (w:=(-15913)) p59629x1_2 p59629x2_3
private theorem p59629x0_3 : Sum (page 59629) 0 96 (-12869) := join (a:=0) (n:=32) (m:=64) (z:=15440) (w:=(-28309)) p59629x0_1 p59629x1_3
private theorem r59629 : Mixed 59629 59630 := rect_one (certify (K:=170) (blocks:=96) (s:=(-50)) (t:=(-12869)) (by decide +kernel) s59629x0_1 p59629x0_3 (by decide +kernel))
private theorem g59629 : Mixed 59630 59651 := from_sparse (skip_interval (n:=21) (w:=0x201ba40e02028103602098202e02018100a02188400602) (by decide +kernel))
private theorem s59651x0_1 : Sum (candidate 59651) 1 170 (-9) := checked (by decide +kernel)
private theorem p59651x0_1 : Sum (page 59651) 0 32 15453 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59651x1_2 : Sum (page 59651) 32 32 (-12425) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59651x2_3 : Sum (page 59651) 64 32 (-15938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59651x1_3 : Sum (page 59651) 32 64 (-28363) := join (a:=32) (n:=32) (m:=32) (z:=(-12425)) (w:=(-15938)) p59651x1_2 p59651x2_3
private theorem p59651x0_3 : Sum (page 59651) 0 96 (-12910) := join (a:=0) (n:=32) (m:=64) (z:=15453) (w:=(-28363)) p59651x0_1 p59651x1_3
private theorem r59651 : Mixed 59651 59652 := rect_one (certify (K:=170) (blocks:=96) (s:=(-9)) (t:=(-12910)) (by decide +kernel) s59651x0_1 p59651x0_3 (by decide +kernel))
private theorem g59651 : Mixed 59652 59659 := from_sparse (skip_interval (n:=7) (w:=0x9520801808f204) (by decide +kernel))
private theorem s59659x0_1 : Sum (candidate 59659) 1 170 (-25) := checked (by decide +kernel)
private theorem p59659x0_1 : Sum (page 59659) 0 32 15442 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59659x1_2 : Sum (page 59659) 32 32 (-12421) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59659x2_3 : Sum (page 59659) 64 32 (-15915) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59659x1_3 : Sum (page 59659) 32 64 (-28336) := join (a:=32) (n:=32) (m:=32) (z:=(-12421)) (w:=(-15915)) p59659x1_2 p59659x2_3
private theorem p59659x0_3 : Sum (page 59659) 0 96 (-12894) := join (a:=0) (n:=32) (m:=64) (z:=15442) (w:=(-28336)) p59659x0_1 p59659x1_3
private theorem r59659 : Mixed 59659 59660 := rect_one (certify (K:=170) (blocks:=96) (s:=(-25)) (t:=(-12894)) (by decide +kernel) s59659x0_1 p59659x0_3 (by decide +kernel))
private theorem g59659 : Mixed 59660 59663 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s59663x0_1 : Sum (candidate 59663) 1 170 (-15) := checked (by decide +kernel)
private theorem p59663x0_1 : Sum (page 59663) 0 32 15456 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59663x1_2 : Sum (page 59663) 32 32 (-12462) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59663x2_3 : Sum (page 59663) 64 32 (-15898) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59663x1_3 : Sum (page 59663) 32 64 (-28360) := join (a:=32) (n:=32) (m:=32) (z:=(-12462)) (w:=(-15898)) p59663x1_2 p59663x2_3
private theorem p59663x0_3 : Sum (page 59663) 0 96 (-12904) := join (a:=0) (n:=32) (m:=64) (z:=15456) (w:=(-28360)) p59663x0_1 p59663x1_3
private theorem r59663 : Mixed 59663 59664 := rect_one (certify (K:=170) (blocks:=96) (s:=(-15)) (t:=(-12904)) (by decide +kernel) s59663x0_1 p59663x0_3 (by decide +kernel))
private theorem g59663 : Mixed 59664 59669 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s59669x0_1 : Sum (candidate 59669) 1 170 (-43) := checked (by decide +kernel)
private theorem p59669x0_1 : Sum (page 59669) 0 32 15444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59669x1_2 : Sum (page 59669) 32 32 (-12455) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59669x2_3 : Sum (page 59669) 64 32 (-15865) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59669x1_3 : Sum (page 59669) 32 64 (-28320) := join (a:=32) (n:=32) (m:=32) (z:=(-12455)) (w:=(-15865)) p59669x1_2 p59669x2_3
private theorem p59669x0_3 : Sum (page 59669) 0 96 (-12876) := join (a:=0) (n:=32) (m:=64) (z:=15444) (w:=(-28320)) p59669x0_1 p59669x1_3
private theorem r59669 : Mixed 59669 59670 := rect_one (certify (K:=170) (blocks:=96) (s:=(-43)) (t:=(-12876)) (by decide +kernel) s59669x0_1 p59669x0_3 (by decide +kernel))
private theorem g59669 : Mixed 59670 59671 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s59671x0_1 : Sum (candidate 59671) 1 170 (-37) := checked (by decide +kernel)
private theorem p59671x0_1 : Sum (page 59671) 0 32 15444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59671x1_2 : Sum (page 59671) 32 32 (-12454) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59671x2_3 : Sum (page 59671) 64 32 (-15872) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59671x1_3 : Sum (page 59671) 32 64 (-28326) := join (a:=32) (n:=32) (m:=32) (z:=(-12454)) (w:=(-15872)) p59671x1_2 p59671x2_3
private theorem p59671x0_3 : Sum (page 59671) 0 96 (-12882) := join (a:=0) (n:=32) (m:=64) (z:=15444) (w:=(-28326)) p59671x0_1 p59671x1_3
private theorem r59671 : Mixed 59671 59672 := rect_one (certify (K:=170) (blocks:=96) (s:=(-37)) (t:=(-12882)) (by decide +kernel) s59671x0_1 p59671x0_3 (by decide +kernel))
private theorem g59671 : Mixed 59672 59693 := from_sparse (skip_interval (n:=21) (w:=0x4018080e08088080604068084a2004808a6040c8080608) (by decide +kernel))
private theorem s59693x0_1 : Sum (candidate 59693) 1 170 28 := checked (by decide +kernel)
private theorem p59693x0_1 : Sum (page 59693) 0 32 15389 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59693x1_2 : Sum (page 59693) 32 32 (-12500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59693x2_3 : Sum (page 59693) 64 32 (-15836) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59693x1_3 : Sum (page 59693) 32 64 (-28336) := join (a:=32) (n:=32) (m:=32) (z:=(-12500)) (w:=(-15836)) p59693x1_2 p59693x2_3
private theorem p59693x0_3 : Sum (page 59693) 0 96 (-12947) := join (a:=0) (n:=32) (m:=64) (z:=15389) (w:=(-28336)) p59693x0_1 p59693x1_3
private theorem r59693 : Mixed 59693 59694 := rect_one (certify (K:=170) (blocks:=96) (s:=28) (t:=(-12947)) (by decide +kernel) s59693x0_1 p59693x0_3 (by decide +kernel))
private theorem g59693 : Mixed 59694 59699 := from_sparse (skip_interval (n:=5) (w:=0x2288400a02) (by decide +kernel))
private theorem s59699x0_1 : Sum (candidate 59699) 1 170 14 := checked (by decide +kernel)
private theorem p59699x0_1 : Sum (page 59699) 0 32 15399 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59699x1_2 : Sum (page 59699) 32 32 (-12501) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59699x2_3 : Sum (page 59699) 64 32 (-15831) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59699x1_3 : Sum (page 59699) 32 64 (-28332) := join (a:=32) (n:=32) (m:=32) (z:=(-12501)) (w:=(-15831)) p59699x1_2 p59699x2_3
private theorem p59699x0_3 : Sum (page 59699) 0 96 (-12933) := join (a:=0) (n:=32) (m:=64) (z:=15399) (w:=(-28332)) p59699x0_1 p59699x1_3
private theorem r59699 : Mixed 59699 59700 := rect_one (certify (K:=170) (blocks:=96) (s:=14) (t:=(-12933)) (by decide +kernel) s59699x0_1 p59699x0_3 (by decide +kernel))
private theorem g59699 : Mixed 59700 59707 := from_sparse (skip_interval (n:=7) (w:=0x80a0801809c604) (by decide +kernel))
private theorem s59707x0_1 : Sum (candidate 59707) 1 170 (-1) := checked (by decide +kernel)
private theorem p59707x0_1 : Sum (page 59707) 0 32 15372 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59707x1_2 : Sum (page 59707) 32 32 (-12477) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59707x2_3 : Sum (page 59707) 64 32 (-15813) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59707x1_3 : Sum (page 59707) 32 64 (-28290) := join (a:=32) (n:=32) (m:=32) (z:=(-12477)) (w:=(-15813)) p59707x1_2 p59707x2_3
private theorem p59707x0_3 : Sum (page 59707) 0 96 (-12918) := join (a:=0) (n:=32) (m:=64) (z:=15372) (w:=(-28290)) p59707x0_1 p59707x1_3
private theorem r59707 : Mixed 59707 59708 := rect_one (certify (K:=170) (blocks:=96) (s:=(-1)) (t:=(-12918)) (by decide +kernel) s59707x0_1 p59707x0_3 (by decide +kernel))
private theorem g59707 : Mixed 59708 59723 := from_sparse (skip_interval (n:=15) (w:=0x80608058080e0404809a640238080604) (by decide +kernel))
private theorem s59723x0_1 : Sum (candidate 59723) 1 170 (-42) := checked (by decide +kernel)
private theorem p59723x0_1 : Sum (page 59723) 0 32 15431 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59723x1_2 : Sum (page 59723) 32 32 (-12467) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59723x2_3 : Sum (page 59723) 64 32 (-15841) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59723x1_3 : Sum (page 59723) 32 64 (-28308) := join (a:=32) (n:=32) (m:=32) (z:=(-12467)) (w:=(-15841)) p59723x1_2 p59723x2_3
private theorem p59723x0_3 : Sum (page 59723) 0 96 (-12877) := join (a:=0) (n:=32) (m:=64) (z:=15431) (w:=(-28308)) p59723x0_1 p59723x1_3
private theorem r59723 : Mixed 59723 59724 := rect_one (certify (K:=170) (blocks:=96) (s:=(-42)) (t:=(-12877)) (by decide +kernel) s59723x0_1 p59723x0_3 (by decide +kernel))
private theorem g59723 : Mixed 59724 59729 := from_sparse (skip_interval (n:=5) (w:=0x10018083204) (by decide +kernel))
private theorem s59729x0_1 : Sum (candidate 59729) 1 170 (-72) := checked (by decide +kernel)
private theorem p59729x0_1 : Sum (page 59729) 0 32 15435 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59729x1_2 : Sum (page 59729) 32 32 (-12473) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59729x2_3 : Sum (page 59729) 64 32 (-15809) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59729x1_3 : Sum (page 59729) 32 64 (-28282) := join (a:=32) (n:=32) (m:=32) (z:=(-12473)) (w:=(-15809)) p59729x1_2 p59729x2_3
private theorem p59729x0_3 : Sum (page 59729) 0 96 (-12847) := join (a:=0) (n:=32) (m:=64) (z:=15435) (w:=(-28282)) p59729x0_1 p59729x1_3
private theorem r59729 : Mixed 59729 59730 := rect_one (certify (K:=170) (blocks:=96) (s:=(-72)) (t:=(-12847)) (by decide +kernel) s59729x0_1 p59729x0_3 (by decide +kernel))
private theorem g59729 : Mixed 59730 59743 := from_sparse (skip_interval (n:=13) (w:=0x20581006020f8200a02048106202) (by decide +kernel))
private theorem s59743x0_1 : Sum (candidate 59743) 1 170 (-150) := checked (by decide +kernel)
private theorem p59743x0_1 : Sum (page 59743) 0 32 15471 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59743x1_2 : Sum (page 59743) 32 32 (-12407) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59743x2_3 : Sum (page 59743) 64 32 (-15833) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59743x1_3 : Sum (page 59743) 32 64 (-28240) := join (a:=32) (n:=32) (m:=32) (z:=(-12407)) (w:=(-15833)) p59743x1_2 p59743x2_3
private theorem p59743x0_3 : Sum (page 59743) 0 96 (-12769) := join (a:=0) (n:=32) (m:=64) (z:=15471) (w:=(-28240)) p59743x0_1 p59743x1_3
private theorem r59743 : Mixed 59743 59744 := rect_one (certify (K:=170) (blocks:=96) (s:=(-150)) (t:=(-12769)) (by decide +kernel) s59743x0_1 p59743x0_3 (by decide +kernel))
private theorem g59743 : Mixed 59744 59747 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s59747x0_1 : Sum (candidate 59747) 1 170 (-146) := checked (by decide +kernel)
private theorem p59747x0_1 : Sum (page 59747) 0 32 15446 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59747x1_2 : Sum (page 59747) 32 32 (-12381) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59747x2_3 : Sum (page 59747) 64 32 (-15838) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59747x1_3 : Sum (page 59747) 32 64 (-28219) := join (a:=32) (n:=32) (m:=32) (z:=(-12381)) (w:=(-15838)) p59747x1_2 p59747x2_3
private theorem p59747x0_3 : Sum (page 59747) 0 96 (-12773) := join (a:=0) (n:=32) (m:=64) (z:=15446) (w:=(-28219)) p59747x0_1 p59747x1_3
private theorem r59747 : Mixed 59747 59748 := rect_one (certify (K:=170) (blocks:=96) (s:=(-146)) (t:=(-12773)) (by decide +kernel) s59747x0_1 p59747x0_3 (by decide +kernel))
private theorem g59747 : Mixed 59748 59753 := from_sparse (skip_interval (n:=5) (w:=0x80d8092a04) (by decide +kernel))
private theorem s59753x0_1 : Sum (candidate 59753) 1 170 (-141) := checked (by decide +kernel)
private theorem p59753x0_1 : Sum (page 59753) 0 32 15416 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59753x1_2 : Sum (page 59753) 32 32 (-12359) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59753x2_3 : Sum (page 59753) 64 32 (-15835) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59753x1_3 : Sum (page 59753) 32 64 (-28194) := join (a:=32) (n:=32) (m:=32) (z:=(-12359)) (w:=(-15835)) p59753x1_2 p59753x2_3
private theorem p59753x0_3 : Sum (page 59753) 0 96 (-12778) := join (a:=0) (n:=32) (m:=64) (z:=15416) (w:=(-28194)) p59753x0_1 p59753x1_3
private theorem r59753 : Mixed 59753 59754 := rect_one (certify (K:=170) (blocks:=96) (s:=(-141)) (t:=(-12778)) (by decide +kernel) s59753x0_1 p59753x0_3 (by decide +kernel))
private theorem g59753 : Mixed 59754 59771 := from_sparse (skip_interval (n:=17) (w:=0x2048207602028100602068400e02018100a02) (by decide +kernel))
private theorem s59771x0_1 : Sum (candidate 59771) 1 170 (-78) := checked (by decide +kernel)
private theorem p59771x0_1 : Sum (page 59771) 0 32 15384 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59771x1_2 : Sum (page 59771) 32 32 (-12365) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59771x2_3 : Sum (page 59771) 64 32 (-15860) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59771x1_3 : Sum (page 59771) 32 64 (-28225) := join (a:=32) (n:=32) (m:=32) (z:=(-12365)) (w:=(-15860)) p59771x1_2 p59771x2_3
private theorem p59771x0_3 : Sum (page 59771) 0 96 (-12841) := join (a:=0) (n:=32) (m:=64) (z:=15384) (w:=(-28225)) p59771x0_1 p59771x1_3
private theorem r59771 : Mixed 59771 59772 := rect_one (certify (K:=170) (blocks:=96) (s:=(-78)) (t:=(-12841)) (by decide +kernel) s59771x0_1 p59771x0_3 (by decide +kernel))
private theorem g59771 : Mixed 59772 59779 := from_sparse (skip_interval (n:=7) (w:=0x8e280018080e04) (by decide +kernel))
private theorem s59779x0_1 : Sum (candidate 59779) 1 170 (-86) := checked (by decide +kernel)
private theorem p59779x0_1 : Sum (page 59779) 0 32 15407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59779x1_2 : Sum (page 59779) 32 32 (-12413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59779x2_3 : Sum (page 59779) 64 32 (-15827) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59779x1_3 : Sum (page 59779) 32 64 (-28240) := join (a:=32) (n:=32) (m:=32) (z:=(-12413)) (w:=(-15827)) p59779x1_2 p59779x2_3
private theorem p59779x0_3 : Sum (page 59779) 0 96 (-12833) := join (a:=0) (n:=32) (m:=64) (z:=15407) (w:=(-28240)) p59779x0_1 p59779x1_3
private theorem r59779 : Mixed 59779 59780 := rect_one (certify (K:=170) (blocks:=96) (s:=(-86)) (t:=(-12833)) (by decide +kernel) s59779x0_1 p59779x0_3 (by decide +kernel))
private theorem g59779 : Mixed 59780 59791 := from_sparse (skip_interval (n:=11) (w:=0x82204048080a085f8080604) (by decide +kernel))
private theorem s59791x0_1 : Sum (candidate 59791) 1 170 (-81) := checked (by decide +kernel)
private theorem p59791x0_1 : Sum (page 59791) 0 32 15386 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59791x1_2 : Sum (page 59791) 32 32 (-12376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59791x2_3 : Sum (page 59791) 64 32 (-15848) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59791x1_3 : Sum (page 59791) 32 64 (-28224) := join (a:=32) (n:=32) (m:=32) (z:=(-12376)) (w:=(-15848)) p59791x1_2 p59791x2_3
private theorem p59791x0_3 : Sum (page 59791) 0 96 (-12838) := join (a:=0) (n:=32) (m:=64) (z:=15386) (w:=(-28224)) p59791x0_1 p59791x1_3
private theorem r59791 : Mixed 59791 59792 := rect_one (certify (K:=170) (blocks:=96) (s:=(-81)) (t:=(-12838)) (by decide +kernel) s59791x0_1 p59791x0_3 (by decide +kernel))
private theorem g59791 : Mixed 59792 59797 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem s59797x0_1 : Sum (candidate 59797) 1 170 (-116) := checked (by decide +kernel)
private theorem p59797x0_1 : Sum (page 59797) 0 32 15413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59797x1_2 : Sum (page 59797) 32 32 (-12385) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59797x2_3 : Sum (page 59797) 64 32 (-15831) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59797x1_3 : Sum (page 59797) 32 64 (-28216) := join (a:=32) (n:=32) (m:=32) (z:=(-12385)) (w:=(-15831)) p59797x1_2 p59797x2_3
private theorem p59797x0_3 : Sum (page 59797) 0 96 (-12803) := join (a:=0) (n:=32) (m:=64) (z:=15413) (w:=(-28216)) p59797x0_1 p59797x1_3
private theorem r59797 : Mixed 59797 59798 := rect_one (certify (K:=170) (blocks:=96) (s:=(-116)) (t:=(-12803)) (by decide +kernel) s59797x0_1 p59797x0_3 (by decide +kernel))
private theorem g59797 : Mixed 59798 59809 := from_sparse (skip_interval (n:=11) (w:=0x8016020d8109e02038200602) (by decide +kernel))
private theorem s59809x0_1 : Sum (candidate 59809) 1 170 (-127) := checked (by decide +kernel)
private theorem p59809x0_1 : Sum (page 59809) 0 32 15399 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59809x1_2 : Sum (page 59809) 32 32 (-12404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59809x2_3 : Sum (page 59809) 64 32 (-15787) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59809x1_3 : Sum (page 59809) 32 64 (-28191) := join (a:=32) (n:=32) (m:=32) (z:=(-12404)) (w:=(-15787)) p59809x1_2 p59809x2_3
private theorem p59809x0_3 : Sum (page 59809) 0 96 (-12792) := join (a:=0) (n:=32) (m:=64) (z:=15399) (w:=(-28191)) p59809x0_1 p59809x1_3
private theorem r59809 : Mixed 59809 59810 := rect_one (certify (K:=170) (blocks:=96) (s:=(-127)) (t:=(-12792)) (by decide +kernel) s59809x0_1 p59809x0_3 (by decide +kernel))
private theorem g59809 : Mixed 59810 59833 := from_sparse (skip_interval (n:=23) (w:=0x202602018103a020c8401202518105202018200a02068100602) (by decide +kernel))
private theorem s59833x0_1 : Sum (candidate 59833) 1 170 (-131) := checked (by decide +kernel)
private theorem p59833x0_1 : Sum (page 59833) 0 32 15411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59833x1_2 : Sum (page 59833) 32 32 (-12389) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59833x2_3 : Sum (page 59833) 64 32 (-15810) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59833x1_3 : Sum (page 59833) 32 64 (-28199) := join (a:=32) (n:=32) (m:=32) (z:=(-12389)) (w:=(-15810)) p59833x1_2 p59833x2_3
private theorem p59833x0_3 : Sum (page 59833) 0 96 (-12788) := join (a:=0) (n:=32) (m:=64) (z:=15411) (w:=(-28199)) p59833x0_1 p59833x1_3
private theorem r59833 : Mixed 59833 59834 := rect_one (certify (K:=170) (blocks:=96) (s:=(-131)) (t:=(-12788)) (by decide +kernel) s59833x0_1 p59833x0_3 (by decide +kernel))
private theorem g59833 : Mixed 59834 59863 := from_sparse (skip_interval (n:=29) (w:=0x20f810a202038400a02018101602308200602028100e02049001a021a8100602) (by decide +kernel))
private theorem s59863x0_1 : Sum (candidate 59863) 1 169 (-2) := checked (by decide +kernel)
private theorem p59863x0_1 : Sum (page 59863) 0 32 15395 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59863x1_2 : Sum (page 59863) 32 32 (-12473) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59863x2_3 : Sum (page 59863) 64 32 (-15763) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59863x1_3 : Sum (page 59863) 32 64 (-28236) := join (a:=32) (n:=32) (m:=32) (z:=(-12473)) (w:=(-15763)) p59863x1_2 p59863x2_3
private theorem p59863x0_3 : Sum (page 59863) 0 96 (-12841) := join (a:=0) (n:=32) (m:=64) (z:=15395) (w:=(-28236)) p59863x0_1 p59863x1_3
private theorem r59863 : Mixed 59863 59864 := rect_one (certify (K:=169) (blocks:=96) (s:=(-2)) (t:=(-12841)) (by decide +kernel) s59863x0_1 p59863x0_3 (by decide +kernel))
private theorem g59863 : Mixed 59864 59879 := from_sparse (skip_interval (n:=15) (w:=0x812043e8081620018082604418080608) (by decide +kernel))
private theorem s59879x0_1 : Sum (candidate 59879) 1 169 (-8) := checked (by decide +kernel)
private theorem p59879x0_1 : Sum (page 59879) 0 32 15346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59879x1_2 : Sum (page 59879) 32 32 (-12401) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59879x2_3 : Sum (page 59879) 64 32 (-15780) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59879x1_3 : Sum (page 59879) 32 64 (-28181) := join (a:=32) (n:=32) (m:=32) (z:=(-12401)) (w:=(-15780)) p59879x1_2 p59879x2_3
private theorem p59879x0_3 : Sum (page 59879) 0 96 (-12835) := join (a:=0) (n:=32) (m:=64) (z:=15346) (w:=(-28181)) p59879x0_1 p59879x1_3
private theorem r59879 : Mixed 59879 59880 := rect_one (certify (K:=169) (blocks:=96) (s:=(-8)) (t:=(-12835)) (by decide +kernel) s59879x0_1 p59879x0_3 (by decide +kernel))
private theorem g59879 : Mixed 59880 59887 := from_sparse (skip_interval (n:=7) (w:=0x80a0401809d208) (by decide +kernel))
private theorem s59887x0_1 : Sum (candidate 59887) 1 169 (-23) := checked (by decide +kernel)
private theorem p59887x0_1 : Sum (page 59887) 0 32 15359 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59887x1_2 : Sum (page 59887) 32 32 (-12376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59887x2_3 : Sum (page 59887) 64 32 (-15803) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59887x1_3 : Sum (page 59887) 32 64 (-28179) := join (a:=32) (n:=32) (m:=32) (z:=(-12376)) (w:=(-15803)) p59887x1_2 p59887x2_3
private theorem p59887x0_3 : Sum (page 59887) 0 96 (-12820) := join (a:=0) (n:=32) (m:=64) (z:=15359) (w:=(-28179)) p59887x0_1 p59887x1_3
private theorem r59887 : Mixed 59887 59888 := rect_one (certify (K:=169) (blocks:=96) (s:=(-23)) (t:=(-12820)) (by decide +kernel) s59887x0_1 p59887x0_3 (by decide +kernel))
private theorem g59887 : Mixed 59888 59921 := from_sparse (skip_interval (n:=33) (w:=0x100180816040280836085a8091604018080a7512808060403808b20804808ca04068080610) (by decide +kernel))
private theorem s59921x0_1 : Sum (candidate 59921) 1 169 (-61) := checked (by decide +kernel)
private theorem p59921x0_1 : Sum (page 59921) 0 32 15333 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59921x1_2 : Sum (page 59921) 32 32 (-12369) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59921x2_3 : Sum (page 59921) 64 32 (-15746) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59921x1_3 : Sum (page 59921) 32 64 (-28115) := join (a:=32) (n:=32) (m:=32) (z:=(-12369)) (w:=(-15746)) p59921x1_2 p59921x2_3
private theorem p59921x0_3 : Sum (page 59921) 0 96 (-12782) := join (a:=0) (n:=32) (m:=64) (z:=15333) (w:=(-28115)) p59921x0_1 p59921x1_3
private theorem r59921 : Mixed 59921 59922 := rect_one (certify (K:=169) (blocks:=96) (s:=(-61)) (t:=(-12782)) (by decide +kernel) s59921x0_1 p59921x0_3 (by decide +kernel))
private theorem g59921 : Mixed 59922 59929 := from_sparse (skip_interval (n:=7) (w:=0x206202018103e02) (by decide +kernel))
private theorem s59929x0_1 : Sum (candidate 59929) 1 169 (-60) := checked (by decide +kernel)
private theorem p59929x0_1 : Sum (page 59929) 0 32 15342 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59929x1_2 : Sum (page 59929) 32 32 (-12359) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59929x2_3 : Sum (page 59929) 64 32 (-15766) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59929x1_3 : Sum (page 59929) 32 64 (-28125) := join (a:=32) (n:=32) (m:=32) (z:=(-12359)) (w:=(-15766)) p59929x1_2 p59929x2_3
private theorem p59929x0_3 : Sum (page 59929) 0 96 (-12783) := join (a:=0) (n:=32) (m:=64) (z:=15342) (w:=(-28125)) p59929x0_1 p59929x1_3
private theorem r59929 : Mixed 59929 59930 := rect_one (certify (K:=169) (blocks:=96) (s:=(-60)) (t:=(-12783)) (by decide +kernel) s59929x0_1 p59929x0_3 (by decide +kernel))
private theorem g59929 : Mixed 59930 59951 := from_sparse (skip_interval (n:=21) (w:=0x2048112e02028200602038101602018800a02248101202) (by decide +kernel))
private theorem s59951x0_1 : Sum (candidate 59951) 1 169 (-18) := checked (by decide +kernel)
private theorem p59951x0_1 : Sum (page 59951) 0 32 15369 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59951x1_2 : Sum (page 59951) 32 32 (-12413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59951x2_3 : Sum (page 59951) 64 32 (-15781) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59951x1_3 : Sum (page 59951) 32 64 (-28194) := join (a:=32) (n:=32) (m:=32) (z:=(-12413)) (w:=(-15781)) p59951x1_2 p59951x2_3
private theorem p59951x0_3 : Sum (page 59951) 0 96 (-12825) := join (a:=0) (n:=32) (m:=64) (z:=15369) (w:=(-28194)) p59951x0_1 p59951x1_3
private theorem r59951 : Mixed 59951 59952 := rect_one (certify (K:=169) (blocks:=96) (s:=(-18)) (t:=(-12825)) (by decide +kernel) s59951x0_1 p59951x0_3 (by decide +kernel))
private theorem g59951 : Mixed 59952 59957 := from_sparse (skip_interval (n:=5) (w:=0x4018094e10) (by decide +kernel))
private theorem h0_1 : Mixed 59407 59408 := r59407
private theorem h1_2 : Mixed 59408 59417 := g59407
private theorem h2_3 : Mixed 59417 59418 := r59417
private theorem h1_3 : Mixed 59408 59418 := mixed_join (b:=59417) h1_2 h2_3
private theorem h0_3 : Mixed 59407 59418 := mixed_join (b:=59408) h0_1 h1_3
private theorem h3_4 : Mixed 59418 59419 := g59417
private theorem h4_5 : Mixed 59419 59420 := r59419
private theorem h5_6 : Mixed 59420 59441 := g59419
private theorem h4_6 : Mixed 59419 59441 := mixed_join (b:=59420) h4_5 h5_6
private theorem h3_6 : Mixed 59418 59441 := mixed_join (b:=59419) h3_4 h4_6
private theorem h0_6 : Mixed 59407 59441 := mixed_join (b:=59418) h0_3 h3_6
private theorem h6_7 : Mixed 59441 59442 := r59441
private theorem h7_8 : Mixed 59442 59443 := g59441
private theorem h8_9 : Mixed 59443 59444 := r59443
private theorem h7_9 : Mixed 59442 59444 := mixed_join (b:=59443) h7_8 h8_9
private theorem h6_9 : Mixed 59441 59444 := mixed_join (b:=59442) h6_7 h7_9
private theorem h9_10 : Mixed 59444 59447 := g59443
private theorem h10_11 : Mixed 59447 59448 := r59447
private theorem h11_12 : Mixed 59448 59453 := g59447
private theorem h10_12 : Mixed 59447 59453 := mixed_join (b:=59448) h10_11 h11_12
private theorem h9_12 : Mixed 59444 59453 := mixed_join (b:=59447) h9_10 h10_12
private theorem h6_12 : Mixed 59441 59453 := mixed_join (b:=59444) h6_9 h9_12
private theorem h0_12 : Mixed 59407 59453 := mixed_join (b:=59441) h0_6 h6_12
private theorem h12_13 : Mixed 59453 59454 := r59453
private theorem h13_14 : Mixed 59454 59467 := g59453
private theorem h14_15 : Mixed 59467 59468 := r59467
private theorem h13_15 : Mixed 59454 59468 := mixed_join (b:=59467) h13_14 h14_15
private theorem h12_15 : Mixed 59453 59468 := mixed_join (b:=59454) h12_13 h13_15
private theorem h15_16 : Mixed 59468 59471 := g59467
private theorem h16_17 : Mixed 59471 59472 := r59471
private theorem h17_18 : Mixed 59472 59473 := g59471
private theorem h16_18 : Mixed 59471 59473 := mixed_join (b:=59472) h16_17 h17_18
private theorem h15_18 : Mixed 59468 59473 := mixed_join (b:=59471) h15_16 h16_18
private theorem h12_18 : Mixed 59453 59473 := mixed_join (b:=59468) h12_15 h15_18
private theorem h18_19 : Mixed 59473 59474 := r59473
private theorem h19_20 : Mixed 59474 59497 := g59473
private theorem h20_21 : Mixed 59497 59498 := r59497
private theorem h19_21 : Mixed 59474 59498 := mixed_join (b:=59497) h19_20 h20_21
private theorem h18_21 : Mixed 59473 59498 := mixed_join (b:=59474) h18_19 h19_21
private theorem h21_22 : Mixed 59498 59509 := g59497
private theorem h22_23 : Mixed 59509 59510 := r59509
private theorem h23_24 : Mixed 59510 59513 := g59509
private theorem h22_24 : Mixed 59509 59513 := mixed_join (b:=59510) h22_23 h23_24
private theorem h21_24 : Mixed 59498 59513 := mixed_join (b:=59509) h21_22 h22_24
private theorem h18_24 : Mixed 59473 59513 := mixed_join (b:=59498) h18_21 h21_24
private theorem h12_24 : Mixed 59453 59513 := mixed_join (b:=59473) h12_18 h18_24
private theorem h0_24 : Mixed 59407 59513 := mixed_join (b:=59453) h0_12 h12_24
private theorem h24_25 : Mixed 59513 59514 := r59513
private theorem h25_26 : Mixed 59514 59539 := g59513
private theorem h26_27 : Mixed 59539 59540 := r59539
private theorem h25_27 : Mixed 59514 59540 := mixed_join (b:=59539) h25_26 h26_27
private theorem h24_27 : Mixed 59513 59540 := mixed_join (b:=59514) h24_25 h25_27
private theorem h27_28 : Mixed 59540 59557 := g59539
private theorem h28_29 : Mixed 59557 59558 := r59557
private theorem h29_30 : Mixed 59558 59561 := g59557
private theorem h28_30 : Mixed 59557 59561 := mixed_join (b:=59558) h28_29 h29_30
private theorem h27_30 : Mixed 59540 59561 := mixed_join (b:=59557) h27_28 h28_30
private theorem h24_30 : Mixed 59513 59561 := mixed_join (b:=59540) h24_27 h27_30
private theorem h30_31 : Mixed 59561 59562 := r59561
private theorem h31_32 : Mixed 59562 59567 := g59561
private theorem h32_33 : Mixed 59567 59568 := r59567
private theorem h31_33 : Mixed 59562 59568 := mixed_join (b:=59567) h31_32 h32_33
private theorem h30_33 : Mixed 59561 59568 := mixed_join (b:=59562) h30_31 h31_33
private theorem h33_34 : Mixed 59568 59581 := g59567
private theorem h34_35 : Mixed 59581 59582 := r59581
private theorem h35_36 : Mixed 59582 59611 := g59581
private theorem h34_36 : Mixed 59581 59611 := mixed_join (b:=59582) h34_35 h35_36
private theorem h33_36 : Mixed 59568 59611 := mixed_join (b:=59581) h33_34 h34_36
private theorem h30_36 : Mixed 59561 59611 := mixed_join (b:=59568) h30_33 h33_36
private theorem h24_36 : Mixed 59513 59611 := mixed_join (b:=59561) h24_30 h30_36
private theorem h36_37 : Mixed 59611 59612 := r59611
private theorem h37_38 : Mixed 59612 59617 := g59611
private theorem h38_39 : Mixed 59617 59618 := r59617
private theorem h37_39 : Mixed 59612 59618 := mixed_join (b:=59617) h37_38 h38_39
private theorem h36_39 : Mixed 59611 59618 := mixed_join (b:=59612) h36_37 h37_39
private theorem h39_40 : Mixed 59618 59621 := g59617
private theorem h40_41 : Mixed 59621 59622 := r59621
private theorem h41_42 : Mixed 59622 59627 := g59621
private theorem h40_42 : Mixed 59621 59627 := mixed_join (b:=59622) h40_41 h41_42
private theorem h39_42 : Mixed 59618 59627 := mixed_join (b:=59621) h39_40 h40_42
private theorem h36_42 : Mixed 59611 59627 := mixed_join (b:=59618) h36_39 h39_42
private theorem h42_43 : Mixed 59627 59628 := r59627
private theorem h43_44 : Mixed 59628 59629 := g59627
private theorem h44_45 : Mixed 59629 59630 := r59629
private theorem h43_45 : Mixed 59628 59630 := mixed_join (b:=59629) h43_44 h44_45
private theorem h42_45 : Mixed 59627 59630 := mixed_join (b:=59628) h42_43 h43_45
private theorem h45_46 : Mixed 59630 59651 := g59629
private theorem h46_47 : Mixed 59651 59652 := r59651
private theorem h47_48 : Mixed 59652 59659 := g59651
private theorem h46_48 : Mixed 59651 59659 := mixed_join (b:=59652) h46_47 h47_48
private theorem h45_48 : Mixed 59630 59659 := mixed_join (b:=59651) h45_46 h46_48
private theorem h42_48 : Mixed 59627 59659 := mixed_join (b:=59630) h42_45 h45_48
private theorem h36_48 : Mixed 59611 59659 := mixed_join (b:=59627) h36_42 h42_48
private theorem h24_48 : Mixed 59513 59659 := mixed_join (b:=59611) h24_36 h36_48
private theorem h0_48 : Mixed 59407 59659 := mixed_join (b:=59513) h0_24 h24_48
private theorem h48_49 : Mixed 59659 59660 := r59659
private theorem h49_50 : Mixed 59660 59663 := g59659
private theorem h50_51 : Mixed 59663 59664 := r59663
private theorem h49_51 : Mixed 59660 59664 := mixed_join (b:=59663) h49_50 h50_51
private theorem h48_51 : Mixed 59659 59664 := mixed_join (b:=59660) h48_49 h49_51
private theorem h51_52 : Mixed 59664 59669 := g59663
private theorem h52_53 : Mixed 59669 59670 := r59669
private theorem h53_54 : Mixed 59670 59671 := g59669
private theorem h52_54 : Mixed 59669 59671 := mixed_join (b:=59670) h52_53 h53_54
private theorem h51_54 : Mixed 59664 59671 := mixed_join (b:=59669) h51_52 h52_54
private theorem h48_54 : Mixed 59659 59671 := mixed_join (b:=59664) h48_51 h51_54
private theorem h54_55 : Mixed 59671 59672 := r59671
private theorem h55_56 : Mixed 59672 59693 := g59671
private theorem h56_57 : Mixed 59693 59694 := r59693
private theorem h55_57 : Mixed 59672 59694 := mixed_join (b:=59693) h55_56 h56_57
private theorem h54_57 : Mixed 59671 59694 := mixed_join (b:=59672) h54_55 h55_57
private theorem h57_58 : Mixed 59694 59699 := g59693
private theorem h58_59 : Mixed 59699 59700 := r59699
private theorem h59_60 : Mixed 59700 59707 := g59699
private theorem h58_60 : Mixed 59699 59707 := mixed_join (b:=59700) h58_59 h59_60
private theorem h57_60 : Mixed 59694 59707 := mixed_join (b:=59699) h57_58 h58_60
private theorem h54_60 : Mixed 59671 59707 := mixed_join (b:=59694) h54_57 h57_60
private theorem h48_60 : Mixed 59659 59707 := mixed_join (b:=59671) h48_54 h54_60
private theorem h60_61 : Mixed 59707 59708 := r59707
private theorem h61_62 : Mixed 59708 59723 := g59707
private theorem h62_63 : Mixed 59723 59724 := r59723
private theorem h61_63 : Mixed 59708 59724 := mixed_join (b:=59723) h61_62 h62_63
private theorem h60_63 : Mixed 59707 59724 := mixed_join (b:=59708) h60_61 h61_63
private theorem h63_64 : Mixed 59724 59729 := g59723
private theorem h64_65 : Mixed 59729 59730 := r59729
private theorem h65_66 : Mixed 59730 59743 := g59729
private theorem h64_66 : Mixed 59729 59743 := mixed_join (b:=59730) h64_65 h65_66
private theorem h63_66 : Mixed 59724 59743 := mixed_join (b:=59729) h63_64 h64_66
private theorem h60_66 : Mixed 59707 59743 := mixed_join (b:=59724) h60_63 h63_66
private theorem h66_67 : Mixed 59743 59744 := r59743
private theorem h67_68 : Mixed 59744 59747 := g59743
private theorem h68_69 : Mixed 59747 59748 := r59747
private theorem h67_69 : Mixed 59744 59748 := mixed_join (b:=59747) h67_68 h68_69
private theorem h66_69 : Mixed 59743 59748 := mixed_join (b:=59744) h66_67 h67_69
private theorem h69_70 : Mixed 59748 59753 := g59747
private theorem h70_71 : Mixed 59753 59754 := r59753
private theorem h71_72 : Mixed 59754 59771 := g59753
private theorem h70_72 : Mixed 59753 59771 := mixed_join (b:=59754) h70_71 h71_72
private theorem h69_72 : Mixed 59748 59771 := mixed_join (b:=59753) h69_70 h70_72
private theorem h66_72 : Mixed 59743 59771 := mixed_join (b:=59748) h66_69 h69_72
private theorem h60_72 : Mixed 59707 59771 := mixed_join (b:=59743) h60_66 h66_72
private theorem h48_72 : Mixed 59659 59771 := mixed_join (b:=59707) h48_60 h60_72
private theorem h72_73 : Mixed 59771 59772 := r59771
private theorem h73_74 : Mixed 59772 59779 := g59771
private theorem h74_75 : Mixed 59779 59780 := r59779
private theorem h73_75 : Mixed 59772 59780 := mixed_join (b:=59779) h73_74 h74_75
private theorem h72_75 : Mixed 59771 59780 := mixed_join (b:=59772) h72_73 h73_75
private theorem h75_76 : Mixed 59780 59791 := g59779
private theorem h76_77 : Mixed 59791 59792 := r59791
private theorem h77_78 : Mixed 59792 59797 := g59791
private theorem h76_78 : Mixed 59791 59797 := mixed_join (b:=59792) h76_77 h77_78
private theorem h75_78 : Mixed 59780 59797 := mixed_join (b:=59791) h75_76 h76_78
private theorem h72_78 : Mixed 59771 59797 := mixed_join (b:=59780) h72_75 h75_78
private theorem h78_79 : Mixed 59797 59798 := r59797
private theorem h79_80 : Mixed 59798 59809 := g59797
private theorem h80_81 : Mixed 59809 59810 := r59809
private theorem h79_81 : Mixed 59798 59810 := mixed_join (b:=59809) h79_80 h80_81
private theorem h78_81 : Mixed 59797 59810 := mixed_join (b:=59798) h78_79 h79_81
private theorem h81_82 : Mixed 59810 59833 := g59809
private theorem h82_83 : Mixed 59833 59834 := r59833
private theorem h83_84 : Mixed 59834 59863 := g59833
private theorem h82_84 : Mixed 59833 59863 := mixed_join (b:=59834) h82_83 h83_84
private theorem h81_84 : Mixed 59810 59863 := mixed_join (b:=59833) h81_82 h82_84
private theorem h78_84 : Mixed 59797 59863 := mixed_join (b:=59810) h78_81 h81_84
private theorem h72_84 : Mixed 59771 59863 := mixed_join (b:=59797) h72_78 h78_84
private theorem h84_85 : Mixed 59863 59864 := r59863
private theorem h85_86 : Mixed 59864 59879 := g59863
private theorem h86_87 : Mixed 59879 59880 := r59879
private theorem h85_87 : Mixed 59864 59880 := mixed_join (b:=59879) h85_86 h86_87
private theorem h84_87 : Mixed 59863 59880 := mixed_join (b:=59864) h84_85 h85_87
private theorem h87_88 : Mixed 59880 59887 := g59879
private theorem h88_89 : Mixed 59887 59888 := r59887
private theorem h89_90 : Mixed 59888 59921 := g59887
private theorem h88_90 : Mixed 59887 59921 := mixed_join (b:=59888) h88_89 h89_90
private theorem h87_90 : Mixed 59880 59921 := mixed_join (b:=59887) h87_88 h88_90
private theorem h84_90 : Mixed 59863 59921 := mixed_join (b:=59880) h84_87 h87_90
private theorem h90_91 : Mixed 59921 59922 := r59921
private theorem h91_92 : Mixed 59922 59929 := g59921
private theorem h92_93 : Mixed 59929 59930 := r59929
private theorem h91_93 : Mixed 59922 59930 := mixed_join (b:=59929) h91_92 h92_93
private theorem h90_93 : Mixed 59921 59930 := mixed_join (b:=59922) h90_91 h91_93
private theorem h93_94 : Mixed 59930 59951 := g59929
private theorem h94_95 : Mixed 59951 59952 := r59951
private theorem h95_96 : Mixed 59952 59957 := g59951
private theorem h94_96 : Mixed 59951 59957 := mixed_join (b:=59952) h94_95 h95_96
private theorem h93_96 : Mixed 59930 59957 := mixed_join (b:=59951) h93_94 h94_96
private theorem h90_96 : Mixed 59921 59957 := mixed_join (b:=59930) h90_93 h93_96
private theorem h84_96 : Mixed 59863 59957 := mixed_join (b:=59921) h84_90 h90_96
private theorem h72_96 : Mixed 59771 59957 := mixed_join (b:=59863) h72_84 h84_96
private theorem h48_96 : Mixed 59659 59957 := mixed_join (b:=59771) h48_72 h72_96
private theorem h0_96 : Mixed 59407 59957 := mixed_join (b:=59659) h0_48 h48_96
public theorem rows : Mixed 59407 59957 := h0_96
end ButheNumeric.Rect.RectGroup127
