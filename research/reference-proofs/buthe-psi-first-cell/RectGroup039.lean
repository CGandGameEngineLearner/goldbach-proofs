module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup039
private theorem s15559x0_1 : Sum (candidate 15559) 1 192 (-2265) := checked (by decide +kernel)
private theorem s15559x1_2 : Sum (candidate 15559) 193 141 416 := checked (by decide +kernel)
private theorem s15559x0_2 : Sum (candidate 15559) 1 333 (-1849) := join (a:=1) (n:=192) (m:=141) (z:=(-2265)) (w:=416) s15559x0_1 s15559x1_2
private theorem p15559x0_1 : Sum (page 15559) 0 32 59175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15559x1_2 : Sum (page 15559) 32 32 (-47684) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15559x2_3 : Sum (page 15559) 64 32 (-60970) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15559x1_3 : Sum (page 15559) 32 64 (-108654) := join (a:=32) (n:=32) (m:=32) (z:=(-47684)) (w:=(-60970)) p15559x1_2 p15559x2_3
private theorem p15559x0_3 : Sum (page 15559) 0 96 (-49479) := join (a:=0) (n:=32) (m:=64) (z:=59175) (w:=(-108654)) p15559x0_1 p15559x1_3
private theorem p15559x3_4 : Sum (page 15559) 96 32 43197 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15559x4_5 : Sum (page 15559) 128 32 6456 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15559x5_6 : Sum (page 15559) 160 28 20324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15559x4_6 : Sum (page 15559) 128 60 26780 := join (a:=128) (n:=32) (m:=28) (z:=6456) (w:=20324) p15559x4_5 p15559x5_6
private theorem p15559x3_6 : Sum (page 15559) 96 92 69977 := join (a:=96) (n:=32) (m:=60) (z:=43197) (w:=26780) p15559x3_4 p15559x4_6
private theorem p15559x0_6 : Sum (page 15559) 0 188 20498 := join (a:=0) (n:=96) (m:=92) (z:=(-49479)) (w:=69977) p15559x0_3 p15559x3_6
private theorem r15559 : Mixed 15559 15560 := rect_one (certify (K:=333) (blocks:=188) (s:=(-1849)) (t:=20498) (by decide +kernel) s15559x0_2 p15559x0_6 (by decide +kernel))
private theorem g15559 : Mixed 15560 15569 := from_sparse (skip_interval (n:=9) (w:=0x10018080a04278081208) (by decide +kernel))
private theorem s15569x0_1 : Sum (candidate 15569) 1 192 (-2314) := checked (by decide +kernel)
private theorem s15569x1_2 : Sum (candidate 15569) 193 141 459 := checked (by decide +kernel)
private theorem s15569x0_2 : Sum (candidate 15569) 1 333 (-1855) := join (a:=1) (n:=192) (m:=141) (z:=(-2314)) (w:=459) s15569x0_1 s15569x1_2
private theorem p15569x0_1 : Sum (page 15569) 0 32 59196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15569x1_2 : Sum (page 15569) 32 32 (-47677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15569x2_3 : Sum (page 15569) 64 32 (-60840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15569x1_3 : Sum (page 15569) 32 64 (-108517) := join (a:=32) (n:=32) (m:=32) (z:=(-47677)) (w:=(-60840)) p15569x1_2 p15569x2_3
private theorem p15569x0_3 : Sum (page 15569) 0 96 (-49321) := join (a:=0) (n:=32) (m:=64) (z:=59196) (w:=(-108517)) p15569x0_1 p15569x1_3
private theorem p15569x3_4 : Sum (page 15569) 96 32 43191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15569x4_5 : Sum (page 15569) 128 32 6398 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15569x5_6 : Sum (page 15569) 160 28 20236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15569x4_6 : Sum (page 15569) 128 60 26634 := join (a:=128) (n:=32) (m:=28) (z:=6398) (w:=20236) p15569x4_5 p15569x5_6
private theorem p15569x3_6 : Sum (page 15569) 96 92 69825 := join (a:=96) (n:=32) (m:=60) (z:=43191) (w:=26634) p15569x3_4 p15569x4_6
private theorem p15569x0_6 : Sum (page 15569) 0 188 20504 := join (a:=0) (n:=96) (m:=92) (z:=(-49321)) (w:=69825) p15569x0_3 p15569x3_6
private theorem r15569 : Mixed 15569 15570 := rect_one (certify (K:=333) (blocks:=188) (s:=(-1855)) (t:=20504) (by decide +kernel) s15569x0_2 p15569x0_6 (by decide +kernel))
private theorem g15569 : Mixed 15570 15581 := from_sparse (skip_interval (n:=11) (w:=0x103602128203202018102e02) (by decide +kernel))
private theorem s15581x0_1 : Sum (candidate 15581) 1 192 (-2343) := checked (by decide +kernel)
private theorem s15581x1_2 : Sum (candidate 15581) 193 141 562 := checked (by decide +kernel)
private theorem s15581x0_2 : Sum (candidate 15581) 1 333 (-1781) := join (a:=1) (n:=192) (m:=141) (z:=(-2343)) (w:=562) s15581x0_1 s15581x1_2
private theorem p15581x0_1 : Sum (page 15581) 0 32 59090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15581x1_2 : Sum (page 15581) 32 32 (-47657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15581x2_3 : Sum (page 15581) 64 32 (-60822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15581x1_3 : Sum (page 15581) 32 64 (-108479) := join (a:=32) (n:=32) (m:=32) (z:=(-47657)) (w:=(-60822)) p15581x1_2 p15581x2_3
private theorem p15581x0_3 : Sum (page 15581) 0 96 (-49389) := join (a:=0) (n:=32) (m:=64) (z:=59090) (w:=(-108479)) p15581x0_1 p15581x1_3
private theorem p15581x3_4 : Sum (page 15581) 96 32 43123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15581x4_5 : Sum (page 15581) 128 32 6303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15581x5_6 : Sum (page 15581) 160 28 20393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15581x4_6 : Sum (page 15581) 128 60 26696 := join (a:=128) (n:=32) (m:=28) (z:=6303) (w:=20393) p15581x4_5 p15581x5_6
private theorem p15581x3_6 : Sum (page 15581) 96 92 69819 := join (a:=96) (n:=32) (m:=60) (z:=43123) (w:=26696) p15581x3_4 p15581x4_6
private theorem p15581x0_6 : Sum (page 15581) 0 188 20430 := join (a:=0) (n:=96) (m:=92) (z:=(-49389)) (w:=69819) p15581x0_3 p15581x3_6
private theorem r15581 : Mixed 15581 15582 := rect_one (certify (K:=333) (blocks:=188) (s:=(-1781)) (t:=20430) (by decide +kernel) s15581x0_2 p15581x0_6 (by decide +kernel))
private theorem g15581 : Mixed 15582 15583 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s15583x0_1 : Sum (candidate 15583) 1 192 (-2380) := checked (by decide +kernel)
private theorem s15583x1_2 : Sum (candidate 15583) 193 141 534 := checked (by decide +kernel)
private theorem s15583x0_2 : Sum (candidate 15583) 1 333 (-1846) := join (a:=1) (n:=192) (m:=141) (z:=(-2380)) (w:=534) s15583x0_1 s15583x1_2
private theorem p15583x0_1 : Sum (page 15583) 0 32 59109 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15583x1_2 : Sum (page 15583) 32 32 (-47657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15583x2_3 : Sum (page 15583) 64 32 (-60823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15583x1_3 : Sum (page 15583) 32 64 (-108480) := join (a:=32) (n:=32) (m:=32) (z:=(-47657)) (w:=(-60823)) p15583x1_2 p15583x2_3
private theorem p15583x0_3 : Sum (page 15583) 0 96 (-49371) := join (a:=0) (n:=32) (m:=64) (z:=59109) (w:=(-108480)) p15583x0_1 p15583x1_3
private theorem p15583x3_4 : Sum (page 15583) 96 32 43158 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15583x4_5 : Sum (page 15583) 128 32 6318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15583x5_6 : Sum (page 15583) 160 28 20390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15583x4_6 : Sum (page 15583) 128 60 26708 := join (a:=128) (n:=32) (m:=28) (z:=6318) (w:=20390) p15583x4_5 p15583x5_6
private theorem p15583x3_6 : Sum (page 15583) 96 92 69866 := join (a:=96) (n:=32) (m:=60) (z:=43158) (w:=26708) p15583x3_4 p15583x4_6
private theorem p15583x0_6 : Sum (page 15583) 0 188 20495 := join (a:=0) (n:=96) (m:=92) (z:=(-49371)) (w:=69866) p15583x0_3 p15583x3_6
private theorem r15583 : Mixed 15583 15584 := rect_one (certify (K:=333) (blocks:=188) (s:=(-1846)) (t:=20495) (by decide +kernel) s15583x0_2 p15583x0_6 (by decide +kernel))
private theorem g15583 : Mixed 15584 15601 := from_sparse (skip_interval (n:=17) (w:=0x10098081204028083e08018080e04058080620) (by decide +kernel))
private theorem s15601x0_1 : Sum (candidate 15601) 1 192 (-2378) := checked (by decide +kernel)
private theorem s15601x1_2 : Sum (candidate 15601) 193 140 537 := checked (by decide +kernel)
private theorem s15601x0_2 : Sum (candidate 15601) 1 332 (-1841) := join (a:=1) (n:=192) (m:=140) (z:=(-2378)) (w:=537) s15601x0_1 s15601x1_2
private theorem p15601x0_1 : Sum (page 15601) 0 32 59031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15601x1_2 : Sum (page 15601) 32 32 (-47556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15601x2_3 : Sum (page 15601) 64 32 (-60747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15601x1_3 : Sum (page 15601) 32 64 (-108303) := join (a:=32) (n:=32) (m:=32) (z:=(-47556)) (w:=(-60747)) p15601x1_2 p15601x2_3
private theorem p15601x0_3 : Sum (page 15601) 0 96 (-49272) := join (a:=0) (n:=32) (m:=64) (z:=59031) (w:=(-108303)) p15601x0_1 p15601x1_3
private theorem p15601x3_4 : Sum (page 15601) 96 32 43065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15601x4_5 : Sum (page 15601) 128 32 6380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15601x5_6 : Sum (page 15601) 160 28 20261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15601x4_6 : Sum (page 15601) 128 60 26641 := join (a:=128) (n:=32) (m:=28) (z:=6380) (w:=20261) p15601x4_5 p15601x5_6
private theorem p15601x3_6 : Sum (page 15601) 96 92 69706 := join (a:=96) (n:=32) (m:=60) (z:=43065) (w:=26641) p15601x3_4 p15601x4_6
private theorem p15601x0_6 : Sum (page 15601) 0 188 20434 := join (a:=0) (n:=96) (m:=92) (z:=(-49272)) (w:=69706) p15601x0_3 p15601x3_6
private theorem r15601 : Mixed 15601 15602 := rect_one (certify (K:=332) (blocks:=188) (s:=(-1841)) (t:=20434) (by decide +kernel) s15601x0_2 p15601x0_6 (by decide +kernel))
private theorem g15601 : Mixed 15602 15607 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s15607x0_1 : Sum (candidate 15607) 1 192 (-2253) := checked (by decide +kernel)
private theorem s15607x1_2 : Sum (candidate 15607) 193 140 471 := checked (by decide +kernel)
private theorem s15607x0_2 : Sum (candidate 15607) 1 332 (-1782) := join (a:=1) (n:=192) (m:=140) (z:=(-2253)) (w:=471) s15607x0_1 s15607x1_2
private theorem p15607x0_1 : Sum (page 15607) 0 32 59039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15607x1_2 : Sum (page 15607) 32 32 (-47545) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15607x2_3 : Sum (page 15607) 64 32 (-60782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15607x1_3 : Sum (page 15607) 32 64 (-108327) := join (a:=32) (n:=32) (m:=32) (z:=(-47545)) (w:=(-60782)) p15607x1_2 p15607x2_3
private theorem p15607x0_3 : Sum (page 15607) 0 96 (-49288) := join (a:=0) (n:=32) (m:=64) (z:=59039) (w:=(-108327)) p15607x0_1 p15607x1_3
private theorem p15607x3_4 : Sum (page 15607) 96 32 43064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15607x4_5 : Sum (page 15607) 128 32 6450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15607x5_6 : Sum (page 15607) 160 28 20149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15607x4_6 : Sum (page 15607) 128 60 26599 := join (a:=128) (n:=32) (m:=28) (z:=6450) (w:=20149) p15607x4_5 p15607x5_6
private theorem p15607x3_6 : Sum (page 15607) 96 92 69663 := join (a:=96) (n:=32) (m:=60) (z:=43064) (w:=26599) p15607x3_4 p15607x4_6
private theorem p15607x0_6 : Sum (page 15607) 0 188 20375 := join (a:=0) (n:=96) (m:=92) (z:=(-49288)) (w:=69663) p15607x0_3 p15607x3_6
private theorem r15607 : Mixed 15607 15608 := rect_one (certify (K:=332) (blocks:=188) (s:=(-1782)) (t:=20375) (by decide +kernel) s15607x0_2 p15607x0_6 (by decide +kernel))
private theorem g15607 : Mixed 15608 15619 := from_sparse (skip_interval (n:=11) (w:=0x80e3d048081a04218080608) (by decide +kernel))
private theorem s15619x0_1 : Sum (candidate 15619) 1 192 (-2336) := checked (by decide +kernel)
private theorem s15619x1_2 : Sum (candidate 15619) 193 140 543 := checked (by decide +kernel)
private theorem s15619x0_2 : Sum (candidate 15619) 1 332 (-1793) := join (a:=1) (n:=192) (m:=140) (z:=(-2336)) (w:=543) s15619x0_1 s15619x1_2
private theorem p15619x0_1 : Sum (page 15619) 0 32 58924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15619x1_2 : Sum (page 15619) 32 32 (-47525) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15619x2_3 : Sum (page 15619) 64 32 (-60704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15619x1_3 : Sum (page 15619) 32 64 (-108229) := join (a:=32) (n:=32) (m:=32) (z:=(-47525)) (w:=(-60704)) p15619x1_2 p15619x2_3
private theorem p15619x0_3 : Sum (page 15619) 0 96 (-49305) := join (a:=0) (n:=32) (m:=64) (z:=58924) (w:=(-108229)) p15619x0_1 p15619x1_3
private theorem p15619x3_4 : Sum (page 15619) 96 32 43031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15619x4_5 : Sum (page 15619) 128 32 6362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15619x5_6 : Sum (page 15619) 160 28 20298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15619x4_6 : Sum (page 15619) 128 60 26660 := join (a:=128) (n:=32) (m:=28) (z:=6362) (w:=20298) p15619x4_5 p15619x5_6
private theorem p15619x3_6 : Sum (page 15619) 96 92 69691 := join (a:=96) (n:=32) (m:=60) (z:=43031) (w:=26660) p15619x3_4 p15619x4_6
private theorem p15619x0_6 : Sum (page 15619) 0 188 20386 := join (a:=0) (n:=96) (m:=92) (z:=(-49305)) (w:=69691) p15619x0_3 p15619x3_6
private theorem r15619 : Mixed 15619 15620 := rect_one (certify (K:=332) (blocks:=188) (s:=(-1793)) (t:=20386) (by decide +kernel) s15619x0_2 p15619x0_6 (by decide +kernel))
private theorem g15619 : Mixed 15620 15625 := from_sparse (skip_interval (n:=5) (w:=0x8088080604) (by decide +kernel))
private theorem s15625x0_1 : Sum (candidate 15625) 1 192 (-2552) := checked (by decide +kernel)
private theorem s15625x1_2 : Sum (candidate 15625) 193 140 610 := checked (by decide +kernel)
private theorem s15625x0_2 : Sum (candidate 15625) 1 332 (-1942) := join (a:=1) (n:=192) (m:=140) (z:=(-2552)) (w:=610) s15625x0_1 s15625x1_2
private theorem p15625x0_1 : Sum (page 15625) 0 32 58954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15625x1_2 : Sum (page 15625) 32 32 (-47531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15625x2_3 : Sum (page 15625) 64 32 (-60733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15625x1_3 : Sum (page 15625) 32 64 (-108264) := join (a:=32) (n:=32) (m:=32) (z:=(-47531)) (w:=(-60733)) p15625x1_2 p15625x2_3
private theorem p15625x0_3 : Sum (page 15625) 0 96 (-49310) := join (a:=0) (n:=32) (m:=64) (z:=58954) (w:=(-108264)) p15625x0_1 p15625x1_3
private theorem p15625x3_4 : Sum (page 15625) 96 32 43044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15625x4_5 : Sum (page 15625) 128 32 6431 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15625x5_6 : Sum (page 15625) 160 28 20370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15625x4_6 : Sum (page 15625) 128 60 26801 := join (a:=128) (n:=32) (m:=28) (z:=6431) (w:=20370) p15625x4_5 p15625x5_6
private theorem p15625x3_6 : Sum (page 15625) 96 92 69845 := join (a:=96) (n:=32) (m:=60) (z:=43044) (w:=26801) p15625x3_4 p15625x4_6
private theorem p15625x0_6 : Sum (page 15625) 0 188 20535 := join (a:=0) (n:=96) (m:=92) (z:=(-49310)) (w:=69845) p15625x0_3 p15625x3_6
private theorem r15625 : Mixed 15625 15626 := rect_one (certify (K:=332) (blocks:=188) (s:=(-1942)) (t:=20535) (by decide +kernel) s15625x0_2 p15625x0_6 (by decide +kernel))
private theorem g15625 : Mixed 15626 15629 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s15629x0_1 : Sum (candidate 15629) 1 192 (-2471) := checked (by decide +kernel)
private theorem s15629x1_2 : Sum (candidate 15629) 193 140 605 := checked (by decide +kernel)
private theorem s15629x0_2 : Sum (candidate 15629) 1 332 (-1866) := join (a:=1) (n:=192) (m:=140) (z:=(-2471)) (w:=605) s15629x0_1 s15629x1_2
private theorem p15629x0_1 : Sum (page 15629) 0 32 58986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15629x1_2 : Sum (page 15629) 32 32 (-47544) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15629x2_3 : Sum (page 15629) 64 32 (-60628) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15629x1_3 : Sum (page 15629) 32 64 (-108172) := join (a:=32) (n:=32) (m:=32) (z:=(-47544)) (w:=(-60628)) p15629x1_2 p15629x2_3
private theorem p15629x0_3 : Sum (page 15629) 0 96 (-49186) := join (a:=0) (n:=32) (m:=64) (z:=58986) (w:=(-108172)) p15629x0_1 p15629x1_3
private theorem p15629x3_4 : Sum (page 15629) 96 32 42990 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15629x4_5 : Sum (page 15629) 128 32 6367 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15629x5_6 : Sum (page 15629) 160 28 20288 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15629x4_6 : Sum (page 15629) 128 60 26655 := join (a:=128) (n:=32) (m:=28) (z:=6367) (w:=20288) p15629x4_5 p15629x5_6
private theorem p15629x3_6 : Sum (page 15629) 96 92 69645 := join (a:=96) (n:=32) (m:=60) (z:=42990) (w:=26655) p15629x3_4 p15629x4_6
private theorem p15629x0_6 : Sum (page 15629) 0 188 20459 := join (a:=0) (n:=96) (m:=92) (z:=(-49186)) (w:=69645) p15629x0_3 p15629x3_6
private theorem r15629 : Mixed 15629 15630 := rect_one (certify (K:=332) (blocks:=188) (s:=(-1866)) (t:=20459) (by decide +kernel) s15629x0_2 p15629x0_6 (by decide +kernel))
private theorem g15629 : Mixed 15630 15641 := from_sparse (skip_interval (n:=11) (w:=0x200602098100a02288406202) (by decide +kernel))
private theorem s15641x0_1 : Sum (candidate 15641) 1 192 (-2450) := checked (by decide +kernel)
private theorem s15641x1_2 : Sum (candidate 15641) 193 140 569 := checked (by decide +kernel)
private theorem s15641x0_2 : Sum (candidate 15641) 1 332 (-1881) := join (a:=1) (n:=192) (m:=140) (z:=(-2450)) (w:=569) s15641x0_1 s15641x1_2
private theorem p15641x0_1 : Sum (page 15641) 0 32 58886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15641x1_2 : Sum (page 15641) 32 32 (-47463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15641x2_3 : Sum (page 15641) 64 32 (-60673) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15641x1_3 : Sum (page 15641) 32 64 (-108136) := join (a:=32) (n:=32) (m:=32) (z:=(-47463)) (w:=(-60673)) p15641x1_2 p15641x2_3
private theorem p15641x0_3 : Sum (page 15641) 0 96 (-49250) := join (a:=0) (n:=32) (m:=64) (z:=58886) (w:=(-108136)) p15641x0_1 p15641x1_3
private theorem p15641x3_4 : Sum (page 15641) 96 32 43055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15641x4_5 : Sum (page 15641) 128 32 6418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15641x5_6 : Sum (page 15641) 160 28 20251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15641x4_6 : Sum (page 15641) 128 60 26669 := join (a:=128) (n:=32) (m:=28) (z:=6418) (w:=20251) p15641x4_5 p15641x5_6
private theorem p15641x3_6 : Sum (page 15641) 96 92 69724 := join (a:=96) (n:=32) (m:=60) (z:=43055) (w:=26669) p15641x3_4 p15641x4_6
private theorem p15641x0_6 : Sum (page 15641) 0 188 20474 := join (a:=0) (n:=96) (m:=92) (z:=(-49250)) (w:=69724) p15641x0_3 p15641x3_6
private theorem r15641 : Mixed 15641 15642 := rect_one (certify (K:=332) (blocks:=188) (s:=(-1881)) (t:=20474) (by decide +kernel) s15641x0_2 p15641x0_6 (by decide +kernel))
private theorem g15641 : Mixed 15642 15643 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s15643x0_1 : Sum (candidate 15643) 1 192 (-2524) := checked (by decide +kernel)
private theorem s15643x1_2 : Sum (candidate 15643) 193 140 672 := checked (by decide +kernel)
private theorem s15643x0_2 : Sum (candidate 15643) 1 332 (-1852) := join (a:=1) (n:=192) (m:=140) (z:=(-2524)) (w:=672) s15643x0_1 s15643x1_2
private theorem p15643x0_1 : Sum (page 15643) 0 32 58871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15643x1_2 : Sum (page 15643) 32 32 (-47409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15643x2_3 : Sum (page 15643) 64 32 (-60652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15643x1_3 : Sum (page 15643) 32 64 (-108061) := join (a:=32) (n:=32) (m:=32) (z:=(-47409)) (w:=(-60652)) p15643x1_2 p15643x2_3
private theorem p15643x0_3 : Sum (page 15643) 0 96 (-49190) := join (a:=0) (n:=32) (m:=64) (z:=58871) (w:=(-108061)) p15643x0_1 p15643x1_3
private theorem p15643x3_4 : Sum (page 15643) 96 32 43023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15643x4_5 : Sum (page 15643) 128 32 6408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15643x5_6 : Sum (page 15643) 160 28 20204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15643x4_6 : Sum (page 15643) 128 60 26612 := join (a:=128) (n:=32) (m:=28) (z:=6408) (w:=20204) p15643x4_5 p15643x5_6
private theorem p15643x3_6 : Sum (page 15643) 96 92 69635 := join (a:=96) (n:=32) (m:=60) (z:=43023) (w:=26612) p15643x3_4 p15643x4_6
private theorem p15643x0_6 : Sum (page 15643) 0 188 20445 := join (a:=0) (n:=96) (m:=92) (z:=(-49190)) (w:=69635) p15643x0_3 p15643x3_6
private theorem r15643 : Mixed 15643 15644 := rect_one (certify (K:=332) (blocks:=188) (s:=(-1852)) (t:=20445) (by decide +kernel) s15643x0_2 p15643x0_6 (by decide +kernel))
private theorem g15643 : Mixed 15644 15647 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s15647x0_1 : Sum (candidate 15647) 1 192 (-2390) := checked (by decide +kernel)
private theorem s15647x1_2 : Sum (candidate 15647) 193 139 590 := checked (by decide +kernel)
private theorem s15647x0_2 : Sum (candidate 15647) 1 331 (-1800) := join (a:=1) (n:=192) (m:=139) (z:=(-2390)) (w:=590) s15647x0_1 s15647x1_2
private theorem p15647x0_1 : Sum (page 15647) 0 32 58848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15647x1_2 : Sum (page 15647) 32 32 (-47420) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15647x2_3 : Sum (page 15647) 64 32 (-60575) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15647x1_3 : Sum (page 15647) 32 64 (-107995) := join (a:=32) (n:=32) (m:=32) (z:=(-47420)) (w:=(-60575)) p15647x1_2 p15647x2_3
private theorem p15647x0_3 : Sum (page 15647) 0 96 (-49147) := join (a:=0) (n:=32) (m:=64) (z:=58848) (w:=(-107995)) p15647x0_1 p15647x1_3
private theorem p15647x3_4 : Sum (page 15647) 96 32 42941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15647x4_5 : Sum (page 15647) 128 32 6397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15647x5_6 : Sum (page 15647) 160 28 20146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15647x4_6 : Sum (page 15647) 128 60 26543 := join (a:=128) (n:=32) (m:=28) (z:=6397) (w:=20146) p15647x4_5 p15647x5_6
private theorem p15647x3_6 : Sum (page 15647) 96 92 69484 := join (a:=96) (n:=32) (m:=60) (z:=42941) (w:=26543) p15647x3_4 p15647x4_6
private theorem p15647x0_6 : Sum (page 15647) 0 188 20337 := join (a:=0) (n:=96) (m:=92) (z:=(-49147)) (w:=69484) p15647x0_3 p15647x3_6
private theorem r15647 : Mixed 15647 15648 := rect_one (certify (K:=331) (blocks:=188) (s:=(-1800)) (t:=20337) (by decide +kernel) s15647x0_2 p15647x0_6 (by decide +kernel))
private theorem g15647 : Mixed 15648 15649 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s15649x0_1 : Sum (candidate 15649) 1 192 (-2374) := checked (by decide +kernel)
private theorem s15649x1_2 : Sum (candidate 15649) 193 139 599 := checked (by decide +kernel)
private theorem s15649x0_2 : Sum (candidate 15649) 1 331 (-1775) := join (a:=1) (n:=192) (m:=139) (z:=(-2374)) (w:=599) s15649x0_1 s15649x1_2
private theorem p15649x0_1 : Sum (page 15649) 0 32 58855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15649x1_2 : Sum (page 15649) 32 32 (-47440) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15649x2_3 : Sum (page 15649) 64 32 (-60553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15649x1_3 : Sum (page 15649) 32 64 (-107993) := join (a:=32) (n:=32) (m:=32) (z:=(-47440)) (w:=(-60553)) p15649x1_2 p15649x2_3
private theorem p15649x0_3 : Sum (page 15649) 0 96 (-49138) := join (a:=0) (n:=32) (m:=64) (z:=58855) (w:=(-107993)) p15649x0_1 p15649x1_3
private theorem p15649x3_4 : Sum (page 15649) 96 32 42940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15649x4_5 : Sum (page 15649) 128 32 6405 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15649x5_6 : Sum (page 15649) 160 28 20105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15649x4_6 : Sum (page 15649) 128 60 26510 := join (a:=128) (n:=32) (m:=28) (z:=6405) (w:=20105) p15649x4_5 p15649x5_6
private theorem p15649x3_6 : Sum (page 15649) 96 92 69450 := join (a:=96) (n:=32) (m:=60) (z:=42940) (w:=26510) p15649x3_4 p15649x4_6
private theorem p15649x0_6 : Sum (page 15649) 0 188 20312 := join (a:=0) (n:=96) (m:=92) (z:=(-49138)) (w:=69450) p15649x0_3 p15649x3_6
private theorem r15649 : Mixed 15649 15650 := rect_one (certify (K:=331) (blocks:=188) (s:=(-1775)) (t:=20312) (by decide +kernel) s15649x0_2 p15649x0_6 (by decide +kernel))
private theorem g15649 : Mixed 15650 15661 := from_sparse (skip_interval (n:=11) (w:=0x100e02018200a02058101202) (by decide +kernel))
private theorem s15661x0_1 : Sum (candidate 15661) 1 192 (-2539) := checked (by decide +kernel)
private theorem s15661x1_2 : Sum (candidate 15661) 193 139 673 := checked (by decide +kernel)
private theorem s15661x0_2 : Sum (candidate 15661) 1 331 (-1866) := join (a:=1) (n:=192) (m:=139) (z:=(-2539)) (w:=673) s15661x0_1 s15661x1_2
private theorem p15661x0_1 : Sum (page 15661) 0 32 58811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15661x1_2 : Sum (page 15661) 32 32 (-47372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15661x2_3 : Sum (page 15661) 64 32 (-60572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15661x1_3 : Sum (page 15661) 32 64 (-107944) := join (a:=32) (n:=32) (m:=32) (z:=(-47372)) (w:=(-60572)) p15661x1_2 p15661x2_3
private theorem p15661x0_3 : Sum (page 15661) 0 96 (-49133) := join (a:=0) (n:=32) (m:=64) (z:=58811) (w:=(-107944)) p15661x0_1 p15661x1_3
private theorem p15661x3_4 : Sum (page 15661) 96 32 42923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15661x4_5 : Sum (page 15661) 128 32 6366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15661x5_6 : Sum (page 15661) 160 28 20247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15661x4_6 : Sum (page 15661) 128 60 26613 := join (a:=128) (n:=32) (m:=28) (z:=6366) (w:=20247) p15661x4_5 p15661x5_6
private theorem p15661x3_6 : Sum (page 15661) 96 92 69536 := join (a:=96) (n:=32) (m:=60) (z:=42923) (w:=26613) p15661x3_4 p15661x4_6
private theorem p15661x0_6 : Sum (page 15661) 0 188 20403 := join (a:=0) (n:=96) (m:=92) (z:=(-49133)) (w:=69536) p15661x0_3 p15661x3_6
private theorem r15661 : Mixed 15661 15662 := rect_one (certify (K:=331) (blocks:=188) (s:=(-1866)) (t:=20403) (by decide +kernel) s15661x0_2 p15661x0_6 (by decide +kernel))
private theorem g15661 : Mixed 15662 15667 := from_sparse (skip_interval (n:=5) (w:=0x2028400602) (by decide +kernel))
private theorem s15667x0_1 : Sum (candidate 15667) 1 192 (-2536) := checked (by decide +kernel)
private theorem s15667x1_2 : Sum (candidate 15667) 193 139 641 := checked (by decide +kernel)
private theorem s15667x0_2 : Sum (candidate 15667) 1 331 (-1895) := join (a:=1) (n:=192) (m:=139) (z:=(-2536)) (w:=641) s15667x0_1 s15667x1_2
private theorem p15667x0_1 : Sum (page 15667) 0 32 58757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15667x1_2 : Sum (page 15667) 32 32 (-47402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15667x2_3 : Sum (page 15667) 64 32 (-60520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15667x1_3 : Sum (page 15667) 32 64 (-107922) := join (a:=32) (n:=32) (m:=32) (z:=(-47402)) (w:=(-60520)) p15667x1_2 p15667x2_3
private theorem p15667x0_3 : Sum (page 15667) 0 96 (-49165) := join (a:=0) (n:=32) (m:=64) (z:=58757) (w:=(-107922)) p15667x0_1 p15667x1_3
private theorem p15667x3_4 : Sum (page 15667) 96 32 42952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15667x4_5 : Sum (page 15667) 128 32 6334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15667x5_6 : Sum (page 15667) 160 28 20311 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15667x4_6 : Sum (page 15667) 128 60 26645 := join (a:=128) (n:=32) (m:=28) (z:=6334) (w:=20311) p15667x4_5 p15667x5_6
private theorem p15667x3_6 : Sum (page 15667) 96 92 69597 := join (a:=96) (n:=32) (m:=60) (z:=42952) (w:=26645) p15667x3_4 p15667x4_6
private theorem p15667x0_6 : Sum (page 15667) 0 188 20432 := join (a:=0) (n:=96) (m:=92) (z:=(-49165)) (w:=69597) p15667x0_3 p15667x3_6
private theorem r15667 : Mixed 15667 15668 := rect_one (certify (K:=331) (blocks:=188) (s:=(-1895)) (t:=20432) (by decide +kernel) s15667x0_2 p15667x0_6 (by decide +kernel))
private theorem g15667 : Mixed 15668 15671 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s15671x0_1 : Sum (candidate 15671) 1 192 (-2585) := checked (by decide +kernel)
private theorem s15671x1_2 : Sum (candidate 15671) 193 139 495 := checked (by decide +kernel)
private theorem s15671x0_2 : Sum (candidate 15671) 1 331 (-2090) := join (a:=1) (n:=192) (m:=139) (z:=(-2585)) (w:=495) s15671x0_1 s15671x1_2
private theorem p15671x0_1 : Sum (page 15671) 0 32 58782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15671x1_2 : Sum (page 15671) 32 32 (-47310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15671x2_3 : Sum (page 15671) 64 32 (-60462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15671x1_3 : Sum (page 15671) 32 64 (-107772) := join (a:=32) (n:=32) (m:=32) (z:=(-47310)) (w:=(-60462)) p15671x1_2 p15671x2_3
private theorem p15671x0_3 : Sum (page 15671) 0 96 (-48990) := join (a:=0) (n:=32) (m:=64) (z:=58782) (w:=(-107772)) p15671x0_1 p15671x1_3
private theorem p15671x3_4 : Sum (page 15671) 96 32 42989 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15671x4_5 : Sum (page 15671) 128 32 6373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15671x5_6 : Sum (page 15671) 160 28 20255 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15671x4_6 : Sum (page 15671) 128 60 26628 := join (a:=128) (n:=32) (m:=28) (z:=6373) (w:=20255) p15671x4_5 p15671x5_6
private theorem p15671x3_6 : Sum (page 15671) 96 92 69617 := join (a:=96) (n:=32) (m:=60) (z:=42989) (w:=26628) p15671x3_4 p15671x4_6
private theorem p15671x0_6 : Sum (page 15671) 0 188 20627 := join (a:=0) (n:=96) (m:=92) (z:=(-48990)) (w:=69617) p15671x0_3 p15671x3_6
private theorem r15671 : Mixed 15671 15672 := rect_one (certify (K:=331) (blocks:=188) (s:=(-2090)) (t:=20627) (by decide +kernel) s15671x0_2 p15671x0_6 (by decide +kernel))
private theorem g15671 : Mixed 15672 15679 := from_sparse (skip_interval (n:=7) (w:=0x87a04018080e08) (by decide +kernel))
private theorem s15679x0_1 : Sum (candidate 15679) 1 192 (-2460) := checked (by decide +kernel)
private theorem s15679x1_2 : Sum (candidate 15679) 193 139 624 := checked (by decide +kernel)
private theorem s15679x0_2 : Sum (candidate 15679) 1 331 (-1836) := join (a:=1) (n:=192) (m:=139) (z:=(-2460)) (w:=624) s15679x0_1 s15679x1_2
private theorem p15679x0_1 : Sum (page 15679) 0 32 58694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15679x1_2 : Sum (page 15679) 32 32 (-47303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15679x2_3 : Sum (page 15679) 64 32 (-60416) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15679x1_3 : Sum (page 15679) 32 64 (-107719) := join (a:=32) (n:=32) (m:=32) (z:=(-47303)) (w:=(-60416)) p15679x1_2 p15679x2_3
private theorem p15679x0_3 : Sum (page 15679) 0 96 (-49025) := join (a:=0) (n:=32) (m:=64) (z:=58694) (w:=(-107719)) p15679x0_1 p15679x1_3
private theorem p15679x3_4 : Sum (page 15679) 96 32 42805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15679x4_5 : Sum (page 15679) 128 32 6393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15679x5_6 : Sum (page 15679) 160 28 20200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15679x4_6 : Sum (page 15679) 128 60 26593 := join (a:=128) (n:=32) (m:=28) (z:=6393) (w:=20200) p15679x4_5 p15679x5_6
private theorem p15679x3_6 : Sum (page 15679) 96 92 69398 := join (a:=96) (n:=32) (m:=60) (z:=42805) (w:=26593) p15679x3_4 p15679x4_6
private theorem p15679x0_6 : Sum (page 15679) 0 188 20373 := join (a:=0) (n:=96) (m:=92) (z:=(-49025)) (w:=69398) p15679x0_3 p15679x3_6
private theorem r15679 : Mixed 15679 15680 := rect_one (certify (K:=331) (blocks:=188) (s:=(-1836)) (t:=20373) (by decide +kernel) s15679x0_2 p15679x0_6 (by decide +kernel))
private theorem g15679 : Mixed 15680 15683 := from_sparse (skip_interval (n:=3) (w:=0x80640) (by decide +kernel))
private theorem s15683x0_1 : Sum (candidate 15683) 1 192 (-2477) := checked (by decide +kernel)
private theorem s15683x1_2 : Sum (candidate 15683) 193 139 671 := checked (by decide +kernel)
private theorem s15683x0_2 : Sum (candidate 15683) 1 331 (-1806) := join (a:=1) (n:=192) (m:=139) (z:=(-2477)) (w:=671) s15683x0_1 s15683x1_2
private theorem p15683x0_1 : Sum (page 15683) 0 32 58787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15683x1_2 : Sum (page 15683) 32 32 (-47349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15683x2_3 : Sum (page 15683) 64 32 (-60431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15683x1_3 : Sum (page 15683) 32 64 (-107780) := join (a:=32) (n:=32) (m:=32) (z:=(-47349)) (w:=(-60431)) p15683x1_2 p15683x2_3
private theorem p15683x0_3 : Sum (page 15683) 0 96 (-48993) := join (a:=0) (n:=32) (m:=64) (z:=58787) (w:=(-107780)) p15683x0_1 p15683x1_3
private theorem p15683x3_4 : Sum (page 15683) 96 32 42831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15683x4_5 : Sum (page 15683) 128 32 6345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15683x5_6 : Sum (page 15683) 160 28 20160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15683x4_6 : Sum (page 15683) 128 60 26505 := join (a:=128) (n:=32) (m:=28) (z:=6345) (w:=20160) p15683x4_5 p15683x5_6
private theorem p15683x3_6 : Sum (page 15683) 96 92 69336 := join (a:=96) (n:=32) (m:=60) (z:=42831) (w:=26505) p15683x3_4 p15683x4_6
private theorem p15683x0_6 : Sum (page 15683) 0 188 20343 := join (a:=0) (n:=96) (m:=92) (z:=(-48993)) (w:=69336) p15683x0_3 p15683x3_6
private theorem r15683 : Mixed 15683 15684 := rect_one (certify (K:=331) (blocks:=188) (s:=(-1806)) (t:=20343) (by decide +kernel) s15683x0_2 p15683x0_6 (by decide +kernel))
private theorem g15683 : Mixed 15684 15727 := from_sparse (skip_interval (n:=43) (w:=0x83204048089e08058080604028082620018082e04388081208148080e04018081610028080604068083a080d8080a04) (by decide +kernel))
private theorem s15727x0_1 : Sum (candidate 15727) 1 192 (-2530) := checked (by decide +kernel)
private theorem s15727x1_2 : Sum (candidate 15727) 193 140 797 := checked (by decide +kernel)
private theorem s15727x0_2 : Sum (candidate 15727) 1 332 (-1733) := join (a:=1) (n:=192) (m:=140) (z:=(-2530)) (w:=797) s15727x0_1 s15727x1_2
private theorem p15727x0_1 : Sum (page 15727) 0 32 58533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15727x1_2 : Sum (page 15727) 32 32 (-47167) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15727x2_3 : Sum (page 15727) 64 32 (-60204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15727x1_3 : Sum (page 15727) 32 64 (-107371) := join (a:=32) (n:=32) (m:=32) (z:=(-47167)) (w:=(-60204)) p15727x1_2 p15727x2_3
private theorem p15727x0_3 : Sum (page 15727) 0 96 (-48838) := join (a:=0) (n:=32) (m:=64) (z:=58533) (w:=(-107371)) p15727x0_1 p15727x1_3
private theorem p15727x3_4 : Sum (page 15727) 96 32 42762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15727x4_5 : Sum (page 15727) 128 32 6364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15727x5_6 : Sum (page 15727) 160 27 28006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15727x4_6 : Sum (page 15727) 128 59 34370 := join (a:=128) (n:=32) (m:=27) (z:=6364) (w:=28006) p15727x4_5 p15727x5_6
private theorem p15727x3_6 : Sum (page 15727) 96 91 77132 := join (a:=96) (n:=32) (m:=59) (z:=42762) (w:=34370) p15727x3_4 p15727x4_6
private theorem p15727x0_6 : Sum (page 15727) 0 187 28294 := join (a:=0) (n:=96) (m:=91) (z:=(-48838)) (w:=77132) p15727x0_3 p15727x3_6
private theorem r15727 : Mixed 15727 15728 := rect_one (certify (K:=332) (blocks:=187) (s:=(-1733)) (t:=28294) (by decide +kernel) s15727x0_2 p15727x0_6 (by decide +kernel))
private theorem g15727 : Mixed 15728 15731 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s15731x0_1 : Sum (candidate 15731) 1 192 (-2366) := checked (by decide +kernel)
private theorem s15731x1_2 : Sum (candidate 15731) 193 139 739 := checked (by decide +kernel)
private theorem s15731x0_2 : Sum (candidate 15731) 1 331 (-1627) := join (a:=1) (n:=192) (m:=139) (z:=(-2366)) (w:=739) s15731x0_1 s15731x1_2
private theorem p15731x0_1 : Sum (page 15731) 0 32 58563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15731x1_2 : Sum (page 15731) 32 32 (-47205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15731x2_3 : Sum (page 15731) 64 32 (-60305) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15731x1_3 : Sum (page 15731) 32 64 (-107510) := join (a:=32) (n:=32) (m:=32) (z:=(-47205)) (w:=(-60305)) p15731x1_2 p15731x2_3
private theorem p15731x0_3 : Sum (page 15731) 0 96 (-48947) := join (a:=0) (n:=32) (m:=64) (z:=58563) (w:=(-107510)) p15731x0_1 p15731x1_3
private theorem p15731x3_4 : Sum (page 15731) 96 32 42730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15731x4_5 : Sum (page 15731) 128 32 6359 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15731x5_6 : Sum (page 15731) 160 27 27966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15731x4_6 : Sum (page 15731) 128 59 34325 := join (a:=128) (n:=32) (m:=27) (z:=6359) (w:=27966) p15731x4_5 p15731x5_6
private theorem p15731x3_6 : Sum (page 15731) 96 91 77055 := join (a:=96) (n:=32) (m:=59) (z:=42730) (w:=34325) p15731x3_4 p15731x4_6
private theorem p15731x0_6 : Sum (page 15731) 0 187 28108 := join (a:=0) (n:=96) (m:=91) (z:=(-48947)) (w:=77055) p15731x0_3 p15731x3_6
private theorem r15731 : Mixed 15731 15732 := rect_one (certify (K:=331) (blocks:=187) (s:=(-1627)) (t:=28108) (by decide +kernel) s15731x0_2 p15731x0_6 (by decide +kernel))
private theorem g15731 : Mixed 15732 15733 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s15733x0_1 : Sum (candidate 15733) 1 192 (-2383) := checked (by decide +kernel)
private theorem s15733x1_2 : Sum (candidate 15733) 193 139 795 := checked (by decide +kernel)
private theorem s15733x0_2 : Sum (candidate 15733) 1 331 (-1588) := join (a:=1) (n:=192) (m:=139) (z:=(-2383)) (w:=795) s15733x0_1 s15733x1_2
private theorem p15733x0_1 : Sum (page 15733) 0 32 58510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15733x1_2 : Sum (page 15733) 32 32 (-47200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15733x2_3 : Sum (page 15733) 64 32 (-60286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15733x1_3 : Sum (page 15733) 32 64 (-107486) := join (a:=32) (n:=32) (m:=32) (z:=(-47200)) (w:=(-60286)) p15733x1_2 p15733x2_3
private theorem p15733x0_3 : Sum (page 15733) 0 96 (-48976) := join (a:=0) (n:=32) (m:=64) (z:=58510) (w:=(-107486)) p15733x0_1 p15733x1_3
private theorem p15733x3_4 : Sum (page 15733) 96 32 42707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15733x4_5 : Sum (page 15733) 128 32 6351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15733x5_6 : Sum (page 15733) 160 27 27987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15733x4_6 : Sum (page 15733) 128 59 34338 := join (a:=128) (n:=32) (m:=27) (z:=6351) (w:=27987) p15733x4_5 p15733x5_6
private theorem p15733x3_6 : Sum (page 15733) 96 91 77045 := join (a:=96) (n:=32) (m:=59) (z:=42707) (w:=34338) p15733x3_4 p15733x4_6
private theorem p15733x0_6 : Sum (page 15733) 0 187 28069 := join (a:=0) (n:=96) (m:=91) (z:=(-48976)) (w:=77045) p15733x0_3 p15733x3_6
private theorem r15733 : Mixed 15733 15734 := rect_one (certify (K:=331) (blocks:=187) (s:=(-1588)) (t:=28069) (by decide +kernel) s15733x0_2 p15733x0_6 (by decide +kernel))
private theorem g15733 : Mixed 15734 15737 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s15737x0_1 : Sum (candidate 15737) 1 192 (-2446) := checked (by decide +kernel)
private theorem s15737x1_2 : Sum (candidate 15737) 193 139 808 := checked (by decide +kernel)
private theorem s15737x0_2 : Sum (candidate 15737) 1 331 (-1638) := join (a:=1) (n:=192) (m:=139) (z:=(-2446)) (w:=808) s15737x0_1 s15737x1_2
private theorem p15737x0_1 : Sum (page 15737) 0 32 58492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15737x1_2 : Sum (page 15737) 32 32 (-47125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15737x2_3 : Sum (page 15737) 64 32 (-60259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15737x1_3 : Sum (page 15737) 32 64 (-107384) := join (a:=32) (n:=32) (m:=32) (z:=(-47125)) (w:=(-60259)) p15737x1_2 p15737x2_3
private theorem p15737x0_3 : Sum (page 15737) 0 96 (-48892) := join (a:=0) (n:=32) (m:=64) (z:=58492) (w:=(-107384)) p15737x0_1 p15737x1_3
private theorem p15737x3_4 : Sum (page 15737) 96 32 42767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15737x4_5 : Sum (page 15737) 128 32 6302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15737x5_6 : Sum (page 15737) 160 27 27942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15737x4_6 : Sum (page 15737) 128 59 34244 := join (a:=128) (n:=32) (m:=27) (z:=6302) (w:=27942) p15737x4_5 p15737x5_6
private theorem p15737x3_6 : Sum (page 15737) 96 91 77011 := join (a:=96) (n:=32) (m:=59) (z:=42767) (w:=34244) p15737x3_4 p15737x4_6
private theorem p15737x0_6 : Sum (page 15737) 0 187 28119 := join (a:=0) (n:=96) (m:=91) (z:=(-48892)) (w:=77011) p15737x0_3 p15737x3_6
private theorem r15737 : Mixed 15737 15738 := rect_one (certify (K:=331) (blocks:=187) (s:=(-1638)) (t:=28119) (by decide +kernel) s15737x0_2 p15737x0_6 (by decide +kernel))
private theorem g15737 : Mixed 15738 15739 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s15739x0_1 : Sum (candidate 15739) 1 192 (-2543) := checked (by decide +kernel)
private theorem s15739x1_2 : Sum (candidate 15739) 193 139 846 := checked (by decide +kernel)
private theorem s15739x0_2 : Sum (candidate 15739) 1 331 (-1697) := join (a:=1) (n:=192) (m:=139) (z:=(-2543)) (w:=846) s15739x0_1 s15739x1_2
private theorem p15739x0_1 : Sum (page 15739) 0 32 58521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15739x1_2 : Sum (page 15739) 32 32 (-47141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15739x2_3 : Sum (page 15739) 64 32 (-60150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15739x1_3 : Sum (page 15739) 32 64 (-107291) := join (a:=32) (n:=32) (m:=32) (z:=(-47141)) (w:=(-60150)) p15739x1_2 p15739x2_3
private theorem p15739x0_3 : Sum (page 15739) 0 96 (-48770) := join (a:=0) (n:=32) (m:=64) (z:=58521) (w:=(-107291)) p15739x0_1 p15739x1_3
private theorem p15739x3_4 : Sum (page 15739) 96 32 42738 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15739x4_5 : Sum (page 15739) 128 32 6287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15739x5_6 : Sum (page 15739) 160 27 27923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15739x4_6 : Sum (page 15739) 128 59 34210 := join (a:=128) (n:=32) (m:=27) (z:=6287) (w:=27923) p15739x4_5 p15739x5_6
private theorem p15739x3_6 : Sum (page 15739) 96 91 76948 := join (a:=96) (n:=32) (m:=59) (z:=42738) (w:=34210) p15739x3_4 p15739x4_6
private theorem p15739x0_6 : Sum (page 15739) 0 187 28178 := join (a:=0) (n:=96) (m:=91) (z:=(-48770)) (w:=76948) p15739x0_3 p15739x3_6
private theorem r15739 : Mixed 15739 15740 := rect_one (certify (K:=331) (blocks:=187) (s:=(-1697)) (t:=28178) (by decide +kernel) s15739x0_2 p15739x0_6 (by decide +kernel))
private theorem g15739 : Mixed 15740 15749 := from_sparse (skip_interval (n:=9) (w:=0x4018080a7b038083604) (by decide +kernel))
private theorem s15749x0_1 : Sum (candidate 15749) 1 192 (-2699) := checked (by decide +kernel)
private theorem s15749x1_2 : Sum (candidate 15749) 193 139 856 := checked (by decide +kernel)
private theorem s15749x0_2 : Sum (candidate 15749) 1 331 (-1843) := join (a:=1) (n:=192) (m:=139) (z:=(-2699)) (w:=856) s15749x0_1 s15749x1_2
private theorem p15749x0_1 : Sum (page 15749) 0 32 58494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15749x1_2 : Sum (page 15749) 32 32 (-47104) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15749x2_3 : Sum (page 15749) 64 32 (-60189) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15749x1_3 : Sum (page 15749) 32 64 (-107293) := join (a:=32) (n:=32) (m:=32) (z:=(-47104)) (w:=(-60189)) p15749x1_2 p15749x2_3
private theorem p15749x0_3 : Sum (page 15749) 0 96 (-48799) := join (a:=0) (n:=32) (m:=64) (z:=58494) (w:=(-107293)) p15749x0_1 p15749x1_3
private theorem p15749x3_4 : Sum (page 15749) 96 32 42734 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15749x4_5 : Sum (page 15749) 128 32 6363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15749x5_6 : Sum (page 15749) 160 27 28026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15749x4_6 : Sum (page 15749) 128 59 34389 := join (a:=128) (n:=32) (m:=27) (z:=6363) (w:=28026) p15749x4_5 p15749x5_6
private theorem p15749x3_6 : Sum (page 15749) 96 91 77123 := join (a:=96) (n:=32) (m:=59) (z:=42734) (w:=34389) p15749x3_4 p15749x4_6
private theorem p15749x0_6 : Sum (page 15749) 0 187 28324 := join (a:=0) (n:=96) (m:=91) (z:=(-48799)) (w:=77123) p15749x0_3 p15749x3_6
private theorem r15749 : Mixed 15749 15750 := rect_one (certify (K:=331) (blocks:=187) (s:=(-1843)) (t:=28324) (by decide +kernel) s15749x0_2 p15749x0_6 (by decide +kernel))
private theorem g15749 : Mixed 15750 15761 := from_sparse (skip_interval (n:=11) (w:=0x401202038100a02018202602) (by decide +kernel))
private theorem s15761x0_1 : Sum (candidate 15761) 1 192 (-2820) := checked (by decide +kernel)
private theorem s15761x1_2 : Sum (candidate 15761) 193 139 1024 := checked (by decide +kernel)
private theorem s15761x0_2 : Sum (candidate 15761) 1 331 (-1796) := join (a:=1) (n:=192) (m:=139) (z:=(-2820)) (w:=1024) s15761x0_1 s15761x1_2
private theorem p15761x0_1 : Sum (page 15761) 0 32 58388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15761x1_2 : Sum (page 15761) 32 32 (-47035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15761x2_3 : Sum (page 15761) 64 32 (-60126) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15761x1_3 : Sum (page 15761) 32 64 (-107161) := join (a:=32) (n:=32) (m:=32) (z:=(-47035)) (w:=(-60126)) p15761x1_2 p15761x2_3
private theorem p15761x0_3 : Sum (page 15761) 0 96 (-48773) := join (a:=0) (n:=32) (m:=64) (z:=58388) (w:=(-107161)) p15761x0_1 p15761x1_3
private theorem p15761x3_4 : Sum (page 15761) 96 32 42644 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15761x4_5 : Sum (page 15761) 128 32 6342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15761x5_6 : Sum (page 15761) 160 27 28064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15761x4_6 : Sum (page 15761) 128 59 34406 := join (a:=128) (n:=32) (m:=27) (z:=6342) (w:=28064) p15761x4_5 p15761x5_6
private theorem p15761x3_6 : Sum (page 15761) 96 91 77050 := join (a:=96) (n:=32) (m:=59) (z:=42644) (w:=34406) p15761x3_4 p15761x4_6
private theorem p15761x0_6 : Sum (page 15761) 0 187 28277 := join (a:=0) (n:=96) (m:=91) (z:=(-48773)) (w:=77050) p15761x0_3 p15761x3_6
private theorem r15761 : Mixed 15761 15762 := rect_one (certify (K:=331) (blocks:=187) (s:=(-1796)) (t:=28277) (by decide +kernel) s15761x0_2 p15761x0_6 (by decide +kernel))
private theorem g15761 : Mixed 15762 15767 := from_sparse (skip_interval (n:=5) (w:=0x2018101602) (by decide +kernel))
private theorem s15767x0_1 : Sum (candidate 15767) 1 192 (-2647) := checked (by decide +kernel)
private theorem s15767x1_2 : Sum (candidate 15767) 193 139 891 := checked (by decide +kernel)
private theorem s15767x0_2 : Sum (candidate 15767) 1 331 (-1756) := join (a:=1) (n:=192) (m:=139) (z:=(-2647)) (w:=891) s15767x0_1 s15767x1_2
private theorem p15767x0_1 : Sum (page 15767) 0 32 58396 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15767x1_2 : Sum (page 15767) 32 32 (-47085) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15767x2_3 : Sum (page 15767) 64 32 (-60125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15767x1_3 : Sum (page 15767) 32 64 (-107210) := join (a:=32) (n:=32) (m:=32) (z:=(-47085)) (w:=(-60125)) p15767x1_2 p15767x2_3
private theorem p15767x0_3 : Sum (page 15767) 0 96 (-48814) := join (a:=0) (n:=32) (m:=64) (z:=58396) (w:=(-107210)) p15767x0_1 p15767x1_3
private theorem p15767x3_4 : Sum (page 15767) 96 32 42686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15767x4_5 : Sum (page 15767) 128 32 6370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15767x5_6 : Sum (page 15767) 160 27 27995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15767x4_6 : Sum (page 15767) 128 59 34365 := join (a:=128) (n:=32) (m:=27) (z:=6370) (w:=27995) p15767x4_5 p15767x5_6
private theorem p15767x3_6 : Sum (page 15767) 96 91 77051 := join (a:=96) (n:=32) (m:=59) (z:=42686) (w:=34365) p15767x3_4 p15767x4_6
private theorem p15767x0_6 : Sum (page 15767) 0 187 28237 := join (a:=0) (n:=96) (m:=91) (z:=(-48814)) (w:=77051) p15767x0_3 p15767x3_6
private theorem r15767 : Mixed 15767 15768 := rect_one (certify (K:=331) (blocks:=187) (s:=(-1756)) (t:=28237) (by decide +kernel) s15767x0_2 p15767x0_6 (by decide +kernel))
private theorem g15767 : Mixed 15768 15773 := from_sparse (skip_interval (n:=5) (w:=0x4018081a08) (by decide +kernel))
private theorem s15773x0_1 : Sum (candidate 15773) 1 192 (-2544) := checked (by decide +kernel)
private theorem s15773x1_2 : Sum (candidate 15773) 193 139 945 := checked (by decide +kernel)
private theorem s15773x0_2 : Sum (candidate 15773) 1 331 (-1599) := join (a:=1) (n:=192) (m:=139) (z:=(-2544)) (w:=945) s15773x0_1 s15773x1_2
private theorem p15773x0_1 : Sum (page 15773) 0 32 58392 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15773x1_2 : Sum (page 15773) 32 32 (-47038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15773x2_3 : Sum (page 15773) 64 32 (-60087) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15773x1_3 : Sum (page 15773) 32 64 (-107125) := join (a:=32) (n:=32) (m:=32) (z:=(-47038)) (w:=(-60087)) p15773x1_2 p15773x2_3
private theorem p15773x0_3 : Sum (page 15773) 0 96 (-48733) := join (a:=0) (n:=32) (m:=64) (z:=58392) (w:=(-107125)) p15773x0_1 p15773x1_3
private theorem p15773x3_4 : Sum (page 15773) 96 32 42604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15773x4_5 : Sum (page 15773) 128 32 6298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15773x5_6 : Sum (page 15773) 160 27 27911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15773x4_6 : Sum (page 15773) 128 59 34209 := join (a:=128) (n:=32) (m:=27) (z:=6298) (w:=27911) p15773x4_5 p15773x5_6
private theorem p15773x3_6 : Sum (page 15773) 96 91 76813 := join (a:=96) (n:=32) (m:=59) (z:=42604) (w:=34209) p15773x3_4 p15773x4_6
private theorem p15773x0_6 : Sum (page 15773) 0 187 28080 := join (a:=0) (n:=96) (m:=91) (z:=(-48733)) (w:=76813) p15773x0_3 p15773x3_6
private theorem r15773 : Mixed 15773 15774 := rect_one (certify (K:=331) (blocks:=187) (s:=(-1599)) (t:=28080) (by decide +kernel) s15773x0_2 p15773x0_6 (by decide +kernel))
private theorem g15773 : Mixed 15774 15787 := from_sparse (skip_interval (n:=13) (w:=0x2028200602158103e02048803202) (by decide +kernel))
private theorem s15787x0_1 : Sum (candidate 15787) 1 192 (-2450) := checked (by decide +kernel)
private theorem s15787x1_2 : Sum (candidate 15787) 193 138 858 := checked (by decide +kernel)
private theorem s15787x0_2 : Sum (candidate 15787) 1 330 (-1592) := join (a:=1) (n:=192) (m:=138) (z:=(-2450)) (w:=858) s15787x0_1 s15787x1_2
private theorem p15787x0_1 : Sum (page 15787) 0 32 58323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15787x1_2 : Sum (page 15787) 32 32 (-47124) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15787x2_3 : Sum (page 15787) 64 32 (-60013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15787x1_3 : Sum (page 15787) 32 64 (-107137) := join (a:=32) (n:=32) (m:=32) (z:=(-47124)) (w:=(-60013)) p15787x1_2 p15787x2_3
private theorem p15787x0_3 : Sum (page 15787) 0 96 (-48814) := join (a:=0) (n:=32) (m:=64) (z:=58323) (w:=(-107137)) p15787x0_1 p15787x1_3
private theorem p15787x3_4 : Sum (page 15787) 96 32 42595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15787x4_5 : Sum (page 15787) 128 32 6344 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15787x5_6 : Sum (page 15787) 160 27 27868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15787x4_6 : Sum (page 15787) 128 59 34212 := join (a:=128) (n:=32) (m:=27) (z:=6344) (w:=27868) p15787x4_5 p15787x5_6
private theorem p15787x3_6 : Sum (page 15787) 96 91 76807 := join (a:=96) (n:=32) (m:=59) (z:=42595) (w:=34212) p15787x3_4 p15787x4_6
private theorem p15787x0_6 : Sum (page 15787) 0 187 27993 := join (a:=0) (n:=96) (m:=91) (z:=(-48814)) (w:=76807) p15787x0_3 p15787x3_6
private theorem r15787 : Mixed 15787 15788 := rect_one (certify (K:=330) (blocks:=187) (s:=(-1592)) (t:=27993) (by decide +kernel) s15787x0_2 p15787x0_6 (by decide +kernel))
private theorem g15787 : Mixed 15788 15791 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s15791x0_1 : Sum (candidate 15791) 1 192 (-2498) := checked (by decide +kernel)
private theorem s15791x1_2 : Sum (candidate 15791) 193 138 733 := checked (by decide +kernel)
private theorem s15791x0_2 : Sum (candidate 15791) 1 330 (-1765) := join (a:=1) (n:=192) (m:=138) (z:=(-2498)) (w:=733) s15791x0_1 s15791x1_2
private theorem p15791x0_1 : Sum (page 15791) 0 32 58297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15791x1_2 : Sum (page 15791) 32 32 (-46961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15791x2_3 : Sum (page 15791) 64 32 (-59959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15791x1_3 : Sum (page 15791) 32 64 (-106920) := join (a:=32) (n:=32) (m:=32) (z:=(-46961)) (w:=(-59959)) p15791x1_2 p15791x2_3
private theorem p15791x0_3 : Sum (page 15791) 0 96 (-48623) := join (a:=0) (n:=32) (m:=64) (z:=58297) (w:=(-106920)) p15791x0_1 p15791x1_3
private theorem p15791x3_4 : Sum (page 15791) 96 32 42584 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15791x4_5 : Sum (page 15791) 128 32 6299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15791x5_6 : Sum (page 15791) 160 27 27906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15791x4_6 : Sum (page 15791) 128 59 34205 := join (a:=128) (n:=32) (m:=27) (z:=6299) (w:=27906) p15791x4_5 p15791x5_6
private theorem p15791x3_6 : Sum (page 15791) 96 91 76789 := join (a:=96) (n:=32) (m:=59) (z:=42584) (w:=34205) p15791x3_4 p15791x4_6
private theorem p15791x0_6 : Sum (page 15791) 0 187 28166 := join (a:=0) (n:=96) (m:=91) (z:=(-48623)) (w:=76789) p15791x0_3 p15791x3_6
private theorem r15791 : Mixed 15791 15792 := rect_one (certify (K:=330) (blocks:=187) (s:=(-1765)) (t:=28166) (by decide +kernel) s15791x0_2 p15791x0_6 (by decide +kernel))
private theorem g15791 : Mixed 15792 15797 := from_sparse (skip_interval (n:=5) (w:=0x4208082210) (by decide +kernel))
private theorem s15797x0_1 : Sum (candidate 15797) 1 192 (-2562) := checked (by decide +kernel)
private theorem s15797x1_2 : Sum (candidate 15797) 193 138 775 := checked (by decide +kernel)
private theorem s15797x0_2 : Sum (candidate 15797) 1 330 (-1787) := join (a:=1) (n:=192) (m:=138) (z:=(-2562)) (w:=775) s15797x0_1 s15797x1_2
private theorem p15797x0_1 : Sum (page 15797) 0 32 58285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15797x1_2 : Sum (page 15797) 32 32 (-46961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15797x2_3 : Sum (page 15797) 64 32 (-59954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15797x1_3 : Sum (page 15797) 32 64 (-106915) := join (a:=32) (n:=32) (m:=32) (z:=(-46961)) (w:=(-59954)) p15797x1_2 p15797x2_3
private theorem p15797x0_3 : Sum (page 15797) 0 96 (-48630) := join (a:=0) (n:=32) (m:=64) (z:=58285) (w:=(-106915)) p15797x0_1 p15797x1_3
private theorem p15797x3_4 : Sum (page 15797) 96 32 42578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15797x4_5 : Sum (page 15797) 128 32 6323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15797x5_6 : Sum (page 15797) 160 27 27917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15797x4_6 : Sum (page 15797) 128 59 34240 := join (a:=128) (n:=32) (m:=27) (z:=6323) (w:=27917) p15797x4_5 p15797x5_6
private theorem p15797x3_6 : Sum (page 15797) 96 91 76818 := join (a:=96) (n:=32) (m:=59) (z:=42578) (w:=34240) p15797x3_4 p15797x4_6
private theorem p15797x0_6 : Sum (page 15797) 0 187 28188 := join (a:=0) (n:=96) (m:=91) (z:=(-48630)) (w:=76818) p15797x0_3 p15797x3_6
private theorem r15797 : Mixed 15797 15798 := rect_one (certify (K:=330) (blocks:=187) (s:=(-1787)) (t:=28188) (by decide +kernel) s15797x0_2 p15797x0_6 (by decide +kernel))
private theorem g15797 : Mixed 15798 15803 := from_sparse (skip_interval (n:=5) (w:=0x2018200e02) (by decide +kernel))
private theorem s15803x0_1 : Sum (candidate 15803) 1 192 (-2633) := checked (by decide +kernel)
private theorem s15803x1_2 : Sum (candidate 15803) 193 138 936 := checked (by decide +kernel)
private theorem s15803x0_2 : Sum (candidate 15803) 1 330 (-1697) := join (a:=1) (n:=192) (m:=138) (z:=(-2633)) (w:=936) s15803x0_1 s15803x1_2
private theorem p15803x0_1 : Sum (page 15803) 0 32 58257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15803x1_2 : Sum (page 15803) 32 32 (-46957) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15803x2_3 : Sum (page 15803) 64 32 (-60054) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15803x1_3 : Sum (page 15803) 32 64 (-107011) := join (a:=32) (n:=32) (m:=32) (z:=(-46957)) (w:=(-60054)) p15803x1_2 p15803x2_3
private theorem p15803x0_3 : Sum (page 15803) 0 96 (-48754) := join (a:=0) (n:=32) (m:=64) (z:=58257) (w:=(-107011)) p15803x0_1 p15803x1_3
private theorem p15803x3_4 : Sum (page 15803) 96 32 42570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15803x4_5 : Sum (page 15803) 128 32 6289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15803x5_6 : Sum (page 15803) 160 27 27993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15803x4_6 : Sum (page 15803) 128 59 34282 := join (a:=128) (n:=32) (m:=27) (z:=6289) (w:=27993) p15803x4_5 p15803x5_6
private theorem p15803x3_6 : Sum (page 15803) 96 91 76852 := join (a:=96) (n:=32) (m:=59) (z:=42570) (w:=34282) p15803x3_4 p15803x4_6
private theorem p15803x0_6 : Sum (page 15803) 0 187 28098 := join (a:=0) (n:=96) (m:=91) (z:=(-48754)) (w:=76852) p15803x0_3 p15803x3_6
private theorem r15803 : Mixed 15803 15804 := rect_one (certify (K:=330) (blocks:=187) (s:=(-1697)) (t:=28098) (by decide +kernel) s15803x0_2 p15803x0_6 (by decide +kernel))
private theorem g15803 : Mixed 15804 15809 := from_sparse (skip_interval (n:=5) (w:=0x40018080a04) (by decide +kernel))
private theorem s15809x0_1 : Sum (candidate 15809) 1 192 (-2766) := checked (by decide +kernel)
private theorem s15809x1_2 : Sum (candidate 15809) 193 138 1058 := checked (by decide +kernel)
private theorem s15809x0_2 : Sum (candidate 15809) 1 330 (-1708) := join (a:=1) (n:=192) (m:=138) (z:=(-2766)) (w:=1058) s15809x0_1 s15809x1_2
private theorem p15809x0_1 : Sum (page 15809) 0 32 58253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15809x1_2 : Sum (page 15809) 32 32 (-46936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15809x2_3 : Sum (page 15809) 64 32 (-59924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15809x1_3 : Sum (page 15809) 32 64 (-106860) := join (a:=32) (n:=32) (m:=32) (z:=(-46936)) (w:=(-59924)) p15809x1_2 p15809x2_3
private theorem p15809x0_3 : Sum (page 15809) 0 96 (-48607) := join (a:=0) (n:=32) (m:=64) (z:=58253) (w:=(-106860)) p15809x0_1 p15809x1_3
private theorem p15809x3_4 : Sum (page 15809) 96 32 42470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15809x4_5 : Sum (page 15809) 128 32 6310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15809x5_6 : Sum (page 15809) 160 27 27936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15809x4_6 : Sum (page 15809) 128 59 34246 := join (a:=128) (n:=32) (m:=27) (z:=6310) (w:=27936) p15809x4_5 p15809x5_6
private theorem p15809x3_6 : Sum (page 15809) 96 91 76716 := join (a:=96) (n:=32) (m:=59) (z:=42470) (w:=34246) p15809x3_4 p15809x4_6
private theorem p15809x0_6 : Sum (page 15809) 0 187 28109 := join (a:=0) (n:=96) (m:=91) (z:=(-48607)) (w:=76716) p15809x0_3 p15809x3_6
private theorem r15809 : Mixed 15809 15810 := rect_one (certify (K:=330) (blocks:=187) (s:=(-1708)) (t:=28109) (by decide +kernel) s15809x0_2 p15809x0_6 (by decide +kernel))
private theorem g15809 : Mixed 15810 15817 := from_sparse (skip_interval (n:=7) (w:=0x200a0204810c202) (by decide +kernel))
private theorem s15817x0_1 : Sum (candidate 15817) 1 192 (-2648) := checked (by decide +kernel)
private theorem s15817x1_2 : Sum (candidate 15817) 193 138 1013 := checked (by decide +kernel)
private theorem s15817x0_2 : Sum (candidate 15817) 1 330 (-1635) := join (a:=1) (n:=192) (m:=138) (z:=(-2648)) (w:=1013) s15817x0_1 s15817x1_2
private theorem p15817x0_1 : Sum (page 15817) 0 32 58232 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15817x1_2 : Sum (page 15817) 32 32 (-46967) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15817x2_3 : Sum (page 15817) 64 32 (-59918) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15817x1_3 : Sum (page 15817) 32 64 (-106885) := join (a:=32) (n:=32) (m:=32) (z:=(-46967)) (w:=(-59918)) p15817x1_2 p15817x2_3
private theorem p15817x0_3 : Sum (page 15817) 0 96 (-48653) := join (a:=0) (n:=32) (m:=64) (z:=58232) (w:=(-106885)) p15817x0_1 p15817x1_3
private theorem p15817x3_4 : Sum (page 15817) 96 32 42529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15817x4_5 : Sum (page 15817) 128 32 6332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15817x5_6 : Sum (page 15817) 160 27 27828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15817x4_6 : Sum (page 15817) 128 59 34160 := join (a:=128) (n:=32) (m:=27) (z:=6332) (w:=27828) p15817x4_5 p15817x5_6
private theorem p15817x3_6 : Sum (page 15817) 96 91 76689 := join (a:=96) (n:=32) (m:=59) (z:=42529) (w:=34160) p15817x3_4 p15817x4_6
private theorem p15817x0_6 : Sum (page 15817) 0 187 28036 := join (a:=0) (n:=96) (m:=91) (z:=(-48653)) (w:=76689) p15817x0_3 p15817x3_6
private theorem r15817 : Mixed 15817 15818 := rect_one (certify (K:=330) (blocks:=187) (s:=(-1635)) (t:=28036) (by decide +kernel) s15817x0_2 p15817x0_6 (by decide +kernel))
private theorem g15817 : Mixed 15818 15823 := from_sparse (skip_interval (n:=5) (w:=0x2068100602) (by decide +kernel))
private theorem s15823x0_1 : Sum (candidate 15823) 1 192 (-2616) := checked (by decide +kernel)
private theorem s15823x1_2 : Sum (candidate 15823) 193 138 1023 := checked (by decide +kernel)
private theorem s15823x0_2 : Sum (candidate 15823) 1 330 (-1593) := join (a:=1) (n:=192) (m:=138) (z:=(-2616)) (w:=1023) s15823x0_1 s15823x1_2
private theorem p15823x0_1 : Sum (page 15823) 0 32 58220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15823x1_2 : Sum (page 15823) 32 32 (-46900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15823x2_3 : Sum (page 15823) 64 32 (-59958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15823x1_3 : Sum (page 15823) 32 64 (-106858) := join (a:=32) (n:=32) (m:=32) (z:=(-46900)) (w:=(-59958)) p15823x1_2 p15823x2_3
private theorem p15823x0_3 : Sum (page 15823) 0 96 (-48638) := join (a:=0) (n:=32) (m:=64) (z:=58220) (w:=(-106858)) p15823x0_1 p15823x1_3
private theorem p15823x3_4 : Sum (page 15823) 96 32 42513 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15823x4_5 : Sum (page 15823) 128 32 6297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15823x5_6 : Sum (page 15823) 160 27 27822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15823x4_6 : Sum (page 15823) 128 59 34119 := join (a:=128) (n:=32) (m:=27) (z:=6297) (w:=27822) p15823x4_5 p15823x5_6
private theorem p15823x3_6 : Sum (page 15823) 96 91 76632 := join (a:=96) (n:=32) (m:=59) (z:=42513) (w:=34119) p15823x3_4 p15823x4_6
private theorem p15823x0_6 : Sum (page 15823) 0 187 27994 := join (a:=0) (n:=96) (m:=91) (z:=(-48638)) (w:=76632) p15823x0_3 p15823x3_6
private theorem r15823 : Mixed 15823 15824 := rect_one (certify (K:=330) (blocks:=187) (s:=(-1593)) (t:=27994) (by decide +kernel) s15823x0_2 p15823x0_6 (by decide +kernel))
private theorem g15823 : Mixed 15824 15859 := from_sparse (skip_interval (n:=35) (w:=0x8ca1001808a6043c8083608068080a04018080e20178080604028088e08048081604188080610) (by decide +kernel))
private theorem s15859x0_1 : Sum (candidate 15859) 1 192 (-2584) := checked (by decide +kernel)
private theorem s15859x1_2 : Sum (candidate 15859) 193 137 1055 := checked (by decide +kernel)
private theorem s15859x0_2 : Sum (candidate 15859) 1 329 (-1529) := join (a:=1) (n:=192) (m:=137) (z:=(-2584)) (w:=1055) s15859x0_1 s15859x1_2
private theorem p15859x0_1 : Sum (page 15859) 0 32 58099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15859x1_2 : Sum (page 15859) 32 32 (-46836) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15859x2_3 : Sum (page 15859) 64 32 (-59864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15859x1_3 : Sum (page 15859) 32 64 (-106700) := join (a:=32) (n:=32) (m:=32) (z:=(-46836)) (w:=(-59864)) p15859x1_2 p15859x2_3
private theorem p15859x0_3 : Sum (page 15859) 0 96 (-48601) := join (a:=0) (n:=32) (m:=64) (z:=58099) (w:=(-106700)) p15859x0_1 p15859x1_3
private theorem p15859x3_4 : Sum (page 15859) 96 32 42384 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15859x4_5 : Sum (page 15859) 128 32 6265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15859x5_6 : Sum (page 15859) 160 27 27802 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15859x4_6 : Sum (page 15859) 128 59 34067 := join (a:=128) (n:=32) (m:=27) (z:=6265) (w:=27802) p15859x4_5 p15859x5_6
private theorem p15859x3_6 : Sum (page 15859) 96 91 76451 := join (a:=96) (n:=32) (m:=59) (z:=42384) (w:=34067) p15859x3_4 p15859x4_6
private theorem p15859x0_6 : Sum (page 15859) 0 187 27850 := join (a:=0) (n:=96) (m:=91) (z:=(-48601)) (w:=76451) p15859x0_3 p15859x3_6
private theorem r15859 : Mixed 15859 15860 := rect_one (certify (K:=329) (blocks:=187) (s:=(-1529)) (t:=27850) (by decide +kernel) s15859x0_2 p15859x0_6 (by decide +kernel))
private theorem g15859 : Mixed 15860 15877 := from_sparse (skip_interval (n:=17) (w:=0x43e808061f1d8080e04048080a080e8080604) (by decide +kernel))
private theorem s15877x0_1 : Sum (candidate 15877) 1 192 (-2736) := checked (by decide +kernel)
private theorem s15877x1_2 : Sum (candidate 15877) 193 138 1117 := checked (by decide +kernel)
private theorem s15877x0_2 : Sum (candidate 15877) 1 330 (-1619) := join (a:=1) (n:=192) (m:=138) (z:=(-2736)) (w:=1117) s15877x0_1 s15877x1_2
private theorem p15877x0_1 : Sum (page 15877) 0 32 58028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15877x1_2 : Sum (page 15877) 32 32 (-46751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15877x2_3 : Sum (page 15877) 64 32 (-59694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15877x1_3 : Sum (page 15877) 32 64 (-106445) := join (a:=32) (n:=32) (m:=32) (z:=(-46751)) (w:=(-59694)) p15877x1_2 p15877x2_3
private theorem p15877x0_3 : Sum (page 15877) 0 96 (-48417) := join (a:=0) (n:=32) (m:=64) (z:=58028) (w:=(-106445)) p15877x0_1 p15877x1_3
private theorem p15877x3_4 : Sum (page 15877) 96 32 42370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15877x4_5 : Sum (page 15877) 128 32 6298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15877x5_6 : Sum (page 15877) 160 26 17539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15877x4_6 : Sum (page 15877) 128 58 23837 := join (a:=128) (n:=32) (m:=26) (z:=6298) (w:=17539) p15877x4_5 p15877x5_6
private theorem p15877x3_6 : Sum (page 15877) 96 90 66207 := join (a:=96) (n:=32) (m:=58) (z:=42370) (w:=23837) p15877x3_4 p15877x4_6
private theorem p15877x0_6 : Sum (page 15877) 0 186 17790 := join (a:=0) (n:=96) (m:=90) (z:=(-48417)) (w:=66207) p15877x0_3 p15877x3_6
private theorem r15877 : Mixed 15877 15878 := rect_one (certify (K:=330) (blocks:=186) (s:=(-1619)) (t:=17790) (by decide +kernel) s15877x0_2 p15877x0_6 (by decide +kernel))
private theorem g15877 : Mixed 15878 15881 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s15881x0_1 : Sum (candidate 15881) 1 192 (-2787) := checked (by decide +kernel)
private theorem s15881x1_2 : Sum (candidate 15881) 193 138 1173 := checked (by decide +kernel)
private theorem s15881x0_2 : Sum (candidate 15881) 1 330 (-1614) := join (a:=1) (n:=192) (m:=138) (z:=(-2787)) (w:=1173) s15881x0_1 s15881x1_2
private theorem p15881x0_1 : Sum (page 15881) 0 32 57954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15881x1_2 : Sum (page 15881) 32 32 (-46663) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15881x2_3 : Sum (page 15881) 64 32 (-59751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15881x1_3 : Sum (page 15881) 32 64 (-106414) := join (a:=32) (n:=32) (m:=32) (z:=(-46663)) (w:=(-59751)) p15881x1_2 p15881x2_3
private theorem p15881x0_3 : Sum (page 15881) 0 96 (-48460) := join (a:=0) (n:=32) (m:=64) (z:=57954) (w:=(-106414)) p15881x0_1 p15881x1_3
private theorem p15881x3_4 : Sum (page 15881) 96 32 42348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15881x4_5 : Sum (page 15881) 128 32 6286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15881x5_6 : Sum (page 15881) 160 26 17611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15881x4_6 : Sum (page 15881) 128 58 23897 := join (a:=128) (n:=32) (m:=26) (z:=6286) (w:=17611) p15881x4_5 p15881x5_6
private theorem p15881x3_6 : Sum (page 15881) 96 90 66245 := join (a:=96) (n:=32) (m:=58) (z:=42348) (w:=23897) p15881x3_4 p15881x4_6
private theorem p15881x0_6 : Sum (page 15881) 0 186 17785 := join (a:=0) (n:=96) (m:=90) (z:=(-48460)) (w:=66245) p15881x0_3 p15881x3_6
private theorem r15881 : Mixed 15881 15882 := rect_one (certify (K:=330) (blocks:=186) (s:=(-1614)) (t:=17785) (by decide +kernel) s15881x0_2 p15881x0_6 (by decide +kernel))
private theorem g15881 : Mixed 15882 15887 := from_sparse (skip_interval (n:=5) (w:=0x2048100e02) (by decide +kernel))
private theorem s15887x0_1 : Sum (candidate 15887) 1 192 (-2563) := checked (by decide +kernel)
private theorem s15887x1_2 : Sum (candidate 15887) 193 138 967 := checked (by decide +kernel)
private theorem s15887x0_2 : Sum (candidate 15887) 1 330 (-1596) := join (a:=1) (n:=192) (m:=138) (z:=(-2563)) (w:=967) s15887x0_1 s15887x1_2
private theorem p15887x0_1 : Sum (page 15887) 0 32 57957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15887x1_2 : Sum (page 15887) 32 32 (-46783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15887x2_3 : Sum (page 15887) 64 32 (-59615) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15887x1_3 : Sum (page 15887) 32 64 (-106398) := join (a:=32) (n:=32) (m:=32) (z:=(-46783)) (w:=(-59615)) p15887x1_2 p15887x2_3
private theorem p15887x0_3 : Sum (page 15887) 0 96 (-48441) := join (a:=0) (n:=32) (m:=64) (z:=57957) (w:=(-106398)) p15887x0_1 p15887x1_3
private theorem p15887x3_4 : Sum (page 15887) 96 32 42317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15887x4_5 : Sum (page 15887) 128 32 6321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15887x5_6 : Sum (page 15887) 160 26 17570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15887x4_6 : Sum (page 15887) 128 58 23891 := join (a:=128) (n:=32) (m:=26) (z:=6321) (w:=17570) p15887x4_5 p15887x5_6
private theorem p15887x3_6 : Sum (page 15887) 96 90 66208 := join (a:=96) (n:=32) (m:=58) (z:=42317) (w:=23891) p15887x3_4 p15887x4_6
private theorem p15887x0_6 : Sum (page 15887) 0 186 17767 := join (a:=0) (n:=96) (m:=90) (z:=(-48441)) (w:=66208) p15887x0_3 p15887x3_6
private theorem r15887 : Mixed 15887 15888 := rect_one (certify (K:=330) (blocks:=186) (s:=(-1596)) (t:=17767) (by decide +kernel) s15887x0_2 p15887x0_6 (by decide +kernel))
private theorem g15887 : Mixed 15888 15889 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s15889x0_1 : Sum (candidate 15889) 1 192 (-2583) := checked (by decide +kernel)
private theorem s15889x1_2 : Sum (candidate 15889) 193 138 1029 := checked (by decide +kernel)
private theorem s15889x0_2 : Sum (candidate 15889) 1 330 (-1554) := join (a:=1) (n:=192) (m:=138) (z:=(-2583)) (w:=1029) s15889x0_1 s15889x1_2
private theorem p15889x0_1 : Sum (page 15889) 0 32 57954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15889x1_2 : Sum (page 15889) 32 32 (-46740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15889x2_3 : Sum (page 15889) 64 32 (-59638) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15889x1_3 : Sum (page 15889) 32 64 (-106378) := join (a:=32) (n:=32) (m:=32) (z:=(-46740)) (w:=(-59638)) p15889x1_2 p15889x2_3
private theorem p15889x0_3 : Sum (page 15889) 0 96 (-48424) := join (a:=0) (n:=32) (m:=64) (z:=57954) (w:=(-106378)) p15889x0_1 p15889x1_3
private theorem p15889x3_4 : Sum (page 15889) 96 32 42269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15889x4_5 : Sum (page 15889) 128 32 6307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15889x5_6 : Sum (page 15889) 160 26 17573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15889x4_6 : Sum (page 15889) 128 58 23880 := join (a:=128) (n:=32) (m:=26) (z:=6307) (w:=17573) p15889x4_5 p15889x5_6
private theorem p15889x3_6 : Sum (page 15889) 96 90 66149 := join (a:=96) (n:=32) (m:=58) (z:=42269) (w:=23880) p15889x3_4 p15889x4_6
private theorem p15889x0_6 : Sum (page 15889) 0 186 17725 := join (a:=0) (n:=96) (m:=90) (z:=(-48424)) (w:=66149) p15889x0_3 p15889x3_6
private theorem r15889 : Mixed 15889 15890 := rect_one (certify (K:=330) (blocks:=186) (s:=(-1554)) (t:=17725) (by decide +kernel) s15889x0_2 p15889x0_6 (by decide +kernel))
private theorem g15889 : Mixed 15890 15901 := from_sparse (skip_interval (n:=11) (w:=0x101a02018200a020b8100602) (by decide +kernel))
private theorem s15901x0_1 : Sum (candidate 15901) 1 192 (-2553) := checked (by decide +kernel)
private theorem s15901x1_2 : Sum (candidate 15901) 193 138 1063 := checked (by decide +kernel)
private theorem s15901x0_2 : Sum (candidate 15901) 1 330 (-1490) := join (a:=1) (n:=192) (m:=138) (z:=(-2553)) (w:=1063) s15901x0_1 s15901x1_2
private theorem p15901x0_1 : Sum (page 15901) 0 32 57894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15901x1_2 : Sum (page 15901) 32 32 (-46711) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15901x2_3 : Sum (page 15901) 64 32 (-59612) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15901x1_3 : Sum (page 15901) 32 64 (-106323) := join (a:=32) (n:=32) (m:=32) (z:=(-46711)) (w:=(-59612)) p15901x1_2 p15901x2_3
private theorem p15901x0_3 : Sum (page 15901) 0 96 (-48429) := join (a:=0) (n:=32) (m:=64) (z:=57894) (w:=(-106323)) p15901x0_1 p15901x1_3
private theorem p15901x3_4 : Sum (page 15901) 96 32 42306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15901x4_5 : Sum (page 15901) 128 32 6185 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15901x5_6 : Sum (page 15901) 160 26 17599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15901x4_6 : Sum (page 15901) 128 58 23784 := join (a:=128) (n:=32) (m:=26) (z:=6185) (w:=17599) p15901x4_5 p15901x5_6
private theorem p15901x3_6 : Sum (page 15901) 96 90 66090 := join (a:=96) (n:=32) (m:=58) (z:=42306) (w:=23784) p15901x3_4 p15901x4_6
private theorem p15901x0_6 : Sum (page 15901) 0 186 17661 := join (a:=0) (n:=96) (m:=90) (z:=(-48429)) (w:=66090) p15901x0_3 p15901x3_6
private theorem r15901 : Mixed 15901 15902 := rect_one (certify (K:=330) (blocks:=186) (s:=(-1490)) (t:=17661) (by decide +kernel) s15901x0_2 p15901x0_6 (by decide +kernel))
private theorem g15901 : Mixed 15902 15907 := from_sparse (skip_interval (n:=5) (w:=0x2028803602) (by decide +kernel))
private theorem s15907x0_1 : Sum (candidate 15907) 1 192 (-2669) := checked (by decide +kernel)
private theorem s15907x1_2 : Sum (candidate 15907) 193 138 1121 := checked (by decide +kernel)
private theorem s15907x0_2 : Sum (candidate 15907) 1 330 (-1548) := join (a:=1) (n:=192) (m:=138) (z:=(-2669)) (w:=1121) s15907x0_1 s15907x1_2
private theorem p15907x0_1 : Sum (page 15907) 0 32 57919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15907x1_2 : Sum (page 15907) 32 32 (-46656) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15907x2_3 : Sum (page 15907) 64 32 (-59544) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15907x1_3 : Sum (page 15907) 32 64 (-106200) := join (a:=32) (n:=32) (m:=32) (z:=(-46656)) (w:=(-59544)) p15907x1_2 p15907x2_3
private theorem p15907x0_3 : Sum (page 15907) 0 96 (-48281) := join (a:=0) (n:=32) (m:=64) (z:=57919) (w:=(-106200)) p15907x0_1 p15907x1_3
private theorem p15907x3_4 : Sum (page 15907) 96 32 42278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15907x4_5 : Sum (page 15907) 128 32 6219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15907x5_6 : Sum (page 15907) 160 26 17503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15907x4_6 : Sum (page 15907) 128 58 23722 := join (a:=128) (n:=32) (m:=26) (z:=6219) (w:=17503) p15907x4_5 p15907x5_6
private theorem p15907x3_6 : Sum (page 15907) 96 90 66000 := join (a:=96) (n:=32) (m:=58) (z:=42278) (w:=23722) p15907x3_4 p15907x4_6
private theorem p15907x0_6 : Sum (page 15907) 0 186 17719 := join (a:=0) (n:=96) (m:=90) (z:=(-48281)) (w:=66000) p15907x0_3 p15907x3_6
private theorem r15907 : Mixed 15907 15908 := rect_one (certify (K:=330) (blocks:=186) (s:=(-1548)) (t:=17719) (by decide +kernel) s15907x0_2 p15907x0_6 (by decide +kernel))
private theorem g15907 : Mixed 15908 15913 := from_sparse (skip_interval (n:=5) (w:=0x8038080604) (by decide +kernel))
private theorem s15913x0_1 : Sum (candidate 15913) 1 192 (-2640) := checked (by decide +kernel)
private theorem s15913x1_2 : Sum (candidate 15913) 193 137 1147 := checked (by decide +kernel)
private theorem s15913x0_2 : Sum (candidate 15913) 1 329 (-1493) := join (a:=1) (n:=192) (m:=137) (z:=(-2640)) (w:=1147) s15913x0_1 s15913x1_2
private theorem p15913x0_1 : Sum (page 15913) 0 32 57860 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15913x1_2 : Sum (page 15913) 32 32 (-46678) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15913x2_3 : Sum (page 15913) 64 32 (-59596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15913x1_3 : Sum (page 15913) 32 64 (-106274) := join (a:=32) (n:=32) (m:=32) (z:=(-46678)) (w:=(-59596)) p15913x1_2 p15913x2_3
private theorem p15913x0_3 : Sum (page 15913) 0 96 (-48414) := join (a:=0) (n:=32) (m:=64) (z:=57860) (w:=(-106274)) p15913x0_1 p15913x1_3
private theorem p15913x3_4 : Sum (page 15913) 96 32 42251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15913x4_5 : Sum (page 15913) 128 32 6292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15913x5_6 : Sum (page 15913) 160 26 17486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15913x4_6 : Sum (page 15913) 128 58 23778 := join (a:=128) (n:=32) (m:=26) (z:=6292) (w:=17486) p15913x4_5 p15913x5_6
private theorem p15913x3_6 : Sum (page 15913) 96 90 66029 := join (a:=96) (n:=32) (m:=58) (z:=42251) (w:=23778) p15913x3_4 p15913x4_6
private theorem p15913x0_6 : Sum (page 15913) 0 186 17615 := join (a:=0) (n:=96) (m:=90) (z:=(-48414)) (w:=66029) p15913x0_3 p15913x3_6
private theorem r15913 : Mixed 15913 15914 := rect_one (certify (K:=329) (blocks:=186) (s:=(-1493)) (t:=17615) (by decide +kernel) s15913x0_2 p15913x0_6 (by decide +kernel))
private theorem g15913 : Mixed 15914 15919 := from_sparse (skip_interval (n:=5) (w:=0x2058100602) (by decide +kernel))
private theorem s15919x0_1 : Sum (candidate 15919) 1 192 (-2722) := checked (by decide +kernel)
private theorem s15919x1_2 : Sum (candidate 15919) 193 137 1219 := checked (by decide +kernel)
private theorem s15919x0_2 : Sum (candidate 15919) 1 329 (-1503) := join (a:=1) (n:=192) (m:=137) (z:=(-2722)) (w:=1219) s15919x0_1 s15919x1_2
private theorem p15919x0_1 : Sum (page 15919) 0 32 57893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15919x1_2 : Sum (page 15919) 32 32 (-46648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15919x2_3 : Sum (page 15919) 64 32 (-59578) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15919x1_3 : Sum (page 15919) 32 64 (-106226) := join (a:=32) (n:=32) (m:=32) (z:=(-46648)) (w:=(-59578)) p15919x1_2 p15919x2_3
private theorem p15919x0_3 : Sum (page 15919) 0 96 (-48333) := join (a:=0) (n:=32) (m:=64) (z:=57893) (w:=(-106226)) p15919x0_1 p15919x1_3
private theorem p15919x3_4 : Sum (page 15919) 96 32 42247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15919x4_5 : Sum (page 15919) 128 32 6234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15919x5_6 : Sum (page 15919) 160 26 17477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15919x4_6 : Sum (page 15919) 128 58 23711 := join (a:=128) (n:=32) (m:=26) (z:=6234) (w:=17477) p15919x4_5 p15919x5_6
private theorem p15919x3_6 : Sum (page 15919) 96 90 65958 := join (a:=96) (n:=32) (m:=58) (z:=42247) (w:=23711) p15919x3_4 p15919x4_6
private theorem p15919x0_6 : Sum (page 15919) 0 186 17625 := join (a:=0) (n:=96) (m:=90) (z:=(-48333)) (w:=65958) p15919x0_3 p15919x3_6
private theorem r15919 : Mixed 15919 15920 := rect_one (certify (K:=329) (blocks:=186) (s:=(-1503)) (t:=17625) (by decide +kernel) s15919x0_2 p15919x0_6 (by decide +kernel))
private theorem g15919 : Mixed 15920 15923 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s15923x0_1 : Sum (candidate 15923) 1 192 (-2882) := checked (by decide +kernel)
private theorem s15923x1_2 : Sum (candidate 15923) 193 137 1237 := checked (by decide +kernel)
private theorem s15923x0_2 : Sum (candidate 15923) 1 329 (-1645) := join (a:=1) (n:=192) (m:=137) (z:=(-2882)) (w:=1237) s15923x0_1 s15923x1_2
private theorem p15923x0_1 : Sum (page 15923) 0 32 57827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15923x1_2 : Sum (page 15923) 32 32 (-46588) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15923x2_3 : Sum (page 15923) 64 32 (-59519) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15923x1_3 : Sum (page 15923) 32 64 (-106107) := join (a:=32) (n:=32) (m:=32) (z:=(-46588)) (w:=(-59519)) p15923x1_2 p15923x2_3
private theorem p15923x0_3 : Sum (page 15923) 0 96 (-48280) := join (a:=0) (n:=32) (m:=64) (z:=57827) (w:=(-106107)) p15923x0_1 p15923x1_3
private theorem p15923x3_4 : Sum (page 15923) 96 32 42208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15923x4_5 : Sum (page 15923) 128 32 6342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15923x5_6 : Sum (page 15923) 160 26 17497 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15923x4_6 : Sum (page 15923) 128 58 23839 := join (a:=128) (n:=32) (m:=26) (z:=6342) (w:=17497) p15923x4_5 p15923x5_6
private theorem p15923x3_6 : Sum (page 15923) 96 90 66047 := join (a:=96) (n:=32) (m:=58) (z:=42208) (w:=23839) p15923x3_4 p15923x4_6
private theorem p15923x0_6 : Sum (page 15923) 0 186 17767 := join (a:=0) (n:=96) (m:=90) (z:=(-48280)) (w:=66047) p15923x0_3 p15923x3_6
private theorem r15923 : Mixed 15923 15924 := rect_one (certify (K:=329) (blocks:=186) (s:=(-1645)) (t:=17767) (by decide +kernel) s15923x0_2 p15923x0_6 (by decide +kernel))
private theorem g15923 : Mixed 15924 15937 := from_sparse (skip_interval (n:=13) (w:=0x400280806042c8082208018083204) (by decide +kernel))
private theorem s15937x0_1 : Sum (candidate 15937) 1 192 (-2651) := checked (by decide +kernel)
private theorem s15937x1_2 : Sum (candidate 15937) 193 137 1184 := checked (by decide +kernel)
private theorem s15937x0_2 : Sum (candidate 15937) 1 329 (-1467) := join (a:=1) (n:=192) (m:=137) (z:=(-2651)) (w:=1184) s15937x0_1 s15937x1_2
private theorem p15937x0_1 : Sum (page 15937) 0 32 57785 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15937x1_2 : Sum (page 15937) 32 32 (-46558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15937x2_3 : Sum (page 15937) 64 32 (-59511) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15937x1_3 : Sum (page 15937) 32 64 (-106069) := join (a:=32) (n:=32) (m:=32) (z:=(-46558)) (w:=(-59511)) p15937x1_2 p15937x2_3
private theorem p15937x0_3 : Sum (page 15937) 0 96 (-48284) := join (a:=0) (n:=32) (m:=64) (z:=57785) (w:=(-106069)) p15937x0_1 p15937x1_3
private theorem p15937x3_4 : Sum (page 15937) 96 32 42153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15937x4_5 : Sum (page 15937) 128 32 6229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15937x5_6 : Sum (page 15937) 160 26 17491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15937x4_6 : Sum (page 15937) 128 58 23720 := join (a:=128) (n:=32) (m:=26) (z:=6229) (w:=17491) p15937x4_5 p15937x5_6
private theorem p15937x3_6 : Sum (page 15937) 96 90 65873 := join (a:=96) (n:=32) (m:=58) (z:=42153) (w:=23720) p15937x3_4 p15937x4_6
private theorem p15937x0_6 : Sum (page 15937) 0 186 17589 := join (a:=0) (n:=96) (m:=90) (z:=(-48284)) (w:=65873) p15937x0_3 p15937x3_6
private theorem r15937 : Mixed 15937 15938 := rect_one (certify (K:=329) (blocks:=186) (s:=(-1467)) (t:=17589) (by decide +kernel) s15937x0_2 p15937x0_6 (by decide +kernel))
private theorem g15937 : Mixed 15938 15959 := from_sparse (skip_interval (n:=21) (w:=0x2288100a02038400602148104a0201820d602098101202) (by decide +kernel))
private theorem s15959x0_1 : Sum (candidate 15959) 1 192 (-2505) := checked (by decide +kernel)
private theorem s15959x1_2 : Sum (candidate 15959) 193 136 995 := checked (by decide +kernel)
private theorem s15959x0_2 : Sum (candidate 15959) 1 328 (-1510) := join (a:=1) (n:=192) (m:=136) (z:=(-2505)) (w:=995) s15959x0_1 s15959x1_2
private theorem p15959x0_1 : Sum (page 15959) 0 32 57695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15959x1_2 : Sum (page 15959) 32 32 (-46508) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15959x2_3 : Sum (page 15959) 64 32 (-59414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15959x1_3 : Sum (page 15959) 32 64 (-105922) := join (a:=32) (n:=32) (m:=32) (z:=(-46508)) (w:=(-59414)) p15959x1_2 p15959x2_3
private theorem p15959x0_3 : Sum (page 15959) 0 96 (-48227) := join (a:=0) (n:=32) (m:=64) (z:=57695) (w:=(-105922)) p15959x0_1 p15959x1_3
private theorem p15959x3_4 : Sum (page 15959) 96 32 42178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15959x4_5 : Sum (page 15959) 128 32 6204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15959x5_6 : Sum (page 15959) 160 26 17428 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15959x4_6 : Sum (page 15959) 128 58 23632 := join (a:=128) (n:=32) (m:=26) (z:=6204) (w:=17428) p15959x4_5 p15959x5_6
private theorem p15959x3_6 : Sum (page 15959) 96 90 65810 := join (a:=96) (n:=32) (m:=58) (z:=42178) (w:=23632) p15959x3_4 p15959x4_6
private theorem p15959x0_6 : Sum (page 15959) 0 186 17583 := join (a:=0) (n:=96) (m:=90) (z:=(-48227)) (w:=65810) p15959x0_3 p15959x3_6
private theorem r15959 : Mixed 15959 15960 := rect_one (certify (K:=328) (blocks:=186) (s:=(-1510)) (t:=17583) (by decide +kernel) s15959x0_2 p15959x0_6 (by decide +kernel))
private theorem g15959 : Mixed 15960 15971 := from_sparse (skip_interval (n:=11) (w:=0x80620038080a04018081608) (by decide +kernel))
private theorem s15971x0_1 : Sum (candidate 15971) 1 192 (-2747) := checked (by decide +kernel)
private theorem s15971x1_2 : Sum (candidate 15971) 193 136 1079 := checked (by decide +kernel)
private theorem s15971x0_2 : Sum (candidate 15971) 1 328 (-1668) := join (a:=1) (n:=192) (m:=136) (z:=(-2747)) (w:=1079) s15971x0_1 s15971x1_2
private theorem p15971x0_1 : Sum (page 15971) 0 32 57719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15971x1_2 : Sum (page 15971) 32 32 (-46504) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15971x2_3 : Sum (page 15971) 64 32 (-59328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15971x1_3 : Sum (page 15971) 32 64 (-105832) := join (a:=32) (n:=32) (m:=32) (z:=(-46504)) (w:=(-59328)) p15971x1_2 p15971x2_3
private theorem p15971x0_3 : Sum (page 15971) 0 96 (-48113) := join (a:=0) (n:=32) (m:=64) (z:=57719) (w:=(-105832)) p15971x0_1 p15971x1_3
private theorem p15971x3_4 : Sum (page 15971) 96 32 42086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15971x4_5 : Sum (page 15971) 128 32 6285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15971x5_6 : Sum (page 15971) 160 26 17483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15971x4_6 : Sum (page 15971) 128 58 23768 := join (a:=128) (n:=32) (m:=26) (z:=6285) (w:=17483) p15971x4_5 p15971x5_6
private theorem p15971x3_6 : Sum (page 15971) 96 90 65854 := join (a:=96) (n:=32) (m:=58) (z:=42086) (w:=23768) p15971x3_4 p15971x4_6
private theorem p15971x0_6 : Sum (page 15971) 0 186 17741 := join (a:=0) (n:=96) (m:=90) (z:=(-48113)) (w:=65854) p15971x0_3 p15971x3_6
private theorem r15971 : Mixed 15971 15972 := rect_one (certify (K:=328) (blocks:=186) (s:=(-1668)) (t:=17741) (by decide +kernel) s15971x0_2 p15971x0_6 (by decide +kernel))
private theorem g15971 : Mixed 15972 15973 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s15973x0_1 : Sum (candidate 15973) 1 192 (-2776) := checked (by decide +kernel)
private theorem s15973x1_2 : Sum (candidate 15973) 193 136 1148 := checked (by decide +kernel)
private theorem s15973x0_2 : Sum (candidate 15973) 1 328 (-1628) := join (a:=1) (n:=192) (m:=136) (z:=(-2776)) (w:=1148) s15973x0_1 s15973x1_2
private theorem p15973x0_1 : Sum (page 15973) 0 32 57632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15973x1_2 : Sum (page 15973) 32 32 (-46457) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15973x2_3 : Sum (page 15973) 64 32 (-59302) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15973x1_3 : Sum (page 15973) 32 64 (-105759) := join (a:=32) (n:=32) (m:=32) (z:=(-46457)) (w:=(-59302)) p15973x1_2 p15973x2_3
private theorem p15973x0_3 : Sum (page 15973) 0 96 (-48127) := join (a:=0) (n:=32) (m:=64) (z:=57632) (w:=(-105759)) p15973x0_1 p15973x1_3
private theorem p15973x3_4 : Sum (page 15973) 96 32 42092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15973x4_5 : Sum (page 15973) 128 32 6251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15973x5_6 : Sum (page 15973) 160 26 17485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p15973x4_6 : Sum (page 15973) 128 58 23736 := join (a:=128) (n:=32) (m:=26) (z:=6251) (w:=17485) p15973x4_5 p15973x5_6
private theorem p15973x3_6 : Sum (page 15973) 96 90 65828 := join (a:=96) (n:=32) (m:=58) (z:=42092) (w:=23736) p15973x3_4 p15973x4_6
private theorem p15973x0_6 : Sum (page 15973) 0 186 17701 := join (a:=0) (n:=96) (m:=90) (z:=(-48127)) (w:=65828) p15973x0_3 p15973x3_6
private theorem r15973 : Mixed 15973 15974 := rect_one (certify (K:=328) (blocks:=186) (s:=(-1628)) (t:=17701) (by decide +kernel) s15973x0_2 p15973x0_6 (by decide +kernel))
private theorem g15973 : Mixed 15974 15991 := from_sparse (skip_interval (n:=17) (w:=0x21d8100602028401602018102602068201202) (by decide +kernel))
private theorem h0_1 : Mixed 15559 15560 := r15559
private theorem h1_2 : Mixed 15560 15569 := g15559
private theorem h2_3 : Mixed 15569 15570 := r15569
private theorem h1_3 : Mixed 15560 15570 := mixed_join (b:=15569) h1_2 h2_3
private theorem h0_3 : Mixed 15559 15570 := mixed_join (b:=15560) h0_1 h1_3
private theorem h3_4 : Mixed 15570 15581 := g15569
private theorem h4_5 : Mixed 15581 15582 := r15581
private theorem h5_6 : Mixed 15582 15583 := g15581
private theorem h4_6 : Mixed 15581 15583 := mixed_join (b:=15582) h4_5 h5_6
private theorem h3_6 : Mixed 15570 15583 := mixed_join (b:=15581) h3_4 h4_6
private theorem h0_6 : Mixed 15559 15583 := mixed_join (b:=15570) h0_3 h3_6
private theorem h6_7 : Mixed 15583 15584 := r15583
private theorem h7_8 : Mixed 15584 15601 := g15583
private theorem h8_9 : Mixed 15601 15602 := r15601
private theorem h7_9 : Mixed 15584 15602 := mixed_join (b:=15601) h7_8 h8_9
private theorem h6_9 : Mixed 15583 15602 := mixed_join (b:=15584) h6_7 h7_9
private theorem h9_10 : Mixed 15602 15607 := g15601
private theorem h10_11 : Mixed 15607 15608 := r15607
private theorem h11_12 : Mixed 15608 15619 := g15607
private theorem h10_12 : Mixed 15607 15619 := mixed_join (b:=15608) h10_11 h11_12
private theorem h9_12 : Mixed 15602 15619 := mixed_join (b:=15607) h9_10 h10_12
private theorem h6_12 : Mixed 15583 15619 := mixed_join (b:=15602) h6_9 h9_12
private theorem h0_12 : Mixed 15559 15619 := mixed_join (b:=15583) h0_6 h6_12
private theorem h12_13 : Mixed 15619 15620 := r15619
private theorem h13_14 : Mixed 15620 15625 := g15619
private theorem h14_15 : Mixed 15625 15626 := r15625
private theorem h13_15 : Mixed 15620 15626 := mixed_join (b:=15625) h13_14 h14_15
private theorem h12_15 : Mixed 15619 15626 := mixed_join (b:=15620) h12_13 h13_15
private theorem h15_16 : Mixed 15626 15629 := g15625
private theorem h16_17 : Mixed 15629 15630 := r15629
private theorem h17_18 : Mixed 15630 15641 := g15629
private theorem h16_18 : Mixed 15629 15641 := mixed_join (b:=15630) h16_17 h17_18
private theorem h15_18 : Mixed 15626 15641 := mixed_join (b:=15629) h15_16 h16_18
private theorem h12_18 : Mixed 15619 15641 := mixed_join (b:=15626) h12_15 h15_18
private theorem h18_19 : Mixed 15641 15642 := r15641
private theorem h19_20 : Mixed 15642 15643 := g15641
private theorem h20_21 : Mixed 15643 15644 := r15643
private theorem h19_21 : Mixed 15642 15644 := mixed_join (b:=15643) h19_20 h20_21
private theorem h18_21 : Mixed 15641 15644 := mixed_join (b:=15642) h18_19 h19_21
private theorem h21_22 : Mixed 15644 15647 := g15643
private theorem h22_23 : Mixed 15647 15648 := r15647
private theorem h23_24 : Mixed 15648 15649 := g15647
private theorem h22_24 : Mixed 15647 15649 := mixed_join (b:=15648) h22_23 h23_24
private theorem h21_24 : Mixed 15644 15649 := mixed_join (b:=15647) h21_22 h22_24
private theorem h18_24 : Mixed 15641 15649 := mixed_join (b:=15644) h18_21 h21_24
private theorem h12_24 : Mixed 15619 15649 := mixed_join (b:=15641) h12_18 h18_24
private theorem h0_24 : Mixed 15559 15649 := mixed_join (b:=15619) h0_12 h12_24
private theorem h24_25 : Mixed 15649 15650 := r15649
private theorem h25_26 : Mixed 15650 15661 := g15649
private theorem h26_27 : Mixed 15661 15662 := r15661
private theorem h25_27 : Mixed 15650 15662 := mixed_join (b:=15661) h25_26 h26_27
private theorem h24_27 : Mixed 15649 15662 := mixed_join (b:=15650) h24_25 h25_27
private theorem h27_28 : Mixed 15662 15667 := g15661
private theorem h28_29 : Mixed 15667 15668 := r15667
private theorem h29_30 : Mixed 15668 15671 := g15667
private theorem h28_30 : Mixed 15667 15671 := mixed_join (b:=15668) h28_29 h29_30
private theorem h27_30 : Mixed 15662 15671 := mixed_join (b:=15667) h27_28 h28_30
private theorem h24_30 : Mixed 15649 15671 := mixed_join (b:=15662) h24_27 h27_30
private theorem h30_31 : Mixed 15671 15672 := r15671
private theorem h31_32 : Mixed 15672 15679 := g15671
private theorem h32_33 : Mixed 15679 15680 := r15679
private theorem h31_33 : Mixed 15672 15680 := mixed_join (b:=15679) h31_32 h32_33
private theorem h30_33 : Mixed 15671 15680 := mixed_join (b:=15672) h30_31 h31_33
private theorem h33_34 : Mixed 15680 15683 := g15679
private theorem h34_35 : Mixed 15683 15684 := r15683
private theorem h35_36 : Mixed 15684 15727 := g15683
private theorem h34_36 : Mixed 15683 15727 := mixed_join (b:=15684) h34_35 h35_36
private theorem h33_36 : Mixed 15680 15727 := mixed_join (b:=15683) h33_34 h34_36
private theorem h30_36 : Mixed 15671 15727 := mixed_join (b:=15680) h30_33 h33_36
private theorem h24_36 : Mixed 15649 15727 := mixed_join (b:=15671) h24_30 h30_36
private theorem h36_37 : Mixed 15727 15728 := r15727
private theorem h37_38 : Mixed 15728 15731 := g15727
private theorem h38_39 : Mixed 15731 15732 := r15731
private theorem h37_39 : Mixed 15728 15732 := mixed_join (b:=15731) h37_38 h38_39
private theorem h36_39 : Mixed 15727 15732 := mixed_join (b:=15728) h36_37 h37_39
private theorem h39_40 : Mixed 15732 15733 := g15731
private theorem h40_41 : Mixed 15733 15734 := r15733
private theorem h41_42 : Mixed 15734 15737 := g15733
private theorem h40_42 : Mixed 15733 15737 := mixed_join (b:=15734) h40_41 h41_42
private theorem h39_42 : Mixed 15732 15737 := mixed_join (b:=15733) h39_40 h40_42
private theorem h36_42 : Mixed 15727 15737 := mixed_join (b:=15732) h36_39 h39_42
private theorem h42_43 : Mixed 15737 15738 := r15737
private theorem h43_44 : Mixed 15738 15739 := g15737
private theorem h44_45 : Mixed 15739 15740 := r15739
private theorem h43_45 : Mixed 15738 15740 := mixed_join (b:=15739) h43_44 h44_45
private theorem h42_45 : Mixed 15737 15740 := mixed_join (b:=15738) h42_43 h43_45
private theorem h45_46 : Mixed 15740 15749 := g15739
private theorem h46_47 : Mixed 15749 15750 := r15749
private theorem h47_48 : Mixed 15750 15761 := g15749
private theorem h46_48 : Mixed 15749 15761 := mixed_join (b:=15750) h46_47 h47_48
private theorem h45_48 : Mixed 15740 15761 := mixed_join (b:=15749) h45_46 h46_48
private theorem h42_48 : Mixed 15737 15761 := mixed_join (b:=15740) h42_45 h45_48
private theorem h36_48 : Mixed 15727 15761 := mixed_join (b:=15737) h36_42 h42_48
private theorem h24_48 : Mixed 15649 15761 := mixed_join (b:=15727) h24_36 h36_48
private theorem h0_48 : Mixed 15559 15761 := mixed_join (b:=15649) h0_24 h24_48
private theorem h48_49 : Mixed 15761 15762 := r15761
private theorem h49_50 : Mixed 15762 15767 := g15761
private theorem h50_51 : Mixed 15767 15768 := r15767
private theorem h49_51 : Mixed 15762 15768 := mixed_join (b:=15767) h49_50 h50_51
private theorem h48_51 : Mixed 15761 15768 := mixed_join (b:=15762) h48_49 h49_51
private theorem h51_52 : Mixed 15768 15773 := g15767
private theorem h52_53 : Mixed 15773 15774 := r15773
private theorem h53_54 : Mixed 15774 15787 := g15773
private theorem h52_54 : Mixed 15773 15787 := mixed_join (b:=15774) h52_53 h53_54
private theorem h51_54 : Mixed 15768 15787 := mixed_join (b:=15773) h51_52 h52_54
private theorem h48_54 : Mixed 15761 15787 := mixed_join (b:=15768) h48_51 h51_54
private theorem h54_55 : Mixed 15787 15788 := r15787
private theorem h55_56 : Mixed 15788 15791 := g15787
private theorem h56_57 : Mixed 15791 15792 := r15791
private theorem h55_57 : Mixed 15788 15792 := mixed_join (b:=15791) h55_56 h56_57
private theorem h54_57 : Mixed 15787 15792 := mixed_join (b:=15788) h54_55 h55_57
private theorem h57_58 : Mixed 15792 15797 := g15791
private theorem h58_59 : Mixed 15797 15798 := r15797
private theorem h59_60 : Mixed 15798 15803 := g15797
private theorem h58_60 : Mixed 15797 15803 := mixed_join (b:=15798) h58_59 h59_60
private theorem h57_60 : Mixed 15792 15803 := mixed_join (b:=15797) h57_58 h58_60
private theorem h54_60 : Mixed 15787 15803 := mixed_join (b:=15792) h54_57 h57_60
private theorem h48_60 : Mixed 15761 15803 := mixed_join (b:=15787) h48_54 h54_60
private theorem h60_61 : Mixed 15803 15804 := r15803
private theorem h61_62 : Mixed 15804 15809 := g15803
private theorem h62_63 : Mixed 15809 15810 := r15809
private theorem h61_63 : Mixed 15804 15810 := mixed_join (b:=15809) h61_62 h62_63
private theorem h60_63 : Mixed 15803 15810 := mixed_join (b:=15804) h60_61 h61_63
private theorem h63_64 : Mixed 15810 15817 := g15809
private theorem h64_65 : Mixed 15817 15818 := r15817
private theorem h65_66 : Mixed 15818 15823 := g15817
private theorem h64_66 : Mixed 15817 15823 := mixed_join (b:=15818) h64_65 h65_66
private theorem h63_66 : Mixed 15810 15823 := mixed_join (b:=15817) h63_64 h64_66
private theorem h60_66 : Mixed 15803 15823 := mixed_join (b:=15810) h60_63 h63_66
private theorem h66_67 : Mixed 15823 15824 := r15823
private theorem h67_68 : Mixed 15824 15859 := g15823
private theorem h68_69 : Mixed 15859 15860 := r15859
private theorem h67_69 : Mixed 15824 15860 := mixed_join (b:=15859) h67_68 h68_69
private theorem h66_69 : Mixed 15823 15860 := mixed_join (b:=15824) h66_67 h67_69
private theorem h69_70 : Mixed 15860 15877 := g15859
private theorem h70_71 : Mixed 15877 15878 := r15877
private theorem h71_72 : Mixed 15878 15881 := g15877
private theorem h70_72 : Mixed 15877 15881 := mixed_join (b:=15878) h70_71 h71_72
private theorem h69_72 : Mixed 15860 15881 := mixed_join (b:=15877) h69_70 h70_72
private theorem h66_72 : Mixed 15823 15881 := mixed_join (b:=15860) h66_69 h69_72
private theorem h60_72 : Mixed 15803 15881 := mixed_join (b:=15823) h60_66 h66_72
private theorem h48_72 : Mixed 15761 15881 := mixed_join (b:=15803) h48_60 h60_72
private theorem h72_73 : Mixed 15881 15882 := r15881
private theorem h73_74 : Mixed 15882 15887 := g15881
private theorem h74_75 : Mixed 15887 15888 := r15887
private theorem h73_75 : Mixed 15882 15888 := mixed_join (b:=15887) h73_74 h74_75
private theorem h72_75 : Mixed 15881 15888 := mixed_join (b:=15882) h72_73 h73_75
private theorem h75_76 : Mixed 15888 15889 := g15887
private theorem h76_77 : Mixed 15889 15890 := r15889
private theorem h77_78 : Mixed 15890 15901 := g15889
private theorem h76_78 : Mixed 15889 15901 := mixed_join (b:=15890) h76_77 h77_78
private theorem h75_78 : Mixed 15888 15901 := mixed_join (b:=15889) h75_76 h76_78
private theorem h72_78 : Mixed 15881 15901 := mixed_join (b:=15888) h72_75 h75_78
private theorem h78_79 : Mixed 15901 15902 := r15901
private theorem h79_80 : Mixed 15902 15907 := g15901
private theorem h80_81 : Mixed 15907 15908 := r15907
private theorem h79_81 : Mixed 15902 15908 := mixed_join (b:=15907) h79_80 h80_81
private theorem h78_81 : Mixed 15901 15908 := mixed_join (b:=15902) h78_79 h79_81
private theorem h81_82 : Mixed 15908 15913 := g15907
private theorem h82_83 : Mixed 15913 15914 := r15913
private theorem h83_84 : Mixed 15914 15919 := g15913
private theorem h82_84 : Mixed 15913 15919 := mixed_join (b:=15914) h82_83 h83_84
private theorem h81_84 : Mixed 15908 15919 := mixed_join (b:=15913) h81_82 h82_84
private theorem h78_84 : Mixed 15901 15919 := mixed_join (b:=15908) h78_81 h81_84
private theorem h72_84 : Mixed 15881 15919 := mixed_join (b:=15901) h72_78 h78_84
private theorem h84_85 : Mixed 15919 15920 := r15919
private theorem h85_86 : Mixed 15920 15923 := g15919
private theorem h86_87 : Mixed 15923 15924 := r15923
private theorem h85_87 : Mixed 15920 15924 := mixed_join (b:=15923) h85_86 h86_87
private theorem h84_87 : Mixed 15919 15924 := mixed_join (b:=15920) h84_85 h85_87
private theorem h87_88 : Mixed 15924 15937 := g15923
private theorem h88_89 : Mixed 15937 15938 := r15937
private theorem h89_90 : Mixed 15938 15959 := g15937
private theorem h88_90 : Mixed 15937 15959 := mixed_join (b:=15938) h88_89 h89_90
private theorem h87_90 : Mixed 15924 15959 := mixed_join (b:=15937) h87_88 h88_90
private theorem h84_90 : Mixed 15919 15959 := mixed_join (b:=15924) h84_87 h87_90
private theorem h90_91 : Mixed 15959 15960 := r15959
private theorem h91_92 : Mixed 15960 15971 := g15959
private theorem h92_93 : Mixed 15971 15972 := r15971
private theorem h91_93 : Mixed 15960 15972 := mixed_join (b:=15971) h91_92 h92_93
private theorem h90_93 : Mixed 15959 15972 := mixed_join (b:=15960) h90_91 h91_93
private theorem h93_94 : Mixed 15972 15973 := g15971
private theorem h94_95 : Mixed 15973 15974 := r15973
private theorem h95_96 : Mixed 15974 15991 := g15973
private theorem h94_96 : Mixed 15973 15991 := mixed_join (b:=15974) h94_95 h95_96
private theorem h93_96 : Mixed 15972 15991 := mixed_join (b:=15973) h93_94 h94_96
private theorem h90_96 : Mixed 15959 15991 := mixed_join (b:=15972) h90_93 h93_96
private theorem h84_96 : Mixed 15919 15991 := mixed_join (b:=15959) h84_90 h90_96
private theorem h72_96 : Mixed 15881 15991 := mixed_join (b:=15919) h72_84 h84_96
private theorem h48_96 : Mixed 15761 15991 := mixed_join (b:=15881) h48_72 h72_96
private theorem h0_96 : Mixed 15559 15991 := mixed_join (b:=15761) h0_48 h48_96
public theorem rows : Mixed 15559 15991 := h0_96
end ButheNumeric.Rect.RectGroup039
