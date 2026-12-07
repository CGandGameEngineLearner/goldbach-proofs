module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup092
private theorem s41443x0_1 : Sum (candidate 41443) 1 192 (-1036) := checked (by decide +kernel)
private theorem s41443x1_2 : Sum (candidate 41443) 193 11 751 := checked (by decide +kernel)
private theorem s41443x0_2 : Sum (candidate 41443) 1 203 (-285) := join (a:=1) (n:=192) (m:=11) (z:=(-1036)) (w:=751) s41443x0_1 s41443x1_2
private theorem p41443x0_1 : Sum (page 41443) 0 32 22217 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41443x1_2 : Sum (page 41443) 32 32 (-17917) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41443x0_2 : Sum (page 41443) 0 64 4300 := join (a:=0) (n:=32) (m:=32) (z:=22217) (w:=(-17917)) p41443x0_1 p41443x1_2
private theorem p41443x2_3 : Sum (page 41443) 64 32 (-22888) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41443x3_4 : Sum (page 41443) 96 20 40392 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41443x2_4 : Sum (page 41443) 64 52 17504 := join (a:=64) (n:=32) (m:=20) (z:=(-22888)) (w:=40392) p41443x2_3 p41443x3_4
private theorem p41443x0_4 : Sum (page 41443) 0 116 21804 := join (a:=0) (n:=64) (m:=52) (z:=4300) (w:=17504) p41443x0_2 p41443x2_4
private theorem r41443 : Mixed 41443 41444 := rect_one (certify (K:=203) (blocks:=116) (s:=(-285)) (t:=21804) (by decide +kernel) s41443x0_2 p41443x0_4 (by decide +kernel))
private theorem g41443 : Mixed 41444 41453 := from_sparse (skip_interval (n:=9) (w:=0x4018096a08038083604) (by decide +kernel))
private theorem s41453x0_1 : Sum (candidate 41453) 1 192 (-1088) := checked (by decide +kernel)
private theorem s41453x1_2 : Sum (candidate 41453) 193 11 751 := checked (by decide +kernel)
private theorem s41453x0_2 : Sum (candidate 41453) 1 203 (-337) := join (a:=1) (n:=192) (m:=11) (z:=(-1088)) (w:=751) s41453x0_1 s41453x1_2
private theorem p41453x0_1 : Sum (page 41453) 0 32 22181 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41453x1_2 : Sum (page 41453) 32 32 (-17849) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41453x0_2 : Sum (page 41453) 0 64 4332 := join (a:=0) (n:=32) (m:=32) (z:=22181) (w:=(-17849)) p41453x0_1 p41453x1_2
private theorem p41453x2_3 : Sum (page 41453) 64 32 (-22874) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41453x3_4 : Sum (page 41453) 96 20 40398 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41453x2_4 : Sum (page 41453) 64 52 17524 := join (a:=64) (n:=32) (m:=20) (z:=(-22874)) (w:=40398) p41453x2_3 p41453x3_4
private theorem p41453x0_4 : Sum (page 41453) 0 116 21856 := join (a:=0) (n:=64) (m:=52) (z:=4332) (w:=17524) p41453x0_2 p41453x2_4
private theorem r41453 : Mixed 41453 41454 := rect_one (certify (K:=203) (blocks:=116) (s:=(-337)) (t:=21856) (by decide +kernel) s41453x0_2 p41453x0_4 (by decide +kernel))
private theorem g41453 : Mixed 41454 41467 := from_sparse (skip_interval (n:=13) (w:=0x2028201202038101602018400a02) (by decide +kernel))
private theorem s41467x0_1 : Sum (candidate 41467) 1 192 (-1186) := checked (by decide +kernel)
private theorem s41467x1_2 : Sum (candidate 41467) 193 11 724 := checked (by decide +kernel)
private theorem s41467x0_2 : Sum (candidate 41467) 1 203 (-462) := join (a:=1) (n:=192) (m:=11) (z:=(-1186)) (w:=724) s41467x0_1 s41467x1_2
private theorem p41467x0_1 : Sum (page 41467) 0 32 22270 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41467x1_2 : Sum (page 41467) 32 32 (-17825) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41467x0_2 : Sum (page 41467) 0 64 4445 := join (a:=0) (n:=32) (m:=32) (z:=22270) (w:=(-17825)) p41467x0_1 p41467x1_2
private theorem p41467x2_3 : Sum (page 41467) 64 32 (-22857) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41467x3_4 : Sum (page 41467) 96 20 40393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41467x2_4 : Sum (page 41467) 64 52 17536 := join (a:=64) (n:=32) (m:=20) (z:=(-22857)) (w:=40393) p41467x2_3 p41467x3_4
private theorem p41467x0_4 : Sum (page 41467) 0 116 21981 := join (a:=0) (n:=64) (m:=52) (z:=4445) (w:=17536) p41467x0_2 p41467x2_4
private theorem r41467 : Mixed 41467 41468 := rect_one (certify (K:=203) (blocks:=116) (s:=(-462)) (t:=21981) (by decide +kernel) s41467x0_2 p41467x0_4 (by decide +kernel))
private theorem g41467 : Mixed 41468 41479 := from_sparse (skip_interval (n:=11) (w:=0x82604018088651388080604) (by decide +kernel))
private theorem s41479x0_1 : Sum (candidate 41479) 1 192 (-1080) := checked (by decide +kernel)
private theorem s41479x1_2 : Sum (candidate 41479) 193 10 631 := checked (by decide +kernel)
private theorem s41479x0_2 : Sum (candidate 41479) 1 202 (-449) := join (a:=1) (n:=192) (m:=10) (z:=(-1080)) (w:=631) s41479x0_1 s41479x1_2
private theorem p41479x0_1 : Sum (page 41479) 0 32 22146 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41479x1_2 : Sum (page 41479) 32 32 (-17872) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41479x0_2 : Sum (page 41479) 0 64 4274 := join (a:=0) (n:=32) (m:=32) (z:=22146) (w:=(-17872)) p41479x0_1 p41479x1_2
private theorem p41479x2_3 : Sum (page 41479) 64 32 (-22816) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41479x3_4 : Sum (page 41479) 96 20 40404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41479x2_4 : Sum (page 41479) 64 52 17588 := join (a:=64) (n:=32) (m:=20) (z:=(-22816)) (w:=40404) p41479x2_3 p41479x3_4
private theorem p41479x0_4 : Sum (page 41479) 0 116 21862 := join (a:=0) (n:=64) (m:=52) (z:=4274) (w:=17588) p41479x0_2 p41479x2_4
private theorem r41479 : Mixed 41479 41480 := rect_one (certify (K:=202) (blocks:=116) (s:=(-449)) (t:=21862) (by decide +kernel) s41479x0_2 p41479x0_4 (by decide +kernel))
private theorem g41479 : Mixed 41480 41491 := from_sparse (skip_interval (n:=11) (w:=0x80e10018080a04068081208) (by decide +kernel))
private theorem s41491x0_1 : Sum (candidate 41491) 1 192 (-1067) := checked (by decide +kernel)
private theorem s41491x1_2 : Sum (candidate 41491) 193 10 611 := checked (by decide +kernel)
private theorem s41491x0_2 : Sum (candidate 41491) 1 202 (-456) := join (a:=1) (n:=192) (m:=10) (z:=(-1067)) (w:=611) s41491x0_1 s41491x1_2
private theorem p41491x0_1 : Sum (page 41491) 0 32 22215 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41491x1_2 : Sum (page 41491) 32 32 (-17960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41491x0_2 : Sum (page 41491) 0 64 4255 := join (a:=0) (n:=32) (m:=32) (z:=22215) (w:=(-17960)) p41491x0_1 p41491x1_2
private theorem p41491x2_3 : Sum (page 41491) 64 32 (-22788) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41491x3_4 : Sum (page 41491) 96 20 40402 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41491x2_4 : Sum (page 41491) 64 52 17614 := join (a:=64) (n:=32) (m:=20) (z:=(-22788)) (w:=40402) p41491x2_3 p41491x3_4
private theorem p41491x0_4 : Sum (page 41491) 0 116 21869 := join (a:=0) (n:=64) (m:=52) (z:=4255) (w:=17614) p41491x0_2 p41491x2_4
private theorem r41491 : Mixed 41491 41492 := rect_one (certify (K:=202) (blocks:=116) (s:=(-456)) (t:=21869) (by decide +kernel) s41491x0_2 p41491x0_4 (by decide +kernel))
private theorem g41491 : Mixed 41492 41507 := from_sparse (skip_interval (n:=15) (w:=0x806203c8085e040d8082208028080604) (by decide +kernel))
private theorem s41507x0_1 : Sum (candidate 41507) 1 192 (-1116) := checked (by decide +kernel)
private theorem s41507x1_2 : Sum (candidate 41507) 193 10 626 := checked (by decide +kernel)
private theorem s41507x0_2 : Sum (candidate 41507) 1 202 (-490) := join (a:=1) (n:=192) (m:=10) (z:=(-1116)) (w:=626) s41507x0_1 s41507x1_2
private theorem p41507x0_1 : Sum (page 41507) 0 32 22160 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41507x1_2 : Sum (page 41507) 32 32 (-17907) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41507x0_2 : Sum (page 41507) 0 64 4253 := join (a:=0) (n:=32) (m:=32) (z:=22160) (w:=(-17907)) p41507x0_1 p41507x1_2
private theorem p41507x2_3 : Sum (page 41507) 64 32 (-22745) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41507x3_4 : Sum (page 41507) 96 20 40395 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41507x2_4 : Sum (page 41507) 64 52 17650 := join (a:=64) (n:=32) (m:=20) (z:=(-22745)) (w:=40395) p41507x2_3 p41507x3_4
private theorem p41507x0_4 : Sum (page 41507) 0 116 21903 := join (a:=0) (n:=64) (m:=52) (z:=4253) (w:=17650) p41507x0_2 p41507x2_4
private theorem r41507 : Mixed 41507 41508 := rect_one (certify (K:=202) (blocks:=116) (s:=(-490)) (t:=21903) (by decide +kernel) s41507x0_2 p41507x0_4 (by decide +kernel))
private theorem g41507 : Mixed 41508 41513 := from_sparse (skip_interval (n:=5) (w:=0x8018081a04) (by decide +kernel))
private theorem s41513x0_1 : Sum (candidate 41513) 1 192 (-1105) := checked (by decide +kernel)
private theorem s41513x1_2 : Sum (candidate 41513) 193 10 613 := checked (by decide +kernel)
private theorem s41513x0_2 : Sum (candidate 41513) 1 202 (-492) := join (a:=1) (n:=192) (m:=10) (z:=(-1105)) (w:=613) s41513x0_1 s41513x1_2
private theorem p41513x0_1 : Sum (page 41513) 0 32 22189 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41513x1_2 : Sum (page 41513) 32 32 (-17876) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41513x0_2 : Sum (page 41513) 0 64 4313 := join (a:=0) (n:=32) (m:=32) (z:=22189) (w:=(-17876)) p41513x0_1 p41513x1_2
private theorem p41513x2_3 : Sum (page 41513) 64 32 (-22815) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41513x3_4 : Sum (page 41513) 96 20 40407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41513x2_4 : Sum (page 41513) 64 52 17592 := join (a:=64) (n:=32) (m:=20) (z:=(-22815)) (w:=40407) p41513x2_3 p41513x3_4
private theorem p41513x0_4 : Sum (page 41513) 0 116 21905 := join (a:=0) (n:=64) (m:=52) (z:=4313) (w:=17592) p41513x0_2 p41513x2_4
private theorem r41513 : Mixed 41513 41514 := rect_one (certify (K:=202) (blocks:=116) (s:=(-492)) (t:=21905) (by decide +kernel) s41513x0_2 p41513x0_4 (by decide +kernel))
private theorem g41513 : Mixed 41514 41519 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s41519x0_1 : Sum (candidate 41519) 1 192 (-1156) := checked (by decide +kernel)
private theorem s41519x1_2 : Sum (candidate 41519) 193 10 631 := checked (by decide +kernel)
private theorem s41519x0_2 : Sum (candidate 41519) 1 202 (-525) := join (a:=1) (n:=192) (m:=10) (z:=(-1156)) (w:=631) s41519x0_1 s41519x1_2
private theorem p41519x0_1 : Sum (page 41519) 0 32 22180 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41519x1_2 : Sum (page 41519) 32 32 (-17852) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41519x0_2 : Sum (page 41519) 0 64 4328 := join (a:=0) (n:=32) (m:=32) (z:=22180) (w:=(-17852)) p41519x0_1 p41519x1_2
private theorem p41519x2_3 : Sum (page 41519) 64 32 (-22786) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41519x3_4 : Sum (page 41519) 96 20 40396 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41519x2_4 : Sum (page 41519) 64 52 17610 := join (a:=64) (n:=32) (m:=20) (z:=(-22786)) (w:=40396) p41519x2_3 p41519x3_4
private theorem p41519x0_4 : Sum (page 41519) 0 116 21938 := join (a:=0) (n:=64) (m:=52) (z:=4328) (w:=17610) p41519x0_2 p41519x2_4
private theorem r41519 : Mixed 41519 41520 := rect_one (certify (K:=202) (blocks:=116) (s:=(-525)) (t:=21938) (by decide +kernel) s41519x0_2 p41519x0_4 (by decide +kernel))
private theorem g41519 : Mixed 41520 41521 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s41521x0_1 : Sum (candidate 41521) 1 192 (-1144) := checked (by decide +kernel)
private theorem s41521x1_2 : Sum (candidate 41521) 193 10 630 := checked (by decide +kernel)
private theorem s41521x0_2 : Sum (candidate 41521) 1 202 (-514) := join (a:=1) (n:=192) (m:=10) (z:=(-1144)) (w:=630) s41521x0_1 s41521x1_2
private theorem p41521x0_1 : Sum (page 41521) 0 32 22179 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41521x1_2 : Sum (page 41521) 32 32 (-17864) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41521x0_2 : Sum (page 41521) 0 64 4315 := join (a:=0) (n:=32) (m:=32) (z:=22179) (w:=(-17864)) p41521x0_1 p41521x1_2
private theorem p41521x2_3 : Sum (page 41521) 64 32 (-22808) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41521x3_4 : Sum (page 41521) 96 20 40420 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41521x2_4 : Sum (page 41521) 64 52 17612 := join (a:=64) (n:=32) (m:=20) (z:=(-22808)) (w:=40420) p41521x2_3 p41521x3_4
private theorem p41521x0_4 : Sum (page 41521) 0 116 21927 := join (a:=0) (n:=64) (m:=52) (z:=4315) (w:=17612) p41521x0_2 p41521x2_4
private theorem r41521 : Mixed 41521 41522 := rect_one (certify (K:=202) (blocks:=116) (s:=(-514)) (t:=21927) (by decide +kernel) s41521x0_2 p41521x0_4 (by decide +kernel))
private theorem g41521 : Mixed 41522 41539 := from_sparse (skip_interval (n:=17) (w:=0x2249001202148100e020182106020c8100602) (by decide +kernel))
private theorem s41539x0_1 : Sum (candidate 41539) 1 192 (-1115) := checked (by decide +kernel)
private theorem s41539x1_2 : Sum (candidate 41539) 193 12 886 := checked (by decide +kernel)
private theorem s41539x0_2 : Sum (candidate 41539) 1 204 (-229) := join (a:=1) (n:=192) (m:=12) (z:=(-1115)) (w:=886) s41539x0_1 s41539x1_2
private theorem p41539x0_1 : Sum (page 41539) 0 32 22125 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41539x1_2 : Sum (page 41539) 32 32 (-17830) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41539x0_2 : Sum (page 41539) 0 64 4295 := join (a:=0) (n:=32) (m:=32) (z:=22125) (w:=(-17830)) p41539x0_1 p41539x1_2
private theorem p41539x2_3 : Sum (page 41539) 64 32 (-22835) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41539x3_4 : Sum (page 41539) 96 19 34070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41539x2_4 : Sum (page 41539) 64 51 11235 := join (a:=64) (n:=32) (m:=19) (z:=(-22835)) (w:=34070) p41539x2_3 p41539x3_4
private theorem p41539x0_4 : Sum (page 41539) 0 115 15530 := join (a:=0) (n:=64) (m:=51) (z:=4295) (w:=11235) p41539x0_2 p41539x2_4
private theorem r41539 : Mixed 41539 41540 := rect_one (certify (K:=204) (blocks:=115) (s:=(-229)) (t:=15530) (by decide +kernel) s41539x0_2 p41539x0_4 (by decide +kernel))
private theorem g41539 : Mixed 41540 41543 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s41543x0_1 : Sum (candidate 41543) 1 192 (-1125) := checked (by decide +kernel)
private theorem s41543x1_2 : Sum (candidate 41543) 193 12 897 := checked (by decide +kernel)
private theorem s41543x0_2 : Sum (candidate 41543) 1 204 (-228) := join (a:=1) (n:=192) (m:=12) (z:=(-1125)) (w:=897) s41543x0_1 s41543x1_2
private theorem p41543x0_1 : Sum (page 41543) 0 32 22124 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41543x1_2 : Sum (page 41543) 32 32 (-17854) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41543x0_2 : Sum (page 41543) 0 64 4270 := join (a:=0) (n:=32) (m:=32) (z:=22124) (w:=(-17854)) p41543x0_1 p41543x1_2
private theorem p41543x2_3 : Sum (page 41543) 64 32 (-22801) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41543x3_4 : Sum (page 41543) 96 19 34060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41543x2_4 : Sum (page 41543) 64 51 11259 := join (a:=64) (n:=32) (m:=19) (z:=(-22801)) (w:=34060) p41543x2_3 p41543x3_4
private theorem p41543x0_4 : Sum (page 41543) 0 115 15529 := join (a:=0) (n:=64) (m:=51) (z:=4270) (w:=11259) p41543x0_2 p41543x2_4
private theorem r41543 : Mixed 41543 41544 := rect_one (certify (K:=204) (blocks:=115) (s:=(-228)) (t:=15529) (by decide +kernel) s41543x0_2 p41543x0_4 (by decide +kernel))
private theorem g41543 : Mixed 41544 41549 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s41549x0_1 : Sum (candidate 41549) 1 192 (-1105) := checked (by decide +kernel)
private theorem s41549x1_2 : Sum (candidate 41549) 193 12 892 := checked (by decide +kernel)
private theorem s41549x0_2 : Sum (candidate 41549) 1 204 (-213) := join (a:=1) (n:=192) (m:=12) (z:=(-1105)) (w:=892) s41549x0_1 s41549x1_2
private theorem p41549x0_1 : Sum (page 41549) 0 32 22167 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41549x1_2 : Sum (page 41549) 32 32 (-17891) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41549x0_2 : Sum (page 41549) 0 64 4276 := join (a:=0) (n:=32) (m:=32) (z:=22167) (w:=(-17891)) p41549x0_1 p41549x1_2
private theorem p41549x2_3 : Sum (page 41549) 64 32 (-22823) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41549x3_4 : Sum (page 41549) 96 19 34061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41549x2_4 : Sum (page 41549) 64 51 11238 := join (a:=64) (n:=32) (m:=19) (z:=(-22823)) (w:=34061) p41549x2_3 p41549x3_4
private theorem p41549x0_4 : Sum (page 41549) 0 115 15514 := join (a:=0) (n:=64) (m:=51) (z:=4276) (w:=11238) p41549x0_2 p41549x2_4
private theorem r41549 : Mixed 41549 41550 := rect_one (certify (K:=204) (blocks:=115) (s:=(-213)) (t:=15514) (by decide +kernel) s41549x0_2 p41549x0_4 (by decide +kernel))
private theorem g41549 : Mixed 41550 41579 := from_sparse (skip_interval (n:=29) (w:=0x2018203202038101202058818a0201810b2020682006020e8100a02098404a02) (by decide +kernel))
private theorem s41579x0_1 : Sum (candidate 41579) 1 192 (-1103) := checked (by decide +kernel)
private theorem s41579x1_2 : Sum (candidate 41579) 193 12 875 := checked (by decide +kernel)
private theorem s41579x0_2 : Sum (candidate 41579) 1 204 (-228) := join (a:=1) (n:=192) (m:=12) (z:=(-1103)) (w:=875) s41579x0_1 s41579x1_2
private theorem p41579x0_1 : Sum (page 41579) 0 32 22111 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41579x1_2 : Sum (page 41579) 32 32 (-17857) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41579x0_2 : Sum (page 41579) 0 64 4254 := join (a:=0) (n:=32) (m:=32) (z:=22111) (w:=(-17857)) p41579x0_1 p41579x1_2
private theorem p41579x2_3 : Sum (page 41579) 64 32 (-22754) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41579x3_4 : Sum (page 41579) 96 19 34029 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41579x2_4 : Sum (page 41579) 64 51 11275 := join (a:=64) (n:=32) (m:=19) (z:=(-22754)) (w:=34029) p41579x2_3 p41579x3_4
private theorem p41579x0_4 : Sum (page 41579) 0 115 15529 := join (a:=0) (n:=64) (m:=51) (z:=4254) (w:=11275) p41579x0_2 p41579x2_4
private theorem r41579 : Mixed 41579 41580 := rect_one (certify (K:=204) (blocks:=115) (s:=(-228)) (t:=15529) (by decide +kernel) s41579x0_2 p41579x0_4 (by decide +kernel))
private theorem g41579 : Mixed 41580 41593 := from_sparse (skip_interval (n:=13) (w:=0x8058081204038080a10018085604) (by decide +kernel))
private theorem s41593x0_1 : Sum (candidate 41593) 1 192 (-1176) := checked (by decide +kernel)
private theorem s41593x1_2 : Sum (candidate 41593) 193 12 887 := checked (by decide +kernel)
private theorem s41593x0_2 : Sum (candidate 41593) 1 204 (-289) := join (a:=1) (n:=192) (m:=12) (z:=(-1176)) (w:=887) s41593x0_1 s41593x1_2
private theorem p41593x0_1 : Sum (page 41593) 0 32 22100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41593x1_2 : Sum (page 41593) 32 32 (-17780) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41593x0_2 : Sum (page 41593) 0 64 4320 := join (a:=0) (n:=32) (m:=32) (z:=22100) (w:=(-17780)) p41593x0_1 p41593x1_2
private theorem p41593x2_3 : Sum (page 41593) 64 32 (-22746) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41593x3_4 : Sum (page 41593) 96 19 34016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41593x2_4 : Sum (page 41593) 64 51 11270 := join (a:=64) (n:=32) (m:=19) (z:=(-22746)) (w:=34016) p41593x2_3 p41593x3_4
private theorem p41593x0_4 : Sum (page 41593) 0 115 15590 := join (a:=0) (n:=64) (m:=51) (z:=4320) (w:=11270) p41593x0_2 p41593x2_4
private theorem r41593 : Mixed 41593 41594 := rect_one (certify (K:=204) (blocks:=115) (s:=(-289)) (t:=15590) (by decide +kernel) s41593x0_2 p41593x0_4 (by decide +kernel))
private theorem g41593 : Mixed 41594 41597 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s41597x0_1 : Sum (candidate 41597) 1 192 (-1222) := checked (by decide +kernel)
private theorem s41597x1_2 : Sum (candidate 41597) 193 12 901 := checked (by decide +kernel)
private theorem s41597x0_2 : Sum (candidate 41597) 1 204 (-321) := join (a:=1) (n:=192) (m:=12) (z:=(-1222)) (w:=901) s41597x0_1 s41597x1_2
private theorem p41597x0_1 : Sum (page 41597) 0 32 22139 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41597x1_2 : Sum (page 41597) 32 32 (-17795) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41597x0_2 : Sum (page 41597) 0 64 4344 := join (a:=0) (n:=32) (m:=32) (z:=22139) (w:=(-17795)) p41597x0_1 p41597x1_2
private theorem p41597x2_3 : Sum (page 41597) 64 32 (-22749) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41597x3_4 : Sum (page 41597) 96 19 34027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41597x2_4 : Sum (page 41597) 64 51 11278 := join (a:=64) (n:=32) (m:=19) (z:=(-22749)) (w:=34027) p41597x2_3 p41597x3_4
private theorem p41597x0_4 : Sum (page 41597) 0 115 15622 := join (a:=0) (n:=64) (m:=51) (z:=4344) (w:=11278) p41597x0_2 p41597x2_4
private theorem r41597 : Mixed 41597 41598 := rect_one (certify (K:=204) (blocks:=115) (s:=(-321)) (t:=15622) (by decide +kernel) s41597x0_2 p41597x0_4 (by decide +kernel))
private theorem g41597 : Mixed 41598 41603 := from_sparse (skip_interval (n:=5) (w:=0x201a002202) (by decide +kernel))
private theorem s41603x0_1 : Sum (candidate 41603) 1 192 (-1137) := checked (by decide +kernel)
private theorem s41603x1_2 : Sum (candidate 41603) 193 12 893 := checked (by decide +kernel)
private theorem s41603x0_2 : Sum (candidate 41603) 1 204 (-244) := join (a:=1) (n:=192) (m:=12) (z:=(-1137)) (w:=893) s41603x0_1 s41603x1_2
private theorem p41603x0_1 : Sum (page 41603) 0 32 22117 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41603x1_2 : Sum (page 41603) 32 32 (-17795) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41603x0_2 : Sum (page 41603) 0 64 4322 := join (a:=0) (n:=32) (m:=32) (z:=22117) (w:=(-17795)) p41603x0_1 p41603x1_2
private theorem p41603x2_3 : Sum (page 41603) 64 32 (-22784) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41603x3_4 : Sum (page 41603) 96 19 34007 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41603x2_4 : Sum (page 41603) 64 51 11223 := join (a:=64) (n:=32) (m:=19) (z:=(-22784)) (w:=34007) p41603x2_3 p41603x3_4
private theorem p41603x0_4 : Sum (page 41603) 0 115 15545 := join (a:=0) (n:=64) (m:=51) (z:=4322) (w:=11223) p41603x0_2 p41603x2_4
private theorem r41603 : Mixed 41603 41604 := rect_one (certify (K:=204) (blocks:=115) (s:=(-244)) (t:=15545) (by decide +kernel) s41603x0_2 p41603x0_4 (by decide +kernel))
private theorem g41603 : Mixed 41604 41609 := from_sparse (skip_interval (n:=5) (w:=0x80d8080a04) (by decide +kernel))
private theorem s41609x0_1 : Sum (candidate 41609) 1 192 (-1110) := checked (by decide +kernel)
private theorem s41609x1_2 : Sum (candidate 41609) 193 12 891 := checked (by decide +kernel)
private theorem s41609x0_2 : Sum (candidate 41609) 1 204 (-219) := join (a:=1) (n:=192) (m:=12) (z:=(-1110)) (w:=891) s41609x0_1 s41609x1_2
private theorem p41609x0_1 : Sum (page 41609) 0 32 22136 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41609x1_2 : Sum (page 41609) 32 32 (-17825) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41609x0_2 : Sum (page 41609) 0 64 4311 := join (a:=0) (n:=32) (m:=32) (z:=22136) (w:=(-17825)) p41609x0_1 p41609x1_2
private theorem p41609x2_3 : Sum (page 41609) 64 32 (-22786) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41609x3_4 : Sum (page 41609) 96 19 33995 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41609x2_4 : Sum (page 41609) 64 51 11209 := join (a:=64) (n:=32) (m:=19) (z:=(-22786)) (w:=33995) p41609x2_3 p41609x3_4
private theorem p41609x0_4 : Sum (page 41609) 0 115 15520 := join (a:=0) (n:=64) (m:=51) (z:=4311) (w:=11209) p41609x0_2 p41609x2_4
private theorem r41609 : Mixed 41609 41610 := rect_one (certify (K:=204) (blocks:=115) (s:=(-219)) (t:=15520) (by decide +kernel) s41609x0_2 p41609x0_4 (by decide +kernel))
private theorem g41609 : Mixed 41610 41611 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s41611x0_1 : Sum (candidate 41611) 1 192 (-1138) := checked (by decide +kernel)
private theorem s41611x1_2 : Sum (candidate 41611) 193 12 888 := checked (by decide +kernel)
private theorem s41611x0_2 : Sum (candidate 41611) 1 204 (-250) := join (a:=1) (n:=192) (m:=12) (z:=(-1138)) (w:=888) s41611x0_1 s41611x1_2
private theorem p41611x0_1 : Sum (page 41611) 0 32 22134 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41611x1_2 : Sum (page 41611) 32 32 (-17816) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41611x0_2 : Sum (page 41611) 0 64 4318 := join (a:=0) (n:=32) (m:=32) (z:=22134) (w:=(-17816)) p41611x0_1 p41611x1_2
private theorem p41611x2_3 : Sum (page 41611) 64 32 (-22754) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41611x3_4 : Sum (page 41611) 96 19 33987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41611x2_4 : Sum (page 41611) 64 51 11233 := join (a:=64) (n:=32) (m:=19) (z:=(-22754)) (w:=33987) p41611x2_3 p41611x3_4
private theorem p41611x0_4 : Sum (page 41611) 0 115 15551 := join (a:=0) (n:=64) (m:=51) (z:=4318) (w:=11233) p41611x0_2 p41611x2_4
private theorem r41611 : Mixed 41611 41612 := rect_one (certify (K:=204) (blocks:=115) (s:=(-250)) (t:=15551) (by decide +kernel) s41611x0_2 p41611x0_4 (by decide +kernel))
private theorem g41611 : Mixed 41612 41617 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s41617x0_1 : Sum (candidate 41617) 1 192 (-1141) := checked (by decide +kernel)
private theorem s41617x1_2 : Sum (candidate 41617) 193 12 903 := checked (by decide +kernel)
private theorem s41617x0_2 : Sum (candidate 41617) 1 204 (-238) := join (a:=1) (n:=192) (m:=12) (z:=(-1141)) (w:=903) s41617x0_1 s41617x1_2
private theorem p41617x0_1 : Sum (page 41617) 0 32 22112 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41617x1_2 : Sum (page 41617) 32 32 (-17859) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41617x0_2 : Sum (page 41617) 0 64 4253 := join (a:=0) (n:=32) (m:=32) (z:=22112) (w:=(-17859)) p41617x0_1 p41617x1_2
private theorem p41617x2_3 : Sum (page 41617) 64 32 (-22704) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41617x3_4 : Sum (page 41617) 96 19 33990 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41617x2_4 : Sum (page 41617) 64 51 11286 := join (a:=64) (n:=32) (m:=19) (z:=(-22704)) (w:=33990) p41617x2_3 p41617x3_4
private theorem p41617x0_4 : Sum (page 41617) 0 115 15539 := join (a:=0) (n:=64) (m:=51) (z:=4253) (w:=11286) p41617x0_2 p41617x2_4
private theorem r41617 : Mixed 41617 41618 := rect_one (certify (K:=204) (blocks:=115) (s:=(-238)) (t:=15539) (by decide +kernel) s41617x0_2 p41617x0_4 (by decide +kernel))
private theorem g41617 : Mixed 41618 41621 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s41621x0_1 : Sum (candidate 41621) 1 192 (-1147) := checked (by decide +kernel)
private theorem s41621x1_2 : Sum (candidate 41621) 193 12 901 := checked (by decide +kernel)
private theorem s41621x0_2 : Sum (candidate 41621) 1 204 (-246) := join (a:=1) (n:=192) (m:=12) (z:=(-1147)) (w:=901) s41621x0_1 s41621x1_2
private theorem p41621x0_1 : Sum (page 41621) 0 32 22116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41621x1_2 : Sum (page 41621) 32 32 (-17875) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41621x0_2 : Sum (page 41621) 0 64 4241 := join (a:=0) (n:=32) (m:=32) (z:=22116) (w:=(-17875)) p41621x0_1 p41621x1_2
private theorem p41621x2_3 : Sum (page 41621) 64 32 (-22692) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41621x3_4 : Sum (page 41621) 96 19 33998 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41621x2_4 : Sum (page 41621) 64 51 11306 := join (a:=64) (n:=32) (m:=19) (z:=(-22692)) (w:=33998) p41621x2_3 p41621x3_4
private theorem p41621x0_4 : Sum (page 41621) 0 115 15547 := join (a:=0) (n:=64) (m:=51) (z:=4241) (w:=11306) p41621x0_2 p41621x2_4
private theorem r41621 : Mixed 41621 41622 := rect_one (certify (K:=204) (blocks:=115) (s:=(-246)) (t:=15547) (by decide +kernel) s41621x0_2 p41621x0_4 (by decide +kernel))
private theorem g41621 : Mixed 41622 41627 := from_sparse (skip_interval (n:=5) (w:=0x204820d602) (by decide +kernel))
private theorem s41627x0_1 : Sum (candidate 41627) 1 192 (-1167) := checked (by decide +kernel)
private theorem s41627x1_2 : Sum (candidate 41627) 193 11 822 := checked (by decide +kernel)
private theorem s41627x0_2 : Sum (candidate 41627) 1 203 (-345) := join (a:=1) (n:=192) (m:=11) (z:=(-1167)) (w:=822) s41627x0_1 s41627x1_2
private theorem p41627x0_1 : Sum (page 41627) 0 32 22113 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41627x1_2 : Sum (page 41627) 32 32 (-17854) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41627x0_2 : Sum (page 41627) 0 64 4259 := join (a:=0) (n:=32) (m:=32) (z:=22113) (w:=(-17854)) p41627x0_1 p41627x1_2
private theorem p41627x2_3 : Sum (page 41627) 64 32 (-22662) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41627x3_4 : Sum (page 41627) 96 19 33974 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41627x2_4 : Sum (page 41627) 64 51 11312 := join (a:=64) (n:=32) (m:=19) (z:=(-22662)) (w:=33974) p41627x2_3 p41627x3_4
private theorem p41627x0_4 : Sum (page 41627) 0 115 15571 := join (a:=0) (n:=64) (m:=51) (z:=4259) (w:=11312) p41627x0_2 p41627x2_4
private theorem r41627 : Mixed 41627 41628 := rect_one (certify (K:=203) (blocks:=115) (s:=(-345)) (t:=15571) (by decide +kernel) s41627x0_2 p41627x0_4 (by decide +kernel))
private theorem g41627 : Mixed 41628 41641 := from_sparse (skip_interval (n:=13) (w:=0x8068080604028082220018080e04) (by decide +kernel))
private theorem s41641x0_1 : Sum (candidate 41641) 1 192 (-1161) := checked (by decide +kernel)
private theorem s41641x1_2 : Sum (candidate 41641) 193 11 823 := checked (by decide +kernel)
private theorem s41641x0_2 : Sum (candidate 41641) 1 203 (-338) := join (a:=1) (n:=192) (m:=11) (z:=(-1161)) (w:=823) s41641x0_1 s41641x1_2
private theorem p41641x0_1 : Sum (page 41641) 0 32 22127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41641x1_2 : Sum (page 41641) 32 32 (-17858) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41641x0_2 : Sum (page 41641) 0 64 4269 := join (a:=0) (n:=32) (m:=32) (z:=22127) (w:=(-17858)) p41641x0_1 p41641x1_2
private theorem p41641x2_3 : Sum (page 41641) 64 32 (-22673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41641x3_4 : Sum (page 41641) 96 19 33968 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41641x2_4 : Sum (page 41641) 64 51 11295 := join (a:=64) (n:=32) (m:=19) (z:=(-22673)) (w:=33968) p41641x2_3 p41641x3_4
private theorem p41641x0_4 : Sum (page 41641) 0 115 15564 := join (a:=0) (n:=64) (m:=51) (z:=4269) (w:=11295) p41641x0_2 p41641x2_4
private theorem r41641 : Mixed 41641 41642 := rect_one (certify (K:=203) (blocks:=115) (s:=(-338)) (t:=15564) (by decide +kernel) s41641x0_2 p41641x0_4 (by decide +kernel))
private theorem g41641 : Mixed 41642 41647 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s41647x0_1 : Sum (candidate 41647) 1 192 (-1119) := checked (by decide +kernel)
private theorem s41647x1_2 : Sum (candidate 41647) 193 11 820 := checked (by decide +kernel)
private theorem s41647x0_2 : Sum (candidate 41647) 1 203 (-299) := join (a:=1) (n:=192) (m:=11) (z:=(-1119)) (w:=820) s41647x0_1 s41647x1_2
private theorem p41647x0_1 : Sum (page 41647) 0 32 22069 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41647x1_2 : Sum (page 41647) 32 32 (-17811) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41647x0_2 : Sum (page 41647) 0 64 4258 := join (a:=0) (n:=32) (m:=32) (z:=22069) (w:=(-17811)) p41647x0_1 p41647x1_2
private theorem p41647x2_3 : Sum (page 41647) 64 32 (-22694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41647x3_4 : Sum (page 41647) 96 19 33961 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41647x2_4 : Sum (page 41647) 64 51 11267 := join (a:=64) (n:=32) (m:=19) (z:=(-22694)) (w:=33961) p41647x2_3 p41647x3_4
private theorem p41647x0_4 : Sum (page 41647) 0 115 15525 := join (a:=0) (n:=64) (m:=51) (z:=4258) (w:=11267) p41647x0_2 p41647x2_4
private theorem r41647 : Mixed 41647 41648 := rect_one (certify (K:=203) (blocks:=115) (s:=(-299)) (t:=15525) (by decide +kernel) s41647x0_2 p41647x0_4 (by decide +kernel))
private theorem g41647 : Mixed 41648 41651 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s41651x0_1 : Sum (candidate 41651) 1 192 (-1088) := checked (by decide +kernel)
private theorem s41651x1_2 : Sum (candidate 41651) 193 11 827 := checked (by decide +kernel)
private theorem s41651x0_2 : Sum (candidate 41651) 1 203 (-261) := join (a:=1) (n:=192) (m:=11) (z:=(-1088)) (w:=827) s41651x0_1 s41651x1_2
private theorem p41651x0_1 : Sum (page 41651) 0 32 22096 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41651x1_2 : Sum (page 41651) 32 32 (-17811) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41651x0_2 : Sum (page 41651) 0 64 4285 := join (a:=0) (n:=32) (m:=32) (z:=22096) (w:=(-17811)) p41651x0_1 p41651x1_2
private theorem p41651x2_3 : Sum (page 41651) 64 32 (-22731) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41651x3_4 : Sum (page 41651) 96 19 33933 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41651x2_4 : Sum (page 41651) 64 51 11202 := join (a:=64) (n:=32) (m:=19) (z:=(-22731)) (w:=33933) p41651x2_3 p41651x3_4
private theorem p41651x0_4 : Sum (page 41651) 0 115 15487 := join (a:=0) (n:=64) (m:=51) (z:=4285) (w:=11202) p41651x0_2 p41651x2_4
private theorem r41651 : Mixed 41651 41652 := rect_one (certify (K:=203) (blocks:=115) (s:=(-261)) (t:=15487) (by decide +kernel) s41651x0_2 p41651x0_4 (by decide +kernel))
private theorem g41651 : Mixed 41652 41659 := from_sparse (skip_interval (n:=7) (w:=0x80e08018082e04) (by decide +kernel))
private theorem s41659x0_1 : Sum (candidate 41659) 1 192 (-1037) := checked (by decide +kernel)
private theorem s41659x1_2 : Sum (candidate 41659) 193 11 797 := checked (by decide +kernel)
private theorem s41659x0_2 : Sum (candidate 41659) 1 203 (-240) := join (a:=1) (n:=192) (m:=11) (z:=(-1037)) (w:=797) s41659x0_1 s41659x1_2
private theorem p41659x0_1 : Sum (page 41659) 0 32 22126 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41659x1_2 : Sum (page 41659) 32 32 (-17788) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41659x0_2 : Sum (page 41659) 0 64 4338 := join (a:=0) (n:=32) (m:=32) (z:=22126) (w:=(-17788)) p41659x0_1 p41659x1_2
private theorem p41659x2_3 : Sum (page 41659) 64 32 (-22783) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41659x3_4 : Sum (page 41659) 96 19 33911 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41659x2_4 : Sum (page 41659) 64 51 11128 := join (a:=64) (n:=32) (m:=19) (z:=(-22783)) (w:=33911) p41659x2_3 p41659x3_4
private theorem p41659x0_4 : Sum (page 41659) 0 115 15466 := join (a:=0) (n:=64) (m:=51) (z:=4338) (w:=11128) p41659x0_2 p41659x2_4
private theorem r41659 : Mixed 41659 41660 := rect_one (certify (K:=203) (blocks:=115) (s:=(-240)) (t:=15466) (by decide +kernel) s41659x0_2 p41659x0_4 (by decide +kernel))
private theorem g41659 : Mixed 41660 41669 := from_sparse (skip_interval (n:=9) (w:=0x4018080a401e8083604) (by decide +kernel))
private theorem s41669x0_1 : Sum (candidate 41669) 1 192 (-1046) := checked (by decide +kernel)
private theorem s41669x1_2 : Sum (candidate 41669) 193 11 804 := checked (by decide +kernel)
private theorem s41669x0_2 : Sum (candidate 41669) 1 203 (-242) := join (a:=1) (n:=192) (m:=11) (z:=(-1046)) (w:=804) s41669x0_1 s41669x1_2
private theorem p41669x0_1 : Sum (page 41669) 0 32 22106 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41669x1_2 : Sum (page 41669) 32 32 (-17776) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41669x0_2 : Sum (page 41669) 0 64 4330 := join (a:=0) (n:=32) (m:=32) (z:=22106) (w:=(-17776)) p41669x0_1 p41669x1_2
private theorem p41669x2_3 : Sum (page 41669) 64 32 (-22769) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41669x3_4 : Sum (page 41669) 96 19 33907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41669x2_4 : Sum (page 41669) 64 51 11138 := join (a:=64) (n:=32) (m:=19) (z:=(-22769)) (w:=33907) p41669x2_3 p41669x3_4
private theorem p41669x0_4 : Sum (page 41669) 0 115 15468 := join (a:=0) (n:=64) (m:=51) (z:=4330) (w:=11138) p41669x0_2 p41669x2_4
private theorem r41669 : Mixed 41669 41670 := rect_one (certify (K:=203) (blocks:=115) (s:=(-242)) (t:=15468) (by decide +kernel) s41669x0_2 p41669x0_4 (by decide +kernel))
private theorem g41669 : Mixed 41670 41681 := from_sparse (skip_interval (n:=11) (w:=0x401202238103202018200e02) (by decide +kernel))
private theorem s41681x0_1 : Sum (candidate 41681) 1 192 (-955) := checked (by decide +kernel)
private theorem s41681x1_2 : Sum (candidate 41681) 193 11 791 := checked (by decide +kernel)
private theorem s41681x0_2 : Sum (candidate 41681) 1 203 (-164) := join (a:=1) (n:=192) (m:=11) (z:=(-955)) (w:=791) s41681x0_1 s41681x1_2
private theorem p41681x0_1 : Sum (page 41681) 0 32 22044 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41681x1_2 : Sum (page 41681) 32 32 (-17787) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41681x0_2 : Sum (page 41681) 0 64 4257 := join (a:=0) (n:=32) (m:=32) (z:=22044) (w:=(-17787)) p41681x0_1 p41681x1_2
private theorem p41681x2_3 : Sum (page 41681) 64 32 (-22774) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41681x3_4 : Sum (page 41681) 96 19 33907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41681x2_4 : Sum (page 41681) 64 51 11133 := join (a:=64) (n:=32) (m:=19) (z:=(-22774)) (w:=33907) p41681x2_3 p41681x3_4
private theorem p41681x0_4 : Sum (page 41681) 0 115 15390 := join (a:=0) (n:=64) (m:=51) (z:=4257) (w:=11133) p41681x0_2 p41681x2_4
private theorem r41681 : Mixed 41681 41682 := rect_one (certify (K:=203) (blocks:=115) (s:=(-164)) (t:=15390) (by decide +kernel) s41681x0_2 p41681x0_4 (by decide +kernel))
private theorem g41681 : Mixed 41682 41687 := from_sparse (skip_interval (n:=5) (w:=0x2018109202) (by decide +kernel))
private theorem s41687x0_1 : Sum (candidate 41687) 1 192 (-1036) := checked (by decide +kernel)
private theorem s41687x1_2 : Sum (candidate 41687) 193 11 797 := checked (by decide +kernel)
private theorem s41687x0_2 : Sum (candidate 41687) 1 203 (-239) := join (a:=1) (n:=192) (m:=11) (z:=(-1036)) (w:=797) s41687x0_1 s41687x1_2
private theorem p41687x0_1 : Sum (page 41687) 0 32 22046 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41687x1_2 : Sum (page 41687) 32 32 (-17768) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41687x0_2 : Sum (page 41687) 0 64 4278 := join (a:=0) (n:=32) (m:=32) (z:=22046) (w:=(-17768)) p41687x0_1 p41687x1_2
private theorem p41687x2_3 : Sum (page 41687) 64 32 (-22737) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41687x3_4 : Sum (page 41687) 96 19 33924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41687x2_4 : Sum (page 41687) 64 51 11187 := join (a:=64) (n:=32) (m:=19) (z:=(-22737)) (w:=33924) p41687x2_3 p41687x3_4
private theorem p41687x0_4 : Sum (page 41687) 0 115 15465 := join (a:=0) (n:=64) (m:=51) (z:=4278) (w:=11187) p41687x0_2 p41687x2_4
private theorem r41687 : Mixed 41687 41688 := rect_one (certify (K:=203) (blocks:=115) (s:=(-239)) (t:=15465) (by decide +kernel) s41687x0_2 p41687x0_4 (by decide +kernel))
private theorem g41687 : Mixed 41688 41719 := from_sparse (skip_interval (n:=31) (w:=0x81a04288080e101a8080604598080a08018081604188081220028095a04018085e08) (by decide +kernel))
private theorem s41719x0_1 : Sum (candidate 41719) 1 192 (-1056) := checked (by decide +kernel)
private theorem s41719x1_2 : Sum (candidate 41719) 193 11 784 := checked (by decide +kernel)
private theorem s41719x0_2 : Sum (candidate 41719) 1 203 (-272) := join (a:=1) (n:=192) (m:=11) (z:=(-1056)) (w:=784) s41719x0_1 s41719x1_2
private theorem p41719x0_1 : Sum (page 41719) 0 32 22091 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41719x1_2 : Sum (page 41719) 32 32 (-17776) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41719x0_2 : Sum (page 41719) 0 64 4315 := join (a:=0) (n:=32) (m:=32) (z:=22091) (w:=(-17776)) p41719x0_1 p41719x1_2
private theorem p41719x2_3 : Sum (page 41719) 64 32 (-22737) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41719x3_4 : Sum (page 41719) 96 19 33920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41719x2_4 : Sum (page 41719) 64 51 11183 := join (a:=64) (n:=32) (m:=19) (z:=(-22737)) (w:=33920) p41719x2_3 p41719x3_4
private theorem p41719x0_4 : Sum (page 41719) 0 115 15498 := join (a:=0) (n:=64) (m:=51) (z:=4315) (w:=11183) p41719x0_2 p41719x2_4
private theorem r41719 : Mixed 41719 41720 := rect_one (certify (K:=203) (blocks:=115) (s:=(-272)) (t:=15498) (by decide +kernel) s41719x0_2 p41719x0_4 (by decide +kernel))
private theorem g41719 : Mixed 41720 41729 := from_sparse (skip_interval (n:=9) (w:=0xa3018083204058080608) (by decide +kernel))
private theorem s41729x0_1 : Sum (candidate 41729) 1 192 (-1025) := checked (by decide +kernel)
private theorem s41729x1_2 : Sum (candidate 41729) 193 11 808 := checked (by decide +kernel)
private theorem s41729x0_2 : Sum (candidate 41729) 1 203 (-217) := join (a:=1) (n:=192) (m:=11) (z:=(-1025)) (w:=808) s41729x0_1 s41729x1_2
private theorem p41729x0_1 : Sum (page 41729) 0 32 22029 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41729x1_2 : Sum (page 41729) 32 32 (-17730) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41729x0_2 : Sum (page 41729) 0 64 4299 := join (a:=0) (n:=32) (m:=32) (z:=22029) (w:=(-17730)) p41729x0_1 p41729x1_2
private theorem p41729x2_3 : Sum (page 41729) 64 32 (-22740) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41729x3_4 : Sum (page 41729) 96 19 33884 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41729x2_4 : Sum (page 41729) 64 51 11144 := join (a:=64) (n:=32) (m:=19) (z:=(-22740)) (w:=33884) p41729x2_3 p41729x3_4
private theorem p41729x0_4 : Sum (page 41729) 0 115 15443 := join (a:=0) (n:=64) (m:=51) (z:=4299) (w:=11144) p41729x0_2 p41729x2_4
private theorem r41729 : Mixed 41729 41730 := rect_one (certify (K:=203) (blocks:=115) (s:=(-217)) (t:=15443) (by decide +kernel) s41729x0_2 p41729x0_4 (by decide +kernel))
private theorem g41729 : Mixed 41730 41737 := from_sparse (skip_interval (n:=7) (w:=0x200a02048103a02) (by decide +kernel))
private theorem s41737x0_1 : Sum (candidate 41737) 1 192 (-1069) := checked (by decide +kernel)
private theorem s41737x1_2 : Sum (candidate 41737) 193 11 816 := checked (by decide +kernel)
private theorem s41737x0_2 : Sum (candidate 41737) 1 203 (-253) := join (a:=1) (n:=192) (m:=11) (z:=(-1069)) (w:=816) s41737x0_1 s41737x1_2
private theorem p41737x0_1 : Sum (page 41737) 0 32 22045 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41737x1_2 : Sum (page 41737) 32 32 (-17766) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41737x0_2 : Sum (page 41737) 0 64 4279 := join (a:=0) (n:=32) (m:=32) (z:=22045) (w:=(-17766)) p41737x0_1 p41737x1_2
private theorem p41737x2_3 : Sum (page 41737) 64 32 (-22687) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41737x3_4 : Sum (page 41737) 96 19 33887 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41737x2_4 : Sum (page 41737) 64 51 11200 := join (a:=64) (n:=32) (m:=19) (z:=(-22687)) (w:=33887) p41737x2_3 p41737x3_4
private theorem p41737x0_4 : Sum (page 41737) 0 115 15479 := join (a:=0) (n:=64) (m:=51) (z:=4279) (w:=11200) p41737x0_2 p41737x2_4
private theorem r41737 : Mixed 41737 41738 := rect_one (certify (K:=203) (blocks:=115) (s:=(-253)) (t:=15479) (by decide +kernel) s41737x0_2 p41737x0_4 (by decide +kernel))
private theorem g41737 : Mixed 41738 41759 := from_sparse (skip_interval (n:=21) (w:=0x2018100a0215820120229810da02018402602038100602) (by decide +kernel))
private theorem s41759x0_1 : Sum (candidate 41759) 1 192 (-1217) := checked (by decide +kernel)
private theorem s41759x1_2 : Sum (candidate 41759) 193 11 871 := checked (by decide +kernel)
private theorem s41759x0_2 : Sum (candidate 41759) 1 203 (-346) := join (a:=1) (n:=192) (m:=11) (z:=(-1217)) (w:=871) s41759x0_1 s41759x1_2
private theorem p41759x0_1 : Sum (page 41759) 0 32 22037 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41759x1_2 : Sum (page 41759) 32 32 (-17788) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41759x0_2 : Sum (page 41759) 0 64 4249 := join (a:=0) (n:=32) (m:=32) (z:=22037) (w:=(-17788)) p41759x0_1 p41759x1_2
private theorem p41759x2_3 : Sum (page 41759) 64 32 (-22597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41759x3_4 : Sum (page 41759) 96 19 33920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41759x2_4 : Sum (page 41759) 64 51 11323 := join (a:=64) (n:=32) (m:=19) (z:=(-22597)) (w:=33920) p41759x2_3 p41759x3_4
private theorem p41759x0_4 : Sum (page 41759) 0 115 15572 := join (a:=0) (n:=64) (m:=51) (z:=4249) (w:=11323) p41759x0_2 p41759x2_4
private theorem r41759 : Mixed 41759 41760 := rect_one (certify (K:=203) (blocks:=115) (s:=(-346)) (t:=15572) (by decide +kernel) s41759x0_2 p41759x0_4 (by decide +kernel))
private theorem g41759 : Mixed 41760 41761 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s41761x0_1 : Sum (candidate 41761) 1 192 (-1230) := checked (by decide +kernel)
private theorem s41761x1_2 : Sum (candidate 41761) 193 11 866 := checked (by decide +kernel)
private theorem s41761x0_2 : Sum (candidate 41761) 1 203 (-364) := join (a:=1) (n:=192) (m:=11) (z:=(-1230)) (w:=866) s41761x0_1 s41761x1_2
private theorem p41761x0_1 : Sum (page 41761) 0 32 22031 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41761x1_2 : Sum (page 41761) 32 32 (-17770) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41761x0_2 : Sum (page 41761) 0 64 4261 := join (a:=0) (n:=32) (m:=32) (z:=22031) (w:=(-17770)) p41761x0_1 p41761x1_2
private theorem p41761x2_3 : Sum (page 41761) 64 32 (-22604) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41761x3_4 : Sum (page 41761) 96 19 33933 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41761x2_4 : Sum (page 41761) 64 51 11329 := join (a:=64) (n:=32) (m:=19) (z:=(-22604)) (w:=33933) p41761x2_3 p41761x3_4
private theorem p41761x0_4 : Sum (page 41761) 0 115 15590 := join (a:=0) (n:=64) (m:=51) (z:=4261) (w:=11329) p41761x0_2 p41761x2_4
private theorem r41761 : Mixed 41761 41762 := rect_one (certify (K:=203) (blocks:=115) (s:=(-364)) (t:=15590) (by decide +kernel) s41761x0_2 p41761x0_4 (by decide +kernel))
private theorem g41761 : Mixed 41762 41771 := from_sparse (skip_interval (n:=9) (w:=0x20d8201602028100602) (by decide +kernel))
private theorem s41771x0_1 : Sum (candidate 41771) 1 192 (-1271) := checked (by decide +kernel)
private theorem s41771x1_2 : Sum (candidate 41771) 193 11 864 := checked (by decide +kernel)
private theorem s41771x0_2 : Sum (candidate 41771) 1 203 (-407) := join (a:=1) (n:=192) (m:=11) (z:=(-1271)) (w:=864) s41771x0_1 s41771x1_2
private theorem p41771x0_1 : Sum (page 41771) 0 32 22053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41771x1_2 : Sum (page 41771) 32 32 (-17719) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41771x0_2 : Sum (page 41771) 0 64 4334 := join (a:=0) (n:=32) (m:=32) (z:=22053) (w:=(-17719)) p41771x0_1 p41771x1_2
private theorem p41771x2_3 : Sum (page 41771) 64 32 (-22591) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41771x3_4 : Sum (page 41771) 96 19 33890 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41771x2_4 : Sum (page 41771) 64 51 11299 := join (a:=64) (n:=32) (m:=19) (z:=(-22591)) (w:=33890) p41771x2_3 p41771x3_4
private theorem p41771x0_4 : Sum (page 41771) 0 115 15633 := join (a:=0) (n:=64) (m:=51) (z:=4334) (w:=11299) p41771x0_2 p41771x2_4
private theorem r41771 : Mixed 41771 41772 := rect_one (certify (K:=203) (blocks:=115) (s:=(-407)) (t:=15633) (by decide +kernel) s41771x0_2 p41771x0_4 (by decide +kernel))
private theorem g41771 : Mixed 41772 41777 := from_sparse (skip_interval (n:=5) (w:=0x10018084a04) (by decide +kernel))
private theorem s41777x0_1 : Sum (candidate 41777) 1 192 (-1152) := checked (by decide +kernel)
private theorem s41777x1_2 : Sum (candidate 41777) 193 11 859 := checked (by decide +kernel)
private theorem s41777x0_2 : Sum (candidate 41777) 1 203 (-293) := join (a:=1) (n:=192) (m:=11) (z:=(-1152)) (w:=859) s41777x0_1 s41777x1_2
private theorem p41777x0_1 : Sum (page 41777) 0 32 22023 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41777x1_2 : Sum (page 41777) 32 32 (-17758) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41777x0_2 : Sum (page 41777) 0 64 4265 := join (a:=0) (n:=32) (m:=32) (z:=22023) (w:=(-17758)) p41777x0_1 p41777x1_2
private theorem p41777x2_3 : Sum (page 41777) 64 32 (-22617) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41777x3_4 : Sum (page 41777) 96 19 33871 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41777x2_4 : Sum (page 41777) 64 51 11254 := join (a:=64) (n:=32) (m:=19) (z:=(-22617)) (w:=33871) p41777x2_3 p41777x3_4
private theorem p41777x0_4 : Sum (page 41777) 0 115 15519 := join (a:=0) (n:=64) (m:=51) (z:=4265) (w:=11254) p41777x0_2 p41777x2_4
private theorem r41777 : Mixed 41777 41778 := rect_one (certify (K:=203) (blocks:=115) (s:=(-293)) (t:=15519) (by decide +kernel) s41777x0_2 p41777x0_4 (by decide +kernel))
private theorem g41777 : Mixed 41778 41801 := from_sparse (skip_interval (n:=23) (w:=0x200602188100a02019009e02058101202028200e02018105202) (by decide +kernel))
private theorem s41801x0_1 : Sum (candidate 41801) 1 192 (-1099) := checked (by decide +kernel)
private theorem s41801x1_2 : Sum (candidate 41801) 193 11 867 := checked (by decide +kernel)
private theorem s41801x0_2 : Sum (candidate 41801) 1 203 (-232) := join (a:=1) (n:=192) (m:=11) (z:=(-1099)) (w:=867) s41801x0_1 s41801x1_2
private theorem p41801x0_1 : Sum (page 41801) 0 32 21956 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41801x1_2 : Sum (page 41801) 32 32 (-17722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41801x0_2 : Sum (page 41801) 0 64 4234 := join (a:=0) (n:=32) (m:=32) (z:=21956) (w:=(-17722)) p41801x0_1 p41801x1_2
private theorem p41801x2_3 : Sum (page 41801) 64 32 (-22627) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41801x3_4 : Sum (page 41801) 96 19 33851 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41801x2_4 : Sum (page 41801) 64 51 11224 := join (a:=64) (n:=32) (m:=19) (z:=(-22627)) (w:=33851) p41801x2_3 p41801x3_4
private theorem p41801x0_4 : Sum (page 41801) 0 115 15458 := join (a:=0) (n:=64) (m:=51) (z:=4234) (w:=11224) p41801x0_2 p41801x2_4
private theorem r41801 : Mixed 41801 41802 := rect_one (certify (K:=203) (blocks:=115) (s:=(-232)) (t:=15458) (by decide +kernel) s41801x0_2 p41801x0_4 (by decide +kernel))
private theorem g41801 : Mixed 41802 41809 := from_sparse (skip_interval (n:=7) (w:=0x40c202048102202) (by decide +kernel))
private theorem s41809x0_1 : Sum (candidate 41809) 1 192 (-1151) := checked (by decide +kernel)
private theorem s41809x1_2 : Sum (candidate 41809) 193 11 880 := checked (by decide +kernel)
private theorem s41809x0_2 : Sum (candidate 41809) 1 203 (-271) := join (a:=1) (n:=192) (m:=11) (z:=(-1151)) (w:=880) s41809x0_1 s41809x1_2
private theorem p41809x0_1 : Sum (page 41809) 0 32 22005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41809x1_2 : Sum (page 41809) 32 32 (-17722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41809x0_2 : Sum (page 41809) 0 64 4283 := join (a:=0) (n:=32) (m:=32) (z:=22005) (w:=(-17722)) p41809x0_1 p41809x1_2
private theorem p41809x2_3 : Sum (page 41809) 64 32 (-22638) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41809x3_4 : Sum (page 41809) 96 19 33852 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41809x2_4 : Sum (page 41809) 64 51 11214 := join (a:=64) (n:=32) (m:=19) (z:=(-22638)) (w:=33852) p41809x2_3 p41809x3_4
private theorem p41809x0_4 : Sum (page 41809) 0 115 15497 := join (a:=0) (n:=64) (m:=51) (z:=4283) (w:=11214) p41809x0_2 p41809x2_4
private theorem r41809 : Mixed 41809 41810 := rect_one (certify (K:=203) (blocks:=115) (s:=(-271)) (t:=15497) (by decide +kernel) s41809x0_2 p41809x0_4 (by decide +kernel))
private theorem g41809 : Mixed 41810 41813 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s41813x0_1 : Sum (candidate 41813) 1 192 (-1149) := checked (by decide +kernel)
private theorem s41813x1_2 : Sum (candidate 41813) 193 11 867 := checked (by decide +kernel)
private theorem s41813x0_2 : Sum (candidate 41813) 1 203 (-282) := join (a:=1) (n:=192) (m:=11) (z:=(-1149)) (w:=867) s41813x0_1 s41813x1_2
private theorem p41813x0_1 : Sum (page 41813) 0 32 22073 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41813x1_2 : Sum (page 41813) 32 32 (-17744) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41813x0_2 : Sum (page 41813) 0 64 4329 := join (a:=0) (n:=32) (m:=32) (z:=22073) (w:=(-17744)) p41813x0_1 p41813x1_2
private theorem p41813x2_3 : Sum (page 41813) 64 32 (-22664) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41813x3_4 : Sum (page 41813) 96 19 33843 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41813x2_4 : Sum (page 41813) 64 51 11179 := join (a:=64) (n:=32) (m:=19) (z:=(-22664)) (w:=33843) p41813x2_3 p41813x3_4
private theorem p41813x0_4 : Sum (page 41813) 0 115 15508 := join (a:=0) (n:=64) (m:=51) (z:=4329) (w:=11179) p41813x0_2 p41813x2_4
private theorem r41813 : Mixed 41813 41814 := rect_one (certify (K:=203) (blocks:=115) (s:=(-282)) (t:=15508) (by decide +kernel) s41813x0_2 p41813x0_4 (by decide +kernel))
private theorem g41813 : Mixed 41814 41843 := from_sparse (skip_interval (n:=29) (w:=0x2048400e02088100602058207602018112e020c8803602068102602018200a02) (by decide +kernel))
private theorem s41843x0_1 : Sum (candidate 41843) 1 192 (-1062) := checked (by decide +kernel)
private theorem s41843x1_2 : Sum (candidate 41843) 193 10 806 := checked (by decide +kernel)
private theorem s41843x0_2 : Sum (candidate 41843) 1 202 (-256) := join (a:=1) (n:=192) (m:=10) (z:=(-1062)) (w:=806) s41843x0_1 s41843x1_2
private theorem p41843x0_1 : Sum (page 41843) 0 32 21968 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41843x1_2 : Sum (page 41843) 32 32 (-17705) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41843x0_2 : Sum (page 41843) 0 64 4263 := join (a:=0) (n:=32) (m:=32) (z:=21968) (w:=(-17705)) p41843x0_1 p41843x1_2
private theorem p41843x2_3 : Sum (page 41843) 64 32 (-22636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41843x3_4 : Sum (page 41843) 96 19 33780 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41843x2_4 : Sum (page 41843) 64 51 11144 := join (a:=64) (n:=32) (m:=19) (z:=(-22636)) (w:=33780) p41843x2_3 p41843x3_4
private theorem p41843x0_4 : Sum (page 41843) 0 115 15407 := join (a:=0) (n:=64) (m:=51) (z:=4263) (w:=11144) p41843x0_2 p41843x2_4
private theorem r41843 : Mixed 41843 41844 := rect_one (certify (K:=202) (blocks:=115) (s:=(-256)) (t:=15407) (by decide +kernel) s41843x0_2 p41843x0_4 (by decide +kernel))
private theorem g41843 : Mixed 41844 41849 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s41849x0_1 : Sum (candidate 41849) 1 192 (-1036) := checked (by decide +kernel)
private theorem s41849x1_2 : Sum (candidate 41849) 193 10 808 := checked (by decide +kernel)
private theorem s41849x0_2 : Sum (candidate 41849) 1 202 (-228) := join (a:=1) (n:=192) (m:=10) (z:=(-1036)) (w:=808) s41849x0_1 s41849x1_2
private theorem p41849x0_1 : Sum (page 41849) 0 32 22008 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41849x1_2 : Sum (page 41849) 32 32 (-17776) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41849x0_2 : Sum (page 41849) 0 64 4232 := join (a:=0) (n:=32) (m:=32) (z:=22008) (w:=(-17776)) p41849x0_1 p41849x1_2
private theorem p41849x2_3 : Sum (page 41849) 64 32 (-22598) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41849x3_4 : Sum (page 41849) 96 19 33745 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41849x2_4 : Sum (page 41849) 64 51 11147 := join (a:=64) (n:=32) (m:=19) (z:=(-22598)) (w:=33745) p41849x2_3 p41849x3_4
private theorem p41849x0_4 : Sum (page 41849) 0 115 15379 := join (a:=0) (n:=64) (m:=51) (z:=4232) (w:=11147) p41849x0_2 p41849x2_4
private theorem r41849 : Mixed 41849 41850 := rect_one (certify (K:=202) (blocks:=115) (s:=(-228)) (t:=15379) (by decide +kernel) s41849x0_2 p41849x0_4 (by decide +kernel))
private theorem g41849 : Mixed 41850 41851 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s41851x0_1 : Sum (candidate 41851) 1 192 (-1024) := checked (by decide +kernel)
private theorem s41851x1_2 : Sum (candidate 41851) 193 10 796 := checked (by decide +kernel)
private theorem s41851x0_2 : Sum (candidate 41851) 1 202 (-228) := join (a:=1) (n:=192) (m:=10) (z:=(-1024)) (w:=796) s41851x0_1 s41851x1_2
private theorem p41851x0_1 : Sum (page 41851) 0 32 22034 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41851x1_2 : Sum (page 41851) 32 32 (-17757) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41851x0_2 : Sum (page 41851) 0 64 4277 := join (a:=0) (n:=32) (m:=32) (z:=22034) (w:=(-17757)) p41851x0_1 p41851x1_2
private theorem p41851x2_3 : Sum (page 41851) 64 32 (-22623) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41851x3_4 : Sum (page 41851) 96 19 33725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41851x2_4 : Sum (page 41851) 64 51 11102 := join (a:=64) (n:=32) (m:=19) (z:=(-22623)) (w:=33725) p41851x2_3 p41851x3_4
private theorem p41851x0_4 : Sum (page 41851) 0 115 15379 := join (a:=0) (n:=64) (m:=51) (z:=4277) (w:=11102) p41851x0_2 p41851x2_4
private theorem r41851 : Mixed 41851 41852 := rect_one (certify (K:=202) (blocks:=115) (s:=(-228)) (t:=15379) (by decide +kernel) s41851x0_2 p41851x0_4 (by decide +kernel))
private theorem g41851 : Mixed 41852 41863 := from_sparse (skip_interval (n:=11) (w:=0x85204048082680028080604) (by decide +kernel))
private theorem s41863x0_1 : Sum (candidate 41863) 1 192 (-1017) := checked (by decide +kernel)
private theorem s41863x1_2 : Sum (candidate 41863) 193 10 812 := checked (by decide +kernel)
private theorem s41863x0_2 : Sum (candidate 41863) 1 202 (-205) := join (a:=1) (n:=192) (m:=10) (z:=(-1017)) (w:=812) s41863x0_1 s41863x1_2
private theorem p41863x0_1 : Sum (page 41863) 0 32 21968 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41863x1_2 : Sum (page 41863) 32 32 (-17707) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41863x0_2 : Sum (page 41863) 0 64 4261 := join (a:=0) (n:=32) (m:=32) (z:=21968) (w:=(-17707)) p41863x0_1 p41863x1_2
private theorem p41863x2_3 : Sum (page 41863) 64 32 (-22628) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41863x3_4 : Sum (page 41863) 96 19 33723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41863x2_4 : Sum (page 41863) 64 51 11095 := join (a:=64) (n:=32) (m:=19) (z:=(-22628)) (w:=33723) p41863x2_3 p41863x3_4
private theorem p41863x0_4 : Sum (page 41863) 0 115 15356 := join (a:=0) (n:=64) (m:=51) (z:=4261) (w:=11095) p41863x0_2 p41863x2_4
private theorem r41863 : Mixed 41863 41864 := rect_one (certify (K:=202) (blocks:=115) (s:=(-205)) (t:=15356) (by decide +kernel) s41863x0_2 p41863x0_4 (by decide +kernel))
private theorem g41863 : Mixed 41864 41879 := from_sparse (skip_interval (n:=15) (w:=0x8a204218081a10018092a04038080608) (by decide +kernel))
private theorem s41879x0_1 : Sum (candidate 41879) 1 192 (-944) := checked (by decide +kernel)
private theorem s41879x1_2 : Sum (candidate 41879) 193 10 781 := checked (by decide +kernel)
private theorem s41879x0_2 : Sum (candidate 41879) 1 202 (-163) := join (a:=1) (n:=192) (m:=10) (z:=(-944)) (w:=781) s41879x0_1 s41879x1_2
private theorem p41879x0_1 : Sum (page 41879) 0 32 21982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41879x1_2 : Sum (page 41879) 32 32 (-17767) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41879x0_2 : Sum (page 41879) 0 64 4215 := join (a:=0) (n:=32) (m:=32) (z:=21982) (w:=(-17767)) p41879x0_1 p41879x1_2
private theorem p41879x2_3 : Sum (page 41879) 64 32 (-22665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41879x3_4 : Sum (page 41879) 96 19 33764 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41879x2_4 : Sum (page 41879) 64 51 11099 := join (a:=64) (n:=32) (m:=19) (z:=(-22665)) (w:=33764) p41879x2_3 p41879x3_4
private theorem p41879x0_4 : Sum (page 41879) 0 115 15314 := join (a:=0) (n:=64) (m:=51) (z:=4215) (w:=11099) p41879x0_2 p41879x2_4
private theorem r41879 : Mixed 41879 41880 := rect_one (certify (K:=202) (blocks:=115) (s:=(-163)) (t:=15314) (by decide +kernel) s41879x0_2 p41879x0_4 (by decide +kernel))
private theorem g41879 : Mixed 41880 41887 := from_sparse (skip_interval (n:=7) (w:=0x80a04018080e08) (by decide +kernel))
private theorem s41887x0_1 : Sum (candidate 41887) 1 192 (-1033) := checked (by decide +kernel)
private theorem s41887x1_2 : Sum (candidate 41887) 193 10 770 := checked (by decide +kernel)
private theorem s41887x0_2 : Sum (candidate 41887) 1 202 (-263) := join (a:=1) (n:=192) (m:=10) (z:=(-1033)) (w:=770) s41887x0_1 s41887x1_2
private theorem p41887x0_1 : Sum (page 41887) 0 32 21959 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41887x1_2 : Sum (page 41887) 32 32 (-17727) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41887x0_2 : Sum (page 41887) 0 64 4232 := join (a:=0) (n:=32) (m:=32) (z:=21959) (w:=(-17727)) p41887x0_1 p41887x1_2
private theorem p41887x2_3 : Sum (page 41887) 64 32 (-22590) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41887x3_4 : Sum (page 41887) 96 19 33772 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41887x2_4 : Sum (page 41887) 64 51 11182 := join (a:=64) (n:=32) (m:=19) (z:=(-22590)) (w:=33772) p41887x2_3 p41887x3_4
private theorem p41887x0_4 : Sum (page 41887) 0 115 15414 := join (a:=0) (n:=64) (m:=51) (z:=4232) (w:=11182) p41887x0_2 p41887x2_4
private theorem r41887 : Mixed 41887 41888 := rect_one (certify (K:=202) (blocks:=115) (s:=(-263)) (t:=15414) (by decide +kernel) s41887x0_2 p41887x0_4 (by decide +kernel))
private theorem g41887 : Mixed 41888 41893 := from_sparse (skip_interval (n:=5) (w:=0x4518080620) (by decide +kernel))
private theorem s41893x0_1 : Sum (candidate 41893) 1 192 (-1062) := checked (by decide +kernel)
private theorem s41893x1_2 : Sum (candidate 41893) 193 10 761 := checked (by decide +kernel)
private theorem s41893x0_2 : Sum (candidate 41893) 1 202 (-301) := join (a:=1) (n:=192) (m:=10) (z:=(-1062)) (w:=761) s41893x0_1 s41893x1_2
private theorem p41893x0_1 : Sum (page 41893) 0 32 21960 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41893x1_2 : Sum (page 41893) 32 32 (-17691) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41893x0_2 : Sum (page 41893) 0 64 4269 := join (a:=0) (n:=32) (m:=32) (z:=21960) (w:=(-17691)) p41893x0_1 p41893x1_2
private theorem p41893x2_3 : Sum (page 41893) 64 32 (-22584) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41893x3_4 : Sum (page 41893) 96 19 33767 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41893x2_4 : Sum (page 41893) 64 51 11183 := join (a:=64) (n:=32) (m:=19) (z:=(-22584)) (w:=33767) p41893x2_3 p41893x3_4
private theorem p41893x0_4 : Sum (page 41893) 0 115 15452 := join (a:=0) (n:=64) (m:=51) (z:=4269) (w:=11183) p41893x0_2 p41893x2_4
private theorem r41893 : Mixed 41893 41894 := rect_one (certify (K:=202) (blocks:=115) (s:=(-301)) (t:=15452) (by decide +kernel) s41893x0_2 p41893x0_4 (by decide +kernel))
private theorem g41893 : Mixed 41894 41897 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s41897x0_1 : Sum (candidate 41897) 1 192 (-1058) := checked (by decide +kernel)
private theorem s41897x1_2 : Sum (candidate 41897) 193 10 750 := checked (by decide +kernel)
private theorem s41897x0_2 : Sum (candidate 41897) 1 202 (-308) := join (a:=1) (n:=192) (m:=10) (z:=(-1058)) (w:=750) s41897x0_1 s41897x1_2
private theorem p41897x0_1 : Sum (page 41897) 0 32 21983 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41897x1_2 : Sum (page 41897) 32 32 (-17667) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41897x0_2 : Sum (page 41897) 0 64 4316 := join (a:=0) (n:=32) (m:=32) (z:=21983) (w:=(-17667)) p41897x0_1 p41897x1_2
private theorem p41897x2_3 : Sum (page 41897) 64 32 (-22611) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41897x3_4 : Sum (page 41897) 96 19 33754 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41897x2_4 : Sum (page 41897) 64 51 11143 := join (a:=64) (n:=32) (m:=19) (z:=(-22611)) (w:=33754) p41897x2_3 p41897x3_4
private theorem p41897x0_4 : Sum (page 41897) 0 115 15459 := join (a:=0) (n:=64) (m:=51) (z:=4316) (w:=11143) p41897x0_2 p41897x2_4
private theorem r41897 : Mixed 41897 41898 := rect_one (certify (K:=202) (blocks:=115) (s:=(-308)) (t:=15459) (by decide +kernel) s41897x0_2 p41897x0_4 (by decide +kernel))
private theorem g41897 : Mixed 41898 41903 := from_sparse (skip_interval (n:=5) (w:=0x2018101602) (by decide +kernel))
private theorem s41903x0_1 : Sum (candidate 41903) 1 192 (-1086) := checked (by decide +kernel)
private theorem s41903x1_2 : Sum (candidate 41903) 193 10 753 := checked (by decide +kernel)
private theorem s41903x0_2 : Sum (candidate 41903) 1 202 (-333) := join (a:=1) (n:=192) (m:=10) (z:=(-1086)) (w:=753) s41903x0_1 s41903x1_2
private theorem p41903x0_1 : Sum (page 41903) 0 32 21971 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41903x1_2 : Sum (page 41903) 32 32 (-17691) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41903x0_2 : Sum (page 41903) 0 64 4280 := join (a:=0) (n:=32) (m:=32) (z:=21971) (w:=(-17691)) p41903x0_1 p41903x1_2
private theorem p41903x2_3 : Sum (page 41903) 64 32 (-22559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41903x3_4 : Sum (page 41903) 96 19 33763 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41903x2_4 : Sum (page 41903) 64 51 11204 := join (a:=64) (n:=32) (m:=19) (z:=(-22559)) (w:=33763) p41903x2_3 p41903x3_4
private theorem p41903x0_4 : Sum (page 41903) 0 115 15484 := join (a:=0) (n:=64) (m:=51) (z:=4280) (w:=11204) p41903x0_2 p41903x2_4
private theorem r41903 : Mixed 41903 41904 := rect_one (certify (K:=202) (blocks:=115) (s:=(-333)) (t:=15484) (by decide +kernel) s41903x0_2 p41903x0_4 (by decide +kernel))
private theorem g41903 : Mixed 41904 41911 := from_sparse (skip_interval (n:=7) (w:=0x80e04018080a10) (by decide +kernel))
private theorem s41911x0_1 : Sum (candidate 41911) 1 192 (-1064) := checked (by decide +kernel)
private theorem s41911x1_2 : Sum (candidate 41911) 193 10 758 := checked (by decide +kernel)
private theorem s41911x0_2 : Sum (candidate 41911) 1 202 (-306) := join (a:=1) (n:=192) (m:=10) (z:=(-1064)) (w:=758) s41911x0_1 s41911x1_2
private theorem p41911x0_1 : Sum (page 41911) 0 32 21958 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41911x1_2 : Sum (page 41911) 32 32 (-17725) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41911x0_2 : Sum (page 41911) 0 64 4233 := join (a:=0) (n:=32) (m:=32) (z:=21958) (w:=(-17725)) p41911x0_1 p41911x1_2
private theorem p41911x2_3 : Sum (page 41911) 64 32 (-22529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41911x3_4 : Sum (page 41911) 96 19 33753 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41911x2_4 : Sum (page 41911) 64 51 11224 := join (a:=64) (n:=32) (m:=19) (z:=(-22529)) (w:=33753) p41911x2_3 p41911x3_4
private theorem p41911x0_4 : Sum (page 41911) 0 115 15457 := join (a:=0) (n:=64) (m:=51) (z:=4233) (w:=11224) p41911x0_2 p41911x2_4
private theorem r41911 : Mixed 41911 41912 := rect_one (certify (K:=202) (blocks:=115) (s:=(-306)) (t:=15457) (by decide +kernel) s41911x0_2 p41911x0_4 (by decide +kernel))
private theorem g41911 : Mixed 41912 41927 := from_sparse (skip_interval (n:=15) (w:=0x80604038081640018094e04028081208) (by decide +kernel))
private theorem h0_1 : Mixed 41443 41444 := r41443
private theorem h1_2 : Mixed 41444 41453 := g41443
private theorem h2_3 : Mixed 41453 41454 := r41453
private theorem h1_3 : Mixed 41444 41454 := mixed_join (b:=41453) h1_2 h2_3
private theorem h0_3 : Mixed 41443 41454 := mixed_join (b:=41444) h0_1 h1_3
private theorem h3_4 : Mixed 41454 41467 := g41453
private theorem h4_5 : Mixed 41467 41468 := r41467
private theorem h5_6 : Mixed 41468 41479 := g41467
private theorem h4_6 : Mixed 41467 41479 := mixed_join (b:=41468) h4_5 h5_6
private theorem h3_6 : Mixed 41454 41479 := mixed_join (b:=41467) h3_4 h4_6
private theorem h0_6 : Mixed 41443 41479 := mixed_join (b:=41454) h0_3 h3_6
private theorem h6_7 : Mixed 41479 41480 := r41479
private theorem h7_8 : Mixed 41480 41491 := g41479
private theorem h8_9 : Mixed 41491 41492 := r41491
private theorem h7_9 : Mixed 41480 41492 := mixed_join (b:=41491) h7_8 h8_9
private theorem h6_9 : Mixed 41479 41492 := mixed_join (b:=41480) h6_7 h7_9
private theorem h9_10 : Mixed 41492 41507 := g41491
private theorem h10_11 : Mixed 41507 41508 := r41507
private theorem h11_12 : Mixed 41508 41513 := g41507
private theorem h10_12 : Mixed 41507 41513 := mixed_join (b:=41508) h10_11 h11_12
private theorem h9_12 : Mixed 41492 41513 := mixed_join (b:=41507) h9_10 h10_12
private theorem h6_12 : Mixed 41479 41513 := mixed_join (b:=41492) h6_9 h9_12
private theorem h0_12 : Mixed 41443 41513 := mixed_join (b:=41479) h0_6 h6_12
private theorem h12_13 : Mixed 41513 41514 := r41513
private theorem h13_14 : Mixed 41514 41519 := g41513
private theorem h14_15 : Mixed 41519 41520 := r41519
private theorem h13_15 : Mixed 41514 41520 := mixed_join (b:=41519) h13_14 h14_15
private theorem h12_15 : Mixed 41513 41520 := mixed_join (b:=41514) h12_13 h13_15
private theorem h15_16 : Mixed 41520 41521 := g41519
private theorem h16_17 : Mixed 41521 41522 := r41521
private theorem h17_18 : Mixed 41522 41539 := g41521
private theorem h16_18 : Mixed 41521 41539 := mixed_join (b:=41522) h16_17 h17_18
private theorem h15_18 : Mixed 41520 41539 := mixed_join (b:=41521) h15_16 h16_18
private theorem h12_18 : Mixed 41513 41539 := mixed_join (b:=41520) h12_15 h15_18
private theorem h18_19 : Mixed 41539 41540 := r41539
private theorem h19_20 : Mixed 41540 41543 := g41539
private theorem h20_21 : Mixed 41543 41544 := r41543
private theorem h19_21 : Mixed 41540 41544 := mixed_join (b:=41543) h19_20 h20_21
private theorem h18_21 : Mixed 41539 41544 := mixed_join (b:=41540) h18_19 h19_21
private theorem h21_22 : Mixed 41544 41549 := g41543
private theorem h22_23 : Mixed 41549 41550 := r41549
private theorem h23_24 : Mixed 41550 41579 := g41549
private theorem h22_24 : Mixed 41549 41579 := mixed_join (b:=41550) h22_23 h23_24
private theorem h21_24 : Mixed 41544 41579 := mixed_join (b:=41549) h21_22 h22_24
private theorem h18_24 : Mixed 41539 41579 := mixed_join (b:=41544) h18_21 h21_24
private theorem h12_24 : Mixed 41513 41579 := mixed_join (b:=41539) h12_18 h18_24
private theorem h0_24 : Mixed 41443 41579 := mixed_join (b:=41513) h0_12 h12_24
private theorem h24_25 : Mixed 41579 41580 := r41579
private theorem h25_26 : Mixed 41580 41593 := g41579
private theorem h26_27 : Mixed 41593 41594 := r41593
private theorem h25_27 : Mixed 41580 41594 := mixed_join (b:=41593) h25_26 h26_27
private theorem h24_27 : Mixed 41579 41594 := mixed_join (b:=41580) h24_25 h25_27
private theorem h27_28 : Mixed 41594 41597 := g41593
private theorem h28_29 : Mixed 41597 41598 := r41597
private theorem h29_30 : Mixed 41598 41603 := g41597
private theorem h28_30 : Mixed 41597 41603 := mixed_join (b:=41598) h28_29 h29_30
private theorem h27_30 : Mixed 41594 41603 := mixed_join (b:=41597) h27_28 h28_30
private theorem h24_30 : Mixed 41579 41603 := mixed_join (b:=41594) h24_27 h27_30
private theorem h30_31 : Mixed 41603 41604 := r41603
private theorem h31_32 : Mixed 41604 41609 := g41603
private theorem h32_33 : Mixed 41609 41610 := r41609
private theorem h31_33 : Mixed 41604 41610 := mixed_join (b:=41609) h31_32 h32_33
private theorem h30_33 : Mixed 41603 41610 := mixed_join (b:=41604) h30_31 h31_33
private theorem h33_34 : Mixed 41610 41611 := g41609
private theorem h34_35 : Mixed 41611 41612 := r41611
private theorem h35_36 : Mixed 41612 41617 := g41611
private theorem h34_36 : Mixed 41611 41617 := mixed_join (b:=41612) h34_35 h35_36
private theorem h33_36 : Mixed 41610 41617 := mixed_join (b:=41611) h33_34 h34_36
private theorem h30_36 : Mixed 41603 41617 := mixed_join (b:=41610) h30_33 h33_36
private theorem h24_36 : Mixed 41579 41617 := mixed_join (b:=41603) h24_30 h30_36
private theorem h36_37 : Mixed 41617 41618 := r41617
private theorem h37_38 : Mixed 41618 41621 := g41617
private theorem h38_39 : Mixed 41621 41622 := r41621
private theorem h37_39 : Mixed 41618 41622 := mixed_join (b:=41621) h37_38 h38_39
private theorem h36_39 : Mixed 41617 41622 := mixed_join (b:=41618) h36_37 h37_39
private theorem h39_40 : Mixed 41622 41627 := g41621
private theorem h40_41 : Mixed 41627 41628 := r41627
private theorem h41_42 : Mixed 41628 41641 := g41627
private theorem h40_42 : Mixed 41627 41641 := mixed_join (b:=41628) h40_41 h41_42
private theorem h39_42 : Mixed 41622 41641 := mixed_join (b:=41627) h39_40 h40_42
private theorem h36_42 : Mixed 41617 41641 := mixed_join (b:=41622) h36_39 h39_42
private theorem h42_43 : Mixed 41641 41642 := r41641
private theorem h43_44 : Mixed 41642 41647 := g41641
private theorem h44_45 : Mixed 41647 41648 := r41647
private theorem h43_45 : Mixed 41642 41648 := mixed_join (b:=41647) h43_44 h44_45
private theorem h42_45 : Mixed 41641 41648 := mixed_join (b:=41642) h42_43 h43_45
private theorem h45_46 : Mixed 41648 41651 := g41647
private theorem h46_47 : Mixed 41651 41652 := r41651
private theorem h47_48 : Mixed 41652 41659 := g41651
private theorem h46_48 : Mixed 41651 41659 := mixed_join (b:=41652) h46_47 h47_48
private theorem h45_48 : Mixed 41648 41659 := mixed_join (b:=41651) h45_46 h46_48
private theorem h42_48 : Mixed 41641 41659 := mixed_join (b:=41648) h42_45 h45_48
private theorem h36_48 : Mixed 41617 41659 := mixed_join (b:=41641) h36_42 h42_48
private theorem h24_48 : Mixed 41579 41659 := mixed_join (b:=41617) h24_36 h36_48
private theorem h0_48 : Mixed 41443 41659 := mixed_join (b:=41579) h0_24 h24_48
private theorem h48_49 : Mixed 41659 41660 := r41659
private theorem h49_50 : Mixed 41660 41669 := g41659
private theorem h50_51 : Mixed 41669 41670 := r41669
private theorem h49_51 : Mixed 41660 41670 := mixed_join (b:=41669) h49_50 h50_51
private theorem h48_51 : Mixed 41659 41670 := mixed_join (b:=41660) h48_49 h49_51
private theorem h51_52 : Mixed 41670 41681 := g41669
private theorem h52_53 : Mixed 41681 41682 := r41681
private theorem h53_54 : Mixed 41682 41687 := g41681
private theorem h52_54 : Mixed 41681 41687 := mixed_join (b:=41682) h52_53 h53_54
private theorem h51_54 : Mixed 41670 41687 := mixed_join (b:=41681) h51_52 h52_54
private theorem h48_54 : Mixed 41659 41687 := mixed_join (b:=41670) h48_51 h51_54
private theorem h54_55 : Mixed 41687 41688 := r41687
private theorem h55_56 : Mixed 41688 41719 := g41687
private theorem h56_57 : Mixed 41719 41720 := r41719
private theorem h55_57 : Mixed 41688 41720 := mixed_join (b:=41719) h55_56 h56_57
private theorem h54_57 : Mixed 41687 41720 := mixed_join (b:=41688) h54_55 h55_57
private theorem h57_58 : Mixed 41720 41729 := g41719
private theorem h58_59 : Mixed 41729 41730 := r41729
private theorem h59_60 : Mixed 41730 41737 := g41729
private theorem h58_60 : Mixed 41729 41737 := mixed_join (b:=41730) h58_59 h59_60
private theorem h57_60 : Mixed 41720 41737 := mixed_join (b:=41729) h57_58 h58_60
private theorem h54_60 : Mixed 41687 41737 := mixed_join (b:=41720) h54_57 h57_60
private theorem h48_60 : Mixed 41659 41737 := mixed_join (b:=41687) h48_54 h54_60
private theorem h60_61 : Mixed 41737 41738 := r41737
private theorem h61_62 : Mixed 41738 41759 := g41737
private theorem h62_63 : Mixed 41759 41760 := r41759
private theorem h61_63 : Mixed 41738 41760 := mixed_join (b:=41759) h61_62 h62_63
private theorem h60_63 : Mixed 41737 41760 := mixed_join (b:=41738) h60_61 h61_63
private theorem h63_64 : Mixed 41760 41761 := g41759
private theorem h64_65 : Mixed 41761 41762 := r41761
private theorem h65_66 : Mixed 41762 41771 := g41761
private theorem h64_66 : Mixed 41761 41771 := mixed_join (b:=41762) h64_65 h65_66
private theorem h63_66 : Mixed 41760 41771 := mixed_join (b:=41761) h63_64 h64_66
private theorem h60_66 : Mixed 41737 41771 := mixed_join (b:=41760) h60_63 h63_66
private theorem h66_67 : Mixed 41771 41772 := r41771
private theorem h67_68 : Mixed 41772 41777 := g41771
private theorem h68_69 : Mixed 41777 41778 := r41777
private theorem h67_69 : Mixed 41772 41778 := mixed_join (b:=41777) h67_68 h68_69
private theorem h66_69 : Mixed 41771 41778 := mixed_join (b:=41772) h66_67 h67_69
private theorem h69_70 : Mixed 41778 41801 := g41777
private theorem h70_71 : Mixed 41801 41802 := r41801
private theorem h71_72 : Mixed 41802 41809 := g41801
private theorem h70_72 : Mixed 41801 41809 := mixed_join (b:=41802) h70_71 h71_72
private theorem h69_72 : Mixed 41778 41809 := mixed_join (b:=41801) h69_70 h70_72
private theorem h66_72 : Mixed 41771 41809 := mixed_join (b:=41778) h66_69 h69_72
private theorem h60_72 : Mixed 41737 41809 := mixed_join (b:=41771) h60_66 h66_72
private theorem h48_72 : Mixed 41659 41809 := mixed_join (b:=41737) h48_60 h60_72
private theorem h72_73 : Mixed 41809 41810 := r41809
private theorem h73_74 : Mixed 41810 41813 := g41809
private theorem h74_75 : Mixed 41813 41814 := r41813
private theorem h73_75 : Mixed 41810 41814 := mixed_join (b:=41813) h73_74 h74_75
private theorem h72_75 : Mixed 41809 41814 := mixed_join (b:=41810) h72_73 h73_75
private theorem h75_76 : Mixed 41814 41843 := g41813
private theorem h76_77 : Mixed 41843 41844 := r41843
private theorem h77_78 : Mixed 41844 41849 := g41843
private theorem h76_78 : Mixed 41843 41849 := mixed_join (b:=41844) h76_77 h77_78
private theorem h75_78 : Mixed 41814 41849 := mixed_join (b:=41843) h75_76 h76_78
private theorem h72_78 : Mixed 41809 41849 := mixed_join (b:=41814) h72_75 h75_78
private theorem h78_79 : Mixed 41849 41850 := r41849
private theorem h79_80 : Mixed 41850 41851 := g41849
private theorem h80_81 : Mixed 41851 41852 := r41851
private theorem h79_81 : Mixed 41850 41852 := mixed_join (b:=41851) h79_80 h80_81
private theorem h78_81 : Mixed 41849 41852 := mixed_join (b:=41850) h78_79 h79_81
private theorem h81_82 : Mixed 41852 41863 := g41851
private theorem h82_83 : Mixed 41863 41864 := r41863
private theorem h83_84 : Mixed 41864 41879 := g41863
private theorem h82_84 : Mixed 41863 41879 := mixed_join (b:=41864) h82_83 h83_84
private theorem h81_84 : Mixed 41852 41879 := mixed_join (b:=41863) h81_82 h82_84
private theorem h78_84 : Mixed 41849 41879 := mixed_join (b:=41852) h78_81 h81_84
private theorem h72_84 : Mixed 41809 41879 := mixed_join (b:=41849) h72_78 h78_84
private theorem h84_85 : Mixed 41879 41880 := r41879
private theorem h85_86 : Mixed 41880 41887 := g41879
private theorem h86_87 : Mixed 41887 41888 := r41887
private theorem h85_87 : Mixed 41880 41888 := mixed_join (b:=41887) h85_86 h86_87
private theorem h84_87 : Mixed 41879 41888 := mixed_join (b:=41880) h84_85 h85_87
private theorem h87_88 : Mixed 41888 41893 := g41887
private theorem h88_89 : Mixed 41893 41894 := r41893
private theorem h89_90 : Mixed 41894 41897 := g41893
private theorem h88_90 : Mixed 41893 41897 := mixed_join (b:=41894) h88_89 h89_90
private theorem h87_90 : Mixed 41888 41897 := mixed_join (b:=41893) h87_88 h88_90
private theorem h84_90 : Mixed 41879 41897 := mixed_join (b:=41888) h84_87 h87_90
private theorem h90_91 : Mixed 41897 41898 := r41897
private theorem h91_92 : Mixed 41898 41903 := g41897
private theorem h92_93 : Mixed 41903 41904 := r41903
private theorem h91_93 : Mixed 41898 41904 := mixed_join (b:=41903) h91_92 h92_93
private theorem h90_93 : Mixed 41897 41904 := mixed_join (b:=41898) h90_91 h91_93
private theorem h93_94 : Mixed 41904 41911 := g41903
private theorem h94_95 : Mixed 41911 41912 := r41911
private theorem h95_96 : Mixed 41912 41927 := g41911
private theorem h94_96 : Mixed 41911 41927 := mixed_join (b:=41912) h94_95 h95_96
private theorem h93_96 : Mixed 41904 41927 := mixed_join (b:=41911) h93_94 h94_96
private theorem h90_96 : Mixed 41897 41927 := mixed_join (b:=41904) h90_93 h93_96
private theorem h84_96 : Mixed 41879 41927 := mixed_join (b:=41897) h84_90 h90_96
private theorem h72_96 : Mixed 41809 41927 := mixed_join (b:=41879) h72_84 h84_96
private theorem h48_96 : Mixed 41659 41927 := mixed_join (b:=41809) h48_72 h72_96
private theorem h0_96 : Mixed 41443 41927 := mixed_join (b:=41659) h0_48 h48_96
public theorem rows : Mixed 41443 41927 := h0_96
end ButheNumeric.Rect.RectGroup092
