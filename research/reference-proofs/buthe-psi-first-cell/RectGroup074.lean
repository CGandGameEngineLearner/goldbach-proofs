module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup074
private theorem s32401x0_1 : Sum (candidate 32401) 1 192 698 := checked (by decide +kernel)
private theorem s32401x1_2 : Sum (candidate 32401) 193 38 (-2330) := checked (by decide +kernel)
private theorem s32401x0_2 : Sum (candidate 32401) 1 230 (-1632) := join (a:=1) (n:=192) (m:=38) (z:=698) (w:=(-2330)) s32401x0_1 s32401x1_2
private theorem p32401x0_1 : Sum (page 32401) 0 32 28460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32401x1_2 : Sum (page 32401) 32 32 (-22896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32401x0_2 : Sum (page 32401) 0 64 5564 := join (a:=0) (n:=32) (m:=32) (z:=28460) (w:=(-22896)) p32401x0_1 p32401x1_2
private theorem p32401x2_3 : Sum (page 32401) 64 32 (-29262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32401x3_4 : Sum (page 32401) 96 32 20726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32401x4_5 : Sum (page 32401) 128 3 2305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32401x3_5 : Sum (page 32401) 96 35 23031 := join (a:=96) (n:=32) (m:=3) (z:=20726) (w:=2305) p32401x3_4 p32401x4_5
private theorem p32401x2_5 : Sum (page 32401) 64 67 (-6231) := join (a:=64) (n:=32) (m:=35) (z:=(-29262)) (w:=23031) p32401x2_3 p32401x3_5
private theorem p32401x0_5 : Sum (page 32401) 0 131 (-667) := join (a:=0) (n:=64) (m:=67) (z:=5564) (w:=(-6231)) p32401x0_2 p32401x2_5
private theorem r32401 : Mixed 32401 32402 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1632)) (t:=(-667)) (by decide +kernel) s32401x0_2 p32401x0_5 (by decide +kernel))
private theorem g32401 : Mixed 32402 32411 := from_sparse (skip_interval (n:=9) (w:=0x2048202e02028100602) (by decide +kernel))
private theorem s32411x0_1 : Sum (candidate 32411) 1 192 704 := checked (by decide +kernel)
private theorem s32411x1_2 : Sum (candidate 32411) 193 38 (-2367) := checked (by decide +kernel)
private theorem s32411x0_2 : Sum (candidate 32411) 1 230 (-1663) := join (a:=1) (n:=192) (m:=38) (z:=704) (w:=(-2367)) s32411x0_1 s32411x1_2
private theorem p32411x0_1 : Sum (page 32411) 0 32 28388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32411x1_2 : Sum (page 32411) 32 32 (-22858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32411x0_2 : Sum (page 32411) 0 64 5530 := join (a:=0) (n:=32) (m:=32) (z:=28388) (w:=(-22858)) p32411x0_1 p32411x1_2
private theorem p32411x2_3 : Sum (page 32411) 64 32 (-29189) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32411x3_4 : Sum (page 32411) 96 32 20718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32411x4_5 : Sum (page 32411) 128 3 2305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32411x3_5 : Sum (page 32411) 96 35 23023 := join (a:=96) (n:=32) (m:=3) (z:=20718) (w:=2305) p32411x3_4 p32411x4_5
private theorem p32411x2_5 : Sum (page 32411) 64 67 (-6166) := join (a:=64) (n:=32) (m:=35) (z:=(-29189)) (w:=23023) p32411x2_3 p32411x3_5
private theorem p32411x0_5 : Sum (page 32411) 0 131 (-636) := join (a:=0) (n:=64) (m:=67) (z:=5530) (w:=(-6166)) p32411x0_2 p32411x2_5
private theorem r32411 : Mixed 32411 32412 := rect_one (certify (K:=230) (blocks:=131) (s:=(-1663)) (t:=(-636)) (by decide +kernel) s32411x0_2 p32411x0_5 (by decide +kernel))
private theorem g32411 : Mixed 32412 32413 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s32413x0_1 : Sum (candidate 32413) 1 192 688 := checked (by decide +kernel)
private theorem s32413x1_2 : Sum (candidate 32413) 193 37 (-2331) := checked (by decide +kernel)
private theorem s32413x0_2 : Sum (candidate 32413) 1 229 (-1643) := join (a:=1) (n:=192) (m:=37) (z:=688) (w:=(-2331)) s32413x0_1 s32413x1_2
private theorem p32413x0_1 : Sum (page 32413) 0 32 28381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32413x1_2 : Sum (page 32413) 32 32 (-22876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32413x0_2 : Sum (page 32413) 0 64 5505 := join (a:=0) (n:=32) (m:=32) (z:=28381) (w:=(-22876)) p32413x0_1 p32413x1_2
private theorem p32413x2_3 : Sum (page 32413) 64 32 (-29172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32413x3_4 : Sum (page 32413) 96 32 20726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32413x4_5 : Sum (page 32413) 128 3 2295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32413x3_5 : Sum (page 32413) 96 35 23021 := join (a:=96) (n:=32) (m:=3) (z:=20726) (w:=2295) p32413x3_4 p32413x4_5
private theorem p32413x2_5 : Sum (page 32413) 64 67 (-6151) := join (a:=64) (n:=32) (m:=35) (z:=(-29172)) (w:=23021) p32413x2_3 p32413x3_5
private theorem p32413x0_5 : Sum (page 32413) 0 131 (-646) := join (a:=0) (n:=64) (m:=67) (z:=5505) (w:=(-6151)) p32413x0_2 p32413x2_5
private theorem r32413 : Mixed 32413 32414 := rect_one (certify (K:=229) (blocks:=131) (s:=(-1643)) (t:=(-646)) (by decide +kernel) s32413x0_2 p32413x0_5 (by decide +kernel))
private theorem g32413 : Mixed 32414 32423 := from_sparse (skip_interval (n:=9) (w:=0x2018102202038800602) (by decide +kernel))
private theorem s32423x0_1 : Sum (candidate 32423) 1 192 733 := checked (by decide +kernel)
private theorem s32423x1_2 : Sum (candidate 32423) 193 37 (-2364) := checked (by decide +kernel)
private theorem s32423x0_2 : Sum (candidate 32423) 1 229 (-1631) := join (a:=1) (n:=192) (m:=37) (z:=733) (w:=(-2364)) s32423x0_1 s32423x1_2
private theorem p32423x0_1 : Sum (page 32423) 0 32 28424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32423x1_2 : Sum (page 32423) 32 32 (-22914) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32423x0_2 : Sum (page 32423) 0 64 5510 := join (a:=0) (n:=32) (m:=32) (z:=28424) (w:=(-22914)) p32423x0_1 p32423x1_2
private theorem p32423x2_3 : Sum (page 32423) 64 32 (-29183) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32423x3_4 : Sum (page 32423) 96 32 20712 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32423x4_5 : Sum (page 32423) 128 3 2303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32423x3_5 : Sum (page 32423) 96 35 23015 := join (a:=96) (n:=32) (m:=3) (z:=20712) (w:=2303) p32423x3_4 p32423x4_5
private theorem p32423x2_5 : Sum (page 32423) 64 67 (-6168) := join (a:=64) (n:=32) (m:=35) (z:=(-29183)) (w:=23015) p32423x2_3 p32423x3_5
private theorem p32423x0_5 : Sum (page 32423) 0 131 (-658) := join (a:=0) (n:=64) (m:=67) (z:=5510) (w:=(-6168)) p32423x0_2 p32423x2_5
private theorem r32423 : Mixed 32423 32424 := rect_one (certify (K:=229) (blocks:=131) (s:=(-1631)) (t:=(-658)) (by decide +kernel) s32423x0_2 p32423x0_5 (by decide +kernel))
private theorem g32423 : Mixed 32424 32429 := from_sparse (skip_interval (n:=5) (w:=0x40d8083208) (by decide +kernel))
private theorem s32429x0_1 : Sum (candidate 32429) 1 192 712 := checked (by decide +kernel)
private theorem s32429x1_2 : Sum (candidate 32429) 193 37 (-2335) := checked (by decide +kernel)
private theorem s32429x0_2 : Sum (candidate 32429) 1 229 (-1623) := join (a:=1) (n:=192) (m:=37) (z:=712) (w:=(-2335)) s32429x0_1 s32429x1_2
private theorem p32429x0_1 : Sum (page 32429) 0 32 28355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32429x1_2 : Sum (page 32429) 32 32 (-22848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32429x0_2 : Sum (page 32429) 0 64 5507 := join (a:=0) (n:=32) (m:=32) (z:=28355) (w:=(-22848)) p32429x0_1 p32429x1_2
private theorem p32429x2_3 : Sum (page 32429) 64 32 (-29196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32429x3_4 : Sum (page 32429) 96 32 20722 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32429x4_5 : Sum (page 32429) 128 3 2301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32429x3_5 : Sum (page 32429) 96 35 23023 := join (a:=96) (n:=32) (m:=3) (z:=20722) (w:=2301) p32429x3_4 p32429x4_5
private theorem p32429x2_5 : Sum (page 32429) 64 67 (-6173) := join (a:=64) (n:=32) (m:=35) (z:=(-29196)) (w:=23023) p32429x2_3 p32429x3_5
private theorem p32429x0_5 : Sum (page 32429) 0 131 (-666) := join (a:=0) (n:=64) (m:=67) (z:=5507) (w:=(-6173)) p32429x0_2 p32429x2_5
private theorem r32429 : Mixed 32429 32430 := rect_one (certify (K:=229) (blocks:=131) (s:=(-1623)) (t:=(-666)) (by decide +kernel) s32429x0_2 p32429x0_5 (by decide +kernel))
private theorem g32429 : Mixed 32430 32441 := from_sparse (skip_interval (n:=11) (w:=0x200602518100a02018400e02) (by decide +kernel))
private theorem s32441x0_1 : Sum (candidate 32441) 1 192 777 := checked (by decide +kernel)
private theorem s32441x1_2 : Sum (candidate 32441) 193 37 (-2390) := checked (by decide +kernel)
private theorem s32441x0_2 : Sum (candidate 32441) 1 229 (-1613) := join (a:=1) (n:=192) (m:=37) (z:=777) (w:=(-2390)) s32441x0_1 s32441x1_2
private theorem p32441x0_1 : Sum (page 32441) 0 32 28406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32441x1_2 : Sum (page 32441) 32 32 (-22925) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32441x0_2 : Sum (page 32441) 0 64 5481 := join (a:=0) (n:=32) (m:=32) (z:=28406) (w:=(-22925)) p32441x0_1 p32441x1_2
private theorem p32441x2_3 : Sum (page 32441) 64 32 (-29195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32441x3_4 : Sum (page 32441) 96 32 20729 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32441x4_5 : Sum (page 32441) 128 3 2309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32441x3_5 : Sum (page 32441) 96 35 23038 := join (a:=96) (n:=32) (m:=3) (z:=20729) (w:=2309) p32441x3_4 p32441x4_5
private theorem p32441x2_5 : Sum (page 32441) 64 67 (-6157) := join (a:=64) (n:=32) (m:=35) (z:=(-29195)) (w:=23038) p32441x2_3 p32441x3_5
private theorem p32441x0_5 : Sum (page 32441) 0 131 (-676) := join (a:=0) (n:=64) (m:=67) (z:=5481) (w:=(-6157)) p32441x0_2 p32441x2_5
private theorem r32441 : Mixed 32441 32442 := rect_one (certify (K:=229) (blocks:=131) (s:=(-1613)) (t:=(-676)) (by decide +kernel) s32441x0_2 p32441x0_5 (by decide +kernel))
private theorem g32441 : Mixed 32442 32443 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32443x0_1 : Sum (candidate 32443) 1 192 796 := checked (by decide +kernel)
private theorem s32443x1_2 : Sum (candidate 32443) 193 37 (-2398) := checked (by decide +kernel)
private theorem s32443x0_2 : Sum (candidate 32443) 1 229 (-1602) := join (a:=1) (n:=192) (m:=37) (z:=796) (w:=(-2398)) s32443x0_1 s32443x1_2
private theorem p32443x0_1 : Sum (page 32443) 0 32 28352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32443x1_2 : Sum (page 32443) 32 32 (-22909) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32443x0_2 : Sum (page 32443) 0 64 5443 := join (a:=0) (n:=32) (m:=32) (z:=28352) (w:=(-22909)) p32443x0_1 p32443x1_2
private theorem p32443x2_3 : Sum (page 32443) 64 32 (-29192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32443x3_4 : Sum (page 32443) 96 32 20754 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32443x4_5 : Sum (page 32443) 128 3 2308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32443x3_5 : Sum (page 32443) 96 35 23062 := join (a:=96) (n:=32) (m:=3) (z:=20754) (w:=2308) p32443x3_4 p32443x4_5
private theorem p32443x2_5 : Sum (page 32443) 64 67 (-6130) := join (a:=64) (n:=32) (m:=35) (z:=(-29192)) (w:=23062) p32443x2_3 p32443x3_5
private theorem p32443x0_5 : Sum (page 32443) 0 131 (-687) := join (a:=0) (n:=64) (m:=67) (z:=5443) (w:=(-6130)) p32443x0_2 p32443x2_5
private theorem r32443 : Mixed 32443 32444 := rect_one (certify (K:=229) (blocks:=131) (s:=(-1602)) (t:=(-687)) (by decide +kernel) s32443x0_2 p32443x0_5 (by decide +kernel))
private theorem g32443 : Mixed 32444 32467 := from_sparse (skip_interval (n:=23) (w:=0x80a10048081604038080608028082204018084a40238081204) (by decide +kernel))
private theorem s32467x0_1 : Sum (candidate 32467) 1 192 759 := checked (by decide +kernel)
private theorem s32467x1_2 : Sum (candidate 32467) 193 37 (-2388) := checked (by decide +kernel)
private theorem s32467x0_2 : Sum (candidate 32467) 1 229 (-1629) := join (a:=1) (n:=192) (m:=37) (z:=759) (w:=(-2388)) s32467x0_1 s32467x1_2
private theorem p32467x0_1 : Sum (page 32467) 0 32 28351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32467x1_2 : Sum (page 32467) 32 32 (-22802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32467x0_2 : Sum (page 32467) 0 64 5549 := join (a:=0) (n:=32) (m:=32) (z:=28351) (w:=(-22802)) p32467x0_1 p32467x1_2
private theorem p32467x2_3 : Sum (page 32467) 64 32 (-29163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32467x3_4 : Sum (page 32467) 96 32 20648 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32467x4_5 : Sum (page 32467) 128 3 2306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32467x3_5 : Sum (page 32467) 96 35 22954 := join (a:=96) (n:=32) (m:=3) (z:=20648) (w:=2306) p32467x3_4 p32467x4_5
private theorem p32467x2_5 : Sum (page 32467) 64 67 (-6209) := join (a:=64) (n:=32) (m:=35) (z:=(-29163)) (w:=22954) p32467x2_3 p32467x3_5
private theorem p32467x0_5 : Sum (page 32467) 0 131 (-660) := join (a:=0) (n:=64) (m:=67) (z:=5549) (w:=(-6209)) p32467x0_2 p32467x2_5
private theorem r32467 : Mixed 32467 32468 := rect_one (certify (K:=229) (blocks:=131) (s:=(-1629)) (t:=(-660)) (by decide +kernel) s32467x0_2 p32467x0_5 (by decide +kernel))
private theorem g32467 : Mixed 32468 32479 := from_sparse (skip_interval (n:=11) (w:=0x85e04018080e08098080604) (by decide +kernel))
private theorem s32479x0_1 : Sum (candidate 32479) 1 192 726 := checked (by decide +kernel)
private theorem s32479x1_2 : Sum (candidate 32479) 193 37 (-2299) := checked (by decide +kernel)
private theorem s32479x0_2 : Sum (candidate 32479) 1 229 (-1573) := join (a:=1) (n:=192) (m:=37) (z:=726) (w:=(-2299)) s32479x0_1 s32479x1_2
private theorem p32479x0_1 : Sum (page 32479) 0 32 28358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32479x1_2 : Sum (page 32479) 32 32 (-22809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32479x0_2 : Sum (page 32479) 0 64 5549 := join (a:=0) (n:=32) (m:=32) (z:=28358) (w:=(-22809)) p32479x0_1 p32479x1_2
private theorem p32479x2_3 : Sum (page 32479) 64 32 (-29216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32479x3_4 : Sum (page 32479) 96 32 20660 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32479x4_5 : Sum (page 32479) 128 3 2291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32479x3_5 : Sum (page 32479) 96 35 22951 := join (a:=96) (n:=32) (m:=3) (z:=20660) (w:=2291) p32479x3_4 p32479x4_5
private theorem p32479x2_5 : Sum (page 32479) 64 67 (-6265) := join (a:=64) (n:=32) (m:=35) (z:=(-29216)) (w:=22951) p32479x2_3 p32479x3_5
private theorem p32479x0_5 : Sum (page 32479) 0 131 (-716) := join (a:=0) (n:=64) (m:=67) (z:=5549) (w:=(-6265)) p32479x0_2 p32479x2_5
private theorem r32479 : Mixed 32479 32480 := rect_one (certify (K:=229) (blocks:=131) (s:=(-1573)) (t:=(-716)) (by decide +kernel) s32479x0_2 p32479x0_5 (by decide +kernel))
private theorem g32479 : Mixed 32480 32491 := from_sparse (skip_interval (n:=11) (w:=0x86a08018080a0405808a220) (by decide +kernel))
private theorem s32491x0_1 : Sum (candidate 32491) 1 192 752 := checked (by decide +kernel)
private theorem s32491x1_2 : Sum (candidate 32491) 193 37 (-2302) := checked (by decide +kernel)
private theorem s32491x0_2 : Sum (candidate 32491) 1 229 (-1550) := join (a:=1) (n:=192) (m:=37) (z:=752) (w:=(-2302)) s32491x0_1 s32491x1_2
private theorem p32491x0_1 : Sum (page 32491) 0 32 28329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32491x1_2 : Sum (page 32491) 32 32 (-22850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32491x0_2 : Sum (page 32491) 0 64 5479 := join (a:=0) (n:=32) (m:=32) (z:=28329) (w:=(-22850)) p32491x0_1 p32491x1_2
private theorem p32491x2_3 : Sum (page 32491) 64 32 (-29162) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32491x3_4 : Sum (page 32491) 96 32 20647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32491x4_5 : Sum (page 32491) 128 3 2297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32491x3_5 : Sum (page 32491) 96 35 22944 := join (a:=96) (n:=32) (m:=3) (z:=20647) (w:=2297) p32491x3_4 p32491x4_5
private theorem p32491x2_5 : Sum (page 32491) 64 67 (-6218) := join (a:=64) (n:=32) (m:=35) (z:=(-29162)) (w:=22944) p32491x2_3 p32491x3_5
private theorem p32491x0_5 : Sum (page 32491) 0 131 (-739) := join (a:=0) (n:=64) (m:=67) (z:=5479) (w:=(-6218)) p32491x0_2 p32491x2_5
private theorem r32491 : Mixed 32491 32492 := rect_one (certify (K:=229) (blocks:=131) (s:=(-1550)) (t:=(-739)) (by decide +kernel) s32491x0_2 p32491x0_5 (by decide +kernel))
private theorem g32491 : Mixed 32492 32497 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s32497x0_1 : Sum (candidate 32497) 1 192 702 := checked (by decide +kernel)
private theorem s32497x1_2 : Sum (candidate 32497) 193 37 (-2282) := checked (by decide +kernel)
private theorem s32497x0_2 : Sum (candidate 32497) 1 229 (-1580) := join (a:=1) (n:=192) (m:=37) (z:=702) (w:=(-2282)) s32497x0_1 s32497x1_2
private theorem p32497x0_1 : Sum (page 32497) 0 32 28347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32497x1_2 : Sum (page 32497) 32 32 (-22858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32497x0_2 : Sum (page 32497) 0 64 5489 := join (a:=0) (n:=32) (m:=32) (z:=28347) (w:=(-22858)) p32497x0_1 p32497x1_2
private theorem p32497x2_3 : Sum (page 32497) 64 32 (-29164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32497x3_4 : Sum (page 32497) 96 32 20669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32497x4_5 : Sum (page 32497) 128 3 2297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32497x3_5 : Sum (page 32497) 96 35 22966 := join (a:=96) (n:=32) (m:=3) (z:=20669) (w:=2297) p32497x3_4 p32497x4_5
private theorem p32497x2_5 : Sum (page 32497) 64 67 (-6198) := join (a:=64) (n:=32) (m:=35) (z:=(-29164)) (w:=22966) p32497x2_3 p32497x3_5
private theorem p32497x0_5 : Sum (page 32497) 0 131 (-709) := join (a:=0) (n:=64) (m:=67) (z:=5489) (w:=(-6198)) p32497x0_2 p32497x2_5
private theorem r32497 : Mixed 32497 32498 := rect_one (certify (K:=229) (blocks:=131) (s:=(-1580)) (t:=(-709)) (by decide +kernel) s32497x0_2 p32497x0_5 (by decide +kernel))
private theorem g32497 : Mixed 32498 32503 := from_sparse (skip_interval (n:=5) (w:=0x2038101202) (by decide +kernel))
private theorem s32503x0_1 : Sum (candidate 32503) 1 192 630 := checked (by decide +kernel)
private theorem s32503x1_2 : Sum (candidate 32503) 193 39 (-2356) := checked (by decide +kernel)
private theorem s32503x0_2 : Sum (candidate 32503) 1 231 (-1726) := join (a:=1) (n:=192) (m:=39) (z:=630) (w:=(-2356)) s32503x0_1 s32503x1_2
private theorem p32503x0_1 : Sum (page 32503) 0 32 28323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32503x1_2 : Sum (page 32503) 32 32 (-22832) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32503x0_2 : Sum (page 32503) 0 64 5491 := join (a:=0) (n:=32) (m:=32) (z:=28323) (w:=(-22832)) p32503x0_1 p32503x1_2
private theorem p32503x2_3 : Sum (page 32503) 64 32 (-29087) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32503x3_4 : Sum (page 32503) 96 32 20649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32503x4_5 : Sum (page 32503) 128 2 (-5490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32503x3_5 : Sum (page 32503) 96 34 15159 := join (a:=96) (n:=32) (m:=2) (z:=20649) (w:=(-5490)) p32503x3_4 p32503x4_5
private theorem p32503x2_5 : Sum (page 32503) 64 66 (-13928) := join (a:=64) (n:=32) (m:=34) (z:=(-29087)) (w:=15159) p32503x2_3 p32503x3_5
private theorem p32503x0_5 : Sum (page 32503) 0 130 (-8437) := join (a:=0) (n:=64) (m:=66) (z:=5491) (w:=(-13928)) p32503x0_2 p32503x2_5
private theorem r32503 : Mixed 32503 32504 := rect_one (certify (K:=231) (blocks:=130) (s:=(-1726)) (t:=(-8437)) (by decide +kernel) s32503x0_2 p32503x0_5 (by decide +kernel))
private theorem g32503 : Mixed 32504 32507 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s32507x0_1 : Sum (candidate 32507) 1 192 625 := checked (by decide +kernel)
private theorem s32507x1_2 : Sum (candidate 32507) 193 39 (-2322) := checked (by decide +kernel)
private theorem s32507x0_2 : Sum (candidate 32507) 1 231 (-1697) := join (a:=1) (n:=192) (m:=39) (z:=625) (w:=(-2322)) s32507x0_1 s32507x1_2
private theorem p32507x0_1 : Sum (page 32507) 0 32 28341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32507x1_2 : Sum (page 32507) 32 32 (-22873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32507x0_2 : Sum (page 32507) 0 64 5468 := join (a:=0) (n:=32) (m:=32) (z:=28341) (w:=(-22873)) p32507x0_1 p32507x1_2
private theorem p32507x2_3 : Sum (page 32507) 64 32 (-29123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32507x3_4 : Sum (page 32507) 96 32 20678 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32507x4_5 : Sum (page 32507) 128 2 (-5489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32507x3_5 : Sum (page 32507) 96 34 15189 := join (a:=96) (n:=32) (m:=2) (z:=20678) (w:=(-5489)) p32507x3_4 p32507x4_5
private theorem p32507x2_5 : Sum (page 32507) 64 66 (-13934) := join (a:=64) (n:=32) (m:=34) (z:=(-29123)) (w:=15189) p32507x2_3 p32507x3_5
private theorem p32507x0_5 : Sum (page 32507) 0 130 (-8466) := join (a:=0) (n:=64) (m:=66) (z:=5468) (w:=(-13934)) p32507x0_2 p32507x2_5
private theorem r32507 : Mixed 32507 32508 := rect_one (certify (K:=231) (blocks:=130) (s:=(-1697)) (t:=(-8466)) (by decide +kernel) s32507x0_2 p32507x0_5 (by decide +kernel))
private theorem g32507 : Mixed 32508 32531 := from_sparse (skip_interval (n:=23) (w:=0x806100580832040180822080f8081204028081a7f018082604) (by decide +kernel))
private theorem s32531x0_1 : Sum (candidate 32531) 1 192 557 := checked (by decide +kernel)
private theorem s32531x1_2 : Sum (candidate 32531) 193 38 (-2314) := checked (by decide +kernel)
private theorem s32531x0_2 : Sum (candidate 32531) 1 230 (-1757) := join (a:=1) (n:=192) (m:=38) (z:=557) (w:=(-2314)) s32531x0_1 s32531x1_2
private theorem p32531x0_1 : Sum (page 32531) 0 32 28312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32531x1_2 : Sum (page 32531) 32 32 (-22809) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32531x0_2 : Sum (page 32531) 0 64 5503 := join (a:=0) (n:=32) (m:=32) (z:=28312) (w:=(-22809)) p32531x0_1 p32531x1_2
private theorem p32531x2_3 : Sum (page 32531) 64 32 (-29064) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32531x3_4 : Sum (page 32531) 96 32 20688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32531x4_5 : Sum (page 32531) 128 2 (-5489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32531x3_5 : Sum (page 32531) 96 34 15199 := join (a:=96) (n:=32) (m:=2) (z:=20688) (w:=(-5489)) p32531x3_4 p32531x4_5
private theorem p32531x2_5 : Sum (page 32531) 64 66 (-13865) := join (a:=64) (n:=32) (m:=34) (z:=(-29064)) (w:=15199) p32531x2_3 p32531x3_5
private theorem p32531x0_5 : Sum (page 32531) 0 130 (-8362) := join (a:=0) (n:=64) (m:=66) (z:=5503) (w:=(-13865)) p32531x0_2 p32531x2_5
private theorem r32531 : Mixed 32531 32532 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1757)) (t:=(-8362)) (by decide +kernel) s32531x0_2 p32531x0_5 (by decide +kernel))
private theorem g32531 : Mixed 32532 32533 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s32533x0_1 : Sum (candidate 32533) 1 192 627 := checked (by decide +kernel)
private theorem s32533x1_2 : Sum (candidate 32533) 193 38 (-2322) := checked (by decide +kernel)
private theorem s32533x0_2 : Sum (candidate 32533) 1 230 (-1695) := join (a:=1) (n:=192) (m:=38) (z:=627) (w:=(-2322)) s32533x0_1 s32533x1_2
private theorem p32533x0_1 : Sum (page 32533) 0 32 28289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32533x1_2 : Sum (page 32533) 32 32 (-22819) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32533x0_2 : Sum (page 32533) 0 64 5470 := join (a:=0) (n:=32) (m:=32) (z:=28289) (w:=(-22819)) p32533x0_1 p32533x1_2
private theorem p32533x2_3 : Sum (page 32533) 64 32 (-29092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32533x3_4 : Sum (page 32533) 96 32 20690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32533x4_5 : Sum (page 32533) 128 2 (-5492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32533x3_5 : Sum (page 32533) 96 34 15198 := join (a:=96) (n:=32) (m:=2) (z:=20690) (w:=(-5492)) p32533x3_4 p32533x4_5
private theorem p32533x2_5 : Sum (page 32533) 64 66 (-13894) := join (a:=64) (n:=32) (m:=34) (z:=(-29092)) (w:=15198) p32533x2_3 p32533x3_5
private theorem p32533x0_5 : Sum (page 32533) 0 130 (-8424) := join (a:=0) (n:=64) (m:=66) (z:=5470) (w:=(-13894)) p32533x0_2 p32533x2_5
private theorem r32533 : Mixed 32533 32534 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1695)) (t:=(-8424)) (by decide +kernel) s32533x0_2 p32533x0_5 (by decide +kernel))
private theorem g32533 : Mixed 32534 32537 := from_sparse (skip_interval (n:=3) (w:=0x203602) (by decide +kernel))
private theorem s32537x0_1 : Sum (candidate 32537) 1 192 600 := checked (by decide +kernel)
private theorem s32537x1_2 : Sum (candidate 32537) 193 38 (-2310) := checked (by decide +kernel)
private theorem s32537x0_2 : Sum (candidate 32537) 1 230 (-1710) := join (a:=1) (n:=192) (m:=38) (z:=600) (w:=(-2310)) s32537x0_1 s32537x1_2
private theorem p32537x0_1 : Sum (page 32537) 0 32 28313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32537x1_2 : Sum (page 32537) 32 32 (-22811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32537x0_2 : Sum (page 32537) 0 64 5502 := join (a:=0) (n:=32) (m:=32) (z:=28313) (w:=(-22811)) p32537x0_1 p32537x1_2
private theorem p32537x2_3 : Sum (page 32537) 64 32 (-29127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32537x3_4 : Sum (page 32537) 96 32 20715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32537x4_5 : Sum (page 32537) 128 2 (-5499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32537x3_5 : Sum (page 32537) 96 34 15216 := join (a:=96) (n:=32) (m:=2) (z:=20715) (w:=(-5499)) p32537x3_4 p32537x4_5
private theorem p32537x2_5 : Sum (page 32537) 64 66 (-13911) := join (a:=64) (n:=32) (m:=34) (z:=(-29127)) (w:=15216) p32537x2_3 p32537x3_5
private theorem p32537x0_5 : Sum (page 32537) 0 130 (-8409) := join (a:=0) (n:=64) (m:=66) (z:=5502) (w:=(-13911)) p32537x0_2 p32537x2_5
private theorem r32537 : Mixed 32537 32538 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1710)) (t:=(-8409)) (by decide +kernel) s32537x0_2 p32537x0_5 (by decide +kernel))
private theorem g32537 : Mixed 32538 32561 := from_sparse (skip_interval (n:=23) (w:=0x400602038100a020482056023c8100602028800e02018101a02) (by decide +kernel))
private theorem s32561x0_1 : Sum (candidate 32561) 1 192 721 := checked (by decide +kernel)
private theorem s32561x1_2 : Sum (candidate 32561) 193 38 (-2313) := checked (by decide +kernel)
private theorem s32561x0_2 : Sum (candidate 32561) 1 230 (-1592) := join (a:=1) (n:=192) (m:=38) (z:=721) (w:=(-2313)) s32561x0_1 s32561x1_2
private theorem p32561x0_1 : Sum (page 32561) 0 32 28289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32561x1_2 : Sum (page 32561) 32 32 (-22806) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32561x0_2 : Sum (page 32561) 0 64 5483 := join (a:=0) (n:=32) (m:=32) (z:=28289) (w:=(-22806)) p32561x0_1 p32561x1_2
private theorem p32561x2_3 : Sum (page 32561) 64 32 (-29146) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32561x3_4 : Sum (page 32561) 96 32 20632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32561x4_5 : Sum (page 32561) 128 2 (-5496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32561x3_5 : Sum (page 32561) 96 34 15136 := join (a:=96) (n:=32) (m:=2) (z:=20632) (w:=(-5496)) p32561x3_4 p32561x4_5
private theorem p32561x2_5 : Sum (page 32561) 64 66 (-14010) := join (a:=64) (n:=32) (m:=34) (z:=(-29146)) (w:=15136) p32561x2_3 p32561x3_5
private theorem p32561x0_5 : Sum (page 32561) 0 130 (-8527) := join (a:=0) (n:=64) (m:=66) (z:=5483) (w:=(-14010)) p32561x0_2 p32561x2_5
private theorem r32561 : Mixed 32561 32562 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1592)) (t:=(-8527)) (by decide +kernel) s32561x0_2 p32561x0_5 (by decide +kernel))
private theorem g32561 : Mixed 32562 32563 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32563x0_1 : Sum (candidate 32563) 1 192 740 := checked (by decide +kernel)
private theorem s32563x1_2 : Sum (candidate 32563) 193 38 (-2324) := checked (by decide +kernel)
private theorem s32563x0_2 : Sum (candidate 32563) 1 230 (-1584) := join (a:=1) (n:=192) (m:=38) (z:=740) (w:=(-2324)) s32563x0_1 s32563x1_2
private theorem p32563x0_1 : Sum (page 32563) 0 32 28264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32563x1_2 : Sum (page 32563) 32 32 (-22813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32563x0_2 : Sum (page 32563) 0 64 5451 := join (a:=0) (n:=32) (m:=32) (z:=28264) (w:=(-22813)) p32563x0_1 p32563x1_2
private theorem p32563x2_3 : Sum (page 32563) 64 32 (-29114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32563x3_4 : Sum (page 32563) 96 32 20624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32563x4_5 : Sum (page 32563) 128 2 (-5496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32563x3_5 : Sum (page 32563) 96 34 15128 := join (a:=96) (n:=32) (m:=2) (z:=20624) (w:=(-5496)) p32563x3_4 p32563x4_5
private theorem p32563x2_5 : Sum (page 32563) 64 66 (-13986) := join (a:=64) (n:=32) (m:=34) (z:=(-29114)) (w:=15128) p32563x2_3 p32563x3_5
private theorem p32563x0_5 : Sum (page 32563) 0 130 (-8535) := join (a:=0) (n:=64) (m:=66) (z:=5451) (w:=(-13986)) p32563x0_2 p32563x2_5
private theorem r32563 : Mixed 32563 32564 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1584)) (t:=(-8535)) (by decide +kernel) s32563x0_2 p32563x0_5 (by decide +kernel))
private theorem g32563 : Mixed 32564 32569 := from_sparse (skip_interval (n:=5) (w:=0x80e8080604) (by decide +kernel))
private theorem s32569x0_1 : Sum (candidate 32569) 1 192 668 := checked (by decide +kernel)
private theorem s32569x1_2 : Sum (candidate 32569) 193 38 (-2323) := checked (by decide +kernel)
private theorem s32569x0_2 : Sum (candidate 32569) 1 230 (-1655) := join (a:=1) (n:=192) (m:=38) (z:=668) (w:=(-2323)) s32569x0_1 s32569x1_2
private theorem p32569x0_1 : Sum (page 32569) 0 32 28311 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32569x1_2 : Sum (page 32569) 32 32 (-22834) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32569x0_2 : Sum (page 32569) 0 64 5477 := join (a:=0) (n:=32) (m:=32) (z:=28311) (w:=(-22834)) p32569x0_1 p32569x1_2
private theorem p32569x2_3 : Sum (page 32569) 64 32 (-29079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32569x3_4 : Sum (page 32569) 96 32 20634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32569x4_5 : Sum (page 32569) 128 2 (-5496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32569x3_5 : Sum (page 32569) 96 34 15138 := join (a:=96) (n:=32) (m:=2) (z:=20634) (w:=(-5496)) p32569x3_4 p32569x4_5
private theorem p32569x2_5 : Sum (page 32569) 64 66 (-13941) := join (a:=64) (n:=32) (m:=34) (z:=(-29079)) (w:=15138) p32569x2_3 p32569x3_5
private theorem p32569x0_5 : Sum (page 32569) 0 130 (-8464) := join (a:=0) (n:=64) (m:=66) (z:=5477) (w:=(-13941)) p32569x0_2 p32569x2_5
private theorem r32569 : Mixed 32569 32570 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1655)) (t:=(-8464)) (by decide +kernel) s32569x0_2 p32569x0_5 (by decide +kernel))
private theorem g32569 : Mixed 32570 32573 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s32573x0_1 : Sum (candidate 32573) 1 192 713 := checked (by decide +kernel)
private theorem s32573x1_2 : Sum (candidate 32573) 193 38 (-2332) := checked (by decide +kernel)
private theorem s32573x0_2 : Sum (candidate 32573) 1 230 (-1619) := join (a:=1) (n:=192) (m:=38) (z:=713) (w:=(-2332)) s32573x0_1 s32573x1_2
private theorem p32573x0_1 : Sum (page 32573) 0 32 28313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32573x1_2 : Sum (page 32573) 32 32 (-22858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32573x0_2 : Sum (page 32573) 0 64 5455 := join (a:=0) (n:=32) (m:=32) (z:=28313) (w:=(-22858)) p32573x0_1 p32573x1_2
private theorem p32573x2_3 : Sum (page 32573) 64 32 (-29083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32573x3_4 : Sum (page 32573) 96 32 20615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32573x4_5 : Sum (page 32573) 128 2 (-5487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32573x3_5 : Sum (page 32573) 96 34 15128 := join (a:=96) (n:=32) (m:=2) (z:=20615) (w:=(-5487)) p32573x3_4 p32573x4_5
private theorem p32573x2_5 : Sum (page 32573) 64 66 (-13955) := join (a:=64) (n:=32) (m:=34) (z:=(-29083)) (w:=15128) p32573x2_3 p32573x3_5
private theorem p32573x0_5 : Sum (page 32573) 0 130 (-8500) := join (a:=0) (n:=64) (m:=66) (z:=5455) (w:=(-13955)) p32573x0_2 p32573x2_5
private theorem r32573 : Mixed 32573 32574 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1619)) (t:=(-8500)) (by decide +kernel) s32573x0_2 p32573x0_5 (by decide +kernel))
private theorem g32573 : Mixed 32574 32579 := from_sparse (skip_interval (n:=5) (w:=0x2019003202) (by decide +kernel))
private theorem s32579x0_1 : Sum (candidate 32579) 1 192 694 := checked (by decide +kernel)
private theorem s32579x1_2 : Sum (candidate 32579) 193 38 (-2339) := checked (by decide +kernel)
private theorem s32579x0_2 : Sum (candidate 32579) 1 230 (-1645) := join (a:=1) (n:=192) (m:=38) (z:=694) (w:=(-2339)) s32579x0_1 s32579x1_2
private theorem p32579x0_1 : Sum (page 32579) 0 32 28252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32579x1_2 : Sum (page 32579) 32 32 (-22802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32579x0_2 : Sum (page 32579) 0 64 5450 := join (a:=0) (n:=32) (m:=32) (z:=28252) (w:=(-22802)) p32579x0_1 p32579x1_2
private theorem p32579x2_3 : Sum (page 32579) 64 32 (-29087) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32579x3_4 : Sum (page 32579) 96 32 20650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32579x4_5 : Sum (page 32579) 128 2 (-5487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32579x3_5 : Sum (page 32579) 96 34 15163 := join (a:=96) (n:=32) (m:=2) (z:=20650) (w:=(-5487)) p32579x3_4 p32579x4_5
private theorem p32579x2_5 : Sum (page 32579) 64 66 (-13924) := join (a:=64) (n:=32) (m:=34) (z:=(-29087)) (w:=15163) p32579x2_3 p32579x3_5
private theorem p32579x0_5 : Sum (page 32579) 0 130 (-8474) := join (a:=0) (n:=64) (m:=66) (z:=5450) (w:=(-13924)) p32579x0_2 p32579x2_5
private theorem r32579 : Mixed 32579 32580 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1645)) (t:=(-8474)) (by decide +kernel) s32579x0_2 p32579x0_5 (by decide +kernel))
private theorem g32579 : Mixed 32580 32587 := from_sparse (skip_interval (n:=7) (w:=0x80a08018083e04) (by decide +kernel))
private theorem s32587x0_1 : Sum (candidate 32587) 1 192 686 := checked (by decide +kernel)
private theorem s32587x1_2 : Sum (candidate 32587) 193 38 (-2336) := checked (by decide +kernel)
private theorem s32587x0_2 : Sum (candidate 32587) 1 230 (-1650) := join (a:=1) (n:=192) (m:=38) (z:=686) (w:=(-2336)) s32587x0_1 s32587x1_2
private theorem p32587x0_1 : Sum (page 32587) 0 32 28256 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32587x1_2 : Sum (page 32587) 32 32 (-22790) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32587x0_2 : Sum (page 32587) 0 64 5466 := join (a:=0) (n:=32) (m:=32) (z:=28256) (w:=(-22790)) p32587x0_1 p32587x1_2
private theorem p32587x2_3 : Sum (page 32587) 64 32 (-29048) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32587x3_4 : Sum (page 32587) 96 32 20594 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32587x4_5 : Sum (page 32587) 128 2 (-5481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32587x3_5 : Sum (page 32587) 96 34 15113 := join (a:=96) (n:=32) (m:=2) (z:=20594) (w:=(-5481)) p32587x3_4 p32587x4_5
private theorem p32587x2_5 : Sum (page 32587) 64 66 (-13935) := join (a:=64) (n:=32) (m:=34) (z:=(-29048)) (w:=15113) p32587x2_3 p32587x3_5
private theorem p32587x0_5 : Sum (page 32587) 0 130 (-8469) := join (a:=0) (n:=64) (m:=66) (z:=5466) (w:=(-13935)) p32587x0_2 p32587x2_5
private theorem r32587 : Mixed 32587 32588 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1650)) (t:=(-8469)) (by decide +kernel) s32587x0_2 p32587x0_5 (by decide +kernel))
private theorem g32587 : Mixed 32588 32603 := from_sparse (skip_interval (n:=15) (w:=0x80608038084a04018081610068083604) (by decide +kernel))
private theorem s32603x0_1 : Sum (candidate 32603) 1 192 733 := checked (by decide +kernel)
private theorem s32603x1_2 : Sum (candidate 32603) 193 38 (-2364) := checked (by decide +kernel)
private theorem s32603x0_2 : Sum (candidate 32603) 1 230 (-1631) := join (a:=1) (n:=192) (m:=38) (z:=733) (w:=(-2364)) s32603x0_1 s32603x1_2
private theorem p32603x0_1 : Sum (page 32603) 0 32 28291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32603x1_2 : Sum (page 32603) 32 32 (-22766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32603x0_2 : Sum (page 32603) 0 64 5525 := join (a:=0) (n:=32) (m:=32) (z:=28291) (w:=(-22766)) p32603x0_1 p32603x1_2
private theorem p32603x2_3 : Sum (page 32603) 64 32 (-29058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32603x3_4 : Sum (page 32603) 96 32 20532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32603x4_5 : Sum (page 32603) 128 2 (-5487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32603x3_5 : Sum (page 32603) 96 34 15045 := join (a:=96) (n:=32) (m:=2) (z:=20532) (w:=(-5487)) p32603x3_4 p32603x4_5
private theorem p32603x2_5 : Sum (page 32603) 64 66 (-14013) := join (a:=64) (n:=32) (m:=34) (z:=(-29058)) (w:=15045) p32603x2_3 p32603x3_5
private theorem p32603x0_5 : Sum (page 32603) 0 130 (-8488) := join (a:=0) (n:=64) (m:=66) (z:=5525) (w:=(-14013)) p32603x0_2 p32603x2_5
private theorem r32603 : Mixed 32603 32604 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1631)) (t:=(-8488)) (by decide +kernel) s32603x0_2 p32603x0_5 (by decide +kernel))
private theorem g32603 : Mixed 32604 32609 := from_sparse (skip_interval (n:=5) (w:=0x20048080a04) (by decide +kernel))
private theorem s32609x0_1 : Sum (candidate 32609) 1 192 698 := checked (by decide +kernel)
private theorem s32609x1_2 : Sum (candidate 32609) 193 38 (-2381) := checked (by decide +kernel)
private theorem s32609x0_2 : Sum (candidate 32609) 1 230 (-1683) := join (a:=1) (n:=192) (m:=38) (z:=698) (w:=(-2381)) s32609x0_1 s32609x1_2
private theorem p32609x0_1 : Sum (page 32609) 0 32 28249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32609x1_2 : Sum (page 32609) 32 32 (-22739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32609x0_2 : Sum (page 32609) 0 64 5510 := join (a:=0) (n:=32) (m:=32) (z:=28249) (w:=(-22739)) p32609x0_1 p32609x1_2
private theorem p32609x2_3 : Sum (page 32609) 64 32 (-29025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32609x3_4 : Sum (page 32609) 96 32 20560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32609x4_5 : Sum (page 32609) 128 2 (-5481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32609x3_5 : Sum (page 32609) 96 34 15079 := join (a:=96) (n:=32) (m:=2) (z:=20560) (w:=(-5481)) p32609x3_4 p32609x4_5
private theorem p32609x2_5 : Sum (page 32609) 64 66 (-13946) := join (a:=64) (n:=32) (m:=34) (z:=(-29025)) (w:=15079) p32609x2_3 p32609x3_5
private theorem p32609x0_5 : Sum (page 32609) 0 130 (-8436) := join (a:=0) (n:=64) (m:=66) (z:=5510) (w:=(-13946)) p32609x0_2 p32609x2_5
private theorem r32609 : Mixed 32609 32610 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1683)) (t:=(-8436)) (by decide +kernel) s32609x0_2 p32609x0_5 (by decide +kernel))
private theorem g32609 : Mixed 32610 32611 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32611x0_1 : Sum (candidate 32611) 1 192 679 := checked (by decide +kernel)
private theorem s32611x1_2 : Sum (candidate 32611) 193 38 (-2374) := checked (by decide +kernel)
private theorem s32611x0_2 : Sum (candidate 32611) 1 230 (-1695) := join (a:=1) (n:=192) (m:=38) (z:=679) (w:=(-2374)) s32611x0_1 s32611x1_2
private theorem p32611x0_1 : Sum (page 32611) 0 32 28209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32611x1_2 : Sum (page 32611) 32 32 (-22745) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32611x0_2 : Sum (page 32611) 0 64 5464 := join (a:=0) (n:=32) (m:=32) (z:=28209) (w:=(-22745)) p32611x0_1 p32611x1_2
private theorem p32611x2_3 : Sum (page 32611) 64 32 (-28973) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32611x3_4 : Sum (page 32611) 96 32 20567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32611x4_5 : Sum (page 32611) 128 2 (-5482) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32611x3_5 : Sum (page 32611) 96 34 15085 := join (a:=96) (n:=32) (m:=2) (z:=20567) (w:=(-5482)) p32611x3_4 p32611x4_5
private theorem p32611x2_5 : Sum (page 32611) 64 66 (-13888) := join (a:=64) (n:=32) (m:=34) (z:=(-28973)) (w:=15085) p32611x2_3 p32611x3_5
private theorem p32611x0_5 : Sum (page 32611) 0 130 (-8424) := join (a:=0) (n:=64) (m:=66) (z:=5464) (w:=(-13888)) p32611x0_2 p32611x2_5
private theorem r32611 : Mixed 32611 32612 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1695)) (t:=(-8424)) (by decide +kernel) s32611x0_2 p32611x0_5 (by decide +kernel))
private theorem g32611 : Mixed 32612 32621 := from_sparse (skip_interval (n:=9) (w:=0x4018095208028080604) (by decide +kernel))
private theorem s32621x0_1 : Sum (candidate 32621) 1 192 679 := checked (by decide +kernel)
private theorem s32621x1_2 : Sum (candidate 32621) 193 38 (-2347) := checked (by decide +kernel)
private theorem s32621x0_2 : Sum (candidate 32621) 1 230 (-1668) := join (a:=1) (n:=192) (m:=38) (z:=679) (w:=(-2347)) s32621x0_1 s32621x1_2
private theorem p32621x0_1 : Sum (page 32621) 0 32 28185 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32621x1_2 : Sum (page 32621) 32 32 (-22667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32621x0_2 : Sum (page 32621) 0 64 5518 := join (a:=0) (n:=32) (m:=32) (z:=28185) (w:=(-22667)) p32621x0_1 p32621x1_2
private theorem p32621x2_3 : Sum (page 32621) 64 32 (-29030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32621x3_4 : Sum (page 32621) 96 32 20535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32621x4_5 : Sum (page 32621) 128 2 (-5474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32621x3_5 : Sum (page 32621) 96 34 15061 := join (a:=96) (n:=32) (m:=2) (z:=20535) (w:=(-5474)) p32621x3_4 p32621x4_5
private theorem p32621x2_5 : Sum (page 32621) 64 66 (-13969) := join (a:=64) (n:=32) (m:=34) (z:=(-29030)) (w:=15061) p32621x2_3 p32621x3_5
private theorem p32621x0_5 : Sum (page 32621) 0 130 (-8451) := join (a:=0) (n:=64) (m:=66) (z:=5518) (w:=(-13969)) p32621x0_2 p32621x2_5
private theorem r32621 : Mixed 32621 32622 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1668)) (t:=(-8451)) (by decide +kernel) s32621x0_2 p32621x0_5 (by decide +kernel))
private theorem g32621 : Mixed 32622 32633 := from_sparse (skip_interval (n:=11) (w:=0x200602218100e02048402202) (by decide +kernel))
private theorem s32633x0_1 : Sum (candidate 32633) 1 192 654 := checked (by decide +kernel)
private theorem s32633x1_2 : Sum (candidate 32633) 193 38 (-2329) := checked (by decide +kernel)
private theorem s32633x0_2 : Sum (candidate 32633) 1 230 (-1675) := join (a:=1) (n:=192) (m:=38) (z:=654) (w:=(-2329)) s32633x0_1 s32633x1_2
private theorem p32633x0_1 : Sum (page 32633) 0 32 28272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32633x1_2 : Sum (page 32633) 32 32 (-22760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32633x0_2 : Sum (page 32633) 0 64 5512 := join (a:=0) (n:=32) (m:=32) (z:=28272) (w:=(-22760)) p32633x0_1 p32633x1_2
private theorem p32633x2_3 : Sum (page 32633) 64 32 (-29113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32633x3_4 : Sum (page 32633) 96 32 20634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32633x4_5 : Sum (page 32633) 128 2 (-5477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32633x3_5 : Sum (page 32633) 96 34 15157 := join (a:=96) (n:=32) (m:=2) (z:=20634) (w:=(-5477)) p32633x3_4 p32633x4_5
private theorem p32633x2_5 : Sum (page 32633) 64 66 (-13956) := join (a:=64) (n:=32) (m:=34) (z:=(-29113)) (w:=15157) p32633x2_3 p32633x3_5
private theorem p32633x0_5 : Sum (page 32633) 0 130 (-8444) := join (a:=0) (n:=64) (m:=66) (z:=5512) (w:=(-13956)) p32633x0_2 p32633x2_5
private theorem r32633 : Mixed 32633 32634 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1675)) (t:=(-8444)) (by decide +kernel) s32633x0_2 p32633x0_5 (by decide +kernel))
private theorem g32633 : Mixed 32634 32647 := from_sparse (skip_interval (n:=13) (w:=0x202810a20203a00fe02018100a02) (by decide +kernel))
private theorem s32647x0_1 : Sum (candidate 32647) 1 192 676 := checked (by decide +kernel)
private theorem s32647x1_2 : Sum (candidate 32647) 193 38 (-2324) := checked (by decide +kernel)
private theorem s32647x0_2 : Sum (candidate 32647) 1 230 (-1648) := join (a:=1) (n:=192) (m:=38) (z:=676) (w:=(-2324)) s32647x0_1 s32647x1_2
private theorem p32647x0_1 : Sum (page 32647) 0 32 28198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32647x1_2 : Sum (page 32647) 32 32 (-22853) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32647x0_2 : Sum (page 32647) 0 64 5345 := join (a:=0) (n:=32) (m:=32) (z:=28198) (w:=(-22853)) p32647x0_1 p32647x1_2
private theorem p32647x2_3 : Sum (page 32647) 64 32 (-29008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32647x3_4 : Sum (page 32647) 96 32 20657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32647x4_5 : Sum (page 32647) 128 2 (-5465) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32647x3_5 : Sum (page 32647) 96 34 15192 := join (a:=96) (n:=32) (m:=2) (z:=20657) (w:=(-5465)) p32647x3_4 p32647x4_5
private theorem p32647x2_5 : Sum (page 32647) 64 66 (-13816) := join (a:=64) (n:=32) (m:=34) (z:=(-29008)) (w:=15192) p32647x2_3 p32647x3_5
private theorem p32647x0_5 : Sum (page 32647) 0 130 (-8471) := join (a:=0) (n:=64) (m:=66) (z:=5345) (w:=(-13816)) p32647x0_2 p32647x2_5
private theorem r32647 : Mixed 32647 32648 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1648)) (t:=(-8471)) (by decide +kernel) s32647x0_2 p32647x0_5 (by decide +kernel))
private theorem g32647 : Mixed 32648 32653 := from_sparse (skip_interval (n:=5) (w:=0x4338080608) (by decide +kernel))
private theorem s32653x0_1 : Sum (candidate 32653) 1 192 574 := checked (by decide +kernel)
private theorem s32653x1_2 : Sum (candidate 32653) 193 38 (-2278) := checked (by decide +kernel)
private theorem s32653x0_2 : Sum (candidate 32653) 1 230 (-1704) := join (a:=1) (n:=192) (m:=38) (z:=574) (w:=(-2278)) s32653x0_1 s32653x1_2
private theorem p32653x0_1 : Sum (page 32653) 0 32 28206 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32653x1_2 : Sum (page 32653) 32 32 (-22747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32653x0_2 : Sum (page 32653) 0 64 5459 := join (a:=0) (n:=32) (m:=32) (z:=28206) (w:=(-22747)) p32653x0_1 p32653x1_2
private theorem p32653x2_3 : Sum (page 32653) 64 32 (-29032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32653x3_4 : Sum (page 32653) 96 32 20622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32653x4_5 : Sum (page 32653) 128 2 (-5464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32653x3_5 : Sum (page 32653) 96 34 15158 := join (a:=96) (n:=32) (m:=2) (z:=20622) (w:=(-5464)) p32653x3_4 p32653x4_5
private theorem p32653x2_5 : Sum (page 32653) 64 66 (-13874) := join (a:=64) (n:=32) (m:=34) (z:=(-29032)) (w:=15158) p32653x2_3 p32653x3_5
private theorem p32653x0_5 : Sum (page 32653) 0 130 (-8415) := join (a:=0) (n:=64) (m:=66) (z:=5459) (w:=(-13874)) p32653x0_2 p32653x2_5
private theorem r32653 : Mixed 32653 32654 := rect_one (certify (K:=230) (blocks:=130) (s:=(-1704)) (t:=(-8415)) (by decide +kernel) s32653x0_2 p32653x0_5 (by decide +kernel))
private theorem g32653 : Mixed 32654 32687 := from_sparse (skip_interval (n:=33) (w:=0x2018106202058201202148103202018804a0203810060202820b202048101602388400602) (by decide +kernel))
private theorem s32687x0_1 : Sum (candidate 32687) 1 192 551 := checked (by decide +kernel)
private theorem s32687x1_2 : Sum (candidate 32687) 193 37 (-2239) := checked (by decide +kernel)
private theorem s32687x0_2 : Sum (candidate 32687) 1 229 (-1688) := join (a:=1) (n:=192) (m:=37) (z:=551) (w:=(-2239)) s32687x0_1 s32687x1_2
private theorem p32687x0_1 : Sum (page 32687) 0 32 28118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32687x1_2 : Sum (page 32687) 32 32 (-22633) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32687x0_2 : Sum (page 32687) 0 64 5485 := join (a:=0) (n:=32) (m:=32) (z:=28118) (w:=(-22633)) p32687x0_1 p32687x1_2
private theorem p32687x2_3 : Sum (page 32687) 64 32 (-28989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32687x3_4 : Sum (page 32687) 96 32 20595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32687x4_5 : Sum (page 32687) 128 2 (-5478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32687x3_5 : Sum (page 32687) 96 34 15117 := join (a:=96) (n:=32) (m:=2) (z:=20595) (w:=(-5478)) p32687x3_4 p32687x4_5
private theorem p32687x2_5 : Sum (page 32687) 64 66 (-13872) := join (a:=64) (n:=32) (m:=34) (z:=(-28989)) (w:=15117) p32687x2_3 p32687x3_5
private theorem p32687x0_5 : Sum (page 32687) 0 130 (-8387) := join (a:=0) (n:=64) (m:=66) (z:=5485) (w:=(-13872)) p32687x0_2 p32687x2_5
private theorem r32687 : Mixed 32687 32688 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1688)) (t:=(-8387)) (by decide +kernel) s32687x0_2 p32687x0_5 (by decide +kernel))
private theorem g32687 : Mixed 32688 32693 := from_sparse (skip_interval (n:=5) (w:=0x401808c210) (by decide +kernel))
private theorem s32693x0_1 : Sum (candidate 32693) 1 192 637 := checked (by decide +kernel)
private theorem s32693x1_2 : Sum (candidate 32693) 193 37 (-2261) := checked (by decide +kernel)
private theorem s32693x0_2 : Sum (candidate 32693) 1 229 (-1624) := join (a:=1) (n:=192) (m:=37) (z:=637) (w:=(-2261)) s32693x0_1 s32693x1_2
private theorem p32693x0_1 : Sum (page 32693) 0 32 28165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32693x1_2 : Sum (page 32693) 32 32 (-22708) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32693x0_2 : Sum (page 32693) 0 64 5457 := join (a:=0) (n:=32) (m:=32) (z:=28165) (w:=(-22708)) p32693x0_1 p32693x1_2
private theorem p32693x2_3 : Sum (page 32693) 64 32 (-28985) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32693x3_4 : Sum (page 32693) 96 32 20554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32693x4_5 : Sum (page 32693) 128 2 (-5477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32693x3_5 : Sum (page 32693) 96 34 15077 := join (a:=96) (n:=32) (m:=2) (z:=20554) (w:=(-5477)) p32693x3_4 p32693x4_5
private theorem p32693x2_5 : Sum (page 32693) 64 66 (-13908) := join (a:=64) (n:=32) (m:=34) (z:=(-28985)) (w:=15077) p32693x2_3 p32693x3_5
private theorem p32693x0_5 : Sum (page 32693) 0 130 (-8451) := join (a:=0) (n:=64) (m:=66) (z:=5457) (w:=(-13908)) p32693x0_2 p32693x2_5
private theorem r32693 : Mixed 32693 32694 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1624)) (t:=(-8451)) (by decide +kernel) s32693x0_2 p32693x0_5 (by decide +kernel))
private theorem g32693 : Mixed 32694 32707 := from_sparse (skip_interval (n:=13) (w:=0x20290006021a81026020d8200a02) (by decide +kernel))
private theorem s32707x0_1 : Sum (candidate 32707) 1 192 696 := checked (by decide +kernel)
private theorem s32707x1_2 : Sum (candidate 32707) 193 37 (-2233) := checked (by decide +kernel)
private theorem s32707x0_2 : Sum (candidate 32707) 1 229 (-1537) := join (a:=1) (n:=192) (m:=37) (z:=696) (w:=(-2233)) s32707x0_1 s32707x1_2
private theorem p32707x0_1 : Sum (page 32707) 0 32 28125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32707x1_2 : Sum (page 32707) 32 32 (-22722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32707x0_2 : Sum (page 32707) 0 64 5403 := join (a:=0) (n:=32) (m:=32) (z:=28125) (w:=(-22722)) p32707x0_1 p32707x1_2
private theorem p32707x2_3 : Sum (page 32707) 64 32 (-28954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32707x3_4 : Sum (page 32707) 96 32 20489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32707x4_5 : Sum (page 32707) 128 2 (-5476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32707x3_5 : Sum (page 32707) 96 34 15013 := join (a:=96) (n:=32) (m:=2) (z:=20489) (w:=(-5476)) p32707x3_4 p32707x4_5
private theorem p32707x2_5 : Sum (page 32707) 64 66 (-13941) := join (a:=64) (n:=32) (m:=34) (z:=(-28954)) (w:=15013) p32707x2_3 p32707x3_5
private theorem p32707x0_5 : Sum (page 32707) 0 130 (-8538) := join (a:=0) (n:=64) (m:=66) (z:=5403) (w:=(-13941)) p32707x0_2 p32707x2_5
private theorem r32707 : Mixed 32707 32708 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1537)) (t:=(-8538)) (by decide +kernel) s32707x0_2 p32707x0_5 (by decide +kernel))
private theorem g32707 : Mixed 32708 32713 := from_sparse (skip_interval (n:=5) (w:=0x8038080604) (by decide +kernel))
private theorem s32713x0_1 : Sum (candidate 32713) 1 192 742 := checked (by decide +kernel)
private theorem s32713x1_2 : Sum (candidate 32713) 193 37 (-2274) := checked (by decide +kernel)
private theorem s32713x0_2 : Sum (candidate 32713) 1 229 (-1532) := join (a:=1) (n:=192) (m:=37) (z:=742) (w:=(-2274)) s32713x0_1 s32713x1_2
private theorem p32713x0_1 : Sum (page 32713) 0 32 28200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32713x1_2 : Sum (page 32713) 32 32 (-22777) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32713x0_2 : Sum (page 32713) 0 64 5423 := join (a:=0) (n:=32) (m:=32) (z:=28200) (w:=(-22777)) p32713x0_1 p32713x1_2
private theorem p32713x2_3 : Sum (page 32713) 64 32 (-28962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32713x3_4 : Sum (page 32713) 96 32 20460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32713x4_5 : Sum (page 32713) 128 2 (-5464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32713x3_5 : Sum (page 32713) 96 34 14996 := join (a:=96) (n:=32) (m:=2) (z:=20460) (w:=(-5464)) p32713x3_4 p32713x4_5
private theorem p32713x2_5 : Sum (page 32713) 64 66 (-13966) := join (a:=64) (n:=32) (m:=34) (z:=(-28962)) (w:=14996) p32713x2_3 p32713x3_5
private theorem p32713x0_5 : Sum (page 32713) 0 130 (-8543) := join (a:=0) (n:=64) (m:=66) (z:=5423) (w:=(-13966)) p32713x0_2 p32713x2_5
private theorem r32713 : Mixed 32713 32714 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1532)) (t:=(-8543)) (by decide +kernel) s32713x0_2 p32713x0_5 (by decide +kernel))
private theorem g32713 : Mixed 32714 32717 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s32717x0_1 : Sum (candidate 32717) 1 192 749 := checked (by decide +kernel)
private theorem s32717x1_2 : Sum (candidate 32717) 193 37 (-2274) := checked (by decide +kernel)
private theorem s32717x0_2 : Sum (candidate 32717) 1 229 (-1525) := join (a:=1) (n:=192) (m:=37) (z:=749) (w:=(-2274)) s32717x0_1 s32717x1_2
private theorem p32717x0_1 : Sum (page 32717) 0 32 28166 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32717x1_2 : Sum (page 32717) 32 32 (-22764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32717x0_2 : Sum (page 32717) 0 64 5402 := join (a:=0) (n:=32) (m:=32) (z:=28166) (w:=(-22764)) p32717x0_1 p32717x1_2
private theorem p32717x2_3 : Sum (page 32717) 64 32 (-28936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32717x3_4 : Sum (page 32717) 96 32 20449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32717x4_5 : Sum (page 32717) 128 2 (-5465) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32717x3_5 : Sum (page 32717) 96 34 14984 := join (a:=96) (n:=32) (m:=2) (z:=20449) (w:=(-5465)) p32717x3_4 p32717x4_5
private theorem p32717x2_5 : Sum (page 32717) 64 66 (-13952) := join (a:=64) (n:=32) (m:=34) (z:=(-28936)) (w:=14984) p32717x2_3 p32717x3_5
private theorem p32717x0_5 : Sum (page 32717) 0 130 (-8550) := join (a:=0) (n:=64) (m:=66) (z:=5402) (w:=(-13952)) p32717x0_2 p32717x2_5
private theorem r32717 : Mixed 32717 32718 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1525)) (t:=(-8550)) (by decide +kernel) s32717x0_2 p32717x0_5 (by decide +kernel))
private theorem g32717 : Mixed 32718 32719 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32719x0_1 : Sum (candidate 32719) 1 192 677 := checked (by decide +kernel)
private theorem s32719x1_2 : Sum (candidate 32719) 193 37 (-2248) := checked (by decide +kernel)
private theorem s32719x0_2 : Sum (candidate 32719) 1 229 (-1571) := join (a:=1) (n:=192) (m:=37) (z:=677) (w:=(-2248)) s32719x0_1 s32719x1_2
private theorem p32719x0_1 : Sum (page 32719) 0 32 28138 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32719x1_2 : Sum (page 32719) 32 32 (-22728) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32719x0_2 : Sum (page 32719) 0 64 5410 := join (a:=0) (n:=32) (m:=32) (z:=28138) (w:=(-22728)) p32719x0_1 p32719x1_2
private theorem p32719x2_3 : Sum (page 32719) 64 32 (-28912) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32719x3_4 : Sum (page 32719) 96 32 20464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32719x4_5 : Sum (page 32719) 128 2 (-5466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32719x3_5 : Sum (page 32719) 96 34 14998 := join (a:=96) (n:=32) (m:=2) (z:=20464) (w:=(-5466)) p32719x3_4 p32719x4_5
private theorem p32719x2_5 : Sum (page 32719) 64 66 (-13914) := join (a:=64) (n:=32) (m:=34) (z:=(-28912)) (w:=14998) p32719x2_3 p32719x3_5
private theorem p32719x0_5 : Sum (page 32719) 0 130 (-8504) := join (a:=0) (n:=64) (m:=66) (z:=5410) (w:=(-13914)) p32719x0_2 p32719x2_5
private theorem r32719 : Mixed 32719 32720 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1571)) (t:=(-8504)) (by decide +kernel) s32719x0_2 p32719x0_5 (by decide +kernel))
private theorem g32719 : Mixed 32720 32749 := from_sparse (skip_interval (n:=29) (w:=0x4058080608448083a04018082620028081204238082e08018083204158080610) (by decide +kernel))
private theorem s32749x0_1 : Sum (candidate 32749) 1 192 606 := checked (by decide +kernel)
private theorem s32749x1_2 : Sum (candidate 32749) 193 37 (-2286) := checked (by decide +kernel)
private theorem s32749x0_2 : Sum (candidate 32749) 1 229 (-1680) := join (a:=1) (n:=192) (m:=37) (z:=606) (w:=(-2286)) s32749x0_1 s32749x1_2
private theorem p32749x0_1 : Sum (page 32749) 0 32 28101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32749x1_2 : Sum (page 32749) 32 32 (-22665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32749x0_2 : Sum (page 32749) 0 64 5436 := join (a:=0) (n:=32) (m:=32) (z:=28101) (w:=(-22665)) p32749x0_1 p32749x1_2
private theorem p32749x2_3 : Sum (page 32749) 64 32 (-28903) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32749x3_4 : Sum (page 32749) 96 32 20536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32749x4_5 : Sum (page 32749) 128 2 (-5464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32749x3_5 : Sum (page 32749) 96 34 15072 := join (a:=96) (n:=32) (m:=2) (z:=20536) (w:=(-5464)) p32749x3_4 p32749x4_5
private theorem p32749x2_5 : Sum (page 32749) 64 66 (-13831) := join (a:=64) (n:=32) (m:=34) (z:=(-28903)) (w:=15072) p32749x2_3 p32749x3_5
private theorem p32749x0_5 : Sum (page 32749) 0 130 (-8395) := join (a:=0) (n:=64) (m:=66) (z:=5436) (w:=(-13831)) p32749x0_2 p32749x2_5
private theorem r32749 : Mixed 32749 32750 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1680)) (t:=(-8395)) (by decide +kernel) s32749x0_2 p32749x0_5 (by decide +kernel))
private theorem g32749 : Mixed 32750 32761 := from_sparse (skip_interval (n:=11) (w:=0x202202018100a02038403602) (by decide +kernel))
private theorem s32761x0_1 : Sum (candidate 32761) 1 192 588 := checked (by decide +kernel)
private theorem s32761x1_2 : Sum (candidate 32761) 193 37 (-2319) := checked (by decide +kernel)
private theorem s32761x0_2 : Sum (candidate 32761) 1 229 (-1731) := join (a:=1) (n:=192) (m:=37) (z:=588) (w:=(-2319)) s32761x0_1 s32761x1_2
private theorem p32761x0_1 : Sum (page 32761) 0 32 28136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32761x1_2 : Sum (page 32761) 32 32 (-22670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32761x0_2 : Sum (page 32761) 0 64 5466 := join (a:=0) (n:=32) (m:=32) (z:=28136) (w:=(-22670)) p32761x0_1 p32761x1_2
private theorem p32761x2_3 : Sum (page 32761) 64 32 (-28927) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32761x3_4 : Sum (page 32761) 96 32 20566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32761x4_5 : Sum (page 32761) 128 2 (-5449) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32761x3_5 : Sum (page 32761) 96 34 15117 := join (a:=96) (n:=32) (m:=2) (z:=20566) (w:=(-5449)) p32761x3_4 p32761x4_5
private theorem p32761x2_5 : Sum (page 32761) 64 66 (-13810) := join (a:=64) (n:=32) (m:=34) (z:=(-28927)) (w:=15117) p32761x2_3 p32761x3_5
private theorem p32761x0_5 : Sum (page 32761) 0 130 (-8344) := join (a:=0) (n:=64) (m:=66) (z:=5466) (w:=(-13810)) p32761x0_2 p32761x2_5
private theorem r32761 : Mixed 32761 32762 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1731)) (t:=(-8344)) (by decide +kernel) s32761x0_2 p32761x0_5 (by decide +kernel))
private theorem g32761 : Mixed 32762 32768 := from_sparse (skip_interval (n:=6) (w:=0xe02028100602) (by decide +kernel))
private theorem s32768x0_1 : Sum (candidate 32768) 1 192 595 := checked (by decide +kernel)
private theorem s32768x1_2 : Sum (candidate 32768) 193 37 (-2287) := checked (by decide +kernel)
private theorem s32768x0_2 : Sum (candidate 32768) 1 229 (-1692) := join (a:=1) (n:=192) (m:=37) (z:=595) (w:=(-2287)) s32768x0_1 s32768x1_2
private theorem p32768x0_1 : Sum (page 32768) 0 32 28095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32768x1_2 : Sum (page 32768) 32 32 (-22666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32768x0_2 : Sum (page 32768) 0 64 5429 := join (a:=0) (n:=32) (m:=32) (z:=28095) (w:=(-22666)) p32768x0_1 p32768x1_2
private theorem p32768x2_3 : Sum (page 32768) 64 32 (-28899) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32768x3_4 : Sum (page 32768) 96 32 20542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32768x4_5 : Sum (page 32768) 128 2 (-5455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32768x3_5 : Sum (page 32768) 96 34 15087 := join (a:=96) (n:=32) (m:=2) (z:=20542) (w:=(-5455)) p32768x3_4 p32768x4_5
private theorem p32768x2_5 : Sum (page 32768) 64 66 (-13812) := join (a:=64) (n:=32) (m:=34) (z:=(-28899)) (w:=15087) p32768x2_3 p32768x3_5
private theorem p32768x0_5 : Sum (page 32768) 0 130 (-8383) := join (a:=0) (n:=64) (m:=66) (z:=5429) (w:=(-13812)) p32768x0_2 p32768x2_5
private theorem r32768 : Mixed 32768 32769 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1692)) (t:=(-8383)) (by decide +kernel) s32768x0_2 p32768x0_5 (by decide +kernel))
private theorem g32768 : Mixed 32769 32771 := from_sparse (skip_interval (n:=2) (w:=0x409) (by decide +kernel))
private theorem s32771x0_1 : Sum (candidate 32771) 1 192 605 := checked (by decide +kernel)
private theorem s32771x1_2 : Sum (candidate 32771) 193 37 (-2308) := checked (by decide +kernel)
private theorem s32771x0_2 : Sum (candidate 32771) 1 229 (-1703) := join (a:=1) (n:=192) (m:=37) (z:=605) (w:=(-2308)) s32771x0_1 s32771x1_2
private theorem p32771x0_1 : Sum (page 32771) 0 32 28076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32771x1_2 : Sum (page 32771) 32 32 (-22693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32771x0_2 : Sum (page 32771) 0 64 5383 := join (a:=0) (n:=32) (m:=32) (z:=28076) (w:=(-22693)) p32771x0_1 p32771x1_2
private theorem p32771x2_3 : Sum (page 32771) 64 32 (-28878) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32771x3_4 : Sum (page 32771) 96 32 20582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32771x4_5 : Sum (page 32771) 128 2 (-5459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32771x3_5 : Sum (page 32771) 96 34 15123 := join (a:=96) (n:=32) (m:=2) (z:=20582) (w:=(-5459)) p32771x3_4 p32771x4_5
private theorem p32771x2_5 : Sum (page 32771) 64 66 (-13755) := join (a:=64) (n:=32) (m:=34) (z:=(-28878)) (w:=15123) p32771x2_3 p32771x3_5
private theorem p32771x0_5 : Sum (page 32771) 0 130 (-8372) := join (a:=0) (n:=64) (m:=66) (z:=5383) (w:=(-13755)) p32771x0_2 p32771x2_5
private theorem r32771 : Mixed 32771 32772 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1703)) (t:=(-8372)) (by decide +kernel) s32771x0_2 p32771x0_5 (by decide +kernel))
private theorem g32771 : Mixed 32772 32779 := from_sparse (skip_interval (n:=7) (w:=0x89208018081a04) (by decide +kernel))
private theorem s32779x0_1 : Sum (candidate 32779) 1 192 628 := checked (by decide +kernel)
private theorem s32779x1_2 : Sum (candidate 32779) 193 37 (-2288) := checked (by decide +kernel)
private theorem s32779x0_2 : Sum (candidate 32779) 1 229 (-1660) := join (a:=1) (n:=192) (m:=37) (z:=628) (w:=(-2288)) s32779x0_1 s32779x1_2
private theorem p32779x0_1 : Sum (page 32779) 0 32 28107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32779x1_2 : Sum (page 32779) 32 32 (-22687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32779x0_2 : Sum (page 32779) 0 64 5420 := join (a:=0) (n:=32) (m:=32) (z:=28107) (w:=(-22687)) p32779x0_1 p32779x1_2
private theorem p32779x2_3 : Sum (page 32779) 64 32 (-28915) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32779x3_4 : Sum (page 32779) 96 32 20532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32779x4_5 : Sum (page 32779) 128 2 (-5452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32779x3_5 : Sum (page 32779) 96 34 15080 := join (a:=96) (n:=32) (m:=2) (z:=20532) (w:=(-5452)) p32779x3_4 p32779x4_5
private theorem p32779x2_5 : Sum (page 32779) 64 66 (-13835) := join (a:=64) (n:=32) (m:=34) (z:=(-28915)) (w:=15080) p32779x2_3 p32779x3_5
private theorem p32779x0_5 : Sum (page 32779) 0 130 (-8415) := join (a:=0) (n:=64) (m:=66) (z:=5420) (w:=(-13835)) p32779x0_2 p32779x2_5
private theorem r32779 : Mixed 32779 32780 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1660)) (t:=(-8415)) (by decide +kernel) s32779x0_2 p32779x0_5 (by decide +kernel))
private theorem g32779 : Mixed 32780 32783 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s32783x0_1 : Sum (candidate 32783) 1 192 616 := checked (by decide +kernel)
private theorem s32783x1_2 : Sum (candidate 32783) 193 37 (-2285) := checked (by decide +kernel)
private theorem s32783x0_2 : Sum (candidate 32783) 1 229 (-1669) := join (a:=1) (n:=192) (m:=37) (z:=616) (w:=(-2285)) s32783x0_1 s32783x1_2
private theorem p32783x0_1 : Sum (page 32783) 0 32 28089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32783x1_2 : Sum (page 32783) 32 32 (-22664) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32783x0_2 : Sum (page 32783) 0 64 5425 := join (a:=0) (n:=32) (m:=32) (z:=28089) (w:=(-22664)) p32783x0_1 p32783x1_2
private theorem p32783x2_3 : Sum (page 32783) 64 32 (-28915) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32783x3_4 : Sum (page 32783) 96 32 20534 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32783x4_5 : Sum (page 32783) 128 2 (-5450) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32783x3_5 : Sum (page 32783) 96 34 15084 := join (a:=96) (n:=32) (m:=2) (z:=20534) (w:=(-5450)) p32783x3_4 p32783x4_5
private theorem p32783x2_5 : Sum (page 32783) 64 66 (-13831) := join (a:=64) (n:=32) (m:=34) (z:=(-28915)) (w:=15084) p32783x2_3 p32783x3_5
private theorem p32783x0_5 : Sum (page 32783) 0 130 (-8406) := join (a:=0) (n:=64) (m:=66) (z:=5425) (w:=(-13831)) p32783x0_2 p32783x2_5
private theorem r32783 : Mixed 32783 32784 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1669)) (t:=(-8406)) (by decide +kernel) s32783x0_2 p32783x0_5 (by decide +kernel))
private theorem g32783 : Mixed 32784 32789 := from_sparse (skip_interval (n:=5) (w:=0x4048080a10) (by decide +kernel))
private theorem s32789x0_1 : Sum (candidate 32789) 1 192 544 := checked (by decide +kernel)
private theorem s32789x1_2 : Sum (candidate 32789) 193 37 (-2268) := checked (by decide +kernel)
private theorem s32789x0_2 : Sum (candidate 32789) 1 229 (-1724) := join (a:=1) (n:=192) (m:=37) (z:=544) (w:=(-2268)) s32789x0_1 s32789x1_2
private theorem p32789x0_1 : Sum (page 32789) 0 32 28078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32789x1_2 : Sum (page 32789) 32 32 (-22653) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32789x0_2 : Sum (page 32789) 0 64 5425 := join (a:=0) (n:=32) (m:=32) (z:=28078) (w:=(-22653)) p32789x0_1 p32789x1_2
private theorem p32789x2_3 : Sum (page 32789) 64 32 (-28861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32789x3_4 : Sum (page 32789) 96 32 20529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32789x4_5 : Sum (page 32789) 128 2 (-5444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32789x3_5 : Sum (page 32789) 96 34 15085 := join (a:=96) (n:=32) (m:=2) (z:=20529) (w:=(-5444)) p32789x3_4 p32789x4_5
private theorem p32789x2_5 : Sum (page 32789) 64 66 (-13776) := join (a:=64) (n:=32) (m:=34) (z:=(-28861)) (w:=15085) p32789x2_3 p32789x3_5
private theorem p32789x0_5 : Sum (page 32789) 0 130 (-8351) := join (a:=0) (n:=64) (m:=66) (z:=5425) (w:=(-13776)) p32789x0_2 p32789x2_5
private theorem r32789 : Mixed 32789 32790 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1724)) (t:=(-8351)) (by decide +kernel) s32789x0_2 p32789x0_5 (by decide +kernel))
private theorem g32789 : Mixed 32790 32797 := from_sparse (skip_interval (n:=7) (w:=0x100a0201820f202) (by decide +kernel))
private theorem s32797x0_1 : Sum (candidate 32797) 1 192 526 := checked (by decide +kernel)
private theorem s32797x1_2 : Sum (candidate 32797) 193 37 (-2247) := checked (by decide +kernel)
private theorem s32797x0_2 : Sum (candidate 32797) 1 229 (-1721) := join (a:=1) (n:=192) (m:=37) (z:=526) (w:=(-2247)) s32797x0_1 s32797x1_2
private theorem p32797x0_1 : Sum (page 32797) 0 32 28093 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32797x1_2 : Sum (page 32797) 32 32 (-22595) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32797x0_2 : Sum (page 32797) 0 64 5498 := join (a:=0) (n:=32) (m:=32) (z:=28093) (w:=(-22595)) p32797x0_1 p32797x1_2
private theorem p32797x2_3 : Sum (page 32797) 64 32 (-28893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32797x3_4 : Sum (page 32797) 96 32 20478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32797x4_5 : Sum (page 32797) 128 2 (-5437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32797x3_5 : Sum (page 32797) 96 34 15041 := join (a:=96) (n:=32) (m:=2) (z:=20478) (w:=(-5437)) p32797x3_4 p32797x4_5
private theorem p32797x2_5 : Sum (page 32797) 64 66 (-13852) := join (a:=64) (n:=32) (m:=34) (z:=(-28893)) (w:=15041) p32797x2_3 p32797x3_5
private theorem p32797x0_5 : Sum (page 32797) 0 130 (-8354) := join (a:=0) (n:=64) (m:=66) (z:=5498) (w:=(-13852)) p32797x0_2 p32797x2_5
private theorem r32797 : Mixed 32797 32798 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1721)) (t:=(-8354)) (by decide +kernel) s32797x0_2 p32797x0_5 (by decide +kernel))
private theorem g32797 : Mixed 32798 32801 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s32801x0_1 : Sum (candidate 32801) 1 192 478 := checked (by decide +kernel)
private theorem s32801x1_2 : Sum (candidate 32801) 193 37 (-2240) := checked (by decide +kernel)
private theorem s32801x0_2 : Sum (candidate 32801) 1 229 (-1762) := join (a:=1) (n:=192) (m:=37) (z:=478) (w:=(-2240)) s32801x0_1 s32801x1_2
private theorem p32801x0_1 : Sum (page 32801) 0 32 28069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32801x1_2 : Sum (page 32801) 32 32 (-22561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32801x0_2 : Sum (page 32801) 0 64 5508 := join (a:=0) (n:=32) (m:=32) (z:=28069) (w:=(-22561)) p32801x0_1 p32801x1_2
private theorem p32801x2_3 : Sum (page 32801) 64 32 (-28871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32801x3_4 : Sum (page 32801) 96 32 20494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32801x4_5 : Sum (page 32801) 128 2 (-5444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32801x3_5 : Sum (page 32801) 96 34 15050 := join (a:=96) (n:=32) (m:=2) (z:=20494) (w:=(-5444)) p32801x3_4 p32801x4_5
private theorem p32801x2_5 : Sum (page 32801) 64 66 (-13821) := join (a:=64) (n:=32) (m:=34) (z:=(-28871)) (w:=15050) p32801x2_3 p32801x3_5
private theorem p32801x0_5 : Sum (page 32801) 0 130 (-8313) := join (a:=0) (n:=64) (m:=66) (z:=5508) (w:=(-13821)) p32801x0_2 p32801x2_5
private theorem r32801 : Mixed 32801 32802 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1762)) (t:=(-8313)) (by decide +kernel) s32801x0_2 p32801x0_5 (by decide +kernel))
private theorem g32801 : Mixed 32802 32803 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s32803x0_1 : Sum (candidate 32803) 1 192 484 := checked (by decide +kernel)
private theorem s32803x1_2 : Sum (candidate 32803) 193 37 (-2245) := checked (by decide +kernel)
private theorem s32803x0_2 : Sum (candidate 32803) 1 229 (-1761) := join (a:=1) (n:=192) (m:=37) (z:=484) (w:=(-2245)) s32803x0_1 s32803x1_2
private theorem p32803x0_1 : Sum (page 32803) 0 32 28070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32803x1_2 : Sum (page 32803) 32 32 (-22541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32803x0_2 : Sum (page 32803) 0 64 5529 := join (a:=0) (n:=32) (m:=32) (z:=28070) (w:=(-22541)) p32803x0_1 p32803x1_2
private theorem p32803x2_3 : Sum (page 32803) 64 32 (-28893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32803x3_4 : Sum (page 32803) 96 32 20498 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32803x4_5 : Sum (page 32803) 128 2 (-5448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32803x3_5 : Sum (page 32803) 96 34 15050 := join (a:=96) (n:=32) (m:=2) (z:=20498) (w:=(-5448)) p32803x3_4 p32803x4_5
private theorem p32803x2_5 : Sum (page 32803) 64 66 (-13843) := join (a:=64) (n:=32) (m:=34) (z:=(-28893)) (w:=15050) p32803x2_3 p32803x3_5
private theorem p32803x0_5 : Sum (page 32803) 0 130 (-8314) := join (a:=0) (n:=64) (m:=66) (z:=5529) (w:=(-13843)) p32803x0_2 p32803x2_5
private theorem r32803 : Mixed 32803 32804 := rect_one (certify (K:=229) (blocks:=130) (s:=(-1761)) (t:=(-8314)) (by decide +kernel) s32803x0_2 p32803x0_5 (by decide +kernel))
private theorem g32803 : Mixed 32804 32831 := from_sparse (skip_interval (n:=27) (w:=0x80604088083208048082e04128080610028081604018080e081a8080a04) (by decide +kernel))
private theorem s32831x0_1 : Sum (candidate 32831) 1 192 581 := checked (by decide +kernel)
private theorem s32831x1_2 : Sum (candidate 32831) 193 36 (-2157) := checked (by decide +kernel)
private theorem s32831x0_2 : Sum (candidate 32831) 1 228 (-1576) := join (a:=1) (n:=192) (m:=36) (z:=581) (w:=(-2157)) s32831x0_1 s32831x1_2
private theorem p32831x0_1 : Sum (page 32831) 0 32 28038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32831x1_2 : Sum (page 32831) 32 32 (-22616) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32831x0_2 : Sum (page 32831) 0 64 5422 := join (a:=0) (n:=32) (m:=32) (z:=28038) (w:=(-22616)) p32831x0_1 p32831x1_2
private theorem p32831x2_3 : Sum (page 32831) 64 32 (-28837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32831x3_4 : Sum (page 32831) 96 32 20414 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32831x4_5 : Sum (page 32831) 128 2 (-5454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32831x3_5 : Sum (page 32831) 96 34 14960 := join (a:=96) (n:=32) (m:=2) (z:=20414) (w:=(-5454)) p32831x3_4 p32831x4_5
private theorem p32831x2_5 : Sum (page 32831) 64 66 (-13877) := join (a:=64) (n:=32) (m:=34) (z:=(-28837)) (w:=14960) p32831x2_3 p32831x3_5
private theorem p32831x0_5 : Sum (page 32831) 0 130 (-8455) := join (a:=0) (n:=64) (m:=66) (z:=5422) (w:=(-13877)) p32831x0_2 p32831x2_5
private theorem r32831 : Mixed 32831 32832 := rect_one (certify (K:=228) (blocks:=130) (s:=(-1576)) (t:=(-8455)) (by decide +kernel) s32831x0_2 p32831x0_5 (by decide +kernel))
private theorem g32831 : Mixed 32832 32833 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s32833x0_1 : Sum (candidate 32833) 1 192 598 := checked (by decide +kernel)
private theorem s32833x1_2 : Sum (candidate 32833) 193 36 (-2159) := checked (by decide +kernel)
private theorem s32833x0_2 : Sum (candidate 32833) 1 228 (-1561) := join (a:=1) (n:=192) (m:=36) (z:=598) (w:=(-2159)) s32833x0_1 s32833x1_2
private theorem p32833x0_1 : Sum (page 32833) 0 32 28004 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32833x1_2 : Sum (page 32833) 32 32 (-22597) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32833x0_2 : Sum (page 32833) 0 64 5407 := join (a:=0) (n:=32) (m:=32) (z:=28004) (w:=(-22597)) p32833x0_1 p32833x1_2
private theorem p32833x2_3 : Sum (page 32833) 64 32 (-28824) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32833x3_4 : Sum (page 32833) 96 32 20402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32833x4_5 : Sum (page 32833) 128 2 (-5455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32833x3_5 : Sum (page 32833) 96 34 14947 := join (a:=96) (n:=32) (m:=2) (z:=20402) (w:=(-5455)) p32833x3_4 p32833x4_5
private theorem p32833x2_5 : Sum (page 32833) 64 66 (-13877) := join (a:=64) (n:=32) (m:=34) (z:=(-28824)) (w:=14947) p32833x2_3 p32833x3_5
private theorem p32833x0_5 : Sum (page 32833) 0 130 (-8470) := join (a:=0) (n:=64) (m:=66) (z:=5407) (w:=(-13877)) p32833x0_2 p32833x2_5
private theorem r32833 : Mixed 32833 32834 := rect_one (certify (K:=228) (blocks:=130) (s:=(-1561)) (t:=(-8470)) (by decide +kernel) s32833x0_2 p32833x0_5 (by decide +kernel))
private theorem g32833 : Mixed 32834 32839 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s32839x0_1 : Sum (candidate 32839) 1 192 631 := checked (by decide +kernel)
private theorem s32839x1_2 : Sum (candidate 32839) 193 36 (-2179) := checked (by decide +kernel)
private theorem s32839x0_2 : Sum (candidate 32839) 1 228 (-1548) := join (a:=1) (n:=192) (m:=36) (z:=631) (w:=(-2179)) s32839x0_1 s32839x1_2
private theorem p32839x0_1 : Sum (page 32839) 0 32 28051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32839x1_2 : Sum (page 32839) 32 32 (-22599) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32839x0_2 : Sum (page 32839) 0 64 5452 := join (a:=0) (n:=32) (m:=32) (z:=28051) (w:=(-22599)) p32839x0_1 p32839x1_2
private theorem p32839x2_3 : Sum (page 32839) 64 32 (-28847) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32839x3_4 : Sum (page 32839) 96 32 20366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32839x4_5 : Sum (page 32839) 128 2 (-5454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p32839x3_5 : Sum (page 32839) 96 34 14912 := join (a:=96) (n:=32) (m:=2) (z:=20366) (w:=(-5454)) p32839x3_4 p32839x4_5
private theorem p32839x2_5 : Sum (page 32839) 64 66 (-13935) := join (a:=64) (n:=32) (m:=34) (z:=(-28847)) (w:=14912) p32839x2_3 p32839x3_5
private theorem p32839x0_5 : Sum (page 32839) 0 130 (-8483) := join (a:=0) (n:=64) (m:=66) (z:=5452) (w:=(-13935)) p32839x0_2 p32839x2_5
private theorem r32839 : Mixed 32839 32840 := rect_one (certify (K:=228) (blocks:=130) (s:=(-1548)) (t:=(-8483)) (by decide +kernel) s32839x0_2 p32839x0_5 (by decide +kernel))
private theorem g32839 : Mixed 32840 32843 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem h0_1 : Mixed 32401 32402 := r32401
private theorem h1_2 : Mixed 32402 32411 := g32401
private theorem h2_3 : Mixed 32411 32412 := r32411
private theorem h1_3 : Mixed 32402 32412 := mixed_join (b:=32411) h1_2 h2_3
private theorem h0_3 : Mixed 32401 32412 := mixed_join (b:=32402) h0_1 h1_3
private theorem h3_4 : Mixed 32412 32413 := g32411
private theorem h4_5 : Mixed 32413 32414 := r32413
private theorem h5_6 : Mixed 32414 32423 := g32413
private theorem h4_6 : Mixed 32413 32423 := mixed_join (b:=32414) h4_5 h5_6
private theorem h3_6 : Mixed 32412 32423 := mixed_join (b:=32413) h3_4 h4_6
private theorem h0_6 : Mixed 32401 32423 := mixed_join (b:=32412) h0_3 h3_6
private theorem h6_7 : Mixed 32423 32424 := r32423
private theorem h7_8 : Mixed 32424 32429 := g32423
private theorem h8_9 : Mixed 32429 32430 := r32429
private theorem h7_9 : Mixed 32424 32430 := mixed_join (b:=32429) h7_8 h8_9
private theorem h6_9 : Mixed 32423 32430 := mixed_join (b:=32424) h6_7 h7_9
private theorem h9_10 : Mixed 32430 32441 := g32429
private theorem h10_11 : Mixed 32441 32442 := r32441
private theorem h11_12 : Mixed 32442 32443 := g32441
private theorem h10_12 : Mixed 32441 32443 := mixed_join (b:=32442) h10_11 h11_12
private theorem h9_12 : Mixed 32430 32443 := mixed_join (b:=32441) h9_10 h10_12
private theorem h6_12 : Mixed 32423 32443 := mixed_join (b:=32430) h6_9 h9_12
private theorem h0_12 : Mixed 32401 32443 := mixed_join (b:=32423) h0_6 h6_12
private theorem h12_13 : Mixed 32443 32444 := r32443
private theorem h13_14 : Mixed 32444 32467 := g32443
private theorem h14_15 : Mixed 32467 32468 := r32467
private theorem h13_15 : Mixed 32444 32468 := mixed_join (b:=32467) h13_14 h14_15
private theorem h12_15 : Mixed 32443 32468 := mixed_join (b:=32444) h12_13 h13_15
private theorem h15_16 : Mixed 32468 32479 := g32467
private theorem h16_17 : Mixed 32479 32480 := r32479
private theorem h17_18 : Mixed 32480 32491 := g32479
private theorem h16_18 : Mixed 32479 32491 := mixed_join (b:=32480) h16_17 h17_18
private theorem h15_18 : Mixed 32468 32491 := mixed_join (b:=32479) h15_16 h16_18
private theorem h12_18 : Mixed 32443 32491 := mixed_join (b:=32468) h12_15 h15_18
private theorem h18_19 : Mixed 32491 32492 := r32491
private theorem h19_20 : Mixed 32492 32497 := g32491
private theorem h20_21 : Mixed 32497 32498 := r32497
private theorem h19_21 : Mixed 32492 32498 := mixed_join (b:=32497) h19_20 h20_21
private theorem h18_21 : Mixed 32491 32498 := mixed_join (b:=32492) h18_19 h19_21
private theorem h21_22 : Mixed 32498 32503 := g32497
private theorem h22_23 : Mixed 32503 32504 := r32503
private theorem h23_24 : Mixed 32504 32507 := g32503
private theorem h22_24 : Mixed 32503 32507 := mixed_join (b:=32504) h22_23 h23_24
private theorem h21_24 : Mixed 32498 32507 := mixed_join (b:=32503) h21_22 h22_24
private theorem h18_24 : Mixed 32491 32507 := mixed_join (b:=32498) h18_21 h21_24
private theorem h12_24 : Mixed 32443 32507 := mixed_join (b:=32491) h12_18 h18_24
private theorem h0_24 : Mixed 32401 32507 := mixed_join (b:=32443) h0_12 h12_24
private theorem h24_25 : Mixed 32507 32508 := r32507
private theorem h25_26 : Mixed 32508 32531 := g32507
private theorem h26_27 : Mixed 32531 32532 := r32531
private theorem h25_27 : Mixed 32508 32532 := mixed_join (b:=32531) h25_26 h26_27
private theorem h24_27 : Mixed 32507 32532 := mixed_join (b:=32508) h24_25 h25_27
private theorem h27_28 : Mixed 32532 32533 := g32531
private theorem h28_29 : Mixed 32533 32534 := r32533
private theorem h29_30 : Mixed 32534 32537 := g32533
private theorem h28_30 : Mixed 32533 32537 := mixed_join (b:=32534) h28_29 h29_30
private theorem h27_30 : Mixed 32532 32537 := mixed_join (b:=32533) h27_28 h28_30
private theorem h24_30 : Mixed 32507 32537 := mixed_join (b:=32532) h24_27 h27_30
private theorem h30_31 : Mixed 32537 32538 := r32537
private theorem h31_32 : Mixed 32538 32561 := g32537
private theorem h32_33 : Mixed 32561 32562 := r32561
private theorem h31_33 : Mixed 32538 32562 := mixed_join (b:=32561) h31_32 h32_33
private theorem h30_33 : Mixed 32537 32562 := mixed_join (b:=32538) h30_31 h31_33
private theorem h33_34 : Mixed 32562 32563 := g32561
private theorem h34_35 : Mixed 32563 32564 := r32563
private theorem h35_36 : Mixed 32564 32569 := g32563
private theorem h34_36 : Mixed 32563 32569 := mixed_join (b:=32564) h34_35 h35_36
private theorem h33_36 : Mixed 32562 32569 := mixed_join (b:=32563) h33_34 h34_36
private theorem h30_36 : Mixed 32537 32569 := mixed_join (b:=32562) h30_33 h33_36
private theorem h24_36 : Mixed 32507 32569 := mixed_join (b:=32537) h24_30 h30_36
private theorem h36_37 : Mixed 32569 32570 := r32569
private theorem h37_38 : Mixed 32570 32573 := g32569
private theorem h38_39 : Mixed 32573 32574 := r32573
private theorem h37_39 : Mixed 32570 32574 := mixed_join (b:=32573) h37_38 h38_39
private theorem h36_39 : Mixed 32569 32574 := mixed_join (b:=32570) h36_37 h37_39
private theorem h39_40 : Mixed 32574 32579 := g32573
private theorem h40_41 : Mixed 32579 32580 := r32579
private theorem h41_42 : Mixed 32580 32587 := g32579
private theorem h40_42 : Mixed 32579 32587 := mixed_join (b:=32580) h40_41 h41_42
private theorem h39_42 : Mixed 32574 32587 := mixed_join (b:=32579) h39_40 h40_42
private theorem h36_42 : Mixed 32569 32587 := mixed_join (b:=32574) h36_39 h39_42
private theorem h42_43 : Mixed 32587 32588 := r32587
private theorem h43_44 : Mixed 32588 32603 := g32587
private theorem h44_45 : Mixed 32603 32604 := r32603
private theorem h43_45 : Mixed 32588 32604 := mixed_join (b:=32603) h43_44 h44_45
private theorem h42_45 : Mixed 32587 32604 := mixed_join (b:=32588) h42_43 h43_45
private theorem h45_46 : Mixed 32604 32609 := g32603
private theorem h46_47 : Mixed 32609 32610 := r32609
private theorem h47_48 : Mixed 32610 32611 := g32609
private theorem h46_48 : Mixed 32609 32611 := mixed_join (b:=32610) h46_47 h47_48
private theorem h45_48 : Mixed 32604 32611 := mixed_join (b:=32609) h45_46 h46_48
private theorem h42_48 : Mixed 32587 32611 := mixed_join (b:=32604) h42_45 h45_48
private theorem h36_48 : Mixed 32569 32611 := mixed_join (b:=32587) h36_42 h42_48
private theorem h24_48 : Mixed 32507 32611 := mixed_join (b:=32569) h24_36 h36_48
private theorem h0_48 : Mixed 32401 32611 := mixed_join (b:=32507) h0_24 h24_48
private theorem h48_49 : Mixed 32611 32612 := r32611
private theorem h49_50 : Mixed 32612 32621 := g32611
private theorem h50_51 : Mixed 32621 32622 := r32621
private theorem h49_51 : Mixed 32612 32622 := mixed_join (b:=32621) h49_50 h50_51
private theorem h48_51 : Mixed 32611 32622 := mixed_join (b:=32612) h48_49 h49_51
private theorem h51_52 : Mixed 32622 32633 := g32621
private theorem h52_53 : Mixed 32633 32634 := r32633
private theorem h53_54 : Mixed 32634 32647 := g32633
private theorem h52_54 : Mixed 32633 32647 := mixed_join (b:=32634) h52_53 h53_54
private theorem h51_54 : Mixed 32622 32647 := mixed_join (b:=32633) h51_52 h52_54
private theorem h48_54 : Mixed 32611 32647 := mixed_join (b:=32622) h48_51 h51_54
private theorem h54_55 : Mixed 32647 32648 := r32647
private theorem h55_56 : Mixed 32648 32653 := g32647
private theorem h56_57 : Mixed 32653 32654 := r32653
private theorem h55_57 : Mixed 32648 32654 := mixed_join (b:=32653) h55_56 h56_57
private theorem h54_57 : Mixed 32647 32654 := mixed_join (b:=32648) h54_55 h55_57
private theorem h57_58 : Mixed 32654 32687 := g32653
private theorem h58_59 : Mixed 32687 32688 := r32687
private theorem h59_60 : Mixed 32688 32693 := g32687
private theorem h58_60 : Mixed 32687 32693 := mixed_join (b:=32688) h58_59 h59_60
private theorem h57_60 : Mixed 32654 32693 := mixed_join (b:=32687) h57_58 h58_60
private theorem h54_60 : Mixed 32647 32693 := mixed_join (b:=32654) h54_57 h57_60
private theorem h48_60 : Mixed 32611 32693 := mixed_join (b:=32647) h48_54 h54_60
private theorem h60_61 : Mixed 32693 32694 := r32693
private theorem h61_62 : Mixed 32694 32707 := g32693
private theorem h62_63 : Mixed 32707 32708 := r32707
private theorem h61_63 : Mixed 32694 32708 := mixed_join (b:=32707) h61_62 h62_63
private theorem h60_63 : Mixed 32693 32708 := mixed_join (b:=32694) h60_61 h61_63
private theorem h63_64 : Mixed 32708 32713 := g32707
private theorem h64_65 : Mixed 32713 32714 := r32713
private theorem h65_66 : Mixed 32714 32717 := g32713
private theorem h64_66 : Mixed 32713 32717 := mixed_join (b:=32714) h64_65 h65_66
private theorem h63_66 : Mixed 32708 32717 := mixed_join (b:=32713) h63_64 h64_66
private theorem h60_66 : Mixed 32693 32717 := mixed_join (b:=32708) h60_63 h63_66
private theorem h66_67 : Mixed 32717 32718 := r32717
private theorem h67_68 : Mixed 32718 32719 := g32717
private theorem h68_69 : Mixed 32719 32720 := r32719
private theorem h67_69 : Mixed 32718 32720 := mixed_join (b:=32719) h67_68 h68_69
private theorem h66_69 : Mixed 32717 32720 := mixed_join (b:=32718) h66_67 h67_69
private theorem h69_70 : Mixed 32720 32749 := g32719
private theorem h70_71 : Mixed 32749 32750 := r32749
private theorem h71_72 : Mixed 32750 32761 := g32749
private theorem h70_72 : Mixed 32749 32761 := mixed_join (b:=32750) h70_71 h71_72
private theorem h69_72 : Mixed 32720 32761 := mixed_join (b:=32749) h69_70 h70_72
private theorem h66_72 : Mixed 32717 32761 := mixed_join (b:=32720) h66_69 h69_72
private theorem h60_72 : Mixed 32693 32761 := mixed_join (b:=32717) h60_66 h66_72
private theorem h48_72 : Mixed 32611 32761 := mixed_join (b:=32693) h48_60 h60_72
private theorem h72_73 : Mixed 32761 32762 := r32761
private theorem h73_74 : Mixed 32762 32768 := g32761
private theorem h74_75 : Mixed 32768 32769 := r32768
private theorem h73_75 : Mixed 32762 32769 := mixed_join (b:=32768) h73_74 h74_75
private theorem h72_75 : Mixed 32761 32769 := mixed_join (b:=32762) h72_73 h73_75
private theorem h75_76 : Mixed 32769 32771 := g32768
private theorem h76_77 : Mixed 32771 32772 := r32771
private theorem h77_78 : Mixed 32772 32779 := g32771
private theorem h76_78 : Mixed 32771 32779 := mixed_join (b:=32772) h76_77 h77_78
private theorem h75_78 : Mixed 32769 32779 := mixed_join (b:=32771) h75_76 h76_78
private theorem h72_78 : Mixed 32761 32779 := mixed_join (b:=32769) h72_75 h75_78
private theorem h78_79 : Mixed 32779 32780 := r32779
private theorem h79_80 : Mixed 32780 32783 := g32779
private theorem h80_81 : Mixed 32783 32784 := r32783
private theorem h79_81 : Mixed 32780 32784 := mixed_join (b:=32783) h79_80 h80_81
private theorem h78_81 : Mixed 32779 32784 := mixed_join (b:=32780) h78_79 h79_81
private theorem h81_82 : Mixed 32784 32789 := g32783
private theorem h82_83 : Mixed 32789 32790 := r32789
private theorem h83_84 : Mixed 32790 32797 := g32789
private theorem h82_84 : Mixed 32789 32797 := mixed_join (b:=32790) h82_83 h83_84
private theorem h81_84 : Mixed 32784 32797 := mixed_join (b:=32789) h81_82 h82_84
private theorem h78_84 : Mixed 32779 32797 := mixed_join (b:=32784) h78_81 h81_84
private theorem h72_84 : Mixed 32761 32797 := mixed_join (b:=32779) h72_78 h78_84
private theorem h84_85 : Mixed 32797 32798 := r32797
private theorem h85_86 : Mixed 32798 32801 := g32797
private theorem h86_87 : Mixed 32801 32802 := r32801
private theorem h85_87 : Mixed 32798 32802 := mixed_join (b:=32801) h85_86 h86_87
private theorem h84_87 : Mixed 32797 32802 := mixed_join (b:=32798) h84_85 h85_87
private theorem h87_88 : Mixed 32802 32803 := g32801
private theorem h88_89 : Mixed 32803 32804 := r32803
private theorem h89_90 : Mixed 32804 32831 := g32803
private theorem h88_90 : Mixed 32803 32831 := mixed_join (b:=32804) h88_89 h89_90
private theorem h87_90 : Mixed 32802 32831 := mixed_join (b:=32803) h87_88 h88_90
private theorem h84_90 : Mixed 32797 32831 := mixed_join (b:=32802) h84_87 h87_90
private theorem h90_91 : Mixed 32831 32832 := r32831
private theorem h91_92 : Mixed 32832 32833 := g32831
private theorem h92_93 : Mixed 32833 32834 := r32833
private theorem h91_93 : Mixed 32832 32834 := mixed_join (b:=32833) h91_92 h92_93
private theorem h90_93 : Mixed 32831 32834 := mixed_join (b:=32832) h90_91 h91_93
private theorem h93_94 : Mixed 32834 32839 := g32833
private theorem h94_95 : Mixed 32839 32840 := r32839
private theorem h95_96 : Mixed 32840 32843 := g32839
private theorem h94_96 : Mixed 32839 32843 := mixed_join (b:=32840) h94_95 h95_96
private theorem h93_96 : Mixed 32834 32843 := mixed_join (b:=32839) h93_94 h94_96
private theorem h90_96 : Mixed 32831 32843 := mixed_join (b:=32834) h90_93 h93_96
private theorem h84_96 : Mixed 32797 32843 := mixed_join (b:=32831) h84_90 h90_96
private theorem h72_96 : Mixed 32761 32843 := mixed_join (b:=32797) h72_84 h84_96
private theorem h48_96 : Mixed 32611 32843 := mixed_join (b:=32761) h48_72 h72_96
private theorem h0_96 : Mixed 32401 32843 := mixed_join (b:=32611) h0_48 h48_96
public theorem rows : Mixed 32401 32843 := h0_96
end ButheNumeric.Rect.RectGroup074
