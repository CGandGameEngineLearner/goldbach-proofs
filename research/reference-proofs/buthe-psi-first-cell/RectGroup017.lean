module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup017
private theorem s5869x0_1 : Sum (candidate 5869) 1 192 (-423) := checked (by decide +kernel)
private theorem s5869x1_2 : Sum (candidate 5869) 193 192 (-265) := checked (by decide +kernel)
private theorem s5869x2_3 : Sum (candidate 5869) 385 159 (-5523) := checked (by decide +kernel)
private theorem s5869x1_3 : Sum (candidate 5869) 193 351 (-5788) := join (a:=193) (n:=192) (m:=159) (z:=(-265)) (w:=(-5523)) s5869x1_2 s5869x2_3
private theorem s5869x0_3 : Sum (candidate 5869) 1 543 (-6211) := join (a:=1) (n:=192) (m:=351) (z:=(-423)) (w:=(-5788)) s5869x0_1 s5869x1_3
private theorem p5869x0_1 : Sum (page 5869) 0 32 156937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5869x1_2 : Sum (page 5869) 32 32 (-126486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5869x0_2 : Sum (page 5869) 0 64 30451 := join (a:=0) (n:=32) (m:=32) (z:=156937) (w:=(-126486)) p5869x0_1 p5869x1_2
private theorem p5869x2_3 : Sum (page 5869) 64 32 (-161608) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5869x3_4 : Sum (page 5869) 96 32 114556 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5869x4_5 : Sum (page 5869) 128 32 17002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5869x3_5 : Sum (page 5869) 96 64 131558 := join (a:=96) (n:=32) (m:=32) (z:=114556) (w:=17002) p5869x3_4 p5869x4_5
private theorem p5869x2_5 : Sum (page 5869) 64 96 (-30050) := join (a:=64) (n:=32) (m:=64) (z:=(-161608)) (w:=131558) p5869x2_3 p5869x3_5
private theorem p5869x0_5 : Sum (page 5869) 0 160 401 := join (a:=0) (n:=64) (m:=96) (z:=30451) (w:=(-30050)) p5869x0_2 p5869x2_5
private theorem p5869x5_6 : Sum (page 5869) 160 32 5512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5869x6_7 : Sum (page 5869) 192 32 (-74619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5869x5_7 : Sum (page 5869) 160 64 (-69107) := join (a:=160) (n:=32) (m:=32) (z:=5512) (w:=(-74619)) p5869x5_6 p5869x6_7
private theorem p5869x7_8 : Sum (page 5869) 224 32 82460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5869x8_9 : Sum (page 5869) 256 32 66843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5869x9_10 : Sum (page 5869) 288 18 (-7053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5869x8_10 : Sum (page 5869) 256 50 59790 := join (a:=256) (n:=32) (m:=18) (z:=66843) (w:=(-7053)) p5869x8_9 p5869x9_10
private theorem p5869x7_10 : Sum (page 5869) 224 82 142250 := join (a:=224) (n:=32) (m:=50) (z:=82460) (w:=59790) p5869x7_8 p5869x8_10
private theorem p5869x5_10 : Sum (page 5869) 160 146 73143 := join (a:=160) (n:=64) (m:=82) (z:=(-69107)) (w:=142250) p5869x5_7 p5869x7_10
private theorem p5869x0_10 : Sum (page 5869) 0 306 73544 := join (a:=0) (n:=160) (m:=146) (z:=401) (w:=73143) p5869x0_5 p5869x5_10
private theorem r5869 : Mixed 5869 5870 := rect_one (certify (K:=543) (blocks:=306) (s:=(-6211)) (t:=73544) (by decide +kernel) s5869x0_3 p5869x0_10 (by decide +kernel))
private theorem g5869 : Mixed 5870 5879 := from_sparse (skip_interval (n:=9) (w:=0x2048105e02038400602) (by decide +kernel))
private theorem s5879x0_1 : Sum (candidate 5879) 1 192 (-293) := checked (by decide +kernel)
private theorem s5879x1_2 : Sum (candidate 5879) 193 192 (-392) := checked (by decide +kernel)
private theorem s5879x2_3 : Sum (candidate 5879) 385 158 (-5502) := checked (by decide +kernel)
private theorem s5879x1_3 : Sum (candidate 5879) 193 350 (-5894) := join (a:=193) (n:=192) (m:=158) (z:=(-392)) (w:=(-5502)) s5879x1_2 s5879x2_3
private theorem s5879x0_3 : Sum (candidate 5879) 1 542 (-6187) := join (a:=1) (n:=192) (m:=350) (z:=(-293)) (w:=(-5894)) s5879x0_1 s5879x1_3
private theorem p5879x0_1 : Sum (page 5879) 0 32 156661 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5879x1_2 : Sum (page 5879) 32 32 (-126237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5879x0_2 : Sum (page 5879) 0 64 30424 := join (a:=0) (n:=32) (m:=32) (z:=156661) (w:=(-126237)) p5879x0_1 p5879x1_2
private theorem p5879x2_3 : Sum (page 5879) 64 32 (-161277) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5879x3_4 : Sum (page 5879) 96 32 114451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5879x4_5 : Sum (page 5879) 128 32 16967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5879x3_5 : Sum (page 5879) 96 64 131418 := join (a:=96) (n:=32) (m:=32) (z:=114451) (w:=16967) p5879x3_4 p5879x4_5
private theorem p5879x2_5 : Sum (page 5879) 64 96 (-29859) := join (a:=64) (n:=32) (m:=64) (z:=(-161277)) (w:=131418) p5879x2_3 p5879x3_5
private theorem p5879x0_5 : Sum (page 5879) 0 160 565 := join (a:=0) (n:=64) (m:=96) (z:=30424) (w:=(-29859)) p5879x0_2 p5879x2_5
private theorem p5879x5_6 : Sum (page 5879) 160 32 5508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5879x6_7 : Sum (page 5879) 192 32 (-74541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5879x5_7 : Sum (page 5879) 160 64 (-69033) := join (a:=160) (n:=32) (m:=32) (z:=5508) (w:=(-74541)) p5879x5_6 p5879x6_7
private theorem p5879x7_8 : Sum (page 5879) 224 32 82198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5879x8_9 : Sum (page 5879) 256 32 66741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5879x9_10 : Sum (page 5879) 288 18 (-7075) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5879x8_10 : Sum (page 5879) 256 50 59666 := join (a:=256) (n:=32) (m:=18) (z:=66741) (w:=(-7075)) p5879x8_9 p5879x9_10
private theorem p5879x7_10 : Sum (page 5879) 224 82 141864 := join (a:=224) (n:=32) (m:=50) (z:=82198) (w:=59666) p5879x7_8 p5879x8_10
private theorem p5879x5_10 : Sum (page 5879) 160 146 72831 := join (a:=160) (n:=64) (m:=82) (z:=(-69033)) (w:=141864) p5879x5_7 p5879x7_10
private theorem p5879x0_10 : Sum (page 5879) 0 306 73396 := join (a:=0) (n:=160) (m:=146) (z:=565) (w:=72831) p5879x0_5 p5879x5_10
private theorem r5879 : Mixed 5879 5880 := rect_one (certify (K:=542) (blocks:=306) (s:=(-6187)) (t:=73396) (by decide +kernel) s5879x0_3 p5879x0_10 (by decide +kernel))
private theorem g5879 : Mixed 5880 5881 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s5881x0_1 : Sum (candidate 5881) 1 192 30 := checked (by decide +kernel)
private theorem s5881x1_2 : Sum (candidate 5881) 193 192 (-624) := checked (by decide +kernel)
private theorem s5881x2_3 : Sum (candidate 5881) 385 158 (-5480) := checked (by decide +kernel)
private theorem s5881x1_3 : Sum (candidate 5881) 193 350 (-6104) := join (a:=193) (n:=192) (m:=158) (z:=(-624)) (w:=(-5480)) s5881x1_2 s5881x2_3
private theorem s5881x0_3 : Sum (candidate 5881) 1 542 (-6074) := join (a:=1) (n:=192) (m:=350) (z:=30) (w:=(-6104)) s5881x0_1 s5881x1_3
private theorem p5881x0_1 : Sum (page 5881) 0 32 156604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5881x1_2 : Sum (page 5881) 32 32 (-126209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5881x0_2 : Sum (page 5881) 0 64 30395 := join (a:=0) (n:=32) (m:=32) (z:=156604) (w:=(-126209)) p5881x0_1 p5881x1_2
private theorem p5881x2_3 : Sum (page 5881) 64 32 (-161281) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5881x3_4 : Sum (page 5881) 96 32 114358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5881x4_5 : Sum (page 5881) 128 32 16983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5881x3_5 : Sum (page 5881) 96 64 131341 := join (a:=96) (n:=32) (m:=32) (z:=114358) (w:=16983) p5881x3_4 p5881x4_5
private theorem p5881x2_5 : Sum (page 5881) 64 96 (-29940) := join (a:=64) (n:=32) (m:=64) (z:=(-161281)) (w:=131341) p5881x2_3 p5881x3_5
private theorem p5881x0_5 : Sum (page 5881) 0 160 455 := join (a:=0) (n:=64) (m:=96) (z:=30395) (w:=(-29940)) p5881x0_2 p5881x2_5
private theorem p5881x5_6 : Sum (page 5881) 160 32 5498 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5881x6_7 : Sum (page 5881) 192 32 (-74469) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5881x5_7 : Sum (page 5881) 160 64 (-68971) := join (a:=160) (n:=32) (m:=32) (z:=5498) (w:=(-74469)) p5881x5_6 p5881x6_7
private theorem p5881x7_8 : Sum (page 5881) 224 32 82173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5881x8_9 : Sum (page 5881) 256 32 66638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5881x9_10 : Sum (page 5881) 288 18 (-7012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5881x8_10 : Sum (page 5881) 256 50 59626 := join (a:=256) (n:=32) (m:=18) (z:=66638) (w:=(-7012)) p5881x8_9 p5881x9_10
private theorem p5881x7_10 : Sum (page 5881) 224 82 141799 := join (a:=224) (n:=32) (m:=50) (z:=82173) (w:=59626) p5881x7_8 p5881x8_10
private theorem p5881x5_10 : Sum (page 5881) 160 146 72828 := join (a:=160) (n:=64) (m:=82) (z:=(-68971)) (w:=141799) p5881x5_7 p5881x7_10
private theorem p5881x0_10 : Sum (page 5881) 0 306 73283 := join (a:=0) (n:=160) (m:=146) (z:=455) (w:=72828) p5881x0_5 p5881x5_10
private theorem r5881 : Mixed 5881 5882 := rect_one (certify (K:=542) (blocks:=306) (s:=(-6074)) (t:=73283) (by decide +kernel) s5881x0_3 p5881x0_10 (by decide +kernel))
private theorem g5881 : Mixed 5882 5897 := from_sparse (skip_interval (n:=15) (w:=0x2012022381056020185c0e02028100602) (by decide +kernel))
private theorem s5897x0_1 : Sum (candidate 5897) 1 192 (-845) := checked (by decide +kernel)
private theorem s5897x1_2 : Sum (candidate 5897) 193 192 43 := checked (by decide +kernel)
private theorem s5897x2_3 : Sum (candidate 5897) 385 157 (-5269) := checked (by decide +kernel)
private theorem s5897x1_3 : Sum (candidate 5897) 193 349 (-5226) := join (a:=193) (n:=192) (m:=157) (z:=43) (w:=(-5269)) s5897x1_2 s5897x2_3
private theorem s5897x0_3 : Sum (candidate 5897) 1 541 (-6071) := join (a:=1) (n:=192) (m:=349) (z:=(-845)) (w:=(-5226)) s5897x0_1 s5897x1_3
private theorem p5897x0_1 : Sum (page 5897) 0 32 156250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5897x1_2 : Sum (page 5897) 32 32 (-125889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5897x0_2 : Sum (page 5897) 0 64 30361 := join (a:=0) (n:=32) (m:=32) (z:=156250) (w:=(-125889)) p5897x0_1 p5897x1_2
private theorem p5897x2_3 : Sum (page 5897) 64 32 (-160778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5897x3_4 : Sum (page 5897) 96 32 113996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5897x4_5 : Sum (page 5897) 128 32 16927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5897x3_5 : Sum (page 5897) 96 64 130923 := join (a:=96) (n:=32) (m:=32) (z:=113996) (w:=16927) p5897x3_4 p5897x4_5
private theorem p5897x2_5 : Sum (page 5897) 64 96 (-29855) := join (a:=64) (n:=32) (m:=64) (z:=(-160778)) (w:=130923) p5897x2_3 p5897x3_5
private theorem p5897x0_5 : Sum (page 5897) 0 160 506 := join (a:=0) (n:=64) (m:=96) (z:=30361) (w:=(-29855)) p5897x0_2 p5897x2_5
private theorem p5897x5_6 : Sum (page 5897) 160 32 5489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5897x6_7 : Sum (page 5897) 192 32 (-74310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5897x5_7 : Sum (page 5897) 160 64 (-68821) := join (a:=160) (n:=32) (m:=32) (z:=5489) (w:=(-74310)) p5897x5_6 p5897x6_7
private theorem p5897x7_8 : Sum (page 5897) 224 32 81952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5897x8_9 : Sum (page 5897) 256 32 66520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5897x9_10 : Sum (page 5897) 288 18 (-7001) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5897x8_10 : Sum (page 5897) 256 50 59519 := join (a:=256) (n:=32) (m:=18) (z:=66520) (w:=(-7001)) p5897x8_9 p5897x9_10
private theorem p5897x7_10 : Sum (page 5897) 224 82 141471 := join (a:=224) (n:=32) (m:=50) (z:=81952) (w:=59519) p5897x7_8 p5897x8_10
private theorem p5897x5_10 : Sum (page 5897) 160 146 72650 := join (a:=160) (n:=64) (m:=82) (z:=(-68821)) (w:=141471) p5897x5_7 p5897x7_10
private theorem p5897x0_10 : Sum (page 5897) 0 306 73156 := join (a:=0) (n:=160) (m:=146) (z:=506) (w:=72650) p5897x0_5 p5897x5_10
private theorem r5897 : Mixed 5897 5898 := rect_one (certify (K:=541) (blocks:=306) (s:=(-6071)) (t:=73156) (by decide +kernel) s5897x0_3 p5897x0_10 (by decide +kernel))
private theorem g5897 : Mixed 5898 5903 := from_sparse (skip_interval (n:=5) (w:=0x2018102202) (by decide +kernel))
private theorem s5903x0_1 : Sum (candidate 5903) 1 192 (-278) := checked (by decide +kernel)
private theorem s5903x1_2 : Sum (candidate 5903) 193 192 (-520) := checked (by decide +kernel)
private theorem s5903x2_3 : Sum (candidate 5903) 385 156 (-5491) := checked (by decide +kernel)
private theorem s5903x1_3 : Sum (candidate 5903) 193 348 (-6011) := join (a:=193) (n:=192) (m:=156) (z:=(-520)) (w:=(-5491)) s5903x1_2 s5903x2_3
private theorem s5903x0_3 : Sum (candidate 5903) 1 540 (-6289) := join (a:=1) (n:=192) (m:=348) (z:=(-278)) (w:=(-6011)) s5903x0_1 s5903x1_3
private theorem p5903x0_1 : Sum (page 5903) 0 32 156071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5903x1_2 : Sum (page 5903) 32 32 (-125766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5903x0_2 : Sum (page 5903) 0 64 30305 := join (a:=0) (n:=32) (m:=32) (z:=156071) (w:=(-125766)) p5903x0_1 p5903x1_2
private theorem p5903x2_3 : Sum (page 5903) 64 32 (-160669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5903x3_4 : Sum (page 5903) 96 32 114008 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5903x4_5 : Sum (page 5903) 128 32 16886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5903x3_5 : Sum (page 5903) 96 64 130894 := join (a:=96) (n:=32) (m:=32) (z:=114008) (w:=16886) p5903x3_4 p5903x4_5
private theorem p5903x2_5 : Sum (page 5903) 64 96 (-29775) := join (a:=64) (n:=32) (m:=64) (z:=(-160669)) (w:=130894) p5903x2_3 p5903x3_5
private theorem p5903x0_5 : Sum (page 5903) 0 160 530 := join (a:=0) (n:=64) (m:=96) (z:=30305) (w:=(-29775)) p5903x0_2 p5903x2_5
private theorem p5903x5_6 : Sum (page 5903) 160 32 5477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5903x6_7 : Sum (page 5903) 192 32 (-74183) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5903x5_7 : Sum (page 5903) 160 64 (-68706) := join (a:=160) (n:=32) (m:=32) (z:=5477) (w:=(-74183)) p5903x5_6 p5903x6_7
private theorem p5903x7_8 : Sum (page 5903) 224 32 81922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5903x8_9 : Sum (page 5903) 256 32 66511 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5903x9_10 : Sum (page 5903) 288 18 (-7007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5903x8_10 : Sum (page 5903) 256 50 59504 := join (a:=256) (n:=32) (m:=18) (z:=66511) (w:=(-7007)) p5903x8_9 p5903x9_10
private theorem p5903x7_10 : Sum (page 5903) 224 82 141426 := join (a:=224) (n:=32) (m:=50) (z:=81922) (w:=59504) p5903x7_8 p5903x8_10
private theorem p5903x5_10 : Sum (page 5903) 160 146 72720 := join (a:=160) (n:=64) (m:=82) (z:=(-68706)) (w:=141426) p5903x5_7 p5903x7_10
private theorem p5903x0_10 : Sum (page 5903) 0 306 73250 := join (a:=0) (n:=160) (m:=146) (z:=530) (w:=72720) p5903x0_5 p5903x5_10
private theorem r5903 : Mixed 5903 5904 := rect_one (certify (K:=540) (blocks:=306) (s:=(-6289)) (t:=73250) (by decide +kernel) s5903x0_3 p5903x0_10 (by decide +kernel))
private theorem g5903 : Mixed 5904 5923 := from_sparse (skip_interval (n:=19) (w:=0x83e20018087a040280892080b8082604018080a10) (by decide +kernel))
private theorem s5923x0_1 : Sum (candidate 5923) 1 192 (-632) := checked (by decide +kernel)
private theorem s5923x1_2 : Sum (candidate 5923) 193 192 (-261) := checked (by decide +kernel)
private theorem s5923x2_3 : Sum (candidate 5923) 385 156 (-5092) := checked (by decide +kernel)
private theorem s5923x1_3 : Sum (candidate 5923) 193 348 (-5353) := join (a:=193) (n:=192) (m:=156) (z:=(-261)) (w:=(-5092)) s5923x1_2 s5923x2_3
private theorem s5923x0_3 : Sum (candidate 5923) 1 540 (-5985) := join (a:=1) (n:=192) (m:=348) (z:=(-632)) (w:=(-5353)) s5923x0_1 s5923x1_3
private theorem p5923x0_1 : Sum (page 5923) 0 32 155540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5923x1_2 : Sum (page 5923) 32 32 (-125326) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5923x0_2 : Sum (page 5923) 0 64 30214 := join (a:=0) (n:=32) (m:=32) (z:=155540) (w:=(-125326)) p5923x0_1 p5923x1_2
private theorem p5923x2_3 : Sum (page 5923) 64 32 (-160120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5923x3_4 : Sum (page 5923) 96 32 113479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5923x4_5 : Sum (page 5923) 128 32 16859 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5923x3_5 : Sum (page 5923) 96 64 130338 := join (a:=96) (n:=32) (m:=32) (z:=113479) (w:=16859) p5923x3_4 p5923x4_5
private theorem p5923x2_5 : Sum (page 5923) 64 96 (-29782) := join (a:=64) (n:=32) (m:=64) (z:=(-160120)) (w:=130338) p5923x2_3 p5923x3_5
private theorem p5923x0_5 : Sum (page 5923) 0 160 432 := join (a:=0) (n:=64) (m:=96) (z:=30214) (w:=(-29782)) p5923x0_2 p5923x2_5
private theorem p5923x5_6 : Sum (page 5923) 160 32 5485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5923x6_7 : Sum (page 5923) 192 32 (-73961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5923x5_7 : Sum (page 5923) 160 64 (-68476) := join (a:=160) (n:=32) (m:=32) (z:=5485) (w:=(-73961)) p5923x5_6 p5923x6_7
private theorem p5923x7_8 : Sum (page 5923) 224 32 81664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5923x8_9 : Sum (page 5923) 256 32 66289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5923x9_10 : Sum (page 5923) 288 17 597 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5923x8_10 : Sum (page 5923) 256 49 66886 := join (a:=256) (n:=32) (m:=17) (z:=66289) (w:=597) p5923x8_9 p5923x9_10
private theorem p5923x7_10 : Sum (page 5923) 224 81 148550 := join (a:=224) (n:=32) (m:=49) (z:=81664) (w:=66886) p5923x7_8 p5923x8_10
private theorem p5923x5_10 : Sum (page 5923) 160 145 80074 := join (a:=160) (n:=64) (m:=81) (z:=(-68476)) (w:=148550) p5923x5_7 p5923x7_10
private theorem p5923x0_10 : Sum (page 5923) 0 305 80506 := join (a:=0) (n:=160) (m:=145) (z:=432) (w:=80074) p5923x0_5 p5923x5_10
private theorem r5923 : Mixed 5923 5924 := rect_one (certify (K:=540) (blocks:=305) (s:=(-5985)) (t:=80506) (by decide +kernel) s5923x0_3 p5923x0_10 (by decide +kernel))
private theorem g5923 : Mixed 5924 5927 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s5927x0_1 : Sum (candidate 5927) 1 192 (-555) := checked (by decide +kernel)
private theorem s5927x1_2 : Sum (candidate 5927) 193 192 (-113) := checked (by decide +kernel)
private theorem s5927x2_3 : Sum (candidate 5927) 385 156 (-5154) := checked (by decide +kernel)
private theorem s5927x1_3 : Sum (candidate 5927) 193 348 (-5267) := join (a:=193) (n:=192) (m:=156) (z:=(-113)) (w:=(-5154)) s5927x1_2 s5927x2_3
private theorem s5927x0_3 : Sum (candidate 5927) 1 540 (-5822) := join (a:=1) (n:=192) (m:=348) (z:=(-555)) (w:=(-5267)) s5927x0_1 s5927x1_3
private theorem p5927x0_1 : Sum (page 5927) 0 32 155424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5927x1_2 : Sum (page 5927) 32 32 (-125298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5927x0_2 : Sum (page 5927) 0 64 30126 := join (a:=0) (n:=32) (m:=32) (z:=155424) (w:=(-125298)) p5927x0_1 p5927x1_2
private theorem p5927x2_3 : Sum (page 5927) 64 32 (-159985) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5927x3_4 : Sum (page 5927) 96 32 113439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5927x4_5 : Sum (page 5927) 128 32 16853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5927x3_5 : Sum (page 5927) 96 64 130292 := join (a:=96) (n:=32) (m:=32) (z:=113439) (w:=16853) p5927x3_4 p5927x4_5
private theorem p5927x2_5 : Sum (page 5927) 64 96 (-29693) := join (a:=64) (n:=32) (m:=64) (z:=(-159985)) (w:=130292) p5927x2_3 p5927x3_5
private theorem p5927x0_5 : Sum (page 5927) 0 160 433 := join (a:=0) (n:=64) (m:=96) (z:=30126) (w:=(-29693)) p5927x0_2 p5927x2_5
private theorem p5927x5_6 : Sum (page 5927) 160 32 5442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5927x6_7 : Sum (page 5927) 192 32 (-73858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5927x5_7 : Sum (page 5927) 160 64 (-68416) := join (a:=160) (n:=32) (m:=32) (z:=5442) (w:=(-73858)) p5927x5_6 p5927x6_7
private theorem p5927x7_8 : Sum (page 5927) 224 32 81573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5927x8_9 : Sum (page 5927) 256 32 66153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5927x9_10 : Sum (page 5927) 288 17 600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5927x8_10 : Sum (page 5927) 256 49 66753 := join (a:=256) (n:=32) (m:=17) (z:=66153) (w:=600) p5927x8_9 p5927x9_10
private theorem p5927x7_10 : Sum (page 5927) 224 81 148326 := join (a:=224) (n:=32) (m:=49) (z:=81573) (w:=66753) p5927x7_8 p5927x8_10
private theorem p5927x5_10 : Sum (page 5927) 160 145 79910 := join (a:=160) (n:=64) (m:=81) (z:=(-68416)) (w:=148326) p5927x5_7 p5927x7_10
private theorem p5927x0_10 : Sum (page 5927) 0 305 80343 := join (a:=0) (n:=160) (m:=145) (z:=433) (w:=79910) p5927x0_5 p5927x5_10
private theorem r5927 : Mixed 5927 5928 := rect_one (certify (K:=540) (blocks:=305) (s:=(-5822)) (t:=80343) (by decide +kernel) s5927x0_3 p5927x0_10 (by decide +kernel))
private theorem g5927 : Mixed 5928 5939 := from_sparse (skip_interval (n:=11) (w:=0x80610028082204048086208) (by decide +kernel))
private theorem s5939x0_1 : Sum (candidate 5939) 1 192 (-519) := checked (by decide +kernel)
private theorem s5939x1_2 : Sum (candidate 5939) 193 192 (-323) := checked (by decide +kernel)
private theorem s5939x2_3 : Sum (candidate 5939) 385 155 (-5032) := checked (by decide +kernel)
private theorem s5939x1_3 : Sum (candidate 5939) 193 347 (-5355) := join (a:=193) (n:=192) (m:=155) (z:=(-323)) (w:=(-5032)) s5939x1_2 s5939x2_3
private theorem s5939x0_3 : Sum (candidate 5939) 1 539 (-5874) := join (a:=1) (n:=192) (m:=347) (z:=(-519)) (w:=(-5355)) s5939x0_1 s5939x1_3
private theorem p5939x0_1 : Sum (page 5939) 0 32 155088 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5939x1_2 : Sum (page 5939) 32 32 (-125073) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5939x0_2 : Sum (page 5939) 0 64 30015 := join (a:=0) (n:=32) (m:=32) (z:=155088) (w:=(-125073)) p5939x0_1 p5939x1_2
private theorem p5939x2_3 : Sum (page 5939) 64 32 (-159649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5939x3_4 : Sum (page 5939) 96 32 113330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5939x4_5 : Sum (page 5939) 128 32 16808 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5939x3_5 : Sum (page 5939) 96 64 130138 := join (a:=96) (n:=32) (m:=32) (z:=113330) (w:=16808) p5939x3_4 p5939x4_5
private theorem p5939x2_5 : Sum (page 5939) 64 96 (-29511) := join (a:=64) (n:=32) (m:=64) (z:=(-159649)) (w:=130138) p5939x2_3 p5939x3_5
private theorem p5939x0_5 : Sum (page 5939) 0 160 504 := join (a:=0) (n:=64) (m:=96) (z:=30015) (w:=(-29511)) p5939x0_2 p5939x2_5
private theorem p5939x5_6 : Sum (page 5939) 160 32 5445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5939x6_7 : Sum (page 5939) 192 32 (-73723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5939x5_7 : Sum (page 5939) 160 64 (-68278) := join (a:=160) (n:=32) (m:=32) (z:=5445) (w:=(-73723)) p5939x5_6 p5939x6_7
private theorem p5939x7_8 : Sum (page 5939) 224 32 81456 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5939x8_9 : Sum (page 5939) 256 32 66003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5939x9_10 : Sum (page 5939) 288 17 572 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5939x8_10 : Sum (page 5939) 256 49 66575 := join (a:=256) (n:=32) (m:=17) (z:=66003) (w:=572) p5939x8_9 p5939x9_10
private theorem p5939x7_10 : Sum (page 5939) 224 81 148031 := join (a:=224) (n:=32) (m:=49) (z:=81456) (w:=66575) p5939x7_8 p5939x8_10
private theorem p5939x5_10 : Sum (page 5939) 160 145 79753 := join (a:=160) (n:=64) (m:=81) (z:=(-68278)) (w:=148031) p5939x5_7 p5939x7_10
private theorem p5939x0_10 : Sum (page 5939) 0 305 80257 := join (a:=0) (n:=160) (m:=145) (z:=504) (w:=79753) p5939x0_5 p5939x5_10
private theorem r5939 : Mixed 5939 5940 := rect_one (certify (K:=539) (blocks:=305) (s:=(-5874)) (t:=80257) (by decide +kernel) s5939x0_3 p5939x0_10 (by decide +kernel))
private theorem g5939 : Mixed 5940 5953 := from_sparse (skip_interval (n:=13) (w:=0x40058081204098080a08018081a04) (by decide +kernel))
private theorem s5953x0_1 : Sum (candidate 5953) 1 192 (-1023) := checked (by decide +kernel)
private theorem s5953x1_2 : Sum (candidate 5953) 193 192 116 := checked (by decide +kernel)
private theorem s5953x2_3 : Sum (candidate 5953) 385 155 (-4788) := checked (by decide +kernel)
private theorem s5953x1_3 : Sum (candidate 5953) 193 347 (-4672) := join (a:=193) (n:=192) (m:=155) (z:=116) (w:=(-4788)) s5953x1_2 s5953x2_3
private theorem s5953x0_3 : Sum (candidate 5953) 1 539 (-5695) := join (a:=1) (n:=192) (m:=347) (z:=(-1023)) (w:=(-4672)) s5953x0_1 s5953x1_3
private theorem p5953x0_1 : Sum (page 5953) 0 32 154748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5953x1_2 : Sum (page 5953) 32 32 (-124604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5953x0_2 : Sum (page 5953) 0 64 30144 := join (a:=0) (n:=32) (m:=32) (z:=154748) (w:=(-124604)) p5953x0_1 p5953x1_2
private theorem p5953x2_3 : Sum (page 5953) 64 32 (-159309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5953x3_4 : Sum (page 5953) 96 32 113013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5953x4_5 : Sum (page 5953) 128 32 16727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5953x3_5 : Sum (page 5953) 96 64 129740 := join (a:=96) (n:=32) (m:=32) (z:=113013) (w:=16727) p5953x3_4 p5953x4_5
private theorem p5953x2_5 : Sum (page 5953) 64 96 (-29569) := join (a:=64) (n:=32) (m:=64) (z:=(-159309)) (w:=129740) p5953x2_3 p5953x3_5
private theorem p5953x0_5 : Sum (page 5953) 0 160 575 := join (a:=0) (n:=64) (m:=96) (z:=30144) (w:=(-29569)) p5953x0_2 p5953x2_5
private theorem p5953x5_6 : Sum (page 5953) 160 32 5459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5953x6_7 : Sum (page 5953) 192 32 (-73602) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5953x5_7 : Sum (page 5953) 160 64 (-68143) := join (a:=160) (n:=32) (m:=32) (z:=5459) (w:=(-73602)) p5953x5_6 p5953x6_7
private theorem p5953x7_8 : Sum (page 5953) 224 32 81174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5953x8_9 : Sum (page 5953) 256 32 65945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5953x9_10 : Sum (page 5953) 288 16 3222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5953x8_10 : Sum (page 5953) 256 48 69167 := join (a:=256) (n:=32) (m:=16) (z:=65945) (w:=3222) p5953x8_9 p5953x9_10
private theorem p5953x7_10 : Sum (page 5953) 224 80 150341 := join (a:=224) (n:=32) (m:=48) (z:=81174) (w:=69167) p5953x7_8 p5953x8_10
private theorem p5953x5_10 : Sum (page 5953) 160 144 82198 := join (a:=160) (n:=64) (m:=80) (z:=(-68143)) (w:=150341) p5953x5_7 p5953x7_10
private theorem p5953x0_10 : Sum (page 5953) 0 304 82773 := join (a:=0) (n:=160) (m:=144) (z:=575) (w:=82198) p5953x0_5 p5953x5_10
private theorem r5953 : Mixed 5953 5954 := rect_one (certify (K:=539) (blocks:=304) (s:=(-5695)) (t:=82773) (by decide +kernel) s5953x0_3 p5953x0_10 (by decide +kernel))
private theorem g5953 : Mixed 5954 5981 := from_sparse (skip_interval (n:=27) (w:=0x100602158203202018100e02178403602028108602018207602038100602) (by decide +kernel))
private theorem s5981x0_1 : Sum (candidate 5981) 1 192 (-997) := checked (by decide +kernel)
private theorem s5981x1_2 : Sum (candidate 5981) 193 192 (-86) := checked (by decide +kernel)
private theorem s5981x2_3 : Sum (candidate 5981) 385 153 (-4554) := checked (by decide +kernel)
private theorem s5981x1_3 : Sum (candidate 5981) 193 345 (-4640) := join (a:=193) (n:=192) (m:=153) (z:=(-86)) (w:=(-4554)) s5981x1_2 s5981x2_3
private theorem s5981x0_3 : Sum (candidate 5981) 1 537 (-5637) := join (a:=1) (n:=192) (m:=345) (z:=(-997)) (w:=(-4640)) s5981x0_1 s5981x1_3
private theorem p5981x0_1 : Sum (page 5981) 0 32 154008 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5981x1_2 : Sum (page 5981) 32 32 (-124052) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5981x0_2 : Sum (page 5981) 0 64 29956 := join (a:=0) (n:=32) (m:=32) (z:=154008) (w:=(-124052)) p5981x0_1 p5981x1_2
private theorem p5981x2_3 : Sum (page 5981) 64 32 (-158506) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5981x3_4 : Sum (page 5981) 96 32 112514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5981x4_5 : Sum (page 5981) 128 32 16669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5981x3_5 : Sum (page 5981) 96 64 129183 := join (a:=96) (n:=32) (m:=32) (z:=112514) (w:=16669) p5981x3_4 p5981x4_5
private theorem p5981x2_5 : Sum (page 5981) 64 96 (-29323) := join (a:=64) (n:=32) (m:=64) (z:=(-158506)) (w:=129183) p5981x2_3 p5981x3_5
private theorem p5981x0_5 : Sum (page 5981) 0 160 633 := join (a:=0) (n:=64) (m:=96) (z:=29956) (w:=(-29323)) p5981x0_2 p5981x2_5
private theorem p5981x5_6 : Sum (page 5981) 160 32 5385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5981x6_7 : Sum (page 5981) 192 32 (-73274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5981x5_7 : Sum (page 5981) 160 64 (-67889) := join (a:=160) (n:=32) (m:=32) (z:=5385) (w:=(-73274)) p5981x5_6 p5981x6_7
private theorem p5981x7_8 : Sum (page 5981) 224 32 80842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5981x8_9 : Sum (page 5981) 256 32 65583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5981x9_10 : Sum (page 5981) 288 16 3260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5981x8_10 : Sum (page 5981) 256 48 68843 := join (a:=256) (n:=32) (m:=16) (z:=65583) (w:=3260) p5981x8_9 p5981x9_10
private theorem p5981x7_10 : Sum (page 5981) 224 80 149685 := join (a:=224) (n:=32) (m:=48) (z:=80842) (w:=68843) p5981x7_8 p5981x8_10
private theorem p5981x5_10 : Sum (page 5981) 160 144 81796 := join (a:=160) (n:=64) (m:=80) (z:=(-67889)) (w:=149685) p5981x5_7 p5981x7_10
private theorem p5981x0_10 : Sum (page 5981) 0 304 82429 := join (a:=0) (n:=160) (m:=144) (z:=633) (w:=81796) p5981x0_5 p5981x5_10
private theorem r5981 : Mixed 5981 5982 := rect_one (certify (K:=537) (blocks:=304) (s:=(-5637)) (t:=82429) (by decide +kernel) s5981x0_3 p5981x0_10 (by decide +kernel))
private theorem g5981 : Mixed 5982 5987 := from_sparse (skip_interval (n:=5) (w:=0x2048803e02) (by decide +kernel))
private theorem s5987x0_1 : Sum (candidate 5987) 1 192 (-659) := checked (by decide +kernel)
private theorem s5987x1_2 : Sum (candidate 5987) 193 192 (-276) := checked (by decide +kernel)
private theorem s5987x2_3 : Sum (candidate 5987) 385 154 (-4456) := checked (by decide +kernel)
private theorem s5987x1_3 : Sum (candidate 5987) 193 346 (-4732) := join (a:=193) (n:=192) (m:=154) (z:=(-276)) (w:=(-4456)) s5987x1_2 s5987x2_3
private theorem s5987x0_3 : Sum (candidate 5987) 1 538 (-5391) := join (a:=1) (n:=192) (m:=346) (z:=(-659)) (w:=(-4732)) s5987x0_1 s5987x1_3
private theorem p5987x0_1 : Sum (page 5987) 0 32 153873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5987x1_2 : Sum (page 5987) 32 32 (-123987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5987x0_2 : Sum (page 5987) 0 64 29886 := join (a:=0) (n:=32) (m:=32) (z:=153873) (w:=(-123987)) p5987x0_1 p5987x1_2
private theorem p5987x2_3 : Sum (page 5987) 64 32 (-158419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5987x3_4 : Sum (page 5987) 96 32 112362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5987x4_5 : Sum (page 5987) 128 32 16696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5987x3_5 : Sum (page 5987) 96 64 129058 := join (a:=96) (n:=32) (m:=32) (z:=112362) (w:=16696) p5987x3_4 p5987x4_5
private theorem p5987x2_5 : Sum (page 5987) 64 96 (-29361) := join (a:=64) (n:=32) (m:=64) (z:=(-158419)) (w:=129058) p5987x2_3 p5987x3_5
private theorem p5987x0_5 : Sum (page 5987) 0 160 525 := join (a:=0) (n:=64) (m:=96) (z:=29886) (w:=(-29361)) p5987x0_2 p5987x2_5
private theorem p5987x5_6 : Sum (page 5987) 160 32 5450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5987x6_7 : Sum (page 5987) 192 32 (-73115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5987x5_7 : Sum (page 5987) 160 64 (-67665) := join (a:=160) (n:=32) (m:=32) (z:=5450) (w:=(-73115)) p5987x5_6 p5987x6_7
private theorem p5987x7_8 : Sum (page 5987) 224 32 80739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5987x8_9 : Sum (page 5987) 256 32 65478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5987x9_10 : Sum (page 5987) 288 15 5939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5987x8_10 : Sum (page 5987) 256 47 71417 := join (a:=256) (n:=32) (m:=15) (z:=65478) (w:=5939) p5987x8_9 p5987x9_10
private theorem p5987x7_10 : Sum (page 5987) 224 79 152156 := join (a:=224) (n:=32) (m:=47) (z:=80739) (w:=71417) p5987x7_8 p5987x8_10
private theorem p5987x5_10 : Sum (page 5987) 160 143 84491 := join (a:=160) (n:=64) (m:=79) (z:=(-67665)) (w:=152156) p5987x5_7 p5987x7_10
private theorem p5987x0_10 : Sum (page 5987) 0 303 85016 := join (a:=0) (n:=160) (m:=143) (z:=525) (w:=84491) p5987x0_5 p5987x5_10
private theorem r5987 : Mixed 5987 5988 := rect_one (certify (K:=538) (blocks:=303) (s:=(-5391)) (t:=85016) (by decide +kernel) s5987x0_3 p5987x0_10 (by decide +kernel))
private theorem g5987 : Mixed 5988 6007 := from_sparse (skip_interval (n:=19) (w:=0x80a04048082210038080604028081a08018086a04) (by decide +kernel))
private theorem s6007x0_1 : Sum (candidate 6007) 1 192 (-707) := checked (by decide +kernel)
private theorem s6007x1_2 : Sum (candidate 6007) 193 192 (-229) := checked (by decide +kernel)
private theorem s6007x2_3 : Sum (candidate 6007) 385 152 (-4436) := checked (by decide +kernel)
private theorem s6007x1_3 : Sum (candidate 6007) 193 344 (-4665) := join (a:=193) (n:=192) (m:=152) (z:=(-229)) (w:=(-4436)) s6007x1_2 s6007x2_3
private theorem s6007x0_3 : Sum (candidate 6007) 1 536 (-5372) := join (a:=1) (n:=192) (m:=344) (z:=(-707)) (w:=(-4665)) s6007x0_1 s6007x1_3
private theorem p6007x0_1 : Sum (page 6007) 0 32 153315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6007x1_2 : Sum (page 6007) 32 32 (-123470) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6007x0_2 : Sum (page 6007) 0 64 29845 := join (a:=0) (n:=32) (m:=32) (z:=153315) (w:=(-123470)) p6007x0_1 p6007x1_2
private theorem p6007x2_3 : Sum (page 6007) 64 32 (-157936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6007x3_4 : Sum (page 6007) 96 32 111897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6007x4_5 : Sum (page 6007) 128 32 16652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6007x3_5 : Sum (page 6007) 96 64 128549 := join (a:=96) (n:=32) (m:=32) (z:=111897) (w:=16652) p6007x3_4 p6007x4_5
private theorem p6007x2_5 : Sum (page 6007) 64 96 (-29387) := join (a:=64) (n:=32) (m:=64) (z:=(-157936)) (w:=128549) p6007x2_3 p6007x3_5
private theorem p6007x0_5 : Sum (page 6007) 0 160 458 := join (a:=0) (n:=64) (m:=96) (z:=29845) (w:=(-29387)) p6007x0_2 p6007x2_5
private theorem p6007x5_6 : Sum (page 6007) 160 32 5398 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6007x6_7 : Sum (page 6007) 192 32 (-72829) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6007x5_7 : Sum (page 6007) 160 64 (-67431) := join (a:=160) (n:=32) (m:=32) (z:=5398) (w:=(-72829)) p6007x5_6 p6007x6_7
private theorem p6007x7_8 : Sum (page 6007) 224 32 80497 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6007x8_9 : Sum (page 6007) 256 32 65257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6007x9_10 : Sum (page 6007) 288 15 5920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6007x8_10 : Sum (page 6007) 256 47 71177 := join (a:=256) (n:=32) (m:=15) (z:=65257) (w:=5920) p6007x8_9 p6007x9_10
private theorem p6007x7_10 : Sum (page 6007) 224 79 151674 := join (a:=224) (n:=32) (m:=47) (z:=80497) (w:=71177) p6007x7_8 p6007x8_10
private theorem p6007x5_10 : Sum (page 6007) 160 143 84243 := join (a:=160) (n:=64) (m:=79) (z:=(-67431)) (w:=151674) p6007x5_7 p6007x7_10
private theorem p6007x0_10 : Sum (page 6007) 0 303 84701 := join (a:=0) (n:=160) (m:=143) (z:=458) (w:=84243) p6007x0_5 p6007x5_10
private theorem r6007 : Mixed 6007 6008 := rect_one (certify (K:=536) (blocks:=303) (s:=(-5372)) (t:=84701) (by decide +kernel) s6007x0_3 p6007x0_10 (by decide +kernel))
private theorem g6007 : Mixed 6008 6011 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s6011x0_1 : Sum (candidate 6011) 1 192 (-617) := checked (by decide +kernel)
private theorem s6011x1_2 : Sum (candidate 6011) 193 192 (-260) := checked (by decide +kernel)
private theorem s6011x2_3 : Sum (candidate 6011) 385 152 (-4413) := checked (by decide +kernel)
private theorem s6011x1_3 : Sum (candidate 6011) 193 344 (-4673) := join (a:=193) (n:=192) (m:=152) (z:=(-260)) (w:=(-4413)) s6011x1_2 s6011x2_3
private theorem s6011x0_3 : Sum (candidate 6011) 1 536 (-5290) := join (a:=1) (n:=192) (m:=344) (z:=(-617)) (w:=(-4673)) s6011x0_1 s6011x1_3
private theorem p6011x0_1 : Sum (page 6011) 0 32 153205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6011x1_2 : Sum (page 6011) 32 32 (-123425) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6011x0_2 : Sum (page 6011) 0 64 29780 := join (a:=0) (n:=32) (m:=32) (z:=153205) (w:=(-123425)) p6011x0_1 p6011x1_2
private theorem p6011x2_3 : Sum (page 6011) 64 32 (-157813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6011x3_4 : Sum (page 6011) 96 32 111837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6011x4_5 : Sum (page 6011) 128 32 16611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6011x3_5 : Sum (page 6011) 96 64 128448 := join (a:=96) (n:=32) (m:=32) (z:=111837) (w:=16611) p6011x3_4 p6011x4_5
private theorem p6011x2_5 : Sum (page 6011) 64 96 (-29365) := join (a:=64) (n:=32) (m:=64) (z:=(-157813)) (w:=128448) p6011x2_3 p6011x3_5
private theorem p6011x0_5 : Sum (page 6011) 0 160 415 := join (a:=0) (n:=64) (m:=96) (z:=29780) (w:=(-29365)) p6011x0_2 p6011x2_5
private theorem p6011x5_6 : Sum (page 6011) 160 32 5472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6011x6_7 : Sum (page 6011) 192 32 (-72866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6011x5_7 : Sum (page 6011) 160 64 (-67394) := join (a:=160) (n:=32) (m:=32) (z:=5472) (w:=(-72866)) p6011x5_6 p6011x6_7
private theorem p6011x7_8 : Sum (page 6011) 224 32 80381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6011x8_9 : Sum (page 6011) 256 32 65295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6011x9_10 : Sum (page 6011) 288 15 5922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6011x8_10 : Sum (page 6011) 256 47 71217 := join (a:=256) (n:=32) (m:=15) (z:=65295) (w:=5922) p6011x8_9 p6011x9_10
private theorem p6011x7_10 : Sum (page 6011) 224 79 151598 := join (a:=224) (n:=32) (m:=47) (z:=80381) (w:=71217) p6011x7_8 p6011x8_10
private theorem p6011x5_10 : Sum (page 6011) 160 143 84204 := join (a:=160) (n:=64) (m:=79) (z:=(-67394)) (w:=151598) p6011x5_7 p6011x7_10
private theorem p6011x0_10 : Sum (page 6011) 0 303 84619 := join (a:=0) (n:=160) (m:=143) (z:=415) (w:=84204) p6011x0_5 p6011x5_10
private theorem r6011 : Mixed 6011 6012 := rect_one (certify (K:=536) (blocks:=303) (s:=(-5290)) (t:=84619) (by decide +kernel) s6011x0_3 p6011x0_10 (by decide +kernel))
private theorem g6011 : Mixed 6012 6029 := from_sparse (skip_interval (n:=17) (w:=0x401808320809808360406808162f018080e04) (by decide +kernel))
private theorem s6029x0_1 : Sum (candidate 6029) 1 192 (-911) := checked (by decide +kernel)
private theorem s6029x1_2 : Sum (candidate 6029) 193 192 51 := checked (by decide +kernel)
private theorem s6029x2_3 : Sum (candidate 6029) 385 152 (-4133) := checked (by decide +kernel)
private theorem s6029x1_3 : Sum (candidate 6029) 193 344 (-4082) := join (a:=193) (n:=192) (m:=152) (z:=51) (w:=(-4133)) s6029x1_2 s6029x2_3
private theorem s6029x0_3 : Sum (candidate 6029) 1 536 (-4993) := join (a:=1) (n:=192) (m:=344) (z:=(-911)) (w:=(-4082)) s6029x0_1 s6029x1_3
private theorem p6029x0_1 : Sum (page 6029) 0 32 152777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6029x1_2 : Sum (page 6029) 32 32 (-123108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6029x0_2 : Sum (page 6029) 0 64 29669 := join (a:=0) (n:=32) (m:=32) (z:=152777) (w:=(-123108)) p6029x0_1 p6029x1_2
private theorem p6029x2_3 : Sum (page 6029) 64 32 (-157234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6029x3_4 : Sum (page 6029) 96 32 111567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6029x4_5 : Sum (page 6029) 128 32 16454 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6029x3_5 : Sum (page 6029) 96 64 128021 := join (a:=96) (n:=32) (m:=32) (z:=111567) (w:=16454) p6029x3_4 p6029x4_5
private theorem p6029x2_5 : Sum (page 6029) 64 96 (-29213) := join (a:=64) (n:=32) (m:=64) (z:=(-157234)) (w:=128021) p6029x2_3 p6029x3_5
private theorem p6029x0_5 : Sum (page 6029) 0 160 456 := join (a:=0) (n:=64) (m:=96) (z:=29669) (w:=(-29213)) p6029x0_2 p6029x2_5
private theorem p6029x5_6 : Sum (page 6029) 160 32 5389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6029x6_7 : Sum (page 6029) 192 32 (-72657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6029x5_7 : Sum (page 6029) 160 64 (-67268) := join (a:=160) (n:=32) (m:=32) (z:=5389) (w:=(-72657)) p6029x5_6 p6029x6_7
private theorem p6029x7_8 : Sum (page 6029) 224 32 80188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6029x8_9 : Sum (page 6029) 256 32 65082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6029x9_10 : Sum (page 6029) 288 14 18192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6029x8_10 : Sum (page 6029) 256 46 83274 := join (a:=256) (n:=32) (m:=14) (z:=65082) (w:=18192) p6029x8_9 p6029x9_10
private theorem p6029x7_10 : Sum (page 6029) 224 78 163462 := join (a:=224) (n:=32) (m:=46) (z:=80188) (w:=83274) p6029x7_8 p6029x8_10
private theorem p6029x5_10 : Sum (page 6029) 160 142 96194 := join (a:=160) (n:=64) (m:=78) (z:=(-67268)) (w:=163462) p6029x5_7 p6029x7_10
private theorem p6029x0_10 : Sum (page 6029) 0 302 96650 := join (a:=0) (n:=160) (m:=142) (z:=456) (w:=96194) p6029x0_5 p6029x5_10
private theorem r6029 : Mixed 6029 6030 := rect_one (certify (K:=536) (blocks:=302) (s:=(-4993)) (t:=96650) (by decide +kernel) s6029x0_3 p6029x0_10 (by decide +kernel))
private theorem g6029 : Mixed 6030 6037 := from_sparse (skip_interval (n:=7) (w:=0x100a02018404a02) (by decide +kernel))
private theorem s6037x0_1 : Sum (candidate 6037) 1 192 (-824) := checked (by decide +kernel)
private theorem s6037x1_2 : Sum (candidate 6037) 193 192 85 := checked (by decide +kernel)
private theorem s6037x2_3 : Sum (candidate 6037) 385 151 (-4243) := checked (by decide +kernel)
private theorem s6037x1_3 : Sum (candidate 6037) 193 343 (-4158) := join (a:=193) (n:=192) (m:=151) (z:=85) (w:=(-4243)) s6037x1_2 s6037x2_3
private theorem s6037x0_3 : Sum (candidate 6037) 1 535 (-4982) := join (a:=1) (n:=192) (m:=343) (z:=(-824)) (w:=(-4158)) s6037x0_1 s6037x1_3
private theorem p6037x0_1 : Sum (page 6037) 0 32 152582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6037x1_2 : Sum (page 6037) 32 32 (-123000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6037x0_2 : Sum (page 6037) 0 64 29582 := join (a:=0) (n:=32) (m:=32) (z:=152582) (w:=(-123000)) p6037x0_1 p6037x1_2
private theorem p6037x2_3 : Sum (page 6037) 64 32 (-157049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6037x3_4 : Sum (page 6037) 96 32 111483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6037x4_5 : Sum (page 6037) 128 32 16562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6037x3_5 : Sum (page 6037) 96 64 128045 := join (a:=96) (n:=32) (m:=32) (z:=111483) (w:=16562) p6037x3_4 p6037x4_5
private theorem p6037x2_5 : Sum (page 6037) 64 96 (-29004) := join (a:=64) (n:=32) (m:=64) (z:=(-157049)) (w:=128045) p6037x2_3 p6037x3_5
private theorem p6037x0_5 : Sum (page 6037) 0 160 578 := join (a:=0) (n:=64) (m:=96) (z:=29582) (w:=(-29004)) p6037x0_2 p6037x2_5
private theorem p6037x5_6 : Sum (page 6037) 160 32 5374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6037x6_7 : Sum (page 6037) 192 32 (-72542) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6037x5_7 : Sum (page 6037) 160 64 (-67168) := join (a:=160) (n:=32) (m:=32) (z:=5374) (w:=(-72542)) p6037x5_6 p6037x6_7
private theorem p6037x7_8 : Sum (page 6037) 224 32 79998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6037x8_9 : Sum (page 6037) 256 32 64903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6037x9_10 : Sum (page 6037) 288 14 18157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6037x8_10 : Sum (page 6037) 256 46 83060 := join (a:=256) (n:=32) (m:=14) (z:=64903) (w:=18157) p6037x8_9 p6037x9_10
private theorem p6037x7_10 : Sum (page 6037) 224 78 163058 := join (a:=224) (n:=32) (m:=46) (z:=79998) (w:=83060) p6037x7_8 p6037x8_10
private theorem p6037x5_10 : Sum (page 6037) 160 142 95890 := join (a:=160) (n:=64) (m:=78) (z:=(-67168)) (w:=163058) p6037x5_7 p6037x7_10
private theorem p6037x0_10 : Sum (page 6037) 0 302 96468 := join (a:=0) (n:=160) (m:=142) (z:=578) (w:=95890) p6037x0_5 p6037x5_10
private theorem r6037 : Mixed 6037 6038 := rect_one (certify (K:=535) (blocks:=302) (s:=(-4982)) (t:=96468) (by decide +kernel) s6037x0_3 p6037x0_10 (by decide +kernel))
private theorem g6037 : Mixed 6038 6043 := from_sparse (skip_interval (n:=5) (w:=0x2038201202) (by decide +kernel))
private theorem s6043x0_1 : Sum (candidate 6043) 1 192 (-1042) := checked (by decide +kernel)
private theorem s6043x1_2 : Sum (candidate 6043) 193 192 229 := checked (by decide +kernel)
private theorem s6043x2_3 : Sum (candidate 6043) 385 151 (-4175) := checked (by decide +kernel)
private theorem s6043x1_3 : Sum (candidate 6043) 193 343 (-3946) := join (a:=193) (n:=192) (m:=151) (z:=229) (w:=(-4175)) s6043x1_2 s6043x2_3
private theorem s6043x0_3 : Sum (candidate 6043) 1 535 (-4988) := join (a:=1) (n:=192) (m:=343) (z:=(-1042)) (w:=(-3946)) s6043x0_1 s6043x1_3
private theorem p6043x0_1 : Sum (page 6043) 0 32 152441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6043x1_2 : Sum (page 6043) 32 32 (-122828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6043x0_2 : Sum (page 6043) 0 64 29613 := join (a:=0) (n:=32) (m:=32) (z:=152441) (w:=(-122828)) p6043x0_1 p6043x1_2
private theorem p6043x2_3 : Sum (page 6043) 64 32 (-156943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6043x3_4 : Sum (page 6043) 96 32 111319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6043x4_5 : Sum (page 6043) 128 32 16508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6043x3_5 : Sum (page 6043) 96 64 127827 := join (a:=96) (n:=32) (m:=32) (z:=111319) (w:=16508) p6043x3_4 p6043x4_5
private theorem p6043x2_5 : Sum (page 6043) 64 96 (-29116) := join (a:=64) (n:=32) (m:=64) (z:=(-156943)) (w:=127827) p6043x2_3 p6043x3_5
private theorem p6043x0_5 : Sum (page 6043) 0 160 497 := join (a:=0) (n:=64) (m:=96) (z:=29613) (w:=(-29116)) p6043x0_2 p6043x2_5
private theorem p6043x5_6 : Sum (page 6043) 160 32 5372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6043x6_7 : Sum (page 6043) 192 32 (-72471) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6043x5_7 : Sum (page 6043) 160 64 (-67099) := join (a:=160) (n:=32) (m:=32) (z:=5372) (w:=(-72471)) p6043x5_6 p6043x6_7
private theorem p6043x7_8 : Sum (page 6043) 224 32 79979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6043x8_9 : Sum (page 6043) 256 32 64940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6043x9_10 : Sum (page 6043) 288 14 18157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6043x8_10 : Sum (page 6043) 256 46 83097 := join (a:=256) (n:=32) (m:=14) (z:=64940) (w:=18157) p6043x8_9 p6043x9_10
private theorem p6043x7_10 : Sum (page 6043) 224 78 163076 := join (a:=224) (n:=32) (m:=46) (z:=79979) (w:=83097) p6043x7_8 p6043x8_10
private theorem p6043x5_10 : Sum (page 6043) 160 142 95977 := join (a:=160) (n:=64) (m:=78) (z:=(-67099)) (w:=163076) p6043x5_7 p6043x7_10
private theorem p6043x0_10 : Sum (page 6043) 0 302 96474 := join (a:=0) (n:=160) (m:=142) (z:=497) (w:=95977) p6043x0_5 p6043x5_10
private theorem r6043 : Mixed 6043 6044 := rect_one (certify (K:=535) (blocks:=302) (s:=(-4988)) (t:=96474) (by decide +kernel) s6043x0_3 p6043x0_10 (by decide +kernel))
private theorem g6043 : Mixed 6044 6047 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s6047x0_1 : Sum (candidate 6047) 1 192 (-991) := checked (by decide +kernel)
private theorem s6047x1_2 : Sum (candidate 6047) 193 192 310 := checked (by decide +kernel)
private theorem s6047x2_3 : Sum (candidate 6047) 385 150 (-4382) := checked (by decide +kernel)
private theorem s6047x1_3 : Sum (candidate 6047) 193 342 (-4072) := join (a:=193) (n:=192) (m:=150) (z:=310) (w:=(-4382)) s6047x1_2 s6047x2_3
private theorem s6047x0_3 : Sum (candidate 6047) 1 534 (-5063) := join (a:=1) (n:=192) (m:=342) (z:=(-991)) (w:=(-4072)) s6047x0_1 s6047x1_3
private theorem p6047x0_1 : Sum (page 6047) 0 32 152297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6047x1_2 : Sum (page 6047) 32 32 (-122772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6047x0_2 : Sum (page 6047) 0 64 29525 := join (a:=0) (n:=32) (m:=32) (z:=152297) (w:=(-122772)) p6047x0_1 p6047x1_2
private theorem p6047x2_3 : Sum (page 6047) 64 32 (-156776) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6047x3_4 : Sum (page 6047) 96 32 111252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6047x4_5 : Sum (page 6047) 128 32 16542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6047x3_5 : Sum (page 6047) 96 64 127794 := join (a:=96) (n:=32) (m:=32) (z:=111252) (w:=16542) p6047x3_4 p6047x4_5
private theorem p6047x2_5 : Sum (page 6047) 64 96 (-28982) := join (a:=64) (n:=32) (m:=64) (z:=(-156776)) (w:=127794) p6047x2_3 p6047x3_5
private theorem p6047x0_5 : Sum (page 6047) 0 160 543 := join (a:=0) (n:=64) (m:=96) (z:=29525) (w:=(-28982)) p6047x0_2 p6047x2_5
private theorem p6047x5_6 : Sum (page 6047) 160 32 5381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6047x6_7 : Sum (page 6047) 192 32 (-72404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6047x5_7 : Sum (page 6047) 160 64 (-67023) := join (a:=160) (n:=32) (m:=32) (z:=5381) (w:=(-72404)) p6047x5_6 p6047x6_7
private theorem p6047x7_8 : Sum (page 6047) 224 32 79951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6047x8_9 : Sum (page 6047) 256 32 64782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6047x9_10 : Sum (page 6047) 288 14 18125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6047x8_10 : Sum (page 6047) 256 46 82907 := join (a:=256) (n:=32) (m:=14) (z:=64782) (w:=18125) p6047x8_9 p6047x9_10
private theorem p6047x7_10 : Sum (page 6047) 224 78 162858 := join (a:=224) (n:=32) (m:=46) (z:=79951) (w:=82907) p6047x7_8 p6047x8_10
private theorem p6047x5_10 : Sum (page 6047) 160 142 95835 := join (a:=160) (n:=64) (m:=78) (z:=(-67023)) (w:=162858) p6047x5_7 p6047x7_10
private theorem p6047x0_10 : Sum (page 6047) 0 302 96378 := join (a:=0) (n:=160) (m:=142) (z:=543) (w:=95835) p6047x0_5 p6047x5_10
private theorem r6047 : Mixed 6047 6048 := rect_one (certify (K:=534) (blocks:=302) (s:=(-5063)) (t:=96378) (by decide +kernel) s6047x0_3 p6047x0_10 (by decide +kernel))
private theorem g6047 : Mixed 6048 6053 := from_sparse (skip_interval (n:=5) (w:=0x4018082e20) (by decide +kernel))
private theorem s6053x0_1 : Sum (candidate 6053) 1 192 (-1020) := checked (by decide +kernel)
private theorem s6053x1_2 : Sum (candidate 6053) 193 192 165 := checked (by decide +kernel)
private theorem s6053x2_3 : Sum (candidate 6053) 385 150 (-4164) := checked (by decide +kernel)
private theorem s6053x1_3 : Sum (candidate 6053) 193 342 (-3999) := join (a:=193) (n:=192) (m:=150) (z:=165) (w:=(-4164)) s6053x1_2 s6053x2_3
private theorem s6053x0_3 : Sum (candidate 6053) 1 534 (-5019) := join (a:=1) (n:=192) (m:=342) (z:=(-1020)) (w:=(-3999)) s6053x0_1 s6053x1_3
private theorem p6053x0_1 : Sum (page 6053) 0 32 152175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6053x1_2 : Sum (page 6053) 32 32 (-122615) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6053x0_2 : Sum (page 6053) 0 64 29560 := join (a:=0) (n:=32) (m:=32) (z:=152175) (w:=(-122615)) p6053x0_1 p6053x1_2
private theorem p6053x2_3 : Sum (page 6053) 64 32 (-156693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6053x3_4 : Sum (page 6053) 96 32 111106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6053x4_5 : Sum (page 6053) 128 32 16438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6053x3_5 : Sum (page 6053) 96 64 127544 := join (a:=96) (n:=32) (m:=32) (z:=111106) (w:=16438) p6053x3_4 p6053x4_5
private theorem p6053x2_5 : Sum (page 6053) 64 96 (-29149) := join (a:=64) (n:=32) (m:=64) (z:=(-156693)) (w:=127544) p6053x2_3 p6053x3_5
private theorem p6053x0_5 : Sum (page 6053) 0 160 411 := join (a:=0) (n:=64) (m:=96) (z:=29560) (w:=(-29149)) p6053x0_2 p6053x2_5
private theorem p6053x5_6 : Sum (page 6053) 160 32 5378 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6053x6_7 : Sum (page 6053) 192 32 (-72332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6053x5_7 : Sum (page 6053) 160 64 (-66954) := join (a:=160) (n:=32) (m:=32) (z:=5378) (w:=(-72332)) p6053x5_6 p6053x6_7
private theorem p6053x7_8 : Sum (page 6053) 224 32 79841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6053x8_9 : Sum (page 6053) 256 32 64897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6053x9_10 : Sum (page 6053) 288 14 18139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6053x8_10 : Sum (page 6053) 256 46 83036 := join (a:=256) (n:=32) (m:=14) (z:=64897) (w:=18139) p6053x8_9 p6053x9_10
private theorem p6053x7_10 : Sum (page 6053) 224 78 162877 := join (a:=224) (n:=32) (m:=46) (z:=79841) (w:=83036) p6053x7_8 p6053x8_10
private theorem p6053x5_10 : Sum (page 6053) 160 142 95923 := join (a:=160) (n:=64) (m:=78) (z:=(-66954)) (w:=162877) p6053x5_7 p6053x7_10
private theorem p6053x0_10 : Sum (page 6053) 0 302 96334 := join (a:=0) (n:=160) (m:=142) (z:=411) (w:=95923) p6053x0_5 p6053x5_10
private theorem r6053 : Mixed 6053 6054 := rect_one (certify (K:=534) (blocks:=302) (s:=(-5019)) (t:=96334) (by decide +kernel) s6053x0_3 p6053x0_10 (by decide +kernel))
private theorem g6053 : Mixed 6054 6067 := from_sparse (skip_interval (n:=13) (w:=0x2028400602058109202048200a02) (by decide +kernel))
private theorem s6067x0_1 : Sum (candidate 6067) 1 192 (-1097) := checked (by decide +kernel)
private theorem s6067x1_2 : Sum (candidate 6067) 193 192 511 := checked (by decide +kernel)
private theorem s6067x2_3 : Sum (candidate 6067) 385 150 (-4079) := checked (by decide +kernel)
private theorem s6067x1_3 : Sum (candidate 6067) 193 342 (-3568) := join (a:=193) (n:=192) (m:=150) (z:=511) (w:=(-4079)) s6067x1_2 s6067x2_3
private theorem s6067x0_3 : Sum (candidate 6067) 1 534 (-4665) := join (a:=1) (n:=192) (m:=342) (z:=(-1097)) (w:=(-3568)) s6067x0_1 s6067x1_3
private theorem p6067x0_1 : Sum (page 6067) 0 32 151855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6067x1_2 : Sum (page 6067) 32 32 (-122402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6067x0_2 : Sum (page 6067) 0 64 29453 := join (a:=0) (n:=32) (m:=32) (z:=151855) (w:=(-122402)) p6067x0_1 p6067x1_2
private theorem p6067x2_3 : Sum (page 6067) 64 32 (-156336) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6067x3_4 : Sum (page 6067) 96 32 110887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6067x4_5 : Sum (page 6067) 128 32 16437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6067x3_5 : Sum (page 6067) 96 64 127324 := join (a:=96) (n:=32) (m:=32) (z:=110887) (w:=16437) p6067x3_4 p6067x4_5
private theorem p6067x2_5 : Sum (page 6067) 64 96 (-29012) := join (a:=64) (n:=32) (m:=64) (z:=(-156336)) (w:=127324) p6067x2_3 p6067x3_5
private theorem p6067x0_5 : Sum (page 6067) 0 160 441 := join (a:=0) (n:=64) (m:=96) (z:=29453) (w:=(-29012)) p6067x0_2 p6067x2_5
private theorem p6067x5_6 : Sum (page 6067) 160 32 5396 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6067x6_7 : Sum (page 6067) 192 32 (-72201) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6067x5_7 : Sum (page 6067) 160 64 (-66805) := join (a:=160) (n:=32) (m:=32) (z:=5396) (w:=(-72201)) p6067x5_6 p6067x6_7
private theorem p6067x7_8 : Sum (page 6067) 224 32 79700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6067x8_9 : Sum (page 6067) 256 32 64558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6067x9_10 : Sum (page 6067) 288 13 22358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6067x8_10 : Sum (page 6067) 256 45 86916 := join (a:=256) (n:=32) (m:=13) (z:=64558) (w:=22358) p6067x8_9 p6067x9_10
private theorem p6067x7_10 : Sum (page 6067) 224 77 166616 := join (a:=224) (n:=32) (m:=45) (z:=79700) (w:=86916) p6067x7_8 p6067x8_10
private theorem p6067x5_10 : Sum (page 6067) 160 141 99811 := join (a:=160) (n:=64) (m:=77) (z:=(-66805)) (w:=166616) p6067x5_7 p6067x7_10
private theorem p6067x0_10 : Sum (page 6067) 0 301 100252 := join (a:=0) (n:=160) (m:=141) (z:=441) (w:=99811) p6067x0_5 p6067x5_10
private theorem r6067 : Mixed 6067 6068 := rect_one (certify (K:=534) (blocks:=301) (s:=(-4665)) (t:=100252) (by decide +kernel) s6067x0_3 p6067x0_10 (by decide +kernel))
private theorem g6067 : Mixed 6068 6073 := from_sparse (skip_interval (n:=5) (w:=0x8068080604) (by decide +kernel))
private theorem s6073x0_1 : Sum (candidate 6073) 1 192 (-1138) := checked (by decide +kernel)
private theorem s6073x1_2 : Sum (candidate 6073) 193 192 402 := checked (by decide +kernel)
private theorem s6073x2_3 : Sum (candidate 6073) 385 150 (-4009) := checked (by decide +kernel)
private theorem s6073x1_3 : Sum (candidate 6073) 193 342 (-3607) := join (a:=193) (n:=192) (m:=150) (z:=402) (w:=(-4009)) s6073x1_2 s6073x2_3
private theorem s6073x0_3 : Sum (candidate 6073) 1 534 (-4745) := join (a:=1) (n:=192) (m:=342) (z:=(-1138)) (w:=(-3607)) s6073x0_1 s6073x1_3
private theorem p6073x0_1 : Sum (page 6073) 0 32 151687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6073x1_2 : Sum (page 6073) 32 32 (-122240) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6073x0_2 : Sum (page 6073) 0 64 29447 := join (a:=0) (n:=32) (m:=32) (z:=151687) (w:=(-122240)) p6073x0_1 p6073x1_2
private theorem p6073x2_3 : Sum (page 6073) 64 32 (-156120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6073x3_4 : Sum (page 6073) 96 32 110756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6073x4_5 : Sum (page 6073) 128 32 16417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6073x3_5 : Sum (page 6073) 96 64 127173 := join (a:=96) (n:=32) (m:=32) (z:=110756) (w:=16417) p6073x3_4 p6073x4_5
private theorem p6073x2_5 : Sum (page 6073) 64 96 (-28947) := join (a:=64) (n:=32) (m:=64) (z:=(-156120)) (w:=127173) p6073x2_3 p6073x3_5
private theorem p6073x0_5 : Sum (page 6073) 0 160 500 := join (a:=0) (n:=64) (m:=96) (z:=29447) (w:=(-28947)) p6073x0_2 p6073x2_5
private theorem p6073x5_6 : Sum (page 6073) 160 32 5347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6073x6_7 : Sum (page 6073) 192 32 (-72119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6073x5_7 : Sum (page 6073) 160 64 (-66772) := join (a:=160) (n:=32) (m:=32) (z:=5347) (w:=(-72119)) p6073x5_6 p6073x6_7
private theorem p6073x7_8 : Sum (page 6073) 224 32 79634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6073x8_9 : Sum (page 6073) 256 32 64676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6073x9_10 : Sum (page 6073) 288 13 22294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6073x8_10 : Sum (page 6073) 256 45 86970 := join (a:=256) (n:=32) (m:=13) (z:=64676) (w:=22294) p6073x8_9 p6073x9_10
private theorem p6073x7_10 : Sum (page 6073) 224 77 166604 := join (a:=224) (n:=32) (m:=45) (z:=79634) (w:=86970) p6073x7_8 p6073x8_10
private theorem p6073x5_10 : Sum (page 6073) 160 141 99832 := join (a:=160) (n:=64) (m:=77) (z:=(-66772)) (w:=166604) p6073x5_7 p6073x7_10
private theorem p6073x0_10 : Sum (page 6073) 0 301 100332 := join (a:=0) (n:=160) (m:=141) (z:=500) (w:=99832) p6073x0_5 p6073x5_10
private theorem r6073 : Mixed 6073 6074 := rect_one (certify (K:=534) (blocks:=301) (s:=(-4745)) (t:=100332) (by decide +kernel) s6073x0_3 p6073x0_10 (by decide +kernel))
private theorem g6073 : Mixed 6074 6079 := from_sparse (skip_interval (n:=5) (w:=0x21d8103202) (by decide +kernel))
private theorem s6079x0_1 : Sum (candidate 6079) 1 192 (-1312) := checked (by decide +kernel)
private theorem s6079x1_2 : Sum (candidate 6079) 193 192 734 := checked (by decide +kernel)
private theorem s6079x2_3 : Sum (candidate 6079) 385 149 (-4092) := checked (by decide +kernel)
private theorem s6079x1_3 : Sum (candidate 6079) 193 341 (-3358) := join (a:=193) (n:=192) (m:=149) (z:=734) (w:=(-4092)) s6079x1_2 s6079x2_3
private theorem s6079x0_3 : Sum (candidate 6079) 1 533 (-4670) := join (a:=1) (n:=192) (m:=341) (z:=(-1312)) (w:=(-3358)) s6079x0_1 s6079x1_3
private theorem p6079x0_1 : Sum (page 6079) 0 32 151565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6079x1_2 : Sum (page 6079) 32 32 (-122153) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6079x0_2 : Sum (page 6079) 0 64 29412 := join (a:=0) (n:=32) (m:=32) (z:=151565) (w:=(-122153)) p6079x0_1 p6079x1_2
private theorem p6079x2_3 : Sum (page 6079) 64 32 (-155991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6079x3_4 : Sum (page 6079) 96 32 110727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6079x4_5 : Sum (page 6079) 128 32 16430 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6079x3_5 : Sum (page 6079) 96 64 127157 := join (a:=96) (n:=32) (m:=32) (z:=110727) (w:=16430) p6079x3_4 p6079x4_5
private theorem p6079x2_5 : Sum (page 6079) 64 96 (-28834) := join (a:=64) (n:=32) (m:=64) (z:=(-155991)) (w:=127157) p6079x2_3 p6079x3_5
private theorem p6079x0_5 : Sum (page 6079) 0 160 578 := join (a:=0) (n:=64) (m:=96) (z:=29412) (w:=(-28834)) p6079x0_2 p6079x2_5
private theorem p6079x5_6 : Sum (page 6079) 160 32 5305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6079x6_7 : Sum (page 6079) 192 32 (-72051) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6079x5_7 : Sum (page 6079) 160 64 (-66746) := join (a:=160) (n:=32) (m:=32) (z:=5305) (w:=(-72051)) p6079x5_6 p6079x6_7
private theorem p6079x7_8 : Sum (page 6079) 224 32 79478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6079x8_9 : Sum (page 6079) 256 32 64469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6079x9_10 : Sum (page 6079) 288 13 22299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6079x8_10 : Sum (page 6079) 256 45 86768 := join (a:=256) (n:=32) (m:=13) (z:=64469) (w:=22299) p6079x8_9 p6079x9_10
private theorem p6079x7_10 : Sum (page 6079) 224 77 166246 := join (a:=224) (n:=32) (m:=45) (z:=79478) (w:=86768) p6079x7_8 p6079x8_10
private theorem p6079x5_10 : Sum (page 6079) 160 141 99500 := join (a:=160) (n:=64) (m:=77) (z:=(-66746)) (w:=166246) p6079x5_7 p6079x7_10
private theorem p6079x0_10 : Sum (page 6079) 0 301 100078 := join (a:=0) (n:=160) (m:=141) (z:=578) (w:=99500) p6079x0_5 p6079x5_10
private theorem r6079 : Mixed 6079 6080 := rect_one (certify (K:=533) (blocks:=301) (s:=(-4670)) (t:=100078) (by decide +kernel) s6079x0_3 p6079x0_10 (by decide +kernel))
private theorem g6079 : Mixed 6080 6089 := from_sparse (skip_interval (n:=9) (w:=0x8018080a04038080640) (by decide +kernel))
private theorem s6089x0_1 : Sum (candidate 6089) 1 192 (-973) := checked (by decide +kernel)
private theorem s6089x1_2 : Sum (candidate 6089) 193 192 592 := checked (by decide +kernel)
private theorem s6089x2_3 : Sum (candidate 6089) 385 148 (-4316) := checked (by decide +kernel)
private theorem s6089x1_3 : Sum (candidate 6089) 193 340 (-3724) := join (a:=193) (n:=192) (m:=148) (z:=592) (w:=(-4316)) s6089x1_2 s6089x2_3
private theorem s6089x0_3 : Sum (candidate 6089) 1 532 (-4697) := join (a:=1) (n:=192) (m:=340) (z:=(-973)) (w:=(-3724)) s6089x0_1 s6089x1_3
private theorem p6089x0_1 : Sum (page 6089) 0 32 151252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6089x1_2 : Sum (page 6089) 32 32 (-121875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6089x0_2 : Sum (page 6089) 0 64 29377 := join (a:=0) (n:=32) (m:=32) (z:=151252) (w:=(-121875)) p6089x0_1 p6089x1_2
private theorem p6089x2_3 : Sum (page 6089) 64 32 (-155770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6089x3_4 : Sum (page 6089) 96 32 110468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6089x4_5 : Sum (page 6089) 128 32 16334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6089x3_5 : Sum (page 6089) 96 64 126802 := join (a:=96) (n:=32) (m:=32) (z:=110468) (w:=16334) p6089x3_4 p6089x4_5
private theorem p6089x2_5 : Sum (page 6089) 64 96 (-28968) := join (a:=64) (n:=32) (m:=64) (z:=(-155770)) (w:=126802) p6089x2_3 p6089x3_5
private theorem p6089x0_5 : Sum (page 6089) 0 160 409 := join (a:=0) (n:=64) (m:=96) (z:=29377) (w:=(-28968)) p6089x0_2 p6089x2_5
private theorem p6089x5_6 : Sum (page 6089) 160 32 5391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6089x6_7 : Sum (page 6089) 192 32 (-71921) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6089x5_7 : Sum (page 6089) 160 64 (-66530) := join (a:=160) (n:=32) (m:=32) (z:=5391) (w:=(-71921)) p6089x5_6 p6089x6_7
private theorem p6089x7_8 : Sum (page 6089) 224 32 79448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6089x8_9 : Sum (page 6089) 256 32 64346 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6089x9_10 : Sum (page 6089) 288 13 22253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6089x8_10 : Sum (page 6089) 256 45 86599 := join (a:=256) (n:=32) (m:=13) (z:=64346) (w:=22253) p6089x8_9 p6089x9_10
private theorem p6089x7_10 : Sum (page 6089) 224 77 166047 := join (a:=224) (n:=32) (m:=45) (z:=79448) (w:=86599) p6089x7_8 p6089x8_10
private theorem p6089x5_10 : Sum (page 6089) 160 141 99517 := join (a:=160) (n:=64) (m:=77) (z:=(-66530)) (w:=166047) p6089x5_7 p6089x7_10
private theorem p6089x0_10 : Sum (page 6089) 0 301 99926 := join (a:=0) (n:=160) (m:=141) (z:=409) (w:=99517) p6089x0_5 p6089x5_10
private theorem r6089 : Mixed 6089 6090 := rect_one (certify (K:=532) (blocks:=301) (s:=(-4697)) (t:=99926) (by decide +kernel) s6089x0_3 p6089x0_10 (by decide +kernel))
private theorem g6089 : Mixed 6090 6091 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s6091x0_1 : Sum (candidate 6091) 1 192 (-1164) := checked (by decide +kernel)
private theorem s6091x1_2 : Sum (candidate 6091) 193 192 522 := checked (by decide +kernel)
private theorem s6091x2_3 : Sum (candidate 6091) 385 148 (-4283) := checked (by decide +kernel)
private theorem s6091x1_3 : Sum (candidate 6091) 193 340 (-3761) := join (a:=193) (n:=192) (m:=148) (z:=522) (w:=(-4283)) s6091x1_2 s6091x2_3
private theorem s6091x0_3 : Sum (candidate 6091) 1 532 (-4925) := join (a:=1) (n:=192) (m:=340) (z:=(-1164)) (w:=(-3761)) s6091x0_1 s6091x1_3
private theorem p6091x0_1 : Sum (page 6091) 0 32 151183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6091x1_2 : Sum (page 6091) 32 32 (-121842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6091x0_2 : Sum (page 6091) 0 64 29341 := join (a:=0) (n:=32) (m:=32) (z:=151183) (w:=(-121842)) p6091x0_1 p6091x1_2
private theorem p6091x2_3 : Sum (page 6091) 64 32 (-155694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6091x3_4 : Sum (page 6091) 96 32 110425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6091x4_5 : Sum (page 6091) 128 32 16423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6091x3_5 : Sum (page 6091) 96 64 126848 := join (a:=96) (n:=32) (m:=32) (z:=110425) (w:=16423) p6091x3_4 p6091x4_5
private theorem p6091x2_5 : Sum (page 6091) 64 96 (-28846) := join (a:=64) (n:=32) (m:=64) (z:=(-155694)) (w:=126848) p6091x2_3 p6091x3_5
private theorem p6091x0_5 : Sum (page 6091) 0 160 495 := join (a:=0) (n:=64) (m:=96) (z:=29341) (w:=(-28846)) p6091x0_2 p6091x2_5
private theorem p6091x5_6 : Sum (page 6091) 160 32 5348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6091x6_7 : Sum (page 6091) 192 32 (-71836) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6091x5_7 : Sum (page 6091) 160 64 (-66488) := join (a:=160) (n:=32) (m:=32) (z:=5348) (w:=(-71836)) p6091x5_6 p6091x6_7
private theorem p6091x7_8 : Sum (page 6091) 224 32 79436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6091x8_9 : Sum (page 6091) 256 32 64442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6091x9_10 : Sum (page 6091) 288 13 22269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6091x8_10 : Sum (page 6091) 256 45 86711 := join (a:=256) (n:=32) (m:=13) (z:=64442) (w:=22269) p6091x8_9 p6091x9_10
private theorem p6091x7_10 : Sum (page 6091) 224 77 166147 := join (a:=224) (n:=32) (m:=45) (z:=79436) (w:=86711) p6091x7_8 p6091x8_10
private theorem p6091x5_10 : Sum (page 6091) 160 141 99659 := join (a:=160) (n:=64) (m:=77) (z:=(-66488)) (w:=166147) p6091x5_7 p6091x7_10
private theorem p6091x0_10 : Sum (page 6091) 0 301 100154 := join (a:=0) (n:=160) (m:=141) (z:=495) (w:=99659) p6091x0_5 p6091x5_10
private theorem r6091 : Mixed 6091 6092 := rect_one (certify (K:=532) (blocks:=301) (s:=(-4925)) (t:=100154) (by decide +kernel) s6091x0_3 p6091x0_10 (by decide +kernel))
private theorem g6091 : Mixed 6092 6101 := from_sparse (skip_interval (n:=9) (w:=0x4018080e10028081204) (by decide +kernel))
private theorem s6101x0_1 : Sum (candidate 6101) 1 192 (-1335) := checked (by decide +kernel)
private theorem s6101x1_2 : Sum (candidate 6101) 193 192 1129 := checked (by decide +kernel)
private theorem s6101x2_3 : Sum (candidate 6101) 385 147 (-4474) := checked (by decide +kernel)
private theorem s6101x1_3 : Sum (candidate 6101) 193 339 (-3345) := join (a:=193) (n:=192) (m:=147) (z:=1129) (w:=(-4474)) s6101x1_2 s6101x2_3
private theorem s6101x0_3 : Sum (candidate 6101) 1 531 (-4680) := join (a:=1) (n:=192) (m:=339) (z:=(-1335)) (w:=(-3345)) s6101x0_1 s6101x1_3
private theorem p6101x0_1 : Sum (page 6101) 0 32 150955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6101x1_2 : Sum (page 6101) 32 32 (-121701) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6101x0_2 : Sum (page 6101) 0 64 29254 := join (a:=0) (n:=32) (m:=32) (z:=150955) (w:=(-121701)) p6101x0_1 p6101x1_2
private theorem p6101x2_3 : Sum (page 6101) 64 32 (-155441) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6101x3_4 : Sum (page 6101) 96 32 110272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6101x4_5 : Sum (page 6101) 128 32 16427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6101x3_5 : Sum (page 6101) 96 64 126699 := join (a:=96) (n:=32) (m:=32) (z:=110272) (w:=16427) p6101x3_4 p6101x4_5
private theorem p6101x2_5 : Sum (page 6101) 64 96 (-28742) := join (a:=64) (n:=32) (m:=64) (z:=(-155441)) (w:=126699) p6101x2_3 p6101x3_5
private theorem p6101x0_5 : Sum (page 6101) 0 160 512 := join (a:=0) (n:=64) (m:=96) (z:=29254) (w:=(-28742)) p6101x0_2 p6101x2_5
private theorem p6101x5_6 : Sum (page 6101) 160 32 5261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6101x6_7 : Sum (page 6101) 192 32 (-71843) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6101x5_7 : Sum (page 6101) 160 64 (-66582) := join (a:=160) (n:=32) (m:=32) (z:=5261) (w:=(-71843)) p6101x5_6 p6101x6_7
private theorem p6101x7_8 : Sum (page 6101) 224 32 79275 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6101x8_9 : Sum (page 6101) 256 32 64300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6101x9_10 : Sum (page 6101) 288 13 22225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6101x8_10 : Sum (page 6101) 256 45 86525 := join (a:=256) (n:=32) (m:=13) (z:=64300) (w:=22225) p6101x8_9 p6101x9_10
private theorem p6101x7_10 : Sum (page 6101) 224 77 165800 := join (a:=224) (n:=32) (m:=45) (z:=79275) (w:=86525) p6101x7_8 p6101x8_10
private theorem p6101x5_10 : Sum (page 6101) 160 141 99218 := join (a:=160) (n:=64) (m:=77) (z:=(-66582)) (w:=165800) p6101x5_7 p6101x7_10
private theorem p6101x0_10 : Sum (page 6101) 0 301 99730 := join (a:=0) (n:=160) (m:=141) (z:=512) (w:=99218) p6101x0_5 p6101x5_10
private theorem r6101 : Mixed 6101 6102 := rect_one (certify (K:=531) (blocks:=301) (s:=(-4680)) (t:=99730) (by decide +kernel) s6101x0_3 p6101x0_10 (by decide +kernel))
private theorem g6101 : Mixed 6102 6113 := from_sparse (skip_interval (n:=11) (w:=0x801202148103e02018202202) (by decide +kernel))
private theorem s6113x0_1 : Sum (candidate 6113) 1 192 (-1404) := checked (by decide +kernel)
private theorem s6113x1_2 : Sum (candidate 6113) 193 192 1109 := checked (by decide +kernel)
private theorem s6113x2_3 : Sum (candidate 6113) 385 148 (-4148) := checked (by decide +kernel)
private theorem s6113x1_3 : Sum (candidate 6113) 193 340 (-3039) := join (a:=193) (n:=192) (m:=148) (z:=1109) (w:=(-4148)) s6113x1_2 s6113x2_3
private theorem s6113x0_3 : Sum (candidate 6113) 1 532 (-4443) := join (a:=1) (n:=192) (m:=340) (z:=(-1404)) (w:=(-3039)) s6113x0_1 s6113x1_3
private theorem p6113x0_1 : Sum (page 6113) 0 32 150713 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6113x1_2 : Sum (page 6113) 32 32 (-121459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6113x0_2 : Sum (page 6113) 0 64 29254 := join (a:=0) (n:=32) (m:=32) (z:=150713) (w:=(-121459)) p6113x0_1 p6113x1_2
private theorem p6113x2_3 : Sum (page 6113) 64 32 (-155105) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6113x3_4 : Sum (page 6113) 96 32 110035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6113x4_5 : Sum (page 6113) 128 32 16389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6113x3_5 : Sum (page 6113) 96 64 126424 := join (a:=96) (n:=32) (m:=32) (z:=110035) (w:=16389) p6113x3_4 p6113x4_5
private theorem p6113x2_5 : Sum (page 6113) 64 96 (-28681) := join (a:=64) (n:=32) (m:=64) (z:=(-155105)) (w:=126424) p6113x2_3 p6113x3_5
private theorem p6113x0_5 : Sum (page 6113) 0 160 573 := join (a:=0) (n:=64) (m:=96) (z:=29254) (w:=(-28681)) p6113x0_2 p6113x2_5
private theorem p6113x5_6 : Sum (page 6113) 160 32 5246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6113x6_7 : Sum (page 6113) 192 32 (-71566) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6113x5_7 : Sum (page 6113) 160 64 (-66320) := join (a:=160) (n:=32) (m:=32) (z:=5246) (w:=(-71566)) p6113x5_6 p6113x6_7
private theorem p6113x7_8 : Sum (page 6113) 224 32 78960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6113x8_9 : Sum (page 6113) 256 32 64267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6113x9_10 : Sum (page 6113) 288 12 14212 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6113x8_10 : Sum (page 6113) 256 44 78479 := join (a:=256) (n:=32) (m:=12) (z:=64267) (w:=14212) p6113x8_9 p6113x9_10
private theorem p6113x7_10 : Sum (page 6113) 224 76 157439 := join (a:=224) (n:=32) (m:=44) (z:=78960) (w:=78479) p6113x7_8 p6113x8_10
private theorem p6113x5_10 : Sum (page 6113) 160 140 91119 := join (a:=160) (n:=64) (m:=76) (z:=(-66320)) (w:=157439) p6113x5_7 p6113x7_10
private theorem p6113x0_10 : Sum (page 6113) 0 300 91692 := join (a:=0) (n:=160) (m:=140) (z:=573) (w:=91119) p6113x0_5 p6113x5_10
private theorem r6113 : Mixed 6113 6114 := rect_one (certify (K:=532) (blocks:=300) (s:=(-4443)) (t:=91692) (by decide +kernel) s6113x0_3 p6113x0_10 (by decide +kernel))
private theorem g6113 : Mixed 6114 6121 := from_sparse (skip_interval (n:=7) (w:=0x203a02018100a02) (by decide +kernel))
private theorem s6121x0_1 : Sum (candidate 6121) 1 192 (-1396) := checked (by decide +kernel)
private theorem s6121x1_2 : Sum (candidate 6121) 193 192 1189 := checked (by decide +kernel)
private theorem s6121x2_3 : Sum (candidate 6121) 385 147 (-4190) := checked (by decide +kernel)
private theorem s6121x1_3 : Sum (candidate 6121) 193 339 (-3001) := join (a:=193) (n:=192) (m:=147) (z:=1189) (w:=(-4190)) s6121x1_2 s6121x2_3
private theorem s6121x0_3 : Sum (candidate 6121) 1 531 (-4397) := join (a:=1) (n:=192) (m:=339) (z:=(-1396)) (w:=(-3001)) s6121x0_1 s6121x1_3
private theorem p6121x0_1 : Sum (page 6121) 0 32 150490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6121x1_2 : Sum (page 6121) 32 32 (-121240) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6121x0_2 : Sum (page 6121) 0 64 29250 := join (a:=0) (n:=32) (m:=32) (z:=150490) (w:=(-121240)) p6121x0_1 p6121x1_2
private theorem p6121x2_3 : Sum (page 6121) 64 32 (-154922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6121x3_4 : Sum (page 6121) 96 32 109860 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6121x4_5 : Sum (page 6121) 128 32 16286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6121x3_5 : Sum (page 6121) 96 64 126146 := join (a:=96) (n:=32) (m:=32) (z:=109860) (w:=16286) p6121x3_4 p6121x4_5
private theorem p6121x2_5 : Sum (page 6121) 64 96 (-28776) := join (a:=64) (n:=32) (m:=64) (z:=(-154922)) (w:=126146) p6121x2_3 p6121x3_5
private theorem p6121x0_5 : Sum (page 6121) 0 160 474 := join (a:=0) (n:=64) (m:=96) (z:=29250) (w:=(-28776)) p6121x0_2 p6121x2_5
private theorem p6121x5_6 : Sum (page 6121) 160 32 5283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6121x6_7 : Sum (page 6121) 192 32 (-71476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6121x5_7 : Sum (page 6121) 160 64 (-66193) := join (a:=160) (n:=32) (m:=32) (z:=5283) (w:=(-71476)) p6121x5_6 p6121x6_7
private theorem p6121x7_8 : Sum (page 6121) 224 32 78919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6121x8_9 : Sum (page 6121) 256 32 64082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6121x9_10 : Sum (page 6121) 288 12 14200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6121x8_10 : Sum (page 6121) 256 44 78282 := join (a:=256) (n:=32) (m:=12) (z:=64082) (w:=14200) p6121x8_9 p6121x9_10
private theorem p6121x7_10 : Sum (page 6121) 224 76 157201 := join (a:=224) (n:=32) (m:=44) (z:=78919) (w:=78282) p6121x7_8 p6121x8_10
private theorem p6121x5_10 : Sum (page 6121) 160 140 91008 := join (a:=160) (n:=64) (m:=76) (z:=(-66193)) (w:=157201) p6121x5_7 p6121x7_10
private theorem p6121x0_10 : Sum (page 6121) 0 300 91482 := join (a:=0) (n:=160) (m:=140) (z:=474) (w:=91008) p6121x0_5 p6121x5_10
private theorem r6121 : Mixed 6121 6122 := rect_one (certify (K:=531) (blocks:=300) (s:=(-4397)) (t:=91482) (by decide +kernel) s6121x0_3 p6121x0_10 (by decide +kernel))
private theorem g6121 : Mixed 6122 6131 := from_sparse (skip_interval (n:=9) (w:=0x20d8401602188100602) (by decide +kernel))
private theorem s6131x0_1 : Sum (candidate 6131) 1 192 (-1455) := checked (by decide +kernel)
private theorem s6131x1_2 : Sum (candidate 6131) 193 192 1394 := checked (by decide +kernel)
private theorem s6131x2_3 : Sum (candidate 6131) 385 146 (-4329) := checked (by decide +kernel)
private theorem s6131x1_3 : Sum (candidate 6131) 193 338 (-2935) := join (a:=193) (n:=192) (m:=146) (z:=1394) (w:=(-4329)) s6131x1_2 s6131x2_3
private theorem s6131x0_3 : Sum (candidate 6131) 1 530 (-4390) := join (a:=1) (n:=192) (m:=338) (z:=(-1455)) (w:=(-2935)) s6131x0_1 s6131x1_3
private theorem p6131x0_1 : Sum (page 6131) 0 32 150246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6131x1_2 : Sum (page 6131) 32 32 (-121087) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6131x0_2 : Sum (page 6131) 0 64 29159 := join (a:=0) (n:=32) (m:=32) (z:=150246) (w:=(-121087)) p6131x0_1 p6131x1_2
private theorem p6131x2_3 : Sum (page 6131) 64 32 (-154675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6131x3_4 : Sum (page 6131) 96 32 109727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6131x4_5 : Sum (page 6131) 128 32 16245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6131x3_5 : Sum (page 6131) 96 64 125972 := join (a:=96) (n:=32) (m:=32) (z:=109727) (w:=16245) p6131x3_4 p6131x4_5
private theorem p6131x2_5 : Sum (page 6131) 64 96 (-28703) := join (a:=64) (n:=32) (m:=64) (z:=(-154675)) (w:=125972) p6131x2_3 p6131x3_5
private theorem p6131x0_5 : Sum (page 6131) 0 160 456 := join (a:=0) (n:=64) (m:=96) (z:=29159) (w:=(-28703)) p6131x0_2 p6131x2_5
private theorem p6131x5_6 : Sum (page 6131) 160 32 5365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6131x6_7 : Sum (page 6131) 192 32 (-71386) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6131x5_7 : Sum (page 6131) 160 64 (-66021) := join (a:=160) (n:=32) (m:=32) (z:=5365) (w:=(-71386)) p6131x5_6 p6131x6_7
private theorem p6131x7_8 : Sum (page 6131) 224 32 78764 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6131x8_9 : Sum (page 6131) 256 32 63961 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6131x9_10 : Sum (page 6131) 288 12 14151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6131x8_10 : Sum (page 6131) 256 44 78112 := join (a:=256) (n:=32) (m:=12) (z:=63961) (w:=14151) p6131x8_9 p6131x9_10
private theorem p6131x7_10 : Sum (page 6131) 224 76 156876 := join (a:=224) (n:=32) (m:=44) (z:=78764) (w:=78112) p6131x7_8 p6131x8_10
private theorem p6131x5_10 : Sum (page 6131) 160 140 90855 := join (a:=160) (n:=64) (m:=76) (z:=(-66021)) (w:=156876) p6131x5_7 p6131x7_10
private theorem p6131x0_10 : Sum (page 6131) 0 300 91311 := join (a:=0) (n:=160) (m:=140) (z:=456) (w:=90855) p6131x0_5 p6131x5_10
private theorem r6131 : Mixed 6131 6132 := rect_one (certify (K:=530) (blocks:=300) (s:=(-4390)) (t:=91311) (by decide +kernel) s6131x0_3 p6131x0_10 (by decide +kernel))
private theorem g6131 : Mixed 6132 6133 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s6133x0_1 : Sum (candidate 6133) 1 192 (-1564) := checked (by decide +kernel)
private theorem s6133x1_2 : Sum (candidate 6133) 193 192 1409 := checked (by decide +kernel)
private theorem s6133x2_3 : Sum (candidate 6133) 385 146 (-4238) := checked (by decide +kernel)
private theorem s6133x1_3 : Sum (candidate 6133) 193 338 (-2829) := join (a:=193) (n:=192) (m:=146) (z:=1409) (w:=(-4238)) s6133x1_2 s6133x2_3
private theorem s6133x0_3 : Sum (candidate 6133) 1 530 (-4393) := join (a:=1) (n:=192) (m:=338) (z:=(-1564)) (w:=(-2829)) s6133x0_1 s6133x1_3
private theorem p6133x0_1 : Sum (page 6133) 0 32 150153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6133x1_2 : Sum (page 6133) 32 32 (-121020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6133x0_2 : Sum (page 6133) 0 64 29133 := join (a:=0) (n:=32) (m:=32) (z:=150153) (w:=(-121020)) p6133x0_1 p6133x1_2
private theorem p6133x2_3 : Sum (page 6133) 64 32 (-154647) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6133x3_4 : Sum (page 6133) 96 32 109644 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6133x4_5 : Sum (page 6133) 128 32 16336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6133x3_5 : Sum (page 6133) 96 64 125980 := join (a:=96) (n:=32) (m:=32) (z:=109644) (w:=16336) p6133x3_4 p6133x4_5
private theorem p6133x2_5 : Sum (page 6133) 64 96 (-28667) := join (a:=64) (n:=32) (m:=64) (z:=(-154647)) (w:=125980) p6133x2_3 p6133x3_5
private theorem p6133x0_5 : Sum (page 6133) 0 160 466 := join (a:=0) (n:=64) (m:=96) (z:=29133) (w:=(-28667)) p6133x0_2 p6133x2_5
private theorem p6133x5_6 : Sum (page 6133) 160 32 5309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6133x6_7 : Sum (page 6133) 192 32 (-71430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6133x5_7 : Sum (page 6133) 160 64 (-66121) := join (a:=160) (n:=32) (m:=32) (z:=5309) (w:=(-71430)) p6133x5_6 p6133x6_7
private theorem p6133x7_8 : Sum (page 6133) 224 32 78782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6133x8_9 : Sum (page 6133) 256 32 64000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6133x9_10 : Sum (page 6133) 288 12 14187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6133x8_10 : Sum (page 6133) 256 44 78187 := join (a:=256) (n:=32) (m:=12) (z:=64000) (w:=14187) p6133x8_9 p6133x9_10
private theorem p6133x7_10 : Sum (page 6133) 224 76 156969 := join (a:=224) (n:=32) (m:=44) (z:=78782) (w:=78187) p6133x7_8 p6133x8_10
private theorem p6133x5_10 : Sum (page 6133) 160 140 90848 := join (a:=160) (n:=64) (m:=76) (z:=(-66121)) (w:=156969) p6133x5_7 p6133x7_10
private theorem p6133x0_10 : Sum (page 6133) 0 300 91314 := join (a:=0) (n:=160) (m:=140) (z:=466) (w:=90848) p6133x0_5 p6133x5_10
private theorem r6133 : Mixed 6133 6134 := rect_one (certify (K:=530) (blocks:=300) (s:=(-4393)) (t:=91314) (by decide +kernel) s6133x0_3 p6133x0_10 (by decide +kernel))
private theorem g6133 : Mixed 6134 6143 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02088200602) (by decide +kernel))
private theorem s6143x0_1 : Sum (candidate 6143) 1 192 (-1211) := checked (by decide +kernel)
private theorem s6143x1_2 : Sum (candidate 6143) 193 192 1112 := checked (by decide +kernel)
private theorem s6143x2_3 : Sum (candidate 6143) 385 145 (-4262) := checked (by decide +kernel)
private theorem s6143x1_3 : Sum (candidate 6143) 193 337 (-3150) := join (a:=193) (n:=192) (m:=145) (z:=1112) (w:=(-4262)) s6143x1_2 s6143x2_3
private theorem s6143x0_3 : Sum (candidate 6143) 1 529 (-4361) := join (a:=1) (n:=192) (m:=337) (z:=(-1211)) (w:=(-3150)) s6143x0_1 s6143x1_3
private theorem p6143x0_1 : Sum (page 6143) 0 32 149976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6143x1_2 : Sum (page 6143) 32 32 (-120878) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6143x0_2 : Sum (page 6143) 0 64 29098 := join (a:=0) (n:=32) (m:=32) (z:=149976) (w:=(-120878)) p6143x0_1 p6143x1_2
private theorem p6143x2_3 : Sum (page 6143) 64 32 (-154340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6143x3_4 : Sum (page 6143) 96 32 109484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6143x4_5 : Sum (page 6143) 128 32 16214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6143x3_5 : Sum (page 6143) 96 64 125698 := join (a:=96) (n:=32) (m:=32) (z:=109484) (w:=16214) p6143x3_4 p6143x4_5
private theorem p6143x2_5 : Sum (page 6143) 64 96 (-28642) := join (a:=64) (n:=32) (m:=64) (z:=(-154340)) (w:=125698) p6143x2_3 p6143x3_5
private theorem p6143x0_5 : Sum (page 6143) 0 160 456 := join (a:=0) (n:=64) (m:=96) (z:=29098) (w:=(-28642)) p6143x0_2 p6143x2_5
private theorem p6143x5_6 : Sum (page 6143) 160 32 5242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6143x6_7 : Sum (page 6143) 192 32 (-71307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6143x5_7 : Sum (page 6143) 160 64 (-66065) := join (a:=160) (n:=32) (m:=32) (z:=5242) (w:=(-71307)) p6143x5_6 p6143x6_7
private theorem p6143x7_8 : Sum (page 6143) 224 32 78677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6143x8_9 : Sum (page 6143) 256 32 63877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6143x9_10 : Sum (page 6143) 288 12 14173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6143x8_10 : Sum (page 6143) 256 44 78050 := join (a:=256) (n:=32) (m:=12) (z:=63877) (w:=14173) p6143x8_9 p6143x9_10
private theorem p6143x7_10 : Sum (page 6143) 224 76 156727 := join (a:=224) (n:=32) (m:=44) (z:=78677) (w:=78050) p6143x7_8 p6143x8_10
private theorem p6143x5_10 : Sum (page 6143) 160 140 90662 := join (a:=160) (n:=64) (m:=76) (z:=(-66065)) (w:=156727) p6143x5_7 p6143x7_10
private theorem p6143x0_10 : Sum (page 6143) 0 300 91118 := join (a:=0) (n:=160) (m:=140) (z:=456) (w:=90662) p6143x0_5 p6143x5_10
private theorem r6143 : Mixed 6143 6144 := rect_one (certify (K:=529) (blocks:=300) (s:=(-4361)) (t:=91118) (by decide +kernel) s6143x0_3 p6143x0_10 (by decide +kernel))
private theorem g6143 : Mixed 6144 6151 := from_sparse (skip_interval (n:=7) (w:=0x81604048080a03) (by decide +kernel))
private theorem s6151x0_1 : Sum (candidate 6151) 1 192 (-1385) := checked (by decide +kernel)
private theorem s6151x1_2 : Sum (candidate 6151) 193 192 1483 := checked (by decide +kernel)
private theorem s6151x2_3 : Sum (candidate 6151) 385 146 (-4080) := checked (by decide +kernel)
private theorem s6151x1_3 : Sum (candidate 6151) 193 338 (-2597) := join (a:=193) (n:=192) (m:=146) (z:=1483) (w:=(-4080)) s6151x1_2 s6151x2_3
private theorem s6151x0_3 : Sum (candidate 6151) 1 530 (-3982) := join (a:=1) (n:=192) (m:=338) (z:=(-1385)) (w:=(-2597)) s6151x0_1 s6151x1_3
private theorem p6151x0_1 : Sum (page 6151) 0 32 149768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6151x1_2 : Sum (page 6151) 32 32 (-120700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6151x0_2 : Sum (page 6151) 0 64 29068 := join (a:=0) (n:=32) (m:=32) (z:=149768) (w:=(-120700)) p6151x0_1 p6151x1_2
private theorem p6151x2_3 : Sum (page 6151) 64 32 (-154147) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6151x3_4 : Sum (page 6151) 96 32 109290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6151x4_5 : Sum (page 6151) 128 32 16241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6151x3_5 : Sum (page 6151) 96 64 125531 := join (a:=96) (n:=32) (m:=32) (z:=109290) (w:=16241) p6151x3_4 p6151x4_5
private theorem p6151x2_5 : Sum (page 6151) 64 96 (-28616) := join (a:=64) (n:=32) (m:=64) (z:=(-154147)) (w:=125531) p6151x2_3 p6151x3_5
private theorem p6151x0_5 : Sum (page 6151) 0 160 452 := join (a:=0) (n:=64) (m:=96) (z:=29068) (w:=(-28616)) p6151x0_2 p6151x2_5
private theorem p6151x5_6 : Sum (page 6151) 160 32 5274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6151x6_7 : Sum (page 6151) 192 32 (-71233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6151x5_7 : Sum (page 6151) 160 64 (-65959) := join (a:=160) (n:=32) (m:=32) (z:=5274) (w:=(-71233)) p6151x5_6 p6151x6_7
private theorem p6151x7_8 : Sum (page 6151) 224 32 78574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6151x8_9 : Sum (page 6151) 256 32 63750 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6151x9_10 : Sum (page 6151) 288 11 14086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6151x8_10 : Sum (page 6151) 256 43 77836 := join (a:=256) (n:=32) (m:=11) (z:=63750) (w:=14086) p6151x8_9 p6151x9_10
private theorem p6151x7_10 : Sum (page 6151) 224 75 156410 := join (a:=224) (n:=32) (m:=43) (z:=78574) (w:=77836) p6151x7_8 p6151x8_10
private theorem p6151x5_10 : Sum (page 6151) 160 139 90451 := join (a:=160) (n:=64) (m:=75) (z:=(-65959)) (w:=156410) p6151x5_7 p6151x7_10
private theorem p6151x0_10 : Sum (page 6151) 0 299 90903 := join (a:=0) (n:=160) (m:=139) (z:=452) (w:=90451) p6151x0_5 p6151x5_10
private theorem r6151 : Mixed 6151 6152 := rect_one (certify (K:=530) (blocks:=299) (s:=(-3982)) (t:=90903) (by decide +kernel) s6151x0_3 p6151x0_10 (by decide +kernel))
private theorem g6151 : Mixed 6152 6163 := from_sparse (skip_interval (n:=11) (w:=0x87a10018085e04028080608) (by decide +kernel))
private theorem s6163x0_1 : Sum (candidate 6163) 1 192 (-1784) := checked (by decide +kernel)
private theorem s6163x1_2 : Sum (candidate 6163) 193 192 2004 := checked (by decide +kernel)
private theorem s6163x2_3 : Sum (candidate 6163) 385 145 (-4357) := checked (by decide +kernel)
private theorem s6163x1_3 : Sum (candidate 6163) 193 337 (-2353) := join (a:=193) (n:=192) (m:=145) (z:=2004) (w:=(-4357)) s6163x1_2 s6163x2_3
private theorem s6163x0_3 : Sum (candidate 6163) 1 529 (-4137) := join (a:=1) (n:=192) (m:=337) (z:=(-1784)) (w:=(-2353)) s6163x0_1 s6163x1_3
private theorem p6163x0_1 : Sum (page 6163) 0 32 149486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6163x1_2 : Sum (page 6163) 32 32 (-120510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6163x0_2 : Sum (page 6163) 0 64 28976 := join (a:=0) (n:=32) (m:=32) (z:=149486) (w:=(-120510)) p6163x0_1 p6163x1_2
private theorem p6163x2_3 : Sum (page 6163) 64 32 (-153891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6163x3_4 : Sum (page 6163) 96 32 109142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6163x4_5 : Sum (page 6163) 128 32 16249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6163x3_5 : Sum (page 6163) 96 64 125391 := join (a:=96) (n:=32) (m:=32) (z:=109142) (w:=16249) p6163x3_4 p6163x4_5
private theorem p6163x2_5 : Sum (page 6163) 64 96 (-28500) := join (a:=64) (n:=32) (m:=64) (z:=(-153891)) (w:=125391) p6163x2_3 p6163x3_5
private theorem p6163x0_5 : Sum (page 6163) 0 160 476 := join (a:=0) (n:=64) (m:=96) (z:=28976) (w:=(-28500)) p6163x0_2 p6163x2_5
private theorem p6163x5_6 : Sum (page 6163) 160 32 5264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6163x6_7 : Sum (page 6163) 192 32 (-70980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6163x5_7 : Sum (page 6163) 160 64 (-65716) := join (a:=160) (n:=32) (m:=32) (z:=5264) (w:=(-70980)) p6163x5_6 p6163x6_7
private theorem p6163x7_8 : Sum (page 6163) 224 32 78399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6163x8_9 : Sum (page 6163) 256 32 63652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6163x9_10 : Sum (page 6163) 288 11 14083 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6163x8_10 : Sum (page 6163) 256 43 77735 := join (a:=256) (n:=32) (m:=11) (z:=63652) (w:=14083) p6163x8_9 p6163x9_10
private theorem p6163x7_10 : Sum (page 6163) 224 75 156134 := join (a:=224) (n:=32) (m:=43) (z:=78399) (w:=77735) p6163x7_8 p6163x8_10
private theorem p6163x5_10 : Sum (page 6163) 160 139 90418 := join (a:=160) (n:=64) (m:=75) (z:=(-65716)) (w:=156134) p6163x5_7 p6163x7_10
private theorem p6163x0_10 : Sum (page 6163) 0 299 90894 := join (a:=0) (n:=160) (m:=139) (z:=476) (w:=90418) p6163x0_5 p6163x5_10
private theorem r6163 : Mixed 6163 6164 := rect_one (certify (K:=529) (blocks:=299) (s:=(-4137)) (t:=90894) (by decide +kernel) s6163x0_3 p6163x0_10 (by decide +kernel))
private theorem g6163 : Mixed 6164 6173 := from_sparse (skip_interval (n:=9) (w:=0x4018083e08038081204) (by decide +kernel))
private theorem s6173x0_1 : Sum (candidate 6173) 1 192 (-1408) := checked (by decide +kernel)
private theorem s6173x1_2 : Sum (candidate 6173) 193 192 1641 := checked (by decide +kernel)
private theorem s6173x2_3 : Sum (candidate 6173) 385 145 (-4225) := checked (by decide +kernel)
private theorem s6173x1_3 : Sum (candidate 6173) 193 337 (-2584) := join (a:=193) (n:=192) (m:=145) (z:=1641) (w:=(-4225)) s6173x1_2 s6173x2_3
private theorem s6173x0_3 : Sum (candidate 6173) 1 529 (-3992) := join (a:=1) (n:=192) (m:=337) (z:=(-1408)) (w:=(-2584)) s6173x0_1 s6173x1_3
private theorem p6173x0_1 : Sum (page 6173) 0 32 149205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6173x1_2 : Sum (page 6173) 32 32 (-120255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6173x0_2 : Sum (page 6173) 0 64 28950 := join (a:=0) (n:=32) (m:=32) (z:=149205) (w:=(-120255)) p6173x0_1 p6173x1_2
private theorem p6173x2_3 : Sum (page 6173) 64 32 (-153649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6173x3_4 : Sum (page 6173) 96 32 108969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6173x4_5 : Sum (page 6173) 128 32 16222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6173x3_5 : Sum (page 6173) 96 64 125191 := join (a:=96) (n:=32) (m:=32) (z:=108969) (w:=16222) p6173x3_4 p6173x4_5
private theorem p6173x2_5 : Sum (page 6173) 64 96 (-28458) := join (a:=64) (n:=32) (m:=64) (z:=(-153649)) (w:=125191) p6173x2_3 p6173x3_5
private theorem p6173x0_5 : Sum (page 6173) 0 160 492 := join (a:=0) (n:=64) (m:=96) (z:=28950) (w:=(-28458)) p6173x0_2 p6173x2_5
private theorem p6173x5_6 : Sum (page 6173) 160 32 5260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6173x6_7 : Sum (page 6173) 192 32 (-70898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6173x5_7 : Sum (page 6173) 160 64 (-65638) := join (a:=160) (n:=32) (m:=32) (z:=5260) (w:=(-70898)) p6173x5_6 p6173x6_7
private theorem p6173x7_8 : Sum (page 6173) 224 32 78304 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6173x8_9 : Sum (page 6173) 256 32 63537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6173x9_10 : Sum (page 6173) 288 11 14054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6173x8_10 : Sum (page 6173) 256 43 77591 := join (a:=256) (n:=32) (m:=11) (z:=63537) (w:=14054) p6173x8_9 p6173x9_10
private theorem p6173x7_10 : Sum (page 6173) 224 75 155895 := join (a:=224) (n:=32) (m:=43) (z:=78304) (w:=77591) p6173x7_8 p6173x8_10
private theorem p6173x5_10 : Sum (page 6173) 160 139 90257 := join (a:=160) (n:=64) (m:=75) (z:=(-65638)) (w:=155895) p6173x5_7 p6173x7_10
private theorem p6173x0_10 : Sum (page 6173) 0 299 90749 := join (a:=0) (n:=160) (m:=139) (z:=492) (w:=90257) p6173x0_5 p6173x5_10
private theorem r6173 : Mixed 6173 6174 := rect_one (certify (K:=529) (blocks:=299) (s:=(-3992)) (t:=90749) (by decide +kernel) s6173x0_3 p6173x0_10 (by decide +kernel))
private theorem g6173 : Mixed 6174 6197 := from_sparse (skip_interval (n:=23) (w:=0x100602058405202018102e02028203602038104a02018803202) (by decide +kernel))
private theorem s6197x0_1 : Sum (candidate 6197) 1 192 (-1740) := checked (by decide +kernel)
private theorem s6197x1_2 : Sum (candidate 6197) 193 192 2007 := checked (by decide +kernel)
private theorem s6197x2_3 : Sum (candidate 6197) 385 144 (-4210) := checked (by decide +kernel)
private theorem s6197x1_3 : Sum (candidate 6197) 193 336 (-2203) := join (a:=193) (n:=192) (m:=144) (z:=2007) (w:=(-4210)) s6197x1_2 s6197x2_3
private theorem s6197x0_3 : Sum (candidate 6197) 1 528 (-3943) := join (a:=1) (n:=192) (m:=336) (z:=(-1740)) (w:=(-2203)) s6197x0_1 s6197x1_3
private theorem p6197x0_1 : Sum (page 6197) 0 32 148662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6197x1_2 : Sum (page 6197) 32 32 (-119802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6197x0_2 : Sum (page 6197) 0 64 28860 := join (a:=0) (n:=32) (m:=32) (z:=148662) (w:=(-119802)) p6197x0_1 p6197x1_2
private theorem p6197x2_3 : Sum (page 6197) 64 32 (-152955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6197x3_4 : Sum (page 6197) 96 32 108508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6197x4_5 : Sum (page 6197) 128 32 16127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6197x3_5 : Sum (page 6197) 96 64 124635 := join (a:=96) (n:=32) (m:=32) (z:=108508) (w:=16127) p6197x3_4 p6197x4_5
private theorem p6197x2_5 : Sum (page 6197) 64 96 (-28320) := join (a:=64) (n:=32) (m:=64) (z:=(-152955)) (w:=124635) p6197x2_3 p6197x3_5
private theorem p6197x0_5 : Sum (page 6197) 0 160 540 := join (a:=0) (n:=64) (m:=96) (z:=28860) (w:=(-28320)) p6197x0_2 p6197x2_5
private theorem p6197x5_6 : Sum (page 6197) 160 32 5231 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6197x6_7 : Sum (page 6197) 192 32 (-70580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6197x5_7 : Sum (page 6197) 160 64 (-65349) := join (a:=160) (n:=32) (m:=32) (z:=5231) (w:=(-70580)) p6197x5_6 p6197x6_7
private theorem p6197x7_8 : Sum (page 6197) 224 32 78089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6197x8_9 : Sum (page 6197) 256 32 63271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6197x9_10 : Sum (page 6197) 288 10 17153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6197x8_10 : Sum (page 6197) 256 42 80424 := join (a:=256) (n:=32) (m:=10) (z:=63271) (w:=17153) p6197x8_9 p6197x9_10
private theorem p6197x7_10 : Sum (page 6197) 224 74 158513 := join (a:=224) (n:=32) (m:=42) (z:=78089) (w:=80424) p6197x7_8 p6197x8_10
private theorem p6197x5_10 : Sum (page 6197) 160 138 93164 := join (a:=160) (n:=64) (m:=74) (z:=(-65349)) (w:=158513) p6197x5_7 p6197x7_10
private theorem p6197x0_10 : Sum (page 6197) 0 298 93704 := join (a:=0) (n:=160) (m:=138) (z:=540) (w:=93164) p6197x0_5 p6197x5_10
private theorem r6197 : Mixed 6197 6198 := rect_one (certify (K:=528) (blocks:=298) (s:=(-3943)) (t:=93704) (by decide +kernel) s6197x0_3 p6197x0_10 (by decide +kernel))
private theorem g6197 : Mixed 6198 6199 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s6199x0_1 : Sum (candidate 6199) 1 192 (-1697) := checked (by decide +kernel)
private theorem s6199x1_2 : Sum (candidate 6199) 193 192 2257 := checked (by decide +kernel)
private theorem s6199x2_3 : Sum (candidate 6199) 385 144 (-4239) := checked (by decide +kernel)
private theorem s6199x1_3 : Sum (candidate 6199) 193 336 (-1982) := join (a:=193) (n:=192) (m:=144) (z:=2257) (w:=(-4239)) s6199x1_2 s6199x2_3
private theorem s6199x0_3 : Sum (candidate 6199) 1 528 (-3679) := join (a:=1) (n:=192) (m:=336) (z:=(-1697)) (w:=(-1982)) s6199x0_1 s6199x1_3
private theorem p6199x0_1 : Sum (page 6199) 0 32 148596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6199x1_2 : Sum (page 6199) 32 32 (-119766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6199x0_2 : Sum (page 6199) 0 64 28830 := join (a:=0) (n:=32) (m:=32) (z:=148596) (w:=(-119766)) p6199x0_1 p6199x1_2
private theorem p6199x2_3 : Sum (page 6199) 64 32 (-153008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6199x3_4 : Sum (page 6199) 96 32 108552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6199x4_5 : Sum (page 6199) 128 32 16123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6199x3_5 : Sum (page 6199) 96 64 124675 := join (a:=96) (n:=32) (m:=32) (z:=108552) (w:=16123) p6199x3_4 p6199x4_5
private theorem p6199x2_5 : Sum (page 6199) 64 96 (-28333) := join (a:=64) (n:=32) (m:=64) (z:=(-153008)) (w:=124675) p6199x2_3 p6199x3_5
private theorem p6199x0_5 : Sum (page 6199) 0 160 497 := join (a:=0) (n:=64) (m:=96) (z:=28830) (w:=(-28333)) p6199x0_2 p6199x2_5
private theorem p6199x5_6 : Sum (page 6199) 160 32 5193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6199x6_7 : Sum (page 6199) 192 32 (-70614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6199x5_7 : Sum (page 6199) 160 64 (-65421) := join (a:=160) (n:=32) (m:=32) (z:=5193) (w:=(-70614)) p6199x5_6 p6199x6_7
private theorem p6199x7_8 : Sum (page 6199) 224 32 77933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6199x8_9 : Sum (page 6199) 256 32 63297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6199x9_10 : Sum (page 6199) 288 10 17134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6199x8_10 : Sum (page 6199) 256 42 80431 := join (a:=256) (n:=32) (m:=10) (z:=63297) (w:=17134) p6199x8_9 p6199x9_10
private theorem p6199x7_10 : Sum (page 6199) 224 74 158364 := join (a:=224) (n:=32) (m:=42) (z:=77933) (w:=80431) p6199x7_8 p6199x8_10
private theorem p6199x5_10 : Sum (page 6199) 160 138 92943 := join (a:=160) (n:=64) (m:=74) (z:=(-65421)) (w:=158364) p6199x5_7 p6199x7_10
private theorem p6199x0_10 : Sum (page 6199) 0 298 93440 := join (a:=0) (n:=160) (m:=138) (z:=497) (w:=92943) p6199x0_5 p6199x5_10
private theorem r6199 : Mixed 6199 6200 := rect_one (certify (K:=528) (blocks:=298) (s:=(-3679)) (t:=93440) (by decide +kernel) s6199x0_3 p6199x0_10 (by decide +kernel))
private theorem g6199 : Mixed 6200 6203 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s6203x0_1 : Sum (candidate 6203) 1 192 (-1757) := checked (by decide +kernel)
private theorem s6203x1_2 : Sum (candidate 6203) 193 192 2318 := checked (by decide +kernel)
private theorem s6203x2_3 : Sum (candidate 6203) 385 144 (-4300) := checked (by decide +kernel)
private theorem s6203x1_3 : Sum (candidate 6203) 193 336 (-1982) := join (a:=193) (n:=192) (m:=144) (z:=2318) (w:=(-4300)) s6203x1_2 s6203x2_3
private theorem s6203x0_3 : Sum (candidate 6203) 1 528 (-3739) := join (a:=1) (n:=192) (m:=336) (z:=(-1757)) (w:=(-1982)) s6203x0_1 s6203x1_3
private theorem p6203x0_1 : Sum (page 6203) 0 32 148539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6203x1_2 : Sum (page 6203) 32 32 (-119667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6203x0_2 : Sum (page 6203) 0 64 28872 := join (a:=0) (n:=32) (m:=32) (z:=148539) (w:=(-119667)) p6203x0_1 p6203x1_2
private theorem p6203x2_3 : Sum (page 6203) 64 32 (-152896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6203x3_4 : Sum (page 6203) 96 32 108477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6203x4_5 : Sum (page 6203) 128 32 16060 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6203x3_5 : Sum (page 6203) 96 64 124537 := join (a:=96) (n:=32) (m:=32) (z:=108477) (w:=16060) p6203x3_4 p6203x4_5
private theorem p6203x2_5 : Sum (page 6203) 64 96 (-28359) := join (a:=64) (n:=32) (m:=64) (z:=(-152896)) (w:=124537) p6203x2_3 p6203x3_5
private theorem p6203x0_5 : Sum (page 6203) 0 160 513 := join (a:=0) (n:=64) (m:=96) (z:=28872) (w:=(-28359)) p6203x0_2 p6203x2_5
private theorem p6203x5_6 : Sum (page 6203) 160 32 5308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6203x6_7 : Sum (page 6203) 192 32 (-70670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6203x5_7 : Sum (page 6203) 160 64 (-65362) := join (a:=160) (n:=32) (m:=32) (z:=5308) (w:=(-70670)) p6203x5_6 p6203x6_7
private theorem p6203x7_8 : Sum (page 6203) 224 32 77928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6203x8_9 : Sum (page 6203) 256 32 63272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6203x9_10 : Sum (page 6203) 288 10 17149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6203x8_10 : Sum (page 6203) 256 42 80421 := join (a:=256) (n:=32) (m:=10) (z:=63272) (w:=17149) p6203x8_9 p6203x9_10
private theorem p6203x7_10 : Sum (page 6203) 224 74 158349 := join (a:=224) (n:=32) (m:=42) (z:=77928) (w:=80421) p6203x7_8 p6203x8_10
private theorem p6203x5_10 : Sum (page 6203) 160 138 92987 := join (a:=160) (n:=64) (m:=74) (z:=(-65362)) (w:=158349) p6203x5_7 p6203x7_10
private theorem p6203x0_10 : Sum (page 6203) 0 298 93500 := join (a:=0) (n:=160) (m:=138) (z:=513) (w:=92987) p6203x0_5 p6203x5_10
private theorem r6203 : Mixed 6203 6204 := rect_one (certify (K:=528) (blocks:=298) (s:=(-3739)) (t:=93500) (by decide +kernel) s6203x0_3 p6203x0_10 (by decide +kernel))
private theorem g6203 : Mixed 6204 6211 := from_sparse (skip_interval (n:=7) (w:=0x80e40018080a04) (by decide +kernel))
private theorem s6211x0_1 : Sum (candidate 6211) 1 192 (-1588) := checked (by decide +kernel)
private theorem s6211x1_2 : Sum (candidate 6211) 193 192 2300 := checked (by decide +kernel)
private theorem s6211x2_3 : Sum (candidate 6211) 385 143 (-4293) := checked (by decide +kernel)
private theorem s6211x1_3 : Sum (candidate 6211) 193 335 (-1993) := join (a:=193) (n:=192) (m:=143) (z:=2300) (w:=(-4293)) s6211x1_2 s6211x2_3
private theorem s6211x0_3 : Sum (candidate 6211) 1 527 (-3581) := join (a:=1) (n:=192) (m:=335) (z:=(-1588)) (w:=(-1993)) s6211x0_1 s6211x1_3
private theorem p6211x0_1 : Sum (page 6211) 0 32 148290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6211x1_2 : Sum (page 6211) 32 32 (-119476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6211x0_2 : Sum (page 6211) 0 64 28814 := join (a:=0) (n:=32) (m:=32) (z:=148290) (w:=(-119476)) p6211x0_1 p6211x1_2
private theorem p6211x2_3 : Sum (page 6211) 64 32 (-152722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6211x3_4 : Sum (page 6211) 96 32 108309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6211x4_5 : Sum (page 6211) 128 32 16068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6211x3_5 : Sum (page 6211) 96 64 124377 := join (a:=96) (n:=32) (m:=32) (z:=108309) (w:=16068) p6211x3_4 p6211x4_5
private theorem p6211x2_5 : Sum (page 6211) 64 96 (-28345) := join (a:=64) (n:=32) (m:=64) (z:=(-152722)) (w:=124377) p6211x2_3 p6211x3_5
private theorem p6211x0_5 : Sum (page 6211) 0 160 469 := join (a:=0) (n:=64) (m:=96) (z:=28814) (w:=(-28345)) p6211x0_2 p6211x2_5
private theorem p6211x5_6 : Sum (page 6211) 160 32 5253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6211x6_7 : Sum (page 6211) 192 32 (-70612) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6211x5_7 : Sum (page 6211) 160 64 (-65359) := join (a:=160) (n:=32) (m:=32) (z:=5253) (w:=(-70612)) p6211x5_6 p6211x6_7
private theorem p6211x7_8 : Sum (page 6211) 224 32 77801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6211x8_9 : Sum (page 6211) 256 32 63149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6211x9_10 : Sum (page 6211) 288 10 17112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6211x8_10 : Sum (page 6211) 256 42 80261 := join (a:=256) (n:=32) (m:=10) (z:=63149) (w:=17112) p6211x8_9 p6211x9_10
private theorem p6211x7_10 : Sum (page 6211) 224 74 158062 := join (a:=224) (n:=32) (m:=42) (z:=77801) (w:=80261) p6211x7_8 p6211x8_10
private theorem p6211x5_10 : Sum (page 6211) 160 138 92703 := join (a:=160) (n:=64) (m:=74) (z:=(-65359)) (w:=158062) p6211x5_7 p6211x7_10
private theorem p6211x0_10 : Sum (page 6211) 0 298 93172 := join (a:=0) (n:=160) (m:=138) (z:=469) (w:=92703) p6211x0_5 p6211x5_10
private theorem r6211 : Mixed 6211 6212 := rect_one (certify (K:=527) (blocks:=298) (s:=(-3581)) (t:=93172) (by decide +kernel) s6211x0_3 p6211x0_10 (by decide +kernel))
private theorem g6211 : Mixed 6212 6217 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s6217x0_1 : Sum (candidate 6217) 1 192 (-2115) := checked (by decide +kernel)
private theorem s6217x1_2 : Sum (candidate 6217) 193 192 2719 := checked (by decide +kernel)
private theorem s6217x2_3 : Sum (candidate 6217) 385 143 (-4303) := checked (by decide +kernel)
private theorem s6217x1_3 : Sum (candidate 6217) 193 335 (-1584) := join (a:=193) (n:=192) (m:=143) (z:=2719) (w:=(-4303)) s6217x1_2 s6217x2_3
private theorem s6217x0_3 : Sum (candidate 6217) 1 527 (-3699) := join (a:=1) (n:=192) (m:=335) (z:=(-2115)) (w:=(-1584)) s6217x0_1 s6217x1_3
private theorem p6217x0_1 : Sum (page 6217) 0 32 148187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6217x1_2 : Sum (page 6217) 32 32 (-119388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6217x0_2 : Sum (page 6217) 0 64 28799 := join (a:=0) (n:=32) (m:=32) (z:=148187) (w:=(-119388)) p6217x0_1 p6217x1_2
private theorem p6217x2_3 : Sum (page 6217) 64 32 (-152528) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6217x3_4 : Sum (page 6217) 96 32 108222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6217x4_5 : Sum (page 6217) 128 32 16085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6217x3_5 : Sum (page 6217) 96 64 124307 := join (a:=96) (n:=32) (m:=32) (z:=108222) (w:=16085) p6217x3_4 p6217x4_5
private theorem p6217x2_5 : Sum (page 6217) 64 96 (-28221) := join (a:=64) (n:=32) (m:=64) (z:=(-152528)) (w:=124307) p6217x2_3 p6217x3_5
private theorem p6217x0_5 : Sum (page 6217) 0 160 578 := join (a:=0) (n:=64) (m:=96) (z:=28799) (w:=(-28221)) p6217x0_2 p6217x2_5
private theorem p6217x5_6 : Sum (page 6217) 160 32 5217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6217x6_7 : Sum (page 6217) 192 32 (-70432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6217x5_7 : Sum (page 6217) 160 64 (-65215) := join (a:=160) (n:=32) (m:=32) (z:=5217) (w:=(-70432)) p6217x5_6 p6217x6_7
private theorem p6217x7_8 : Sum (page 6217) 224 32 77771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6217x8_9 : Sum (page 6217) 256 32 63017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6217x9_10 : Sum (page 6217) 288 10 17139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6217x8_10 : Sum (page 6217) 256 42 80156 := join (a:=256) (n:=32) (m:=10) (z:=63017) (w:=17139) p6217x8_9 p6217x9_10
private theorem p6217x7_10 : Sum (page 6217) 224 74 157927 := join (a:=224) (n:=32) (m:=42) (z:=77771) (w:=80156) p6217x7_8 p6217x8_10
private theorem p6217x5_10 : Sum (page 6217) 160 138 92712 := join (a:=160) (n:=64) (m:=74) (z:=(-65215)) (w:=157927) p6217x5_7 p6217x7_10
private theorem p6217x0_10 : Sum (page 6217) 0 298 93290 := join (a:=0) (n:=160) (m:=138) (z:=578) (w:=92712) p6217x0_5 p6217x5_10
private theorem r6217 : Mixed 6217 6218 := rect_one (certify (K:=527) (blocks:=298) (s:=(-3699)) (t:=93290) (by decide +kernel) s6217x0_3 p6217x0_10 (by decide +kernel))
private theorem g6217 : Mixed 6218 6221 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s6221x0_1 : Sum (candidate 6221) 1 192 (-2178) := checked (by decide +kernel)
private theorem s6221x1_2 : Sum (candidate 6221) 193 192 2955 := checked (by decide +kernel)
private theorem s6221x2_3 : Sum (candidate 6221) 385 142 (-4459) := checked (by decide +kernel)
private theorem s6221x1_3 : Sum (candidate 6221) 193 334 (-1504) := join (a:=193) (n:=192) (m:=142) (z:=2955) (w:=(-4459)) s6221x1_2 s6221x2_3
private theorem s6221x0_3 : Sum (candidate 6221) 1 526 (-3682) := join (a:=1) (n:=192) (m:=334) (z:=(-2178)) (w:=(-1504)) s6221x0_1 s6221x1_3
private theorem p6221x0_1 : Sum (page 6221) 0 32 148071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6221x1_2 : Sum (page 6221) 32 32 (-119390) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6221x0_2 : Sum (page 6221) 0 64 28681 := join (a:=0) (n:=32) (m:=32) (z:=148071) (w:=(-119390)) p6221x0_1 p6221x1_2
private theorem p6221x2_3 : Sum (page 6221) 64 32 (-152353) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6221x3_4 : Sum (page 6221) 96 32 108208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6221x4_5 : Sum (page 6221) 128 32 16020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6221x3_5 : Sum (page 6221) 96 64 124228 := join (a:=96) (n:=32) (m:=32) (z:=108208) (w:=16020) p6221x3_4 p6221x4_5
private theorem p6221x2_5 : Sum (page 6221) 64 96 (-28125) := join (a:=64) (n:=32) (m:=64) (z:=(-152353)) (w:=124228) p6221x2_3 p6221x3_5
private theorem p6221x0_5 : Sum (page 6221) 0 160 556 := join (a:=0) (n:=64) (m:=96) (z:=28681) (w:=(-28125)) p6221x0_2 p6221x2_5
private theorem p6221x5_6 : Sum (page 6221) 160 32 5145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6221x6_7 : Sum (page 6221) 192 32 (-70382) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6221x5_7 : Sum (page 6221) 160 64 (-65237) := join (a:=160) (n:=32) (m:=32) (z:=5145) (w:=(-70382)) p6221x5_6 p6221x6_7
private theorem p6221x7_8 : Sum (page 6221) 224 32 77651 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6221x8_9 : Sum (page 6221) 256 32 63024 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6221x9_10 : Sum (page 6221) 288 10 17109 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6221x8_10 : Sum (page 6221) 256 42 80133 := join (a:=256) (n:=32) (m:=10) (z:=63024) (w:=17109) p6221x8_9 p6221x9_10
private theorem p6221x7_10 : Sum (page 6221) 224 74 157784 := join (a:=224) (n:=32) (m:=42) (z:=77651) (w:=80133) p6221x7_8 p6221x8_10
private theorem p6221x5_10 : Sum (page 6221) 160 138 92547 := join (a:=160) (n:=64) (m:=74) (z:=(-65237)) (w:=157784) p6221x5_7 p6221x7_10
private theorem p6221x0_10 : Sum (page 6221) 0 298 93103 := join (a:=0) (n:=160) (m:=138) (z:=556) (w:=92547) p6221x0_5 p6221x5_10
private theorem r6221 : Mixed 6221 6222 := rect_one (certify (K:=526) (blocks:=298) (s:=(-3682)) (t:=93103) (by decide +kernel) s6221x0_3 p6221x0_10 (by decide +kernel))
private theorem g6221 : Mixed 6222 6229 := from_sparse (skip_interval (n:=7) (w:=0x101a02018406202) (by decide +kernel))
private theorem s6229x0_1 : Sum (candidate 6229) 1 192 (-1575) := checked (by decide +kernel)
private theorem s6229x1_2 : Sum (candidate 6229) 193 192 2491 := checked (by decide +kernel)
private theorem s6229x2_3 : Sum (candidate 6229) 385 143 (-4268) := checked (by decide +kernel)
private theorem s6229x1_3 : Sum (candidate 6229) 193 335 (-1777) := join (a:=193) (n:=192) (m:=143) (z:=2491) (w:=(-4268)) s6229x1_2 s6229x2_3
private theorem s6229x0_3 : Sum (candidate 6229) 1 527 (-3352) := join (a:=1) (n:=192) (m:=335) (z:=(-1575)) (w:=(-1777)) s6229x0_1 s6229x1_3
private theorem p6229x0_1 : Sum (page 6229) 0 32 147902 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6229x1_2 : Sum (page 6229) 32 32 (-119195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6229x0_2 : Sum (page 6229) 0 64 28707 := join (a:=0) (n:=32) (m:=32) (z:=147902) (w:=(-119195)) p6229x0_1 p6229x1_2
private theorem p6229x2_3 : Sum (page 6229) 64 32 (-152287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6229x3_4 : Sum (page 6229) 96 32 108005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6229x4_5 : Sum (page 6229) 128 32 16064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6229x3_5 : Sum (page 6229) 96 64 124069 := join (a:=96) (n:=32) (m:=32) (z:=108005) (w:=16064) p6229x3_4 p6229x4_5
private theorem p6229x2_5 : Sum (page 6229) 64 96 (-28218) := join (a:=64) (n:=32) (m:=64) (z:=(-152287)) (w:=124069) p6229x2_3 p6229x3_5
private theorem p6229x0_5 : Sum (page 6229) 0 160 489 := join (a:=0) (n:=64) (m:=96) (z:=28707) (w:=(-28218)) p6229x0_2 p6229x2_5
private theorem p6229x5_6 : Sum (page 6229) 160 32 5180 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6229x6_7 : Sum (page 6229) 192 32 (-70360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6229x5_7 : Sum (page 6229) 160 64 (-65180) := join (a:=160) (n:=32) (m:=32) (z:=5180) (w:=(-70360)) p6229x5_6 p6229x6_7
private theorem p6229x7_8 : Sum (page 6229) 224 32 77574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6229x8_9 : Sum (page 6229) 256 32 62964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6229x9_10 : Sum (page 6229) 288 9 13407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6229x8_10 : Sum (page 6229) 256 41 76371 := join (a:=256) (n:=32) (m:=9) (z:=62964) (w:=13407) p6229x8_9 p6229x9_10
private theorem p6229x7_10 : Sum (page 6229) 224 73 153945 := join (a:=224) (n:=32) (m:=41) (z:=77574) (w:=76371) p6229x7_8 p6229x8_10
private theorem p6229x5_10 : Sum (page 6229) 160 137 88765 := join (a:=160) (n:=64) (m:=73) (z:=(-65180)) (w:=153945) p6229x5_7 p6229x7_10
private theorem p6229x0_10 : Sum (page 6229) 0 297 89254 := join (a:=0) (n:=160) (m:=137) (z:=489) (w:=88765) p6229x0_5 p6229x5_10
private theorem r6229 : Mixed 6229 6230 := rect_one (certify (K:=527) (blocks:=297) (s:=(-3352)) (t:=89254) (by decide +kernel) s6229x0_3 p6229x0_10 (by decide +kernel))
private theorem g6229 : Mixed 6230 6241 := from_sparse (skip_interval (n:=11) (w:=0x802202268100a020b8200602) (by decide +kernel))
private theorem s6241x0_1 : Sum (candidate 6241) 1 192 (-2088) := checked (by decide +kernel)
private theorem s6241x1_2 : Sum (candidate 6241) 193 192 2917 := checked (by decide +kernel)
private theorem s6241x2_3 : Sum (candidate 6241) 385 142 (-4374) := checked (by decide +kernel)
private theorem s6241x1_3 : Sum (candidate 6241) 193 334 (-1457) := join (a:=193) (n:=192) (m:=142) (z:=2917) (w:=(-4374)) s6241x1_2 s6241x2_3
private theorem s6241x0_3 : Sum (candidate 6241) 1 526 (-3545) := join (a:=1) (n:=192) (m:=334) (z:=(-2088)) (w:=(-1457)) s6241x0_1 s6241x1_3
private theorem p6241x0_1 : Sum (page 6241) 0 32 147588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6241x1_2 : Sum (page 6241) 32 32 (-118932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6241x0_2 : Sum (page 6241) 0 64 28656 := join (a:=0) (n:=32) (m:=32) (z:=147588) (w:=(-118932)) p6241x0_1 p6241x1_2
private theorem p6241x2_3 : Sum (page 6241) 64 32 (-151967) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6241x3_4 : Sum (page 6241) 96 32 107760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6241x4_5 : Sum (page 6241) 128 32 16041 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6241x3_5 : Sum (page 6241) 96 64 123801 := join (a:=96) (n:=32) (m:=32) (z:=107760) (w:=16041) p6241x3_4 p6241x4_5
private theorem p6241x2_5 : Sum (page 6241) 64 96 (-28166) := join (a:=64) (n:=32) (m:=64) (z:=(-151967)) (w:=123801) p6241x2_3 p6241x3_5
private theorem p6241x0_5 : Sum (page 6241) 0 160 490 := join (a:=0) (n:=64) (m:=96) (z:=28656) (w:=(-28166)) p6241x0_2 p6241x2_5
private theorem p6241x5_6 : Sum (page 6241) 160 32 5235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6241x6_7 : Sum (page 6241) 192 32 (-70139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6241x5_7 : Sum (page 6241) 160 64 (-64904) := join (a:=160) (n:=32) (m:=32) (z:=5235) (w:=(-70139)) p6241x5_6 p6241x6_7
private theorem p6241x7_8 : Sum (page 6241) 224 32 77482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6241x8_9 : Sum (page 6241) 256 32 62845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6241x9_10 : Sum (page 6241) 288 9 13371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6241x8_10 : Sum (page 6241) 256 41 76216 := join (a:=256) (n:=32) (m:=9) (z:=62845) (w:=13371) p6241x8_9 p6241x9_10
private theorem p6241x7_10 : Sum (page 6241) 224 73 153698 := join (a:=224) (n:=32) (m:=41) (z:=77482) (w:=76216) p6241x7_8 p6241x8_10
private theorem p6241x5_10 : Sum (page 6241) 160 137 88794 := join (a:=160) (n:=64) (m:=73) (z:=(-64904)) (w:=153698) p6241x5_7 p6241x7_10
private theorem p6241x0_10 : Sum (page 6241) 0 297 89284 := join (a:=0) (n:=160) (m:=137) (z:=490) (w:=88794) p6241x0_5 p6241x5_10
private theorem r6241 : Mixed 6241 6242 := rect_one (certify (K:=526) (blocks:=297) (s:=(-3545)) (t:=89284) (by decide +kernel) s6241x0_3 p6241x0_10 (by decide +kernel))
private theorem g6241 : Mixed 6242 6247 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s6247x0_1 : Sum (candidate 6247) 1 192 (-2103) := checked (by decide +kernel)
private theorem s6247x1_2 : Sum (candidate 6247) 193 192 3128 := checked (by decide +kernel)
private theorem s6247x2_3 : Sum (candidate 6247) 385 142 (-4339) := checked (by decide +kernel)
private theorem s6247x1_3 : Sum (candidate 6247) 193 334 (-1211) := join (a:=193) (n:=192) (m:=142) (z:=3128) (w:=(-4339)) s6247x1_2 s6247x2_3
private theorem s6247x0_3 : Sum (candidate 6247) 1 526 (-3314) := join (a:=1) (n:=192) (m:=334) (z:=(-2103)) (w:=(-1211)) s6247x0_1 s6247x1_3
private theorem p6247x0_1 : Sum (page 6247) 0 32 147438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6247x1_2 : Sum (page 6247) 32 32 (-118828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6247x0_2 : Sum (page 6247) 0 64 28610 := join (a:=0) (n:=32) (m:=32) (z:=147438) (w:=(-118828)) p6247x0_1 p6247x1_2
private theorem p6247x2_3 : Sum (page 6247) 64 32 (-151799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6247x3_4 : Sum (page 6247) 96 32 107638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6247x4_5 : Sum (page 6247) 128 32 16037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6247x3_5 : Sum (page 6247) 96 64 123675 := join (a:=96) (n:=32) (m:=32) (z:=107638) (w:=16037) p6247x3_4 p6247x4_5
private theorem p6247x2_5 : Sum (page 6247) 64 96 (-28124) := join (a:=64) (n:=32) (m:=64) (z:=(-151799)) (w:=123675) p6247x2_3 p6247x3_5
private theorem p6247x0_5 : Sum (page 6247) 0 160 486 := join (a:=0) (n:=64) (m:=96) (z:=28610) (w:=(-28124)) p6247x0_2 p6247x2_5
private theorem p6247x5_6 : Sum (page 6247) 160 32 5193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6247x6_7 : Sum (page 6247) 192 32 (-70041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6247x5_7 : Sum (page 6247) 160 64 (-64848) := join (a:=160) (n:=32) (m:=32) (z:=5193) (w:=(-70041)) p6247x5_6 p6247x6_7
private theorem p6247x7_8 : Sum (page 6247) 224 32 77354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6247x8_9 : Sum (page 6247) 256 32 62722 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6247x9_10 : Sum (page 6247) 288 9 13339 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6247x8_10 : Sum (page 6247) 256 41 76061 := join (a:=256) (n:=32) (m:=9) (z:=62722) (w:=13339) p6247x8_9 p6247x9_10
private theorem p6247x7_10 : Sum (page 6247) 224 73 153415 := join (a:=224) (n:=32) (m:=41) (z:=77354) (w:=76061) p6247x7_8 p6247x8_10
private theorem p6247x5_10 : Sum (page 6247) 160 137 88567 := join (a:=160) (n:=64) (m:=73) (z:=(-64848)) (w:=153415) p6247x5_7 p6247x7_10
private theorem p6247x0_10 : Sum (page 6247) 0 297 89053 := join (a:=0) (n:=160) (m:=137) (z:=486) (w:=88567) p6247x0_5 p6247x5_10
private theorem r6247 : Mixed 6247 6248 := rect_one (certify (K:=526) (blocks:=297) (s:=(-3314)) (t:=89053) (by decide +kernel) s6247x0_3 p6247x0_10 (by decide +kernel))
private theorem g6247 : Mixed 6248 6257 := from_sparse (skip_interval (n:=9) (w:=0x10048084a04038080608) (by decide +kernel))
private theorem s6257x0_1 : Sum (candidate 6257) 1 192 (-1927) := checked (by decide +kernel)
private theorem s6257x1_2 : Sum (candidate 6257) 193 192 2984 := checked (by decide +kernel)
private theorem s6257x2_3 : Sum (candidate 6257) 385 141 (-4457) := checked (by decide +kernel)
private theorem s6257x1_3 : Sum (candidate 6257) 193 333 (-1473) := join (a:=193) (n:=192) (m:=141) (z:=2984) (w:=(-4457)) s6257x1_2 s6257x2_3
private theorem s6257x0_3 : Sum (candidate 6257) 1 525 (-3400) := join (a:=1) (n:=192) (m:=333) (z:=(-1927)) (w:=(-1473)) s6257x0_1 s6257x1_3
private theorem p6257x0_1 : Sum (page 6257) 0 32 147237 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6257x1_2 : Sum (page 6257) 32 32 (-118672) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6257x0_2 : Sum (page 6257) 0 64 28565 := join (a:=0) (n:=32) (m:=32) (z:=147237) (w:=(-118672)) p6257x0_1 p6257x1_2
private theorem p6257x2_3 : Sum (page 6257) 64 32 (-151522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6257x3_4 : Sum (page 6257) 96 32 107446 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6257x4_5 : Sum (page 6257) 128 32 15993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6257x3_5 : Sum (page 6257) 96 64 123439 := join (a:=96) (n:=32) (m:=32) (z:=107446) (w:=15993) p6257x3_4 p6257x4_5
private theorem p6257x2_5 : Sum (page 6257) 64 96 (-28083) := join (a:=64) (n:=32) (m:=64) (z:=(-151522)) (w:=123439) p6257x2_3 p6257x3_5
private theorem p6257x0_5 : Sum (page 6257) 0 160 482 := join (a:=0) (n:=64) (m:=96) (z:=28565) (w:=(-28083)) p6257x0_2 p6257x2_5
private theorem p6257x5_6 : Sum (page 6257) 160 32 5173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6257x6_7 : Sum (page 6257) 192 32 (-69941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6257x5_7 : Sum (page 6257) 160 64 (-64768) := join (a:=160) (n:=32) (m:=32) (z:=5173) (w:=(-69941)) p6257x5_6 p6257x6_7
private theorem p6257x7_8 : Sum (page 6257) 224 32 77263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6257x8_9 : Sum (page 6257) 256 32 62680 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6257x9_10 : Sum (page 6257) 288 9 13319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6257x8_10 : Sum (page 6257) 256 41 75999 := join (a:=256) (n:=32) (m:=9) (z:=62680) (w:=13319) p6257x8_9 p6257x9_10
private theorem p6257x7_10 : Sum (page 6257) 224 73 153262 := join (a:=224) (n:=32) (m:=41) (z:=77263) (w:=75999) p6257x7_8 p6257x8_10
private theorem p6257x5_10 : Sum (page 6257) 160 137 88494 := join (a:=160) (n:=64) (m:=73) (z:=(-64768)) (w:=153262) p6257x5_7 p6257x7_10
private theorem p6257x0_10 : Sum (page 6257) 0 297 88976 := join (a:=0) (n:=160) (m:=137) (z:=482) (w:=88494) p6257x0_5 p6257x5_10
private theorem r6257 : Mixed 6257 6258 := rect_one (certify (K:=525) (blocks:=297) (s:=(-3400)) (t:=88976) (by decide +kernel) s6257x0_3 p6257x0_10 (by decide +kernel))
private theorem g6257 : Mixed 6258 6263 := from_sparse (skip_interval (n:=5) (w:=0x2018101602) (by decide +kernel))
private theorem s6263x0_1 : Sum (candidate 6263) 1 192 (-1866) := checked (by decide +kernel)
private theorem s6263x1_2 : Sum (candidate 6263) 193 192 2863 := checked (by decide +kernel)
private theorem s6263x2_3 : Sum (candidate 6263) 385 141 (-4337) := checked (by decide +kernel)
private theorem s6263x1_3 : Sum (candidate 6263) 193 333 (-1474) := join (a:=193) (n:=192) (m:=141) (z:=2863) (w:=(-4337)) s6263x1_2 s6263x2_3
private theorem s6263x0_3 : Sum (candidate 6263) 1 525 (-3340) := join (a:=1) (n:=192) (m:=333) (z:=(-1866)) (w:=(-1474)) s6263x0_1 s6263x1_3
private theorem p6263x0_1 : Sum (page 6263) 0 32 147056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6263x1_2 : Sum (page 6263) 32 32 (-118540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6263x0_2 : Sum (page 6263) 0 64 28516 := join (a:=0) (n:=32) (m:=32) (z:=147056) (w:=(-118540)) p6263x0_1 p6263x1_2
private theorem p6263x2_3 : Sum (page 6263) 64 32 (-151373) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6263x3_4 : Sum (page 6263) 96 32 107478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6263x4_5 : Sum (page 6263) 128 32 15956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6263x3_5 : Sum (page 6263) 96 64 123434 := join (a:=96) (n:=32) (m:=32) (z:=107478) (w:=15956) p6263x3_4 p6263x4_5
private theorem p6263x2_5 : Sum (page 6263) 64 96 (-27939) := join (a:=64) (n:=32) (m:=64) (z:=(-151373)) (w:=123434) p6263x2_3 p6263x3_5
private theorem p6263x0_5 : Sum (page 6263) 0 160 577 := join (a:=0) (n:=64) (m:=96) (z:=28516) (w:=(-27939)) p6263x0_2 p6263x2_5
private theorem p6263x5_6 : Sum (page 6263) 160 32 5214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6263x6_7 : Sum (page 6263) 192 32 (-70004) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6263x5_7 : Sum (page 6263) 160 64 (-64790) := join (a:=160) (n:=32) (m:=32) (z:=5214) (w:=(-70004)) p6263x5_6 p6263x6_7
private theorem p6263x7_8 : Sum (page 6263) 224 32 77166 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6263x8_9 : Sum (page 6263) 256 32 62627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6263x9_10 : Sum (page 6263) 288 9 13336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6263x8_10 : Sum (page 6263) 256 41 75963 := join (a:=256) (n:=32) (m:=9) (z:=62627) (w:=13336) p6263x8_9 p6263x9_10
private theorem p6263x7_10 : Sum (page 6263) 224 73 153129 := join (a:=224) (n:=32) (m:=41) (z:=77166) (w:=75963) p6263x7_8 p6263x8_10
private theorem p6263x5_10 : Sum (page 6263) 160 137 88339 := join (a:=160) (n:=64) (m:=73) (z:=(-64790)) (w:=153129) p6263x5_7 p6263x7_10
private theorem p6263x0_10 : Sum (page 6263) 0 297 88916 := join (a:=0) (n:=160) (m:=137) (z:=577) (w:=88339) p6263x0_5 p6263x5_10
private theorem r6263 : Mixed 6263 6264 := rect_one (certify (K:=525) (blocks:=297) (s:=(-3340)) (t:=88916) (by decide +kernel) s6263x0_3 p6263x0_10 (by decide +kernel))
private theorem g6263 : Mixed 6264 6269 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s6269x0_1 : Sum (candidate 6269) 1 192 (-2003) := checked (by decide +kernel)
private theorem s6269x1_2 : Sum (candidate 6269) 193 192 3372 := checked (by decide +kernel)
private theorem s6269x2_3 : Sum (candidate 6269) 385 142 (-4192) := checked (by decide +kernel)
private theorem s6269x1_3 : Sum (candidate 6269) 193 334 (-820) := join (a:=193) (n:=192) (m:=142) (z:=3372) (w:=(-4192)) s6269x1_2 s6269x2_3
private theorem s6269x0_3 : Sum (candidate 6269) 1 526 (-2823) := join (a:=1) (n:=192) (m:=334) (z:=(-2003)) (w:=(-820)) s6269x0_1 s6269x1_3
private theorem p6269x0_1 : Sum (page 6269) 0 32 146917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6269x1_2 : Sum (page 6269) 32 32 (-118379) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6269x0_2 : Sum (page 6269) 0 64 28538 := join (a:=0) (n:=32) (m:=32) (z:=146917) (w:=(-118379)) p6269x0_1 p6269x1_2
private theorem p6269x2_3 : Sum (page 6269) 64 32 (-151323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6269x3_4 : Sum (page 6269) 96 32 107222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6269x4_5 : Sum (page 6269) 128 32 15922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6269x3_5 : Sum (page 6269) 96 64 123144 := join (a:=96) (n:=32) (m:=32) (z:=107222) (w:=15922) p6269x3_4 p6269x4_5
private theorem p6269x2_5 : Sum (page 6269) 64 96 (-28179) := join (a:=64) (n:=32) (m:=64) (z:=(-151323)) (w:=123144) p6269x2_3 p6269x3_5
private theorem p6269x0_5 : Sum (page 6269) 0 160 359 := join (a:=0) (n:=64) (m:=96) (z:=28538) (w:=(-28179)) p6269x0_2 p6269x2_5
private theorem p6269x5_6 : Sum (page 6269) 160 32 5163 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6269x6_7 : Sum (page 6269) 192 32 (-69911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6269x5_7 : Sum (page 6269) 160 64 (-64748) := join (a:=160) (n:=32) (m:=32) (z:=5163) (w:=(-69911)) p6269x5_6 p6269x6_7
private theorem p6269x7_8 : Sum (page 6269) 224 32 77173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6269x8_9 : Sum (page 6269) 256 32 62485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6269x9_10 : Sum (page 6269) 288 8 12767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6269x8_10 : Sum (page 6269) 256 40 75252 := join (a:=256) (n:=32) (m:=8) (z:=62485) (w:=12767) p6269x8_9 p6269x9_10
private theorem p6269x7_10 : Sum (page 6269) 224 72 152425 := join (a:=224) (n:=32) (m:=40) (z:=77173) (w:=75252) p6269x7_8 p6269x8_10
private theorem p6269x5_10 : Sum (page 6269) 160 136 87677 := join (a:=160) (n:=64) (m:=72) (z:=(-64748)) (w:=152425) p6269x5_7 p6269x7_10
private theorem p6269x0_10 : Sum (page 6269) 0 296 88036 := join (a:=0) (n:=160) (m:=136) (z:=359) (w:=87677) p6269x0_5 p6269x5_10
private theorem r6269 : Mixed 6269 6270 := rect_one (certify (K:=526) (blocks:=296) (s:=(-2823)) (t:=88036) (by decide +kernel) s6269x0_3 p6269x0_10 (by decide +kernel))
private theorem g6269 : Mixed 6270 6271 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s6271x0_1 : Sum (candidate 6271) 1 192 (-2072) := checked (by decide +kernel)
private theorem s6271x1_2 : Sum (candidate 6271) 193 192 3336 := checked (by decide +kernel)
private theorem s6271x2_3 : Sum (candidate 6271) 385 142 (-4207) := checked (by decide +kernel)
private theorem s6271x1_3 : Sum (candidate 6271) 193 334 (-871) := join (a:=193) (n:=192) (m:=142) (z:=3336) (w:=(-4207)) s6271x1_2 s6271x2_3
private theorem s6271x0_3 : Sum (candidate 6271) 1 526 (-2943) := join (a:=1) (n:=192) (m:=334) (z:=(-2072)) (w:=(-871)) s6271x0_1 s6271x1_3
private theorem p6271x0_1 : Sum (page 6271) 0 32 146867 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6271x1_2 : Sum (page 6271) 32 32 (-118372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6271x0_2 : Sum (page 6271) 0 64 28495 := join (a:=0) (n:=32) (m:=32) (z:=146867) (w:=(-118372)) p6271x0_1 p6271x1_2
private theorem p6271x2_3 : Sum (page 6271) 64 32 (-151174) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6271x3_4 : Sum (page 6271) 96 32 107312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6271x4_5 : Sum (page 6271) 128 32 15873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6271x3_5 : Sum (page 6271) 96 64 123185 := join (a:=96) (n:=32) (m:=32) (z:=107312) (w:=15873) p6271x3_4 p6271x4_5
private theorem p6271x2_5 : Sum (page 6271) 64 96 (-27989) := join (a:=64) (n:=32) (m:=64) (z:=(-151174)) (w:=123185) p6271x2_3 p6271x3_5
private theorem p6271x0_5 : Sum (page 6271) 0 160 506 := join (a:=0) (n:=64) (m:=96) (z:=28495) (w:=(-27989)) p6271x0_2 p6271x2_5
private theorem p6271x5_6 : Sum (page 6271) 160 32 5175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6271x6_7 : Sum (page 6271) 192 32 (-69925) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6271x5_7 : Sum (page 6271) 160 64 (-64750) := join (a:=160) (n:=32) (m:=32) (z:=5175) (w:=(-69925)) p6271x5_6 p6271x6_7
private theorem p6271x7_8 : Sum (page 6271) 224 32 77077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6271x8_9 : Sum (page 6271) 256 32 62559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6271x9_10 : Sum (page 6271) 288 8 12764 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6271x8_10 : Sum (page 6271) 256 40 75323 := join (a:=256) (n:=32) (m:=8) (z:=62559) (w:=12764) p6271x8_9 p6271x9_10
private theorem p6271x7_10 : Sum (page 6271) 224 72 152400 := join (a:=224) (n:=32) (m:=40) (z:=77077) (w:=75323) p6271x7_8 p6271x8_10
private theorem p6271x5_10 : Sum (page 6271) 160 136 87650 := join (a:=160) (n:=64) (m:=72) (z:=(-64750)) (w:=152400) p6271x5_7 p6271x7_10
private theorem p6271x0_10 : Sum (page 6271) 0 296 88156 := join (a:=0) (n:=160) (m:=136) (z:=506) (w:=87650) p6271x0_5 p6271x5_10
private theorem r6271 : Mixed 6271 6272 := rect_one (certify (K:=526) (blocks:=296) (s:=(-2943)) (t:=88156) (by decide +kernel) s6271x0_3 p6271x0_10 (by decide +kernel))
private theorem g6271 : Mixed 6272 6277 := from_sparse (skip_interval (n:=5) (w:=0x40c8081231) (by decide +kernel))
private theorem s6277x0_1 : Sum (candidate 6277) 1 192 (-2044) := checked (by decide +kernel)
private theorem s6277x1_2 : Sum (candidate 6277) 193 192 3205 := checked (by decide +kernel)
private theorem s6277x2_3 : Sum (candidate 6277) 385 141 (-4280) := checked (by decide +kernel)
private theorem s6277x1_3 : Sum (candidate 6277) 193 333 (-1075) := join (a:=193) (n:=192) (m:=141) (z:=3205) (w:=(-4280)) s6277x1_2 s6277x2_3
private theorem s6277x0_3 : Sum (candidate 6277) 1 525 (-3119) := join (a:=1) (n:=192) (m:=333) (z:=(-2044)) (w:=(-1075)) s6277x0_1 s6277x1_3
private theorem p6277x0_1 : Sum (page 6277) 0 32 146756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6277x1_2 : Sum (page 6277) 32 32 (-118220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6277x0_2 : Sum (page 6277) 0 64 28536 := join (a:=0) (n:=32) (m:=32) (z:=146756) (w:=(-118220)) p6277x0_1 p6277x1_2
private theorem p6277x2_3 : Sum (page 6277) 64 32 (-151110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6277x3_4 : Sum (page 6277) 96 32 107158 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6277x4_5 : Sum (page 6277) 128 32 15877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6277x3_5 : Sum (page 6277) 96 64 123035 := join (a:=96) (n:=32) (m:=32) (z:=107158) (w:=15877) p6277x3_4 p6277x4_5
private theorem p6277x2_5 : Sum (page 6277) 64 96 (-28075) := join (a:=64) (n:=32) (m:=64) (z:=(-151110)) (w:=123035) p6277x2_3 p6277x3_5
private theorem p6277x0_5 : Sum (page 6277) 0 160 461 := join (a:=0) (n:=64) (m:=96) (z:=28536) (w:=(-28075)) p6277x0_2 p6277x2_5
private theorem p6277x5_6 : Sum (page 6277) 160 32 5169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6277x6_7 : Sum (page 6277) 192 32 (-69785) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6277x5_7 : Sum (page 6277) 160 64 (-64616) := join (a:=160) (n:=32) (m:=32) (z:=5169) (w:=(-69785)) p6277x5_6 p6277x6_7
private theorem p6277x7_8 : Sum (page 6277) 224 32 77015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6277x8_9 : Sum (page 6277) 256 32 62549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6277x9_10 : Sum (page 6277) 288 8 12761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6277x8_10 : Sum (page 6277) 256 40 75310 := join (a:=256) (n:=32) (m:=8) (z:=62549) (w:=12761) p6277x8_9 p6277x9_10
private theorem p6277x7_10 : Sum (page 6277) 224 72 152325 := join (a:=224) (n:=32) (m:=40) (z:=77015) (w:=75310) p6277x7_8 p6277x8_10
private theorem p6277x5_10 : Sum (page 6277) 160 136 87709 := join (a:=160) (n:=64) (m:=72) (z:=(-64616)) (w:=152325) p6277x5_7 p6277x7_10
private theorem p6277x0_10 : Sum (page 6277) 0 296 88170 := join (a:=0) (n:=160) (m:=136) (z:=461) (w:=87709) p6277x0_5 p6277x5_10
private theorem r6277 : Mixed 6277 6278 := rect_one (certify (K:=525) (blocks:=296) (s:=(-3119)) (t:=88170) (by decide +kernel) s6277x0_3 p6277x0_10 (by decide +kernel))
private theorem g6277 : Mixed 6278 6287 := from_sparse (skip_interval (n:=9) (w:=0x2018107a02058200602) (by decide +kernel))
private theorem s6287x0_1 : Sum (candidate 6287) 1 192 (-2328) := checked (by decide +kernel)
private theorem s6287x1_2 : Sum (candidate 6287) 193 192 3737 := checked (by decide +kernel)
private theorem s6287x2_3 : Sum (candidate 6287) 385 140 (-4467) := checked (by decide +kernel)
private theorem s6287x1_3 : Sum (candidate 6287) 193 332 (-730) := join (a:=193) (n:=192) (m:=140) (z:=3737) (w:=(-4467)) s6287x1_2 s6287x2_3
private theorem s6287x0_3 : Sum (candidate 6287) 1 524 (-3058) := join (a:=1) (n:=192) (m:=332) (z:=(-2328)) (w:=(-730)) s6287x0_1 s6287x1_3
private theorem p6287x0_1 : Sum (page 6287) 0 32 146505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6287x1_2 : Sum (page 6287) 32 32 (-118020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6287x0_2 : Sum (page 6287) 0 64 28485 := join (a:=0) (n:=32) (m:=32) (z:=146505) (w:=(-118020)) p6287x0_1 p6287x1_2
private theorem p6287x2_3 : Sum (page 6287) 64 32 (-150894) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6287x3_4 : Sum (page 6287) 96 32 107020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6287x4_5 : Sum (page 6287) 128 32 15879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6287x3_5 : Sum (page 6287) 96 64 122899 := join (a:=96) (n:=32) (m:=32) (z:=107020) (w:=15879) p6287x3_4 p6287x4_5
private theorem p6287x2_5 : Sum (page 6287) 64 96 (-27995) := join (a:=64) (n:=32) (m:=64) (z:=(-150894)) (w:=122899) p6287x2_3 p6287x3_5
private theorem p6287x0_5 : Sum (page 6287) 0 160 490 := join (a:=0) (n:=64) (m:=96) (z:=28485) (w:=(-27995)) p6287x0_2 p6287x2_5
private theorem p6287x5_6 : Sum (page 6287) 160 32 5161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6287x6_7 : Sum (page 6287) 192 32 (-69733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6287x5_7 : Sum (page 6287) 160 64 (-64572) := join (a:=160) (n:=32) (m:=32) (z:=5161) (w:=(-69733)) p6287x5_6 p6287x6_7
private theorem p6287x7_8 : Sum (page 6287) 224 32 76866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6287x8_9 : Sum (page 6287) 256 32 62420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6287x9_10 : Sum (page 6287) 288 8 12743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6287x8_10 : Sum (page 6287) 256 40 75163 := join (a:=256) (n:=32) (m:=8) (z:=62420) (w:=12743) p6287x8_9 p6287x9_10
private theorem p6287x7_10 : Sum (page 6287) 224 72 152029 := join (a:=224) (n:=32) (m:=40) (z:=76866) (w:=75163) p6287x7_8 p6287x8_10
private theorem p6287x5_10 : Sum (page 6287) 160 136 87457 := join (a:=160) (n:=64) (m:=72) (z:=(-64572)) (w:=152029) p6287x5_7 p6287x7_10
private theorem p6287x0_10 : Sum (page 6287) 0 296 87947 := join (a:=0) (n:=160) (m:=136) (z:=490) (w:=87457) p6287x0_5 p6287x5_10
private theorem r6287 : Mixed 6287 6288 := rect_one (certify (K:=524) (blocks:=296) (s:=(-3058)) (t:=87947) (by decide +kernel) s6287x0_3 p6287x0_10 (by decide +kernel))
private theorem g6287 : Mixed 6288 6299 := from_sparse (skip_interval (n:=11) (w:=0x80608028080e040d8082610) (by decide +kernel))
private theorem s6299x0_1 : Sum (candidate 6299) 1 192 (-2131) := checked (by decide +kernel)
private theorem s6299x1_2 : Sum (candidate 6299) 193 192 3460 := checked (by decide +kernel)
private theorem s6299x2_3 : Sum (candidate 6299) 385 139 (-4460) := checked (by decide +kernel)
private theorem s6299x1_3 : Sum (candidate 6299) 193 331 (-1000) := join (a:=193) (n:=192) (m:=139) (z:=3460) (w:=(-4460)) s6299x1_2 s6299x2_3
private theorem s6299x0_3 : Sum (candidate 6299) 1 523 (-3131) := join (a:=1) (n:=192) (m:=331) (z:=(-2131)) (w:=(-1000)) s6299x0_1 s6299x1_3
private theorem p6299x0_1 : Sum (page 6299) 0 32 146265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6299x1_2 : Sum (page 6299) 32 32 (-117855) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6299x0_2 : Sum (page 6299) 0 64 28410 := join (a:=0) (n:=32) (m:=32) (z:=146265) (w:=(-117855)) p6299x0_1 p6299x1_2
private theorem p6299x2_3 : Sum (page 6299) 64 32 (-150614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6299x3_4 : Sum (page 6299) 96 32 106820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6299x4_5 : Sum (page 6299) 128 32 15809 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6299x3_5 : Sum (page 6299) 96 64 122629 := join (a:=96) (n:=32) (m:=32) (z:=106820) (w:=15809) p6299x3_4 p6299x4_5
private theorem p6299x2_5 : Sum (page 6299) 64 96 (-27985) := join (a:=64) (n:=32) (m:=64) (z:=(-150614)) (w:=122629) p6299x2_3 p6299x3_5
private theorem p6299x0_5 : Sum (page 6299) 0 160 425 := join (a:=0) (n:=64) (m:=96) (z:=28410) (w:=(-27985)) p6299x0_2 p6299x2_5
private theorem p6299x5_6 : Sum (page 6299) 160 32 5128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6299x6_7 : Sum (page 6299) 192 32 (-69476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6299x5_7 : Sum (page 6299) 160 64 (-64348) := join (a:=160) (n:=32) (m:=32) (z:=5128) (w:=(-69476)) p6299x5_6 p6299x6_7
private theorem p6299x7_8 : Sum (page 6299) 224 32 76746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6299x8_9 : Sum (page 6299) 256 32 62321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6299x9_10 : Sum (page 6299) 288 8 12714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6299x8_10 : Sum (page 6299) 256 40 75035 := join (a:=256) (n:=32) (m:=8) (z:=62321) (w:=12714) p6299x8_9 p6299x9_10
private theorem p6299x7_10 : Sum (page 6299) 224 72 151781 := join (a:=224) (n:=32) (m:=40) (z:=76746) (w:=75035) p6299x7_8 p6299x8_10
private theorem p6299x5_10 : Sum (page 6299) 160 136 87433 := join (a:=160) (n:=64) (m:=72) (z:=(-64348)) (w:=151781) p6299x5_7 p6299x7_10
private theorem p6299x0_10 : Sum (page 6299) 0 296 87858 := join (a:=0) (n:=160) (m:=136) (z:=425) (w:=87433) p6299x0_5 p6299x5_10
private theorem r6299 : Mixed 6299 6300 := rect_one (certify (K:=523) (blocks:=296) (s:=(-3131)) (t:=87858) (by decide +kernel) s6299x0_3 p6299x0_10 (by decide +kernel))
private theorem g6299 : Mixed 6300 6301 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem h0_1 : Mixed 5869 5870 := r5869
private theorem h1_2 : Mixed 5870 5879 := g5869
private theorem h2_3 : Mixed 5879 5880 := r5879
private theorem h1_3 : Mixed 5870 5880 := mixed_join (b:=5879) h1_2 h2_3
private theorem h0_3 : Mixed 5869 5880 := mixed_join (b:=5870) h0_1 h1_3
private theorem h3_4 : Mixed 5880 5881 := g5879
private theorem h4_5 : Mixed 5881 5882 := r5881
private theorem h5_6 : Mixed 5882 5897 := g5881
private theorem h4_6 : Mixed 5881 5897 := mixed_join (b:=5882) h4_5 h5_6
private theorem h3_6 : Mixed 5880 5897 := mixed_join (b:=5881) h3_4 h4_6
private theorem h0_6 : Mixed 5869 5897 := mixed_join (b:=5880) h0_3 h3_6
private theorem h6_7 : Mixed 5897 5898 := r5897
private theorem h7_8 : Mixed 5898 5903 := g5897
private theorem h8_9 : Mixed 5903 5904 := r5903
private theorem h7_9 : Mixed 5898 5904 := mixed_join (b:=5903) h7_8 h8_9
private theorem h6_9 : Mixed 5897 5904 := mixed_join (b:=5898) h6_7 h7_9
private theorem h9_10 : Mixed 5904 5923 := g5903
private theorem h10_11 : Mixed 5923 5924 := r5923
private theorem h11_12 : Mixed 5924 5927 := g5923
private theorem h10_12 : Mixed 5923 5927 := mixed_join (b:=5924) h10_11 h11_12
private theorem h9_12 : Mixed 5904 5927 := mixed_join (b:=5923) h9_10 h10_12
private theorem h6_12 : Mixed 5897 5927 := mixed_join (b:=5904) h6_9 h9_12
private theorem h0_12 : Mixed 5869 5927 := mixed_join (b:=5897) h0_6 h6_12
private theorem h12_13 : Mixed 5927 5928 := r5927
private theorem h13_14 : Mixed 5928 5939 := g5927
private theorem h14_15 : Mixed 5939 5940 := r5939
private theorem h13_15 : Mixed 5928 5940 := mixed_join (b:=5939) h13_14 h14_15
private theorem h12_15 : Mixed 5927 5940 := mixed_join (b:=5928) h12_13 h13_15
private theorem h15_16 : Mixed 5940 5953 := g5939
private theorem h16_17 : Mixed 5953 5954 := r5953
private theorem h17_18 : Mixed 5954 5981 := g5953
private theorem h16_18 : Mixed 5953 5981 := mixed_join (b:=5954) h16_17 h17_18
private theorem h15_18 : Mixed 5940 5981 := mixed_join (b:=5953) h15_16 h16_18
private theorem h12_18 : Mixed 5927 5981 := mixed_join (b:=5940) h12_15 h15_18
private theorem h18_19 : Mixed 5981 5982 := r5981
private theorem h19_20 : Mixed 5982 5987 := g5981
private theorem h20_21 : Mixed 5987 5988 := r5987
private theorem h19_21 : Mixed 5982 5988 := mixed_join (b:=5987) h19_20 h20_21
private theorem h18_21 : Mixed 5981 5988 := mixed_join (b:=5982) h18_19 h19_21
private theorem h21_22 : Mixed 5988 6007 := g5987
private theorem h22_23 : Mixed 6007 6008 := r6007
private theorem h23_24 : Mixed 6008 6011 := g6007
private theorem h22_24 : Mixed 6007 6011 := mixed_join (b:=6008) h22_23 h23_24
private theorem h21_24 : Mixed 5988 6011 := mixed_join (b:=6007) h21_22 h22_24
private theorem h18_24 : Mixed 5981 6011 := mixed_join (b:=5988) h18_21 h21_24
private theorem h12_24 : Mixed 5927 6011 := mixed_join (b:=5981) h12_18 h18_24
private theorem h0_24 : Mixed 5869 6011 := mixed_join (b:=5927) h0_12 h12_24
private theorem h24_25 : Mixed 6011 6012 := r6011
private theorem h25_26 : Mixed 6012 6029 := g6011
private theorem h26_27 : Mixed 6029 6030 := r6029
private theorem h25_27 : Mixed 6012 6030 := mixed_join (b:=6029) h25_26 h26_27
private theorem h24_27 : Mixed 6011 6030 := mixed_join (b:=6012) h24_25 h25_27
private theorem h27_28 : Mixed 6030 6037 := g6029
private theorem h28_29 : Mixed 6037 6038 := r6037
private theorem h29_30 : Mixed 6038 6043 := g6037
private theorem h28_30 : Mixed 6037 6043 := mixed_join (b:=6038) h28_29 h29_30
private theorem h27_30 : Mixed 6030 6043 := mixed_join (b:=6037) h27_28 h28_30
private theorem h24_30 : Mixed 6011 6043 := mixed_join (b:=6030) h24_27 h27_30
private theorem h30_31 : Mixed 6043 6044 := r6043
private theorem h31_32 : Mixed 6044 6047 := g6043
private theorem h32_33 : Mixed 6047 6048 := r6047
private theorem h31_33 : Mixed 6044 6048 := mixed_join (b:=6047) h31_32 h32_33
private theorem h30_33 : Mixed 6043 6048 := mixed_join (b:=6044) h30_31 h31_33
private theorem h33_34 : Mixed 6048 6053 := g6047
private theorem h34_35 : Mixed 6053 6054 := r6053
private theorem h35_36 : Mixed 6054 6067 := g6053
private theorem h34_36 : Mixed 6053 6067 := mixed_join (b:=6054) h34_35 h35_36
private theorem h33_36 : Mixed 6048 6067 := mixed_join (b:=6053) h33_34 h34_36
private theorem h30_36 : Mixed 6043 6067 := mixed_join (b:=6048) h30_33 h33_36
private theorem h24_36 : Mixed 6011 6067 := mixed_join (b:=6043) h24_30 h30_36
private theorem h36_37 : Mixed 6067 6068 := r6067
private theorem h37_38 : Mixed 6068 6073 := g6067
private theorem h38_39 : Mixed 6073 6074 := r6073
private theorem h37_39 : Mixed 6068 6074 := mixed_join (b:=6073) h37_38 h38_39
private theorem h36_39 : Mixed 6067 6074 := mixed_join (b:=6068) h36_37 h37_39
private theorem h39_40 : Mixed 6074 6079 := g6073
private theorem h40_41 : Mixed 6079 6080 := r6079
private theorem h41_42 : Mixed 6080 6089 := g6079
private theorem h40_42 : Mixed 6079 6089 := mixed_join (b:=6080) h40_41 h41_42
private theorem h39_42 : Mixed 6074 6089 := mixed_join (b:=6079) h39_40 h40_42
private theorem h36_42 : Mixed 6067 6089 := mixed_join (b:=6074) h36_39 h39_42
private theorem h42_43 : Mixed 6089 6090 := r6089
private theorem h43_44 : Mixed 6090 6091 := g6089
private theorem h44_45 : Mixed 6091 6092 := r6091
private theorem h43_45 : Mixed 6090 6092 := mixed_join (b:=6091) h43_44 h44_45
private theorem h42_45 : Mixed 6089 6092 := mixed_join (b:=6090) h42_43 h43_45
private theorem h45_46 : Mixed 6092 6101 := g6091
private theorem h46_47 : Mixed 6101 6102 := r6101
private theorem h47_48 : Mixed 6102 6113 := g6101
private theorem h46_48 : Mixed 6101 6113 := mixed_join (b:=6102) h46_47 h47_48
private theorem h45_48 : Mixed 6092 6113 := mixed_join (b:=6101) h45_46 h46_48
private theorem h42_48 : Mixed 6089 6113 := mixed_join (b:=6092) h42_45 h45_48
private theorem h36_48 : Mixed 6067 6113 := mixed_join (b:=6089) h36_42 h42_48
private theorem h24_48 : Mixed 6011 6113 := mixed_join (b:=6067) h24_36 h36_48
private theorem h0_48 : Mixed 5869 6113 := mixed_join (b:=6011) h0_24 h24_48
private theorem h48_49 : Mixed 6113 6114 := r6113
private theorem h49_50 : Mixed 6114 6121 := g6113
private theorem h50_51 : Mixed 6121 6122 := r6121
private theorem h49_51 : Mixed 6114 6122 := mixed_join (b:=6121) h49_50 h50_51
private theorem h48_51 : Mixed 6113 6122 := mixed_join (b:=6114) h48_49 h49_51
private theorem h51_52 : Mixed 6122 6131 := g6121
private theorem h52_53 : Mixed 6131 6132 := r6131
private theorem h53_54 : Mixed 6132 6133 := g6131
private theorem h52_54 : Mixed 6131 6133 := mixed_join (b:=6132) h52_53 h53_54
private theorem h51_54 : Mixed 6122 6133 := mixed_join (b:=6131) h51_52 h52_54
private theorem h48_54 : Mixed 6113 6133 := mixed_join (b:=6122) h48_51 h51_54
private theorem h54_55 : Mixed 6133 6134 := r6133
private theorem h55_56 : Mixed 6134 6143 := g6133
private theorem h56_57 : Mixed 6143 6144 := r6143
private theorem h55_57 : Mixed 6134 6144 := mixed_join (b:=6143) h55_56 h56_57
private theorem h54_57 : Mixed 6133 6144 := mixed_join (b:=6134) h54_55 h55_57
private theorem h57_58 : Mixed 6144 6151 := g6143
private theorem h58_59 : Mixed 6151 6152 := r6151
private theorem h59_60 : Mixed 6152 6163 := g6151
private theorem h58_60 : Mixed 6151 6163 := mixed_join (b:=6152) h58_59 h59_60
private theorem h57_60 : Mixed 6144 6163 := mixed_join (b:=6151) h57_58 h58_60
private theorem h54_60 : Mixed 6133 6163 := mixed_join (b:=6144) h54_57 h57_60
private theorem h48_60 : Mixed 6113 6163 := mixed_join (b:=6133) h48_54 h54_60
private theorem h60_61 : Mixed 6163 6164 := r6163
private theorem h61_62 : Mixed 6164 6173 := g6163
private theorem h62_63 : Mixed 6173 6174 := r6173
private theorem h61_63 : Mixed 6164 6174 := mixed_join (b:=6173) h61_62 h62_63
private theorem h60_63 : Mixed 6163 6174 := mixed_join (b:=6164) h60_61 h61_63
private theorem h63_64 : Mixed 6174 6197 := g6173
private theorem h64_65 : Mixed 6197 6198 := r6197
private theorem h65_66 : Mixed 6198 6199 := g6197
private theorem h64_66 : Mixed 6197 6199 := mixed_join (b:=6198) h64_65 h65_66
private theorem h63_66 : Mixed 6174 6199 := mixed_join (b:=6197) h63_64 h64_66
private theorem h60_66 : Mixed 6163 6199 := mixed_join (b:=6174) h60_63 h63_66
private theorem h66_67 : Mixed 6199 6200 := r6199
private theorem h67_68 : Mixed 6200 6203 := g6199
private theorem h68_69 : Mixed 6203 6204 := r6203
private theorem h67_69 : Mixed 6200 6204 := mixed_join (b:=6203) h67_68 h68_69
private theorem h66_69 : Mixed 6199 6204 := mixed_join (b:=6200) h66_67 h67_69
private theorem h69_70 : Mixed 6204 6211 := g6203
private theorem h70_71 : Mixed 6211 6212 := r6211
private theorem h71_72 : Mixed 6212 6217 := g6211
private theorem h70_72 : Mixed 6211 6217 := mixed_join (b:=6212) h70_71 h71_72
private theorem h69_72 : Mixed 6204 6217 := mixed_join (b:=6211) h69_70 h70_72
private theorem h66_72 : Mixed 6199 6217 := mixed_join (b:=6204) h66_69 h69_72
private theorem h60_72 : Mixed 6163 6217 := mixed_join (b:=6199) h60_66 h66_72
private theorem h48_72 : Mixed 6113 6217 := mixed_join (b:=6163) h48_60 h60_72
private theorem h72_73 : Mixed 6217 6218 := r6217
private theorem h73_74 : Mixed 6218 6221 := g6217
private theorem h74_75 : Mixed 6221 6222 := r6221
private theorem h73_75 : Mixed 6218 6222 := mixed_join (b:=6221) h73_74 h74_75
private theorem h72_75 : Mixed 6217 6222 := mixed_join (b:=6218) h72_73 h73_75
private theorem h75_76 : Mixed 6222 6229 := g6221
private theorem h76_77 : Mixed 6229 6230 := r6229
private theorem h77_78 : Mixed 6230 6241 := g6229
private theorem h76_78 : Mixed 6229 6241 := mixed_join (b:=6230) h76_77 h77_78
private theorem h75_78 : Mixed 6222 6241 := mixed_join (b:=6229) h75_76 h76_78
private theorem h72_78 : Mixed 6217 6241 := mixed_join (b:=6222) h72_75 h75_78
private theorem h78_79 : Mixed 6241 6242 := r6241
private theorem h79_80 : Mixed 6242 6247 := g6241
private theorem h80_81 : Mixed 6247 6248 := r6247
private theorem h79_81 : Mixed 6242 6248 := mixed_join (b:=6247) h79_80 h80_81
private theorem h78_81 : Mixed 6241 6248 := mixed_join (b:=6242) h78_79 h79_81
private theorem h81_82 : Mixed 6248 6257 := g6247
private theorem h82_83 : Mixed 6257 6258 := r6257
private theorem h83_84 : Mixed 6258 6263 := g6257
private theorem h82_84 : Mixed 6257 6263 := mixed_join (b:=6258) h82_83 h83_84
private theorem h81_84 : Mixed 6248 6263 := mixed_join (b:=6257) h81_82 h82_84
private theorem h78_84 : Mixed 6241 6263 := mixed_join (b:=6248) h78_81 h81_84
private theorem h72_84 : Mixed 6217 6263 := mixed_join (b:=6241) h72_78 h78_84
private theorem h84_85 : Mixed 6263 6264 := r6263
private theorem h85_86 : Mixed 6264 6269 := g6263
private theorem h86_87 : Mixed 6269 6270 := r6269
private theorem h85_87 : Mixed 6264 6270 := mixed_join (b:=6269) h85_86 h86_87
private theorem h84_87 : Mixed 6263 6270 := mixed_join (b:=6264) h84_85 h85_87
private theorem h87_88 : Mixed 6270 6271 := g6269
private theorem h88_89 : Mixed 6271 6272 := r6271
private theorem h89_90 : Mixed 6272 6277 := g6271
private theorem h88_90 : Mixed 6271 6277 := mixed_join (b:=6272) h88_89 h89_90
private theorem h87_90 : Mixed 6270 6277 := mixed_join (b:=6271) h87_88 h88_90
private theorem h84_90 : Mixed 6263 6277 := mixed_join (b:=6270) h84_87 h87_90
private theorem h90_91 : Mixed 6277 6278 := r6277
private theorem h91_92 : Mixed 6278 6287 := g6277
private theorem h92_93 : Mixed 6287 6288 := r6287
private theorem h91_93 : Mixed 6278 6288 := mixed_join (b:=6287) h91_92 h92_93
private theorem h90_93 : Mixed 6277 6288 := mixed_join (b:=6278) h90_91 h91_93
private theorem h93_94 : Mixed 6288 6299 := g6287
private theorem h94_95 : Mixed 6299 6300 := r6299
private theorem h95_96 : Mixed 6300 6301 := g6299
private theorem h94_96 : Mixed 6299 6301 := mixed_join (b:=6300) h94_95 h95_96
private theorem h93_96 : Mixed 6288 6301 := mixed_join (b:=6299) h93_94 h94_96
private theorem h90_96 : Mixed 6277 6301 := mixed_join (b:=6288) h90_93 h93_96
private theorem h84_96 : Mixed 6263 6301 := mixed_join (b:=6277) h84_90 h90_96
private theorem h72_96 : Mixed 6217 6301 := mixed_join (b:=6263) h72_84 h84_96
private theorem h48_96 : Mixed 6113 6301 := mixed_join (b:=6217) h48_72 h72_96
private theorem h0_96 : Mixed 5869 6301 := mixed_join (b:=6113) h0_48 h48_96
public theorem rows : Mixed 5869 6301 := h0_96
end ButheNumeric.Rect.RectGroup017
