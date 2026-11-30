module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup005
private theorem s1319x0_1 : Sum (candidate 1319) 1 192 2557 := checked (by decide +kernel)
private theorem s1319x1_2 : Sum (candidate 1319) 193 192 (-11121) := checked (by decide +kernel)
private theorem s1319x2_3 : Sum (candidate 1319) 385 192 6042 := checked (by decide +kernel)
private theorem s1319x1_3 : Sum (candidate 1319) 193 384 (-5079) := join (a:=193) (n:=192) (m:=192) (z:=(-11121)) (w:=6042) s1319x1_2 s1319x2_3
private theorem s1319x0_3 : Sum (candidate 1319) 1 576 (-2522) := join (a:=1) (n:=192) (m:=384) (z:=2557) (w:=(-5079)) s1319x0_1 s1319x1_3
private theorem s1319x3_4 : Sum (candidate 1319) 577 192 13550 := checked (by decide +kernel)
private theorem s1319x4_5 : Sum (candidate 1319) 769 192 (-24468) := checked (by decide +kernel)
private theorem s1319x5_6 : Sum (candidate 1319) 961 186 23061 := checked (by decide +kernel)
private theorem s1319x4_6 : Sum (candidate 1319) 769 378 (-1407) := join (a:=769) (n:=192) (m:=186) (z:=(-24468)) (w:=23061) s1319x4_5 s1319x5_6
private theorem s1319x3_6 : Sum (candidate 1319) 577 570 12143 := join (a:=577) (n:=192) (m:=378) (z:=13550) (w:=(-1407)) s1319x3_4 s1319x4_6
private theorem s1319x0_6 : Sum (candidate 1319) 1 1146 9621 := join (a:=1) (n:=576) (m:=570) (z:=(-2522)) (w:=12143) s1319x0_3 s1319x3_6
private theorem p1319x0_1 : Sum (page 1319) 0 32 698386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x1_2 : Sum (page 1319) 32 32 (-562808) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x0_2 : Sum (page 1319) 0 64 135578 := join (a:=0) (n:=32) (m:=32) (z:=698386) (w:=(-562808)) p1319x0_1 p1319x1_2
private theorem p1319x2_3 : Sum (page 1319) 64 32 (-719132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x3_4 : Sum (page 1319) 96 32 510074 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x4_5 : Sum (page 1319) 128 32 75738 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x3_5 : Sum (page 1319) 96 64 585812 := join (a:=96) (n:=32) (m:=32) (z:=510074) (w:=75738) p1319x3_4 p1319x4_5
private theorem p1319x2_5 : Sum (page 1319) 64 96 (-133320) := join (a:=64) (n:=32) (m:=64) (z:=(-719132)) (w:=585812) p1319x2_3 p1319x3_5
private theorem p1319x0_5 : Sum (page 1319) 0 160 2258 := join (a:=0) (n:=64) (m:=96) (z:=135578) (w:=(-133320)) p1319x0_2 p1319x2_5
private theorem p1319x5_6 : Sum (page 1319) 160 32 24539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x6_7 : Sum (page 1319) 192 32 (-332250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x5_7 : Sum (page 1319) 160 64 (-307711) := join (a:=160) (n:=32) (m:=32) (z:=24539) (w:=(-332250)) p1319x5_6 p1319x6_7
private theorem p1319x7_8 : Sum (page 1319) 224 32 366628 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x8_9 : Sum (page 1319) 256 32 297582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x9_10 : Sum (page 1319) 288 32 (-528286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x8_10 : Sum (page 1319) 256 64 (-230704) := join (a:=256) (n:=32) (m:=32) (z:=297582) (w:=(-528286)) p1319x8_9 p1319x9_10
private theorem p1319x7_10 : Sum (page 1319) 224 96 135924 := join (a:=224) (n:=32) (m:=64) (z:=366628) (w:=(-230704)) p1319x7_8 p1319x8_10
private theorem p1319x5_10 : Sum (page 1319) 160 160 (-171787) := join (a:=160) (n:=64) (m:=96) (z:=(-307711)) (w:=135924) p1319x5_7 p1319x7_10
private theorem p1319x0_10 : Sum (page 1319) 0 320 (-169529) := join (a:=0) (n:=160) (m:=160) (z:=2258) (w:=(-171787)) p1319x0_5 p1319x5_10
private theorem p1319x10_11 : Sum (page 1319) 320 32 (-170400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x11_12 : Sum (page 1319) 352 32 317458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x10_12 : Sum (page 1319) 320 64 147058 := join (a:=320) (n:=32) (m:=32) (z:=(-170400)) (w:=317458) p1319x10_11 p1319x11_12
private theorem p1319x12_13 : Sum (page 1319) 384 32 242701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x13_14 : Sum (page 1319) 416 32 (-7546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x14_15 : Sum (page 1319) 448 32 (-168676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x13_15 : Sum (page 1319) 416 64 (-176222) := join (a:=416) (n:=32) (m:=32) (z:=(-7546)) (w:=(-168676)) p1319x13_14 p1319x14_15
private theorem p1319x12_15 : Sum (page 1319) 384 96 66479 := join (a:=384) (n:=32) (m:=64) (z:=242701) (w:=(-176222)) p1319x12_13 p1319x13_15
private theorem p1319x10_15 : Sum (page 1319) 320 160 213537 := join (a:=320) (n:=64) (m:=96) (z:=147058) (w:=66479) p1319x10_12 p1319x12_15
private theorem p1319x15_16 : Sum (page 1319) 480 32 (-214959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x16_17 : Sum (page 1319) 512 32 183783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x17_18 : Sum (page 1319) 544 32 (-220391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x16_18 : Sum (page 1319) 512 64 (-36608) := join (a:=512) (n:=32) (m:=32) (z:=183783) (w:=(-220391)) p1319x16_17 p1319x17_18
private theorem p1319x15_18 : Sum (page 1319) 480 96 (-251567) := join (a:=480) (n:=32) (m:=64) (z:=(-214959)) (w:=(-36608)) p1319x15_16 p1319x16_18
private theorem p1319x18_19 : Sum (page 1319) 576 32 (-4351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x19_20 : Sum (page 1319) 608 32 368316 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x20_21 : Sum (page 1319) 640 6 45984 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1319x19_21 : Sum (page 1319) 608 38 414300 := join (a:=608) (n:=32) (m:=6) (z:=368316) (w:=45984) p1319x19_20 p1319x20_21
private theorem p1319x18_21 : Sum (page 1319) 576 70 409949 := join (a:=576) (n:=32) (m:=38) (z:=(-4351)) (w:=414300) p1319x18_19 p1319x19_21
private theorem p1319x15_21 : Sum (page 1319) 480 166 158382 := join (a:=480) (n:=96) (m:=70) (z:=(-251567)) (w:=409949) p1319x15_18 p1319x18_21
private theorem p1319x10_21 : Sum (page 1319) 320 326 371919 := join (a:=320) (n:=160) (m:=166) (z:=213537) (w:=158382) p1319x10_15 p1319x15_21
private theorem p1319x0_21 : Sum (page 1319) 0 646 202390 := join (a:=0) (n:=320) (m:=326) (z:=(-169529)) (w:=371919) p1319x0_10 p1319x10_21
private theorem r1319 : Mixed 1319 1320 := rect_one (certify (K:=1146) (blocks:=646) (s:=9621) (t:=202390) (by decide +kernel) s1319x0_6 p1319x0_21 (by decide +kernel))
private theorem g1319 : Mixed 1320 1321 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s1321x0_1 : Sum (candidate 1321) 1 192 1968 := checked (by decide +kernel)
private theorem s1321x1_2 : Sum (candidate 1321) 193 192 (-10923) := checked (by decide +kernel)
private theorem s1321x2_3 : Sum (candidate 1321) 385 192 6315 := checked (by decide +kernel)
private theorem s1321x1_3 : Sum (candidate 1321) 193 384 (-4608) := join (a:=193) (n:=192) (m:=192) (z:=(-10923)) (w:=6315) s1321x1_2 s1321x2_3
private theorem s1321x0_3 : Sum (candidate 1321) 1 576 (-2640) := join (a:=1) (n:=192) (m:=384) (z:=1968) (w:=(-4608)) s1321x0_1 s1321x1_3
private theorem s1321x3_4 : Sum (candidate 1321) 577 192 14047 := checked (by decide +kernel)
private theorem s1321x4_5 : Sum (candidate 1321) 769 192 (-24705) := checked (by decide +kernel)
private theorem s1321x5_6 : Sum (candidate 1321) 961 186 23222 := checked (by decide +kernel)
private theorem s1321x4_6 : Sum (candidate 1321) 769 378 (-1483) := join (a:=769) (n:=192) (m:=186) (z:=(-24705)) (w:=23222) s1321x4_5 s1321x5_6
private theorem s1321x3_6 : Sum (candidate 1321) 577 570 12564 := join (a:=577) (n:=192) (m:=378) (z:=14047) (w:=(-1483)) s1321x3_4 s1321x4_6
private theorem s1321x0_6 : Sum (candidate 1321) 1 1146 9924 := join (a:=1) (n:=576) (m:=570) (z:=(-2640)) (w:=12564) s1321x0_3 s1321x3_6
private theorem p1321x0_1 : Sum (page 1321) 0 32 697401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x1_2 : Sum (page 1321) 32 32 (-561954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x0_2 : Sum (page 1321) 0 64 135447 := join (a:=0) (n:=32) (m:=32) (z:=697401) (w:=(-561954)) p1321x0_1 p1321x1_2
private theorem p1321x2_3 : Sum (page 1321) 64 32 (-718083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x3_4 : Sum (page 1321) 96 32 509322 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x4_5 : Sum (page 1321) 128 32 75682 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x3_5 : Sum (page 1321) 96 64 585004 := join (a:=96) (n:=32) (m:=32) (z:=509322) (w:=75682) p1321x3_4 p1321x4_5
private theorem p1321x2_5 : Sum (page 1321) 64 96 (-133079) := join (a:=64) (n:=32) (m:=64) (z:=(-718083)) (w:=585004) p1321x2_3 p1321x3_5
private theorem p1321x0_5 : Sum (page 1321) 0 160 2368 := join (a:=0) (n:=64) (m:=96) (z:=135447) (w:=(-133079)) p1321x0_2 p1321x2_5
private theorem p1321x5_6 : Sum (page 1321) 160 32 24557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x6_7 : Sum (page 1321) 192 32 (-331774) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x5_7 : Sum (page 1321) 160 64 (-307217) := join (a:=160) (n:=32) (m:=32) (z:=24557) (w:=(-331774)) p1321x5_6 p1321x6_7
private theorem p1321x7_8 : Sum (page 1321) 224 32 366159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x8_9 : Sum (page 1321) 256 32 297119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x9_10 : Sum (page 1321) 288 32 (-527515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x8_10 : Sum (page 1321) 256 64 (-230396) := join (a:=256) (n:=32) (m:=32) (z:=297119) (w:=(-527515)) p1321x8_9 p1321x9_10
private theorem p1321x7_10 : Sum (page 1321) 224 96 135763 := join (a:=224) (n:=32) (m:=64) (z:=366159) (w:=(-230396)) p1321x7_8 p1321x8_10
private theorem p1321x5_10 : Sum (page 1321) 160 160 (-171454) := join (a:=160) (n:=64) (m:=96) (z:=(-307217)) (w:=135763) p1321x5_7 p1321x7_10
private theorem p1321x0_10 : Sum (page 1321) 0 320 (-169086) := join (a:=0) (n:=160) (m:=160) (z:=2368) (w:=(-171454)) p1321x0_5 p1321x5_10
private theorem p1321x10_11 : Sum (page 1321) 320 32 (-170120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x11_12 : Sum (page 1321) 352 32 316918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x10_12 : Sum (page 1321) 320 64 146798 := join (a:=320) (n:=32) (m:=32) (z:=(-170120)) (w:=316918) p1321x10_11 p1321x11_12
private theorem p1321x12_13 : Sum (page 1321) 384 32 242374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x13_14 : Sum (page 1321) 416 32 (-7532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x14_15 : Sum (page 1321) 448 32 (-168533) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x13_15 : Sum (page 1321) 416 64 (-176065) := join (a:=416) (n:=32) (m:=32) (z:=(-7532)) (w:=(-168533)) p1321x13_14 p1321x14_15
private theorem p1321x12_15 : Sum (page 1321) 384 96 66309 := join (a:=384) (n:=32) (m:=64) (z:=242374) (w:=(-176065)) p1321x12_13 p1321x13_15
private theorem p1321x10_15 : Sum (page 1321) 320 160 213107 := join (a:=320) (n:=64) (m:=96) (z:=146798) (w:=66309) p1321x10_12 p1321x12_15
private theorem p1321x15_16 : Sum (page 1321) 480 32 (-214702) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x16_17 : Sum (page 1321) 512 32 183507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x17_18 : Sum (page 1321) 544 32 (-220050) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x16_18 : Sum (page 1321) 512 64 (-36543) := join (a:=512) (n:=32) (m:=32) (z:=183507) (w:=(-220050)) p1321x16_17 p1321x17_18
private theorem p1321x15_18 : Sum (page 1321) 480 96 (-251245) := join (a:=480) (n:=32) (m:=64) (z:=(-214702)) (w:=(-36543)) p1321x15_16 p1321x16_18
private theorem p1321x18_19 : Sum (page 1321) 576 32 (-4336) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x19_20 : Sum (page 1321) 608 32 367689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x20_21 : Sum (page 1321) 640 5 17308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1321x19_21 : Sum (page 1321) 608 37 384997 := join (a:=608) (n:=32) (m:=5) (z:=367689) (w:=17308) p1321x19_20 p1321x20_21
private theorem p1321x18_21 : Sum (page 1321) 576 69 380661 := join (a:=576) (n:=32) (m:=37) (z:=(-4336)) (w:=384997) p1321x18_19 p1321x19_21
private theorem p1321x15_21 : Sum (page 1321) 480 165 129416 := join (a:=480) (n:=96) (m:=69) (z:=(-251245)) (w:=380661) p1321x15_18 p1321x18_21
private theorem p1321x10_21 : Sum (page 1321) 320 325 342523 := join (a:=320) (n:=160) (m:=165) (z:=213107) (w:=129416) p1321x10_15 p1321x15_21
private theorem p1321x0_21 : Sum (page 1321) 0 645 173437 := join (a:=0) (n:=320) (m:=325) (z:=(-169086)) (w:=342523) p1321x0_10 p1321x10_21
private theorem r1321 : Mixed 1321 1322 := rect_one (certify (K:=1146) (blocks:=645) (s:=9924) (t:=173437) (by decide +kernel) s1321x0_6 p1321x0_21 (by decide +kernel))
private theorem g1321 : Mixed 1322 1327 := from_sparse (skip_interval (n:=5) (w:=0x20c8103602) (by decide +kernel))
private theorem s1327x0_1 : Sum (candidate 1327) 1 192 2336 := checked (by decide +kernel)
private theorem s1327x1_2 : Sum (candidate 1327) 193 192 (-11753) := checked (by decide +kernel)
private theorem s1327x2_3 : Sum (candidate 1327) 385 192 6516 := checked (by decide +kernel)
private theorem s1327x1_3 : Sum (candidate 1327) 193 384 (-5237) := join (a:=193) (n:=192) (m:=192) (z:=(-11753)) (w:=6516) s1327x1_2 s1327x2_3
private theorem s1327x0_3 : Sum (candidate 1327) 1 576 (-2901) := join (a:=1) (n:=192) (m:=384) (z:=2336) (w:=(-5237)) s1327x0_1 s1327x1_3
private theorem s1327x3_4 : Sum (candidate 1327) 577 192 14654 := checked (by decide +kernel)
private theorem s1327x4_5 : Sum (candidate 1327) 769 192 (-24989) := checked (by decide +kernel)
private theorem s1327x5_6 : Sum (candidate 1327) 961 182 23206 := checked (by decide +kernel)
private theorem s1327x4_6 : Sum (candidate 1327) 769 374 (-1783) := join (a:=769) (n:=192) (m:=182) (z:=(-24989)) (w:=23206) s1327x4_5 s1327x5_6
private theorem s1327x3_6 : Sum (candidate 1327) 577 566 12871 := join (a:=577) (n:=192) (m:=374) (z:=14654) (w:=(-1783)) s1327x3_4 s1327x4_6
private theorem s1327x0_6 : Sum (candidate 1327) 1 1142 9970 := join (a:=1) (n:=576) (m:=566) (z:=(-2901)) (w:=12871) s1327x0_3 s1327x3_6
private theorem p1327x0_1 : Sum (page 1327) 0 32 694213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x1_2 : Sum (page 1327) 32 32 (-559349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x0_2 : Sum (page 1327) 0 64 134864 := join (a:=0) (n:=32) (m:=32) (z:=694213) (w:=(-559349)) p1327x0_1 p1327x1_2
private theorem p1327x2_3 : Sum (page 1327) 64 32 (-714860) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x3_4 : Sum (page 1327) 96 32 506950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x4_5 : Sum (page 1327) 128 32 75332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x3_5 : Sum (page 1327) 96 64 582282 := join (a:=96) (n:=32) (m:=32) (z:=506950) (w:=75332) p1327x3_4 p1327x4_5
private theorem p1327x2_5 : Sum (page 1327) 64 96 (-132578) := join (a:=64) (n:=32) (m:=64) (z:=(-714860)) (w:=582282) p1327x2_3 p1327x3_5
private theorem p1327x0_5 : Sum (page 1327) 0 160 2286 := join (a:=0) (n:=64) (m:=96) (z:=134864) (w:=(-132578)) p1327x0_2 p1327x2_5
private theorem p1327x5_6 : Sum (page 1327) 160 32 24404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x6_7 : Sum (page 1327) 192 32 (-330224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x5_7 : Sum (page 1327) 160 64 (-305820) := join (a:=160) (n:=32) (m:=32) (z:=24404) (w:=(-330224)) p1327x5_6 p1327x6_7
private theorem p1327x7_8 : Sum (page 1327) 224 32 364503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x8_9 : Sum (page 1327) 256 32 295766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x9_10 : Sum (page 1327) 288 32 (-525103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x8_10 : Sum (page 1327) 256 64 (-229337) := join (a:=256) (n:=32) (m:=32) (z:=295766) (w:=(-525103)) p1327x8_9 p1327x9_10
private theorem p1327x7_10 : Sum (page 1327) 224 96 135166 := join (a:=224) (n:=32) (m:=64) (z:=364503) (w:=(-229337)) p1327x7_8 p1327x8_10
private theorem p1327x5_10 : Sum (page 1327) 160 160 (-170654) := join (a:=160) (n:=64) (m:=96) (z:=(-305820)) (w:=135166) p1327x5_7 p1327x7_10
private theorem p1327x0_10 : Sum (page 1327) 0 320 (-168368) := join (a:=0) (n:=160) (m:=160) (z:=2286) (w:=(-170654)) p1327x0_5 p1327x5_10
private theorem p1327x10_11 : Sum (page 1327) 320 32 (-169315) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x11_12 : Sum (page 1327) 352 32 315634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x10_12 : Sum (page 1327) 320 64 146319 := join (a:=320) (n:=32) (m:=32) (z:=(-169315)) (w:=315634) p1327x10_11 p1327x11_12
private theorem p1327x12_13 : Sum (page 1327) 384 32 241259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x13_14 : Sum (page 1327) 416 32 (-7499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x14_15 : Sum (page 1327) 448 32 (-167785) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x13_15 : Sum (page 1327) 416 64 (-175284) := join (a:=416) (n:=32) (m:=32) (z:=(-7499)) (w:=(-167785)) p1327x13_14 p1327x14_15
private theorem p1327x12_15 : Sum (page 1327) 384 96 65975 := join (a:=384) (n:=32) (m:=64) (z:=241259) (w:=(-175284)) p1327x12_13 p1327x13_15
private theorem p1327x10_15 : Sum (page 1327) 320 160 212294 := join (a:=320) (n:=64) (m:=96) (z:=146319) (w:=65975) p1327x10_12 p1327x12_15
private theorem p1327x15_16 : Sum (page 1327) 480 32 (-213722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x16_17 : Sum (page 1327) 512 32 182720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x17_18 : Sum (page 1327) 544 32 (-219083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x16_18 : Sum (page 1327) 512 64 (-36363) := join (a:=512) (n:=32) (m:=32) (z:=182720) (w:=(-219083)) p1327x16_17 p1327x17_18
private theorem p1327x15_18 : Sum (page 1327) 480 96 (-250085) := join (a:=480) (n:=32) (m:=64) (z:=(-213722)) (w:=(-36363)) p1327x15_16 p1327x16_18
private theorem p1327x18_19 : Sum (page 1327) 576 32 (-4330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x19_20 : Sum (page 1327) 608 32 366011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x20_21 : Sum (page 1327) 640 4 35501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1327x19_21 : Sum (page 1327) 608 36 401512 := join (a:=608) (n:=32) (m:=4) (z:=366011) (w:=35501) p1327x19_20 p1327x20_21
private theorem p1327x18_21 : Sum (page 1327) 576 68 397182 := join (a:=576) (n:=32) (m:=36) (z:=(-4330)) (w:=401512) p1327x18_19 p1327x19_21
private theorem p1327x15_21 : Sum (page 1327) 480 164 147097 := join (a:=480) (n:=96) (m:=68) (z:=(-250085)) (w:=397182) p1327x15_18 p1327x18_21
private theorem p1327x10_21 : Sum (page 1327) 320 324 359391 := join (a:=320) (n:=160) (m:=164) (z:=212294) (w:=147097) p1327x10_15 p1327x15_21
private theorem p1327x0_21 : Sum (page 1327) 0 644 191023 := join (a:=0) (n:=320) (m:=324) (z:=(-168368)) (w:=359391) p1327x0_10 p1327x10_21
private theorem r1327 : Mixed 1327 1328 := rect_one (certify (K:=1142) (blocks:=644) (s:=9970) (t:=191023) (by decide +kernel) s1327x0_6 p1327x0_21 (by decide +kernel))
private theorem g1327 : Mixed 1328 1331 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s1331x0_1 : Sum (candidate 1331) 1 192 2178 := checked (by decide +kernel)
private theorem s1331x1_2 : Sum (candidate 1331) 193 192 (-11997) := checked (by decide +kernel)
private theorem s1331x2_3 : Sum (candidate 1331) 385 192 6670 := checked (by decide +kernel)
private theorem s1331x1_3 : Sum (candidate 1331) 193 384 (-5327) := join (a:=193) (n:=192) (m:=192) (z:=(-11997)) (w:=6670) s1331x1_2 s1331x2_3
private theorem s1331x0_3 : Sum (candidate 1331) 1 576 (-3149) := join (a:=1) (n:=192) (m:=384) (z:=2178) (w:=(-5327)) s1331x0_1 s1331x1_3
private theorem s1331x3_4 : Sum (candidate 1331) 577 192 14866 := checked (by decide +kernel)
private theorem s1331x4_5 : Sum (candidate 1331) 769 192 (-25310) := checked (by decide +kernel)
private theorem s1331x5_6 : Sum (candidate 1331) 961 181 23743 := checked (by decide +kernel)
private theorem s1331x4_6 : Sum (candidate 1331) 769 373 (-1567) := join (a:=769) (n:=192) (m:=181) (z:=(-25310)) (w:=23743) s1331x4_5 s1331x5_6
private theorem s1331x3_6 : Sum (candidate 1331) 577 565 13299 := join (a:=577) (n:=192) (m:=373) (z:=14866) (w:=(-1567)) s1331x3_4 s1331x4_6
private theorem s1331x0_6 : Sum (candidate 1331) 1 1141 10150 := join (a:=1) (n:=576) (m:=565) (z:=(-3149)) (w:=13299) s1331x0_3 s1331x3_6
private theorem p1331x0_1 : Sum (page 1331) 0 32 692128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x1_2 : Sum (page 1331) 32 32 (-557769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x0_2 : Sum (page 1331) 0 64 134359 := join (a:=0) (n:=32) (m:=32) (z:=692128) (w:=(-557769)) p1331x0_1 p1331x1_2
private theorem p1331x2_3 : Sum (page 1331) 64 32 (-712573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x3_4 : Sum (page 1331) 96 32 505512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x4_5 : Sum (page 1331) 128 32 75099 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x3_5 : Sum (page 1331) 96 64 580611 := join (a:=96) (n:=32) (m:=32) (z:=505512) (w:=75099) p1331x3_4 p1331x4_5
private theorem p1331x2_5 : Sum (page 1331) 64 96 (-131962) := join (a:=64) (n:=32) (m:=64) (z:=(-712573)) (w:=580611) p1331x2_3 p1331x3_5
private theorem p1331x0_5 : Sum (page 1331) 0 160 2397 := join (a:=0) (n:=64) (m:=96) (z:=134359) (w:=(-131962)) p1331x0_2 p1331x2_5
private theorem p1331x5_6 : Sum (page 1331) 160 32 24363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x6_7 : Sum (page 1331) 192 32 (-329260) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x5_7 : Sum (page 1331) 160 64 (-304897) := join (a:=160) (n:=32) (m:=32) (z:=24363) (w:=(-329260)) p1331x5_6 p1331x6_7
private theorem p1331x7_8 : Sum (page 1331) 224 32 363462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x8_9 : Sum (page 1331) 256 32 294987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x9_10 : Sum (page 1331) 288 32 (-523657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x8_10 : Sum (page 1331) 256 64 (-228670) := join (a:=256) (n:=32) (m:=32) (z:=294987) (w:=(-523657)) p1331x8_9 p1331x9_10
private theorem p1331x7_10 : Sum (page 1331) 224 96 134792 := join (a:=224) (n:=32) (m:=64) (z:=363462) (w:=(-228670)) p1331x7_8 p1331x8_10
private theorem p1331x5_10 : Sum (page 1331) 160 160 (-170105) := join (a:=160) (n:=64) (m:=96) (z:=(-304897)) (w:=134792) p1331x5_7 p1331x7_10
private theorem p1331x0_10 : Sum (page 1331) 0 320 (-167708) := join (a:=0) (n:=160) (m:=160) (z:=2397) (w:=(-170105)) p1331x0_5 p1331x5_10
private theorem p1331x10_11 : Sum (page 1331) 320 32 (-168923) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x11_12 : Sum (page 1331) 352 32 314694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x10_12 : Sum (page 1331) 320 64 145771 := join (a:=320) (n:=32) (m:=32) (z:=(-168923)) (w:=314694) p1331x10_11 p1331x11_12
private theorem p1331x12_13 : Sum (page 1331) 384 32 240603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x13_14 : Sum (page 1331) 416 32 (-7457) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x14_15 : Sum (page 1331) 448 32 (-167275) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x13_15 : Sum (page 1331) 416 64 (-174732) := join (a:=416) (n:=32) (m:=32) (z:=(-7457)) (w:=(-167275)) p1331x13_14 p1331x14_15
private theorem p1331x12_15 : Sum (page 1331) 384 96 65871 := join (a:=384) (n:=32) (m:=64) (z:=240603) (w:=(-174732)) p1331x12_13 p1331x13_15
private theorem p1331x10_15 : Sum (page 1331) 320 160 211642 := join (a:=320) (n:=64) (m:=96) (z:=145771) (w:=65871) p1331x10_12 p1331x12_15
private theorem p1331x15_16 : Sum (page 1331) 480 32 (-213090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x16_17 : Sum (page 1331) 512 32 182081 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x17_18 : Sum (page 1331) 544 32 (-218444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x16_18 : Sum (page 1331) 512 64 (-36363) := join (a:=512) (n:=32) (m:=32) (z:=182081) (w:=(-218444)) p1331x16_17 p1331x17_18
private theorem p1331x15_18 : Sum (page 1331) 480 96 (-249453) := join (a:=480) (n:=32) (m:=64) (z:=(-213090)) (w:=(-36363)) p1331x15_16 p1331x16_18
private theorem p1331x18_19 : Sum (page 1331) 576 32 (-4269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x19_20 : Sum (page 1331) 608 32 365024 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x20_21 : Sum (page 1331) 640 3 25162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1331x19_21 : Sum (page 1331) 608 35 390186 := join (a:=608) (n:=32) (m:=3) (z:=365024) (w:=25162) p1331x19_20 p1331x20_21
private theorem p1331x18_21 : Sum (page 1331) 576 67 385917 := join (a:=576) (n:=32) (m:=35) (z:=(-4269)) (w:=390186) p1331x18_19 p1331x19_21
private theorem p1331x15_21 : Sum (page 1331) 480 163 136464 := join (a:=480) (n:=96) (m:=67) (z:=(-249453)) (w:=385917) p1331x15_18 p1331x18_21
private theorem p1331x10_21 : Sum (page 1331) 320 323 348106 := join (a:=320) (n:=160) (m:=163) (z:=211642) (w:=136464) p1331x10_15 p1331x15_21
private theorem p1331x0_21 : Sum (page 1331) 0 643 180398 := join (a:=0) (n:=320) (m:=323) (z:=(-167708)) (w:=348106) p1331x0_10 p1331x10_21
private theorem r1331 : Mixed 1331 1332 := rect_one (certify (K:=1141) (blocks:=643) (s:=10150) (t:=180398) (by decide +kernel) s1331x0_6 p1331x0_21 (by decide +kernel))
private theorem g1331 : Mixed 1332 1361 := from_sparse (skip_interval (n:=29) (w:=0x10048082e04028080608038082604018080a15088081204068080e08018083e04) (by decide +kernel))
private theorem s1361x0_1 : Sum (candidate 1361) 1 192 2932 := checked (by decide +kernel)
private theorem s1361x1_2 : Sum (candidate 1361) 193 192 (-13960) := checked (by decide +kernel)
private theorem s1361x2_3 : Sum (candidate 1361) 385 192 6095 := checked (by decide +kernel)
private theorem s1361x1_3 : Sum (candidate 1361) 193 384 (-7865) := join (a:=193) (n:=192) (m:=192) (z:=(-13960)) (w:=6095) s1361x1_2 s1361x2_3
private theorem s1361x0_3 : Sum (candidate 1361) 1 576 (-4933) := join (a:=1) (n:=192) (m:=384) (z:=2932) (w:=(-7865)) s1361x0_1 s1361x1_3
private theorem s1361x3_4 : Sum (candidate 1361) 577 192 16856 := checked (by decide +kernel)
private theorem s1361x4_5 : Sum (candidate 1361) 769 192 (-24009) := checked (by decide +kernel)
private theorem s1361x5_6 : Sum (candidate 1361) 961 168 24173 := checked (by decide +kernel)
private theorem s1361x4_6 : Sum (candidate 1361) 769 360 164 := join (a:=769) (n:=192) (m:=168) (z:=(-24009)) (w:=24173) s1361x4_5 s1361x5_6
private theorem s1361x3_6 : Sum (candidate 1361) 577 552 17020 := join (a:=577) (n:=192) (m:=360) (z:=16856) (w:=164) s1361x3_4 s1361x4_6
private theorem s1361x0_6 : Sum (candidate 1361) 1 1128 12087 := join (a:=1) (n:=576) (m:=552) (z:=(-4933)) (w:=17020) s1361x0_3 s1361x3_6
private theorem p1361x0_1 : Sum (page 1361) 0 32 676901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x1_2 : Sum (page 1361) 32 32 (-545468) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x0_2 : Sum (page 1361) 0 64 131433 := join (a:=0) (n:=32) (m:=32) (z:=676901) (w:=(-545468)) p1361x0_1 p1361x1_2
private theorem p1361x2_3 : Sum (page 1361) 64 32 (-696936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x3_4 : Sum (page 1361) 96 32 494297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x4_5 : Sum (page 1361) 128 32 73439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x3_5 : Sum (page 1361) 96 64 567736 := join (a:=96) (n:=32) (m:=32) (z:=494297) (w:=73439) p1361x3_4 p1361x4_5
private theorem p1361x2_5 : Sum (page 1361) 64 96 (-129200) := join (a:=64) (n:=32) (m:=64) (z:=(-696936)) (w:=567736) p1361x2_3 p1361x3_5
private theorem p1361x0_5 : Sum (page 1361) 0 160 2233 := join (a:=0) (n:=64) (m:=96) (z:=131433) (w:=(-129200)) p1361x0_2 p1361x2_5
private theorem p1361x5_6 : Sum (page 1361) 160 32 23829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x6_7 : Sum (page 1361) 192 32 (-321977) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x5_7 : Sum (page 1361) 160 64 (-298148) := join (a:=160) (n:=32) (m:=32) (z:=23829) (w:=(-321977)) p1361x5_6 p1361x6_7
private theorem p1361x7_8 : Sum (page 1361) 224 32 355439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x8_9 : Sum (page 1361) 256 32 288368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x9_10 : Sum (page 1361) 288 32 (-512013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x8_10 : Sum (page 1361) 256 64 (-223645) := join (a:=256) (n:=32) (m:=32) (z:=288368) (w:=(-512013)) p1361x8_9 p1361x9_10
private theorem p1361x7_10 : Sum (page 1361) 224 96 131794 := join (a:=224) (n:=32) (m:=64) (z:=355439) (w:=(-223645)) p1361x7_8 p1361x8_10
private theorem p1361x5_10 : Sum (page 1361) 160 160 (-166354) := join (a:=160) (n:=64) (m:=96) (z:=(-298148)) (w:=131794) p1361x5_7 p1361x7_10
private theorem p1361x0_10 : Sum (page 1361) 0 320 (-164121) := join (a:=0) (n:=160) (m:=160) (z:=2233) (w:=(-166354)) p1361x0_5 p1361x5_10
private theorem p1361x10_11 : Sum (page 1361) 320 32 (-165134) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x11_12 : Sum (page 1361) 352 32 307693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x10_12 : Sum (page 1361) 320 64 142559 := join (a:=320) (n:=32) (m:=32) (z:=(-165134)) (w:=307693) p1361x10_11 p1361x11_12
private theorem p1361x12_13 : Sum (page 1361) 384 32 235222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x13_14 : Sum (page 1361) 416 32 (-7313) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x14_15 : Sum (page 1361) 448 32 (-163630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x13_15 : Sum (page 1361) 416 64 (-170943) := join (a:=416) (n:=32) (m:=32) (z:=(-7313)) (w:=(-163630)) p1361x13_14 p1361x14_15
private theorem p1361x12_15 : Sum (page 1361) 384 96 64279 := join (a:=384) (n:=32) (m:=64) (z:=235222) (w:=(-170943)) p1361x12_13 p1361x13_15
private theorem p1361x10_15 : Sum (page 1361) 320 160 206838 := join (a:=320) (n:=64) (m:=96) (z:=142559) (w:=64279) p1361x10_12 p1361x12_15
private theorem p1361x15_16 : Sum (page 1361) 480 32 (-208421) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x16_17 : Sum (page 1361) 512 32 178109 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x15_17 : Sum (page 1361) 480 64 (-30312) := join (a:=480) (n:=32) (m:=32) (z:=(-208421)) (w:=178109) p1361x15_16 p1361x16_17
private theorem p1361x17_18 : Sum (page 1361) 544 32 (-213532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x18_19 : Sum (page 1361) 576 32 (-4211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x19_20 : Sum (page 1361) 608 28 344404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1361x18_20 : Sum (page 1361) 576 60 340193 := join (a:=576) (n:=32) (m:=28) (z:=(-4211)) (w:=344404) p1361x18_19 p1361x19_20
private theorem p1361x17_20 : Sum (page 1361) 544 92 126661 := join (a:=544) (n:=32) (m:=60) (z:=(-213532)) (w:=340193) p1361x17_18 p1361x18_20
private theorem p1361x15_20 : Sum (page 1361) 480 156 96349 := join (a:=480) (n:=64) (m:=92) (z:=(-30312)) (w:=126661) p1361x15_17 p1361x17_20
private theorem p1361x10_20 : Sum (page 1361) 320 316 303187 := join (a:=320) (n:=160) (m:=156) (z:=206838) (w:=96349) p1361x10_15 p1361x15_20
private theorem p1361x0_20 : Sum (page 1361) 0 636 139066 := join (a:=0) (n:=320) (m:=316) (z:=(-164121)) (w:=303187) p1361x0_10 p1361x10_20
private theorem r1361 : Mixed 1361 1362 := rect_one (certify (K:=1128) (blocks:=636) (s:=12087) (t:=139066) (by decide +kernel) s1361x0_6 p1361x0_20 (by decide +kernel))
private theorem g1361 : Mixed 1362 1367 := from_sparse (skip_interval (n:=5) (w:=0x2018103a02) (by decide +kernel))
private theorem s1367x0_1 : Sum (candidate 1367) 1 192 3090 := checked (by decide +kernel)
private theorem s1367x1_2 : Sum (candidate 1367) 193 192 (-14211) := checked (by decide +kernel)
private theorem s1367x2_3 : Sum (candidate 1367) 385 192 5742 := checked (by decide +kernel)
private theorem s1367x1_3 : Sum (candidate 1367) 193 384 (-8469) := join (a:=193) (n:=192) (m:=192) (z:=(-14211)) (w:=5742) s1367x1_2 s1367x2_3
private theorem s1367x0_3 : Sum (candidate 1367) 1 576 (-5379) := join (a:=1) (n:=192) (m:=384) (z:=3090) (w:=(-8469)) s1367x0_1 s1367x1_3
private theorem s1367x3_4 : Sum (candidate 1367) 577 192 16638 := checked (by decide +kernel)
private theorem s1367x4_5 : Sum (candidate 1367) 769 192 (-23209) := checked (by decide +kernel)
private theorem s1367x5_6 : Sum (candidate 1367) 961 166 24201 := checked (by decide +kernel)
private theorem s1367x4_6 : Sum (candidate 1367) 769 358 992 := join (a:=769) (n:=192) (m:=166) (z:=(-23209)) (w:=24201) s1367x4_5 s1367x5_6
private theorem s1367x3_6 : Sum (candidate 1367) 577 550 17630 := join (a:=577) (n:=192) (m:=358) (z:=16638) (w:=992) s1367x3_4 s1367x4_6
private theorem s1367x0_6 : Sum (candidate 1367) 1 1126 12251 := join (a:=1) (n:=576) (m:=550) (z:=(-5379)) (w:=17630) s1367x0_3 s1367x3_6
private theorem p1367x0_1 : Sum (page 1367) 0 32 673920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x1_2 : Sum (page 1367) 32 32 (-543096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x0_2 : Sum (page 1367) 0 64 130824 := join (a:=0) (n:=32) (m:=32) (z:=673920) (w:=(-543096)) p1367x0_1 p1367x1_2
private theorem p1367x2_3 : Sum (page 1367) 64 32 (-693978) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x3_4 : Sum (page 1367) 96 32 492140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x4_5 : Sum (page 1367) 128 32 73133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x3_5 : Sum (page 1367) 96 64 565273 := join (a:=96) (n:=32) (m:=32) (z:=492140) (w:=73133) p1367x3_4 p1367x4_5
private theorem p1367x2_5 : Sum (page 1367) 64 96 (-128705) := join (a:=64) (n:=32) (m:=64) (z:=(-693978)) (w:=565273) p1367x2_3 p1367x3_5
private theorem p1367x0_5 : Sum (page 1367) 0 160 2119 := join (a:=0) (n:=64) (m:=96) (z:=130824) (w:=(-128705)) p1367x0_2 p1367x2_5
private theorem p1367x5_6 : Sum (page 1367) 160 32 23795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x6_7 : Sum (page 1367) 192 32 (-320530) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x5_7 : Sum (page 1367) 160 64 (-296735) := join (a:=160) (n:=32) (m:=32) (z:=23795) (w:=(-320530)) p1367x5_6 p1367x6_7
private theorem p1367x7_8 : Sum (page 1367) 224 32 353853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x8_9 : Sum (page 1367) 256 32 287149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x9_10 : Sum (page 1367) 288 32 (-509729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x8_10 : Sum (page 1367) 256 64 (-222580) := join (a:=256) (n:=32) (m:=32) (z:=287149) (w:=(-509729)) p1367x8_9 p1367x9_10
private theorem p1367x7_10 : Sum (page 1367) 224 96 131273 := join (a:=224) (n:=32) (m:=64) (z:=353853) (w:=(-222580)) p1367x7_8 p1367x8_10
private theorem p1367x5_10 : Sum (page 1367) 160 160 (-165462) := join (a:=160) (n:=64) (m:=96) (z:=(-296735)) (w:=131273) p1367x5_7 p1367x7_10
private theorem p1367x0_10 : Sum (page 1367) 0 320 (-163343) := join (a:=0) (n:=160) (m:=160) (z:=2119) (w:=(-165462)) p1367x0_5 p1367x5_10
private theorem p1367x10_11 : Sum (page 1367) 320 32 (-164374) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x11_12 : Sum (page 1367) 352 32 306387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x10_12 : Sum (page 1367) 320 64 142013 := join (a:=320) (n:=32) (m:=32) (z:=(-164374)) (w:=306387) p1367x10_11 p1367x11_12
private theorem p1367x12_13 : Sum (page 1367) 384 32 234230 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x13_14 : Sum (page 1367) 416 32 (-7295) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x14_15 : Sum (page 1367) 448 32 (-162885) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x13_15 : Sum (page 1367) 416 64 (-170180) := join (a:=416) (n:=32) (m:=32) (z:=(-7295)) (w:=(-162885)) p1367x13_14 p1367x14_15
private theorem p1367x12_15 : Sum (page 1367) 384 96 64050 := join (a:=384) (n:=32) (m:=64) (z:=234230) (w:=(-170180)) p1367x12_13 p1367x13_15
private theorem p1367x10_15 : Sum (page 1367) 320 160 206063 := join (a:=320) (n:=64) (m:=96) (z:=142013) (w:=64050) p1367x10_12 p1367x12_15
private theorem p1367x15_16 : Sum (page 1367) 480 32 (-207452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x16_17 : Sum (page 1367) 512 32 177326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x15_17 : Sum (page 1367) 480 64 (-30126) := join (a:=480) (n:=32) (m:=32) (z:=(-207452)) (w:=177326) p1367x15_16 p1367x16_17
private theorem p1367x17_18 : Sum (page 1367) 544 32 (-212676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x18_19 : Sum (page 1367) 576 32 (-4184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x19_20 : Sum (page 1367) 608 26 347404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1367x18_20 : Sum (page 1367) 576 58 343220 := join (a:=576) (n:=32) (m:=26) (z:=(-4184)) (w:=347404) p1367x18_19 p1367x19_20
private theorem p1367x17_20 : Sum (page 1367) 544 90 130544 := join (a:=544) (n:=32) (m:=58) (z:=(-212676)) (w:=343220) p1367x17_18 p1367x18_20
private theorem p1367x15_20 : Sum (page 1367) 480 154 100418 := join (a:=480) (n:=64) (m:=90) (z:=(-30126)) (w:=130544) p1367x15_17 p1367x17_20
private theorem p1367x10_20 : Sum (page 1367) 320 314 306481 := join (a:=320) (n:=160) (m:=154) (z:=206063) (w:=100418) p1367x10_15 p1367x15_20
private theorem p1367x0_20 : Sum (page 1367) 0 634 143138 := join (a:=0) (n:=320) (m:=314) (z:=(-163343)) (w:=306481) p1367x0_10 p1367x10_20
private theorem r1367 : Mixed 1367 1368 := rect_one (certify (K:=1126) (blocks:=634) (s:=12251) (t:=143138) (by decide +kernel) s1367x0_6 p1367x0_20 (by decide +kernel))
private theorem g1367 : Mixed 1368 1369 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s1369x0_1 : Sum (candidate 1369) 1 192 3086 := checked (by decide +kernel)
private theorem s1369x1_2 : Sum (candidate 1369) 193 192 (-13747) := checked (by decide +kernel)
private theorem s1369x2_3 : Sum (candidate 1369) 385 192 5235 := checked (by decide +kernel)
private theorem s1369x1_3 : Sum (candidate 1369) 193 384 (-8512) := join (a:=193) (n:=192) (m:=192) (z:=(-13747)) (w:=5235) s1369x1_2 s1369x2_3
private theorem s1369x0_3 : Sum (candidate 1369) 1 576 (-5426) := join (a:=1) (n:=192) (m:=384) (z:=3086) (w:=(-8512)) s1369x0_1 s1369x1_3
private theorem s1369x3_4 : Sum (candidate 1369) 577 192 16657 := checked (by decide +kernel)
private theorem s1369x4_5 : Sum (candidate 1369) 769 192 (-22952) := checked (by decide +kernel)
private theorem s1369x5_6 : Sum (candidate 1369) 961 165 24152 := checked (by decide +kernel)
private theorem s1369x4_6 : Sum (candidate 1369) 769 357 1200 := join (a:=769) (n:=192) (m:=165) (z:=(-22952)) (w:=24152) s1369x4_5 s1369x5_6
private theorem s1369x3_6 : Sum (candidate 1369) 577 549 17857 := join (a:=577) (n:=192) (m:=357) (z:=16657) (w:=1200) s1369x3_4 s1369x4_6
private theorem s1369x0_6 : Sum (candidate 1369) 1 1125 12431 := join (a:=1) (n:=576) (m:=549) (z:=(-5426)) (w:=17857) s1369x0_3 s1369x3_6
private theorem p1369x0_1 : Sum (page 1369) 0 32 672924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x1_2 : Sum (page 1369) 32 32 (-542175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x0_2 : Sum (page 1369) 0 64 130749 := join (a:=0) (n:=32) (m:=32) (z:=672924) (w:=(-542175)) p1369x0_1 p1369x1_2
private theorem p1369x2_3 : Sum (page 1369) 64 32 (-692845) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x3_4 : Sum (page 1369) 96 32 491435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x4_5 : Sum (page 1369) 128 32 73015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x3_5 : Sum (page 1369) 96 64 564450 := join (a:=96) (n:=32) (m:=32) (z:=491435) (w:=73015) p1369x3_4 p1369x4_5
private theorem p1369x2_5 : Sum (page 1369) 64 96 (-128395) := join (a:=64) (n:=32) (m:=64) (z:=(-692845)) (w:=564450) p1369x2_3 p1369x3_5
private theorem p1369x0_5 : Sum (page 1369) 0 160 2354 := join (a:=0) (n:=64) (m:=96) (z:=130749) (w:=(-128395)) p1369x0_2 p1369x2_5
private theorem p1369x5_6 : Sum (page 1369) 160 32 23642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x6_7 : Sum (page 1369) 192 32 (-320163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x5_7 : Sum (page 1369) 160 64 (-296521) := join (a:=160) (n:=32) (m:=32) (z:=23642) (w:=(-320163)) p1369x5_6 p1369x6_7
private theorem p1369x7_8 : Sum (page 1369) 224 32 353291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x8_9 : Sum (page 1369) 256 32 286721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x9_10 : Sum (page 1369) 288 32 (-508986) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x8_10 : Sum (page 1369) 256 64 (-222265) := join (a:=256) (n:=32) (m:=32) (z:=286721) (w:=(-508986)) p1369x8_9 p1369x9_10
private theorem p1369x7_10 : Sum (page 1369) 224 96 131026 := join (a:=224) (n:=32) (m:=64) (z:=353291) (w:=(-222265)) p1369x7_8 p1369x8_10
private theorem p1369x5_10 : Sum (page 1369) 160 160 (-165495) := join (a:=160) (n:=64) (m:=96) (z:=(-296521)) (w:=131026) p1369x5_7 p1369x7_10
private theorem p1369x0_10 : Sum (page 1369) 0 320 (-163141) := join (a:=0) (n:=160) (m:=160) (z:=2354) (w:=(-165495)) p1369x0_5 p1369x5_10
private theorem p1369x10_11 : Sum (page 1369) 320 32 (-164149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x11_12 : Sum (page 1369) 352 32 305933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x10_12 : Sum (page 1369) 320 64 141784 := join (a:=320) (n:=32) (m:=32) (z:=(-164149)) (w:=305933) p1369x10_11 p1369x11_12
private theorem p1369x12_13 : Sum (page 1369) 384 32 233901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x13_14 : Sum (page 1369) 416 32 (-7319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x14_15 : Sum (page 1369) 448 32 (-162657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x13_15 : Sum (page 1369) 416 64 (-169976) := join (a:=416) (n:=32) (m:=32) (z:=(-7319)) (w:=(-162657)) p1369x13_14 p1369x14_15
private theorem p1369x12_15 : Sum (page 1369) 384 96 63925 := join (a:=384) (n:=32) (m:=64) (z:=233901) (w:=(-169976)) p1369x12_13 p1369x13_15
private theorem p1369x10_15 : Sum (page 1369) 320 160 205709 := join (a:=320) (n:=64) (m:=96) (z:=141784) (w:=63925) p1369x10_12 p1369x12_15
private theorem p1369x15_16 : Sum (page 1369) 480 32 (-207090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x16_17 : Sum (page 1369) 512 32 177041 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x15_17 : Sum (page 1369) 480 64 (-30049) := join (a:=480) (n:=32) (m:=32) (z:=(-207090)) (w:=177041) p1369x15_16 p1369x16_17
private theorem p1369x17_18 : Sum (page 1369) 544 32 (-212342) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x18_19 : Sum (page 1369) 576 32 (-4206) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x19_20 : Sum (page 1369) 608 26 346849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1369x18_20 : Sum (page 1369) 576 58 342643 := join (a:=576) (n:=32) (m:=26) (z:=(-4206)) (w:=346849) p1369x18_19 p1369x19_20
private theorem p1369x17_20 : Sum (page 1369) 544 90 130301 := join (a:=544) (n:=32) (m:=58) (z:=(-212342)) (w:=342643) p1369x17_18 p1369x18_20
private theorem p1369x15_20 : Sum (page 1369) 480 154 100252 := join (a:=480) (n:=64) (m:=90) (z:=(-30049)) (w:=130301) p1369x15_17 p1369x17_20
private theorem p1369x10_20 : Sum (page 1369) 320 314 305961 := join (a:=320) (n:=160) (m:=154) (z:=205709) (w:=100252) p1369x10_15 p1369x15_20
private theorem p1369x0_20 : Sum (page 1369) 0 634 142820 := join (a:=0) (n:=320) (m:=314) (z:=(-163141)) (w:=305961) p1369x0_10 p1369x10_20
private theorem r1369 : Mixed 1369 1370 := rect_one (certify (K:=1125) (blocks:=634) (s:=12431) (t:=142820) (by decide +kernel) s1369x0_6 p1369x0_20 (by decide +kernel))
private theorem g1369 : Mixed 1370 1373 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s1373x0_1 : Sum (candidate 1373) 1 192 3323 := checked (by decide +kernel)
private theorem s1373x1_2 : Sum (candidate 1373) 193 192 (-14156) := checked (by decide +kernel)
private theorem s1373x2_3 : Sum (candidate 1373) 385 192 5085 := checked (by decide +kernel)
private theorem s1373x1_3 : Sum (candidate 1373) 193 384 (-9071) := join (a:=193) (n:=192) (m:=192) (z:=(-14156)) (w:=5085) s1373x1_2 s1373x2_3
private theorem s1373x0_3 : Sum (candidate 1373) 1 576 (-5748) := join (a:=1) (n:=192) (m:=384) (z:=3323) (w:=(-9071)) s1373x0_1 s1373x1_3
private theorem s1373x3_4 : Sum (candidate 1373) 577 192 16551 := checked (by decide +kernel)
private theorem s1373x4_5 : Sum (candidate 1373) 769 192 (-22071) := checked (by decide +kernel)
private theorem s1373x5_6 : Sum (candidate 1373) 961 163 23873 := checked (by decide +kernel)
private theorem s1373x4_6 : Sum (candidate 1373) 769 355 1802 := join (a:=769) (n:=192) (m:=163) (z:=(-22071)) (w:=23873) s1373x4_5 s1373x5_6
private theorem s1373x3_6 : Sum (candidate 1373) 577 547 18353 := join (a:=577) (n:=192) (m:=355) (z:=16551) (w:=1802) s1373x3_4 s1373x4_6
private theorem s1373x0_6 : Sum (candidate 1373) 1 1123 12605 := join (a:=1) (n:=576) (m:=547) (z:=(-5748)) (w:=18353) s1373x0_3 s1373x3_6
private theorem p1373x0_1 : Sum (page 1373) 0 32 670960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x1_2 : Sum (page 1373) 32 32 (-540643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x0_2 : Sum (page 1373) 0 64 130317 := join (a:=0) (n:=32) (m:=32) (z:=670960) (w:=(-540643)) p1373x0_1 p1373x1_2
private theorem p1373x2_3 : Sum (page 1373) 64 32 (-690823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x3_4 : Sum (page 1373) 96 32 489990 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x4_5 : Sum (page 1373) 128 32 72745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x3_5 : Sum (page 1373) 96 64 562735 := join (a:=96) (n:=32) (m:=32) (z:=489990) (w:=72745) p1373x3_4 p1373x4_5
private theorem p1373x2_5 : Sum (page 1373) 64 96 (-128088) := join (a:=64) (n:=32) (m:=64) (z:=(-690823)) (w:=562735) p1373x2_3 p1373x3_5
private theorem p1373x0_5 : Sum (page 1373) 0 160 2229 := join (a:=0) (n:=64) (m:=96) (z:=130317) (w:=(-128088)) p1373x0_2 p1373x2_5
private theorem p1373x5_6 : Sum (page 1373) 160 32 23562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x6_7 : Sum (page 1373) 192 32 (-319137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x5_7 : Sum (page 1373) 160 64 (-295575) := join (a:=160) (n:=32) (m:=32) (z:=23562) (w:=(-319137)) p1373x5_6 p1373x6_7
private theorem p1373x7_8 : Sum (page 1373) 224 32 352195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x8_9 : Sum (page 1373) 256 32 285814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x9_10 : Sum (page 1373) 288 32 (-507490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x8_10 : Sum (page 1373) 256 64 (-221676) := join (a:=256) (n:=32) (m:=32) (z:=285814) (w:=(-507490)) p1373x8_9 p1373x9_10
private theorem p1373x7_10 : Sum (page 1373) 224 96 130519 := join (a:=224) (n:=32) (m:=64) (z:=352195) (w:=(-221676)) p1373x7_8 p1373x8_10
private theorem p1373x5_10 : Sum (page 1373) 160 160 (-165056) := join (a:=160) (n:=64) (m:=96) (z:=(-295575)) (w:=130519) p1373x5_7 p1373x7_10
private theorem p1373x0_10 : Sum (page 1373) 0 320 (-162827) := join (a:=0) (n:=160) (m:=160) (z:=2229) (w:=(-165056)) p1373x0_5 p1373x5_10
private theorem p1373x10_11 : Sum (page 1373) 320 32 (-163664) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x11_12 : Sum (page 1373) 352 32 305004 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x10_12 : Sum (page 1373) 320 64 141340 := join (a:=320) (n:=32) (m:=32) (z:=(-163664)) (w:=305004) p1373x10_11 p1373x11_12
private theorem p1373x12_13 : Sum (page 1373) 384 32 233141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x13_14 : Sum (page 1373) 416 32 (-7224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x14_15 : Sum (page 1373) 448 32 (-162123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x13_15 : Sum (page 1373) 416 64 (-169347) := join (a:=416) (n:=32) (m:=32) (z:=(-7224)) (w:=(-162123)) p1373x13_14 p1373x14_15
private theorem p1373x12_15 : Sum (page 1373) 384 96 63794 := join (a:=384) (n:=32) (m:=64) (z:=233141) (w:=(-169347)) p1373x12_13 p1373x13_15
private theorem p1373x10_15 : Sum (page 1373) 320 160 205134 := join (a:=320) (n:=64) (m:=96) (z:=141340) (w:=63794) p1373x10_12 p1373x12_15
private theorem p1373x15_16 : Sum (page 1373) 480 32 (-206514) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x16_17 : Sum (page 1373) 512 32 176541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x15_17 : Sum (page 1373) 480 64 (-29973) := join (a:=480) (n:=32) (m:=32) (z:=(-206514)) (w:=176541) p1373x15_16 p1373x16_17
private theorem p1373x17_18 : Sum (page 1373) 544 32 (-211731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x18_19 : Sum (page 1373) 576 32 (-4159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x19_20 : Sum (page 1373) 608 25 298760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1373x18_20 : Sum (page 1373) 576 57 294601 := join (a:=576) (n:=32) (m:=25) (z:=(-4159)) (w:=298760) p1373x18_19 p1373x19_20
private theorem p1373x17_20 : Sum (page 1373) 544 89 82870 := join (a:=544) (n:=32) (m:=57) (z:=(-211731)) (w:=294601) p1373x17_18 p1373x18_20
private theorem p1373x15_20 : Sum (page 1373) 480 153 52897 := join (a:=480) (n:=64) (m:=89) (z:=(-29973)) (w:=82870) p1373x15_17 p1373x17_20
private theorem p1373x10_20 : Sum (page 1373) 320 313 258031 := join (a:=320) (n:=160) (m:=153) (z:=205134) (w:=52897) p1373x10_15 p1373x15_20
private theorem p1373x0_20 : Sum (page 1373) 0 633 95204 := join (a:=0) (n:=320) (m:=313) (z:=(-162827)) (w:=258031) p1373x0_10 p1373x10_20
private theorem r1373 : Mixed 1373 1374 := rect_one (certify (K:=1123) (blocks:=633) (s:=12605) (t:=95204) (by decide +kernel) s1373x0_6 p1373x0_20 (by decide +kernel))
private theorem g1373 : Mixed 1374 1381 := from_sparse (skip_interval (n:=7) (w:=0x100e02088801602) (by decide +kernel))
private theorem s1381x0_1 : Sum (candidate 1381) 1 192 3582 := checked (by decide +kernel)
private theorem s1381x1_2 : Sum (candidate 1381) 193 192 (-14324) := checked (by decide +kernel)
private theorem s1381x2_3 : Sum (candidate 1381) 385 192 4384 := checked (by decide +kernel)
private theorem s1381x1_3 : Sum (candidate 1381) 193 384 (-9940) := join (a:=193) (n:=192) (m:=192) (z:=(-14324)) (w:=4384) s1381x1_2 s1381x2_3
private theorem s1381x0_3 : Sum (candidate 1381) 1 576 (-6358) := join (a:=1) (n:=192) (m:=384) (z:=3582) (w:=(-9940)) s1381x0_1 s1381x1_3
private theorem s1381x3_4 : Sum (candidate 1381) 577 192 15913 := checked (by decide +kernel)
private theorem s1381x4_5 : Sum (candidate 1381) 769 192 (-20465) := checked (by decide +kernel)
private theorem s1381x5_6 : Sum (candidate 1381) 961 160 23707 := checked (by decide +kernel)
private theorem s1381x4_6 : Sum (candidate 1381) 769 352 3242 := join (a:=769) (n:=192) (m:=160) (z:=(-20465)) (w:=23707) s1381x4_5 s1381x5_6
private theorem s1381x3_6 : Sum (candidate 1381) 577 544 19155 := join (a:=577) (n:=192) (m:=352) (z:=15913) (w:=3242) s1381x3_4 s1381x4_6
private theorem s1381x0_6 : Sum (candidate 1381) 1 1120 12797 := join (a:=1) (n:=576) (m:=544) (z:=(-6358)) (w:=19155) s1381x0_3 s1381x3_6
private theorem p1381x0_1 : Sum (page 1381) 0 32 667070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x1_2 : Sum (page 1381) 32 32 (-537478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x0_2 : Sum (page 1381) 0 64 129592 := join (a:=0) (n:=32) (m:=32) (z:=667070) (w:=(-537478)) p1381x0_1 p1381x1_2
private theorem p1381x2_3 : Sum (page 1381) 64 32 (-686840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x3_4 : Sum (page 1381) 96 32 487190 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x4_5 : Sum (page 1381) 128 32 72323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x3_5 : Sum (page 1381) 96 64 559513 := join (a:=96) (n:=32) (m:=32) (z:=487190) (w:=72323) p1381x3_4 p1381x4_5
private theorem p1381x2_5 : Sum (page 1381) 64 96 (-127327) := join (a:=64) (n:=32) (m:=64) (z:=(-686840)) (w:=559513) p1381x2_3 p1381x3_5
private theorem p1381x0_5 : Sum (page 1381) 0 160 2265 := join (a:=0) (n:=64) (m:=96) (z:=129592) (w:=(-127327)) p1381x0_2 p1381x2_5
private theorem p1381x5_6 : Sum (page 1381) 160 32 23481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x6_7 : Sum (page 1381) 192 32 (-317307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x5_7 : Sum (page 1381) 160 64 (-293826) := join (a:=160) (n:=32) (m:=32) (z:=23481) (w:=(-317307)) p1381x5_6 p1381x6_7
private theorem p1381x7_8 : Sum (page 1381) 224 32 350192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x8_9 : Sum (page 1381) 256 32 284197 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x9_10 : Sum (page 1381) 288 32 (-504616) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x8_10 : Sum (page 1381) 256 64 (-220419) := join (a:=256) (n:=32) (m:=32) (z:=284197) (w:=(-504616)) p1381x8_9 p1381x9_10
private theorem p1381x7_10 : Sum (page 1381) 224 96 129773 := join (a:=224) (n:=32) (m:=64) (z:=350192) (w:=(-220419)) p1381x7_8 p1381x8_10
private theorem p1381x5_10 : Sum (page 1381) 160 160 (-164053) := join (a:=160) (n:=64) (m:=96) (z:=(-293826)) (w:=129773) p1381x5_7 p1381x7_10
private theorem p1381x0_10 : Sum (page 1381) 0 320 (-161788) := join (a:=0) (n:=160) (m:=160) (z:=2265) (w:=(-164053)) p1381x0_5 p1381x5_10
private theorem p1381x10_11 : Sum (page 1381) 320 32 (-162843) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x11_12 : Sum (page 1381) 352 32 303265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x10_12 : Sum (page 1381) 320 64 140422 := join (a:=320) (n:=32) (m:=32) (z:=(-162843)) (w:=303265) p1381x10_11 p1381x11_12
private theorem p1381x12_13 : Sum (page 1381) 384 32 231831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x13_14 : Sum (page 1381) 416 32 (-7181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x14_15 : Sum (page 1381) 448 32 (-161130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x13_15 : Sum (page 1381) 416 64 (-168311) := join (a:=416) (n:=32) (m:=32) (z:=(-7181)) (w:=(-161130)) p1381x13_14 p1381x14_15
private theorem p1381x12_15 : Sum (page 1381) 384 96 63520 := join (a:=384) (n:=32) (m:=64) (z:=231831) (w:=(-168311)) p1381x12_13 p1381x13_15
private theorem p1381x10_15 : Sum (page 1381) 320 160 203942 := join (a:=320) (n:=64) (m:=96) (z:=140422) (w:=63520) p1381x10_12 p1381x12_15
private theorem p1381x15_16 : Sum (page 1381) 480 32 (-205364) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x16_17 : Sum (page 1381) 512 32 175521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x15_17 : Sum (page 1381) 480 64 (-29843) := join (a:=480) (n:=32) (m:=32) (z:=(-205364)) (w:=175521) p1381x15_16 p1381x16_17
private theorem p1381x17_18 : Sum (page 1381) 544 32 (-210510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x18_19 : Sum (page 1381) 576 32 (-4112) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x19_20 : Sum (page 1381) 608 23 312715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1381x18_20 : Sum (page 1381) 576 55 308603 := join (a:=576) (n:=32) (m:=23) (z:=(-4112)) (w:=312715) p1381x18_19 p1381x19_20
private theorem p1381x17_20 : Sum (page 1381) 544 87 98093 := join (a:=544) (n:=32) (m:=55) (z:=(-210510)) (w:=308603) p1381x17_18 p1381x18_20
private theorem p1381x15_20 : Sum (page 1381) 480 151 68250 := join (a:=480) (n:=64) (m:=87) (z:=(-29843)) (w:=98093) p1381x15_17 p1381x17_20
private theorem p1381x10_20 : Sum (page 1381) 320 311 272192 := join (a:=320) (n:=160) (m:=151) (z:=203942) (w:=68250) p1381x10_15 p1381x15_20
private theorem p1381x0_20 : Sum (page 1381) 0 631 110404 := join (a:=0) (n:=320) (m:=311) (z:=(-161788)) (w:=272192) p1381x0_10 p1381x10_20
private theorem r1381 : Mixed 1381 1382 := rect_one (certify (K:=1120) (blocks:=631) (s:=12797) (t:=110404) (by decide +kernel) s1381x0_6 p1381x0_20 (by decide +kernel))
private theorem g1381 : Mixed 1382 1399 := from_sparse (skip_interval (n:=17) (w:=0x2058101202038401a02018102602028200602) (by decide +kernel))
private theorem s1399x0_1 : Sum (candidate 1399) 1 192 3532 := checked (by decide +kernel)
private theorem s1399x1_2 : Sum (candidate 1399) 193 192 (-12802) := checked (by decide +kernel)
private theorem s1399x2_3 : Sum (candidate 1399) 385 192 3745 := checked (by decide +kernel)
private theorem s1399x1_3 : Sum (candidate 1399) 193 384 (-9057) := join (a:=193) (n:=192) (m:=192) (z:=(-12802)) (w:=3745) s1399x1_2 s1399x2_3
private theorem s1399x0_3 : Sum (candidate 1399) 1 576 (-5525) := join (a:=1) (n:=192) (m:=384) (z:=3532) (w:=(-9057)) s1399x0_1 s1399x1_3
private theorem s1399x3_4 : Sum (candidate 1399) 577 192 12998 := checked (by decide +kernel)
private theorem s1399x4_5 : Sum (candidate 1399) 769 192 (-16532) := checked (by decide +kernel)
private theorem s1399x5_6 : Sum (candidate 1399) 961 153 22475 := checked (by decide +kernel)
private theorem s1399x4_6 : Sum (candidate 1399) 769 345 5943 := join (a:=769) (n:=192) (m:=153) (z:=(-16532)) (w:=22475) s1399x4_5 s1399x5_6
private theorem s1399x3_6 : Sum (candidate 1399) 577 537 18941 := join (a:=577) (n:=192) (m:=345) (z:=12998) (w:=5943) s1399x3_4 s1399x4_6
private theorem s1399x0_6 : Sum (candidate 1399) 1 1113 13416 := join (a:=1) (n:=576) (m:=537) (z:=(-5525)) (w:=18941) s1399x0_3 s1399x3_6
private theorem p1399x0_1 : Sum (page 1399) 0 32 658434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x1_2 : Sum (page 1399) 32 32 (-530554) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x0_2 : Sum (page 1399) 0 64 127880 := join (a:=0) (n:=32) (m:=32) (z:=658434) (w:=(-530554)) p1399x0_1 p1399x1_2
private theorem p1399x2_3 : Sum (page 1399) 64 32 (-678008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x3_4 : Sum (page 1399) 96 32 480832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x4_5 : Sum (page 1399) 128 32 71407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x3_5 : Sum (page 1399) 96 64 552239 := join (a:=96) (n:=32) (m:=32) (z:=480832) (w:=71407) p1399x3_4 p1399x4_5
private theorem p1399x2_5 : Sum (page 1399) 64 96 (-125769) := join (a:=64) (n:=32) (m:=64) (z:=(-678008)) (w:=552239) p1399x2_3 p1399x3_5
private theorem p1399x0_5 : Sum (page 1399) 0 160 2111 := join (a:=0) (n:=64) (m:=96) (z:=127880) (w:=(-125769)) p1399x0_2 p1399x2_5
private theorem p1399x5_6 : Sum (page 1399) 160 32 23242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x6_7 : Sum (page 1399) 192 32 (-313217) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x5_7 : Sum (page 1399) 160 64 (-289975) := join (a:=160) (n:=32) (m:=32) (z:=23242) (w:=(-313217)) p1399x5_6 p1399x6_7
private theorem p1399x7_8 : Sum (page 1399) 224 32 345779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x8_9 : Sum (page 1399) 256 32 280528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x9_10 : Sum (page 1399) 288 32 (-498026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x8_10 : Sum (page 1399) 256 64 (-217498) := join (a:=256) (n:=32) (m:=32) (z:=280528) (w:=(-498026)) p1399x8_9 p1399x9_10
private theorem p1399x7_10 : Sum (page 1399) 224 96 128281 := join (a:=224) (n:=32) (m:=64) (z:=345779) (w:=(-217498)) p1399x7_8 p1399x8_10
private theorem p1399x5_10 : Sum (page 1399) 160 160 (-161694) := join (a:=160) (n:=64) (m:=96) (z:=(-289975)) (w:=128281) p1399x5_7 p1399x7_10
private theorem p1399x0_10 : Sum (page 1399) 0 320 (-159583) := join (a:=0) (n:=160) (m:=160) (z:=2111) (w:=(-161694)) p1399x0_5 p1399x5_10
private theorem p1399x10_11 : Sum (page 1399) 320 32 (-160714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x11_12 : Sum (page 1399) 352 32 299271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x10_12 : Sum (page 1399) 320 64 138557 := join (a:=320) (n:=32) (m:=32) (z:=(-160714)) (w:=299271) p1399x10_11 p1399x11_12
private theorem p1399x12_13 : Sum (page 1399) 384 32 228815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x13_14 : Sum (page 1399) 416 32 (-7132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x14_15 : Sum (page 1399) 448 32 (-159187) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x13_15 : Sum (page 1399) 416 64 (-166319) := join (a:=416) (n:=32) (m:=32) (z:=(-7132)) (w:=(-159187)) p1399x13_14 p1399x14_15
private theorem p1399x12_15 : Sum (page 1399) 384 96 62496 := join (a:=384) (n:=32) (m:=64) (z:=228815) (w:=(-166319)) p1399x12_13 p1399x13_15
private theorem p1399x10_15 : Sum (page 1399) 320 160 201053 := join (a:=320) (n:=64) (m:=96) (z:=138557) (w:=62496) p1399x10_12 p1399x12_15
private theorem p1399x15_16 : Sum (page 1399) 480 32 (-202756) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x16_17 : Sum (page 1399) 512 32 173299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x15_17 : Sum (page 1399) 480 64 (-29457) := join (a:=480) (n:=32) (m:=32) (z:=(-202756)) (w:=173299) p1399x15_16 p1399x16_17
private theorem p1399x17_18 : Sum (page 1399) 544 32 (-207725) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x18_19 : Sum (page 1399) 576 32 (-4079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x19_20 : Sum (page 1399) 608 19 253156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1399x18_20 : Sum (page 1399) 576 51 249077 := join (a:=576) (n:=32) (m:=19) (z:=(-4079)) (w:=253156) p1399x18_19 p1399x19_20
private theorem p1399x17_20 : Sum (page 1399) 544 83 41352 := join (a:=544) (n:=32) (m:=51) (z:=(-207725)) (w:=249077) p1399x17_18 p1399x18_20
private theorem p1399x15_20 : Sum (page 1399) 480 147 11895 := join (a:=480) (n:=64) (m:=83) (z:=(-29457)) (w:=41352) p1399x15_17 p1399x17_20
private theorem p1399x10_20 : Sum (page 1399) 320 307 212948 := join (a:=320) (n:=160) (m:=147) (z:=201053) (w:=11895) p1399x10_15 p1399x15_20
private theorem p1399x0_20 : Sum (page 1399) 0 627 53365 := join (a:=0) (n:=320) (m:=307) (z:=(-159583)) (w:=212948) p1399x0_10 p1399x10_20
private theorem r1399 : Mixed 1399 1400 := rect_one (certify (K:=1113) (blocks:=627) (s:=13416) (t:=53365) (by decide +kernel) s1399x0_6 p1399x0_20 (by decide +kernel))
private theorem g1399 : Mixed 1400 1409 := from_sparse (skip_interval (n:=9) (w:=0xb018080a040b8080608) (by decide +kernel))
private theorem s1409x0_1 : Sum (candidate 1409) 1 192 3337 := checked (by decide +kernel)
private theorem s1409x1_2 : Sum (candidate 1409) 193 192 (-11916) := checked (by decide +kernel)
private theorem s1409x2_3 : Sum (candidate 1409) 385 192 2827 := checked (by decide +kernel)
private theorem s1409x1_3 : Sum (candidate 1409) 193 384 (-9089) := join (a:=193) (n:=192) (m:=192) (z:=(-11916)) (w:=2827) s1409x1_2 s1409x2_3
private theorem s1409x0_3 : Sum (candidate 1409) 1 576 (-5752) := join (a:=1) (n:=192) (m:=384) (z:=3337) (w:=(-9089)) s1409x0_1 s1409x1_3
private theorem s1409x3_4 : Sum (candidate 1409) 577 192 11326 := checked (by decide +kernel)
private theorem s1409x4_5 : Sum (candidate 1409) 769 192 (-14413) := checked (by decide +kernel)
private theorem s1409x5_6 : Sum (candidate 1409) 961 148 22341 := checked (by decide +kernel)
private theorem s1409x4_6 : Sum (candidate 1409) 769 340 7928 := join (a:=769) (n:=192) (m:=148) (z:=(-14413)) (w:=22341) s1409x4_5 s1409x5_6
private theorem s1409x3_6 : Sum (candidate 1409) 577 532 19254 := join (a:=577) (n:=192) (m:=340) (z:=11326) (w:=7928) s1409x3_4 s1409x4_6
private theorem s1409x0_6 : Sum (candidate 1409) 1 1108 13502 := join (a:=1) (n:=576) (m:=532) (z:=(-5752)) (w:=19254) s1409x0_3 s1409x3_6
private theorem p1409x0_1 : Sum (page 1409) 0 32 653841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x1_2 : Sum (page 1409) 32 32 (-526872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x0_2 : Sum (page 1409) 0 64 126969 := join (a:=0) (n:=32) (m:=32) (z:=653841) (w:=(-526872)) p1409x0_1 p1409x1_2
private theorem p1409x2_3 : Sum (page 1409) 64 32 (-673220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x3_4 : Sum (page 1409) 96 32 477491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x4_5 : Sum (page 1409) 128 32 70934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x3_5 : Sum (page 1409) 96 64 548425 := join (a:=96) (n:=32) (m:=32) (z:=477491) (w:=70934) p1409x3_4 p1409x4_5
private theorem p1409x2_5 : Sum (page 1409) 64 96 (-124795) := join (a:=64) (n:=32) (m:=64) (z:=(-673220)) (w:=548425) p1409x2_3 p1409x3_5
private theorem p1409x0_5 : Sum (page 1409) 0 160 2174 := join (a:=0) (n:=64) (m:=96) (z:=126969) (w:=(-124795)) p1409x0_2 p1409x2_5
private theorem p1409x5_6 : Sum (page 1409) 160 32 22967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x6_7 : Sum (page 1409) 192 32 (-310971) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x5_7 : Sum (page 1409) 160 64 (-288004) := join (a:=160) (n:=32) (m:=32) (z:=22967) (w:=(-310971)) p1409x5_6 p1409x6_7
private theorem p1409x7_8 : Sum (page 1409) 224 32 343213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x8_9 : Sum (page 1409) 256 32 278613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x9_10 : Sum (page 1409) 288 32 (-494542) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x8_10 : Sum (page 1409) 256 64 (-215929) := join (a:=256) (n:=32) (m:=32) (z:=278613) (w:=(-494542)) p1409x8_9 p1409x9_10
private theorem p1409x7_10 : Sum (page 1409) 224 96 127284 := join (a:=224) (n:=32) (m:=64) (z:=343213) (w:=(-215929)) p1409x7_8 p1409x8_10
private theorem p1409x5_10 : Sum (page 1409) 160 160 (-160720) := join (a:=160) (n:=64) (m:=96) (z:=(-288004)) (w:=127284) p1409x5_7 p1409x7_10
private theorem p1409x0_10 : Sum (page 1409) 0 320 (-158546) := join (a:=0) (n:=160) (m:=160) (z:=2174) (w:=(-160720)) p1409x0_5 p1409x5_10
private theorem p1409x10_11 : Sum (page 1409) 320 32 (-159491) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x11_12 : Sum (page 1409) 352 32 297247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x10_12 : Sum (page 1409) 320 64 137756 := join (a:=320) (n:=32) (m:=32) (z:=(-159491)) (w:=297247) p1409x10_11 p1409x11_12
private theorem p1409x12_13 : Sum (page 1409) 384 32 227220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x13_14 : Sum (page 1409) 416 32 (-7157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x14_15 : Sum (page 1409) 448 32 (-158014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x13_15 : Sum (page 1409) 416 64 (-165171) := join (a:=416) (n:=32) (m:=32) (z:=(-7157)) (w:=(-158014)) p1409x13_14 p1409x14_15
private theorem p1409x12_15 : Sum (page 1409) 384 96 62049 := join (a:=384) (n:=32) (m:=64) (z:=227220) (w:=(-165171)) p1409x12_13 p1409x13_15
private theorem p1409x10_15 : Sum (page 1409) 320 160 199805 := join (a:=320) (n:=64) (m:=96) (z:=137756) (w:=62049) p1409x10_12 p1409x12_15
private theorem p1409x15_16 : Sum (page 1409) 480 32 (-201235) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x16_17 : Sum (page 1409) 512 32 171972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x15_17 : Sum (page 1409) 480 64 (-29263) := join (a:=480) (n:=32) (m:=32) (z:=(-201235)) (w:=171972) p1409x15_16 p1409x16_17
private theorem p1409x17_18 : Sum (page 1409) 544 32 (-206324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x18_19 : Sum (page 1409) 576 32 (-4095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x19_20 : Sum (page 1409) 608 17 240322 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1409x18_20 : Sum (page 1409) 576 49 236227 := join (a:=576) (n:=32) (m:=17) (z:=(-4095)) (w:=240322) p1409x18_19 p1409x19_20
private theorem p1409x17_20 : Sum (page 1409) 544 81 29903 := join (a:=544) (n:=32) (m:=49) (z:=(-206324)) (w:=236227) p1409x17_18 p1409x18_20
private theorem p1409x15_20 : Sum (page 1409) 480 145 640 := join (a:=480) (n:=64) (m:=81) (z:=(-29263)) (w:=29903) p1409x15_17 p1409x17_20
private theorem p1409x10_20 : Sum (page 1409) 320 305 200445 := join (a:=320) (n:=160) (m:=145) (z:=199805) (w:=640) p1409x10_15 p1409x15_20
private theorem p1409x0_20 : Sum (page 1409) 0 625 41899 := join (a:=0) (n:=320) (m:=305) (z:=(-158546)) (w:=200445) p1409x0_10 p1409x10_20
private theorem r1409 : Mixed 1409 1410 := rect_one (certify (K:=1108) (blocks:=625) (s:=13502) (t:=41899) (by decide +kernel) s1409x0_6 p1409x0_20 (by decide +kernel))
private theorem g1409 : Mixed 1410 1423 := from_sparse (skip_interval (n:=13) (w:=0x20e8100602068200a02048102202) (by decide +kernel))
private theorem s1423x0_1 : Sum (candidate 1423) 1 192 2768 := checked (by decide +kernel)
private theorem s1423x1_2 : Sum (candidate 1423) 193 192 (-10362) := checked (by decide +kernel)
private theorem s1423x2_3 : Sum (candidate 1423) 385 192 1371 := checked (by decide +kernel)
private theorem s1423x1_3 : Sum (candidate 1423) 193 384 (-8991) := join (a:=193) (n:=192) (m:=192) (z:=(-10362)) (w:=1371) s1423x1_2 s1423x2_3
private theorem s1423x0_3 : Sum (candidate 1423) 1 576 (-6223) := join (a:=1) (n:=192) (m:=384) (z:=2768) (w:=(-8991)) s1423x0_1 s1423x1_3
private theorem s1423x3_4 : Sum (candidate 1423) 577 192 9934 := checked (by decide +kernel)
private theorem s1423x4_5 : Sum (candidate 1423) 769 192 (-12068) := checked (by decide +kernel)
private theorem s1423x5_6 : Sum (candidate 1423) 961 143 21527 := checked (by decide +kernel)
private theorem s1423x4_6 : Sum (candidate 1423) 769 335 9459 := join (a:=769) (n:=192) (m:=143) (z:=(-12068)) (w:=21527) s1423x4_5 s1423x5_6
private theorem s1423x3_6 : Sum (candidate 1423) 577 527 19393 := join (a:=577) (n:=192) (m:=335) (z:=9934) (w:=9459) s1423x3_4 s1423x4_6
private theorem s1423x0_6 : Sum (candidate 1423) 1 1103 13170 := join (a:=1) (n:=576) (m:=527) (z:=(-6223)) (w:=19393) s1423x0_3 s1423x3_6
private theorem p1423x0_1 : Sum (page 1423) 0 32 647430 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x1_2 : Sum (page 1423) 32 32 (-521658) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x0_2 : Sum (page 1423) 0 64 125772 := join (a:=0) (n:=32) (m:=32) (z:=647430) (w:=(-521658)) p1423x0_1 p1423x1_2
private theorem p1423x2_3 : Sum (page 1423) 64 32 (-666572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x3_4 : Sum (page 1423) 96 32 472775 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x4_5 : Sum (page 1423) 128 32 70229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x3_5 : Sum (page 1423) 96 64 543004 := join (a:=96) (n:=32) (m:=32) (z:=472775) (w:=70229) p1423x3_4 p1423x4_5
private theorem p1423x2_5 : Sum (page 1423) 64 96 (-123568) := join (a:=64) (n:=32) (m:=64) (z:=(-666572)) (w:=543004) p1423x2_3 p1423x3_5
private theorem p1423x0_5 : Sum (page 1423) 0 160 2204 := join (a:=0) (n:=64) (m:=96) (z:=125772) (w:=(-123568)) p1423x0_2 p1423x2_5
private theorem p1423x5_6 : Sum (page 1423) 160 32 22766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x6_7 : Sum (page 1423) 192 32 (-307879) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x5_7 : Sum (page 1423) 160 64 (-285113) := join (a:=160) (n:=32) (m:=32) (z:=22766) (w:=(-307879)) p1423x5_6 p1423x6_7
private theorem p1423x7_8 : Sum (page 1423) 224 32 339943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x8_9 : Sum (page 1423) 256 32 275778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x9_10 : Sum (page 1423) 288 32 (-489655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x8_10 : Sum (page 1423) 256 64 (-213877) := join (a:=256) (n:=32) (m:=32) (z:=275778) (w:=(-489655)) p1423x8_9 p1423x9_10
private theorem p1423x7_10 : Sum (page 1423) 224 96 126066 := join (a:=224) (n:=32) (m:=64) (z:=339943) (w:=(-213877)) p1423x7_8 p1423x8_10
private theorem p1423x5_10 : Sum (page 1423) 160 160 (-159047) := join (a:=160) (n:=64) (m:=96) (z:=(-285113)) (w:=126066) p1423x5_7 p1423x7_10
private theorem p1423x0_10 : Sum (page 1423) 0 320 (-156843) := join (a:=0) (n:=160) (m:=160) (z:=2204) (w:=(-159047)) p1423x0_5 p1423x5_10
private theorem p1423x10_11 : Sum (page 1423) 320 32 (-158039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x11_12 : Sum (page 1423) 352 32 294259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x10_12 : Sum (page 1423) 320 64 136220 := join (a:=320) (n:=32) (m:=32) (z:=(-158039)) (w:=294259) p1423x10_11 p1423x11_12
private theorem p1423x12_13 : Sum (page 1423) 384 32 224954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x13_14 : Sum (page 1423) 416 32 (-7023) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x14_15 : Sum (page 1423) 448 32 (-156432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x13_15 : Sum (page 1423) 416 64 (-163455) := join (a:=416) (n:=32) (m:=32) (z:=(-7023)) (w:=(-156432)) p1423x13_14 p1423x14_15
private theorem p1423x12_15 : Sum (page 1423) 384 96 61499 := join (a:=384) (n:=32) (m:=64) (z:=224954) (w:=(-163455)) p1423x12_13 p1423x13_15
private theorem p1423x10_15 : Sum (page 1423) 320 160 197719 := join (a:=320) (n:=64) (m:=96) (z:=136220) (w:=61499) p1423x10_12 p1423x12_15
private theorem p1423x15_16 : Sum (page 1423) 480 32 (-199283) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x16_17 : Sum (page 1423) 512 32 170318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x15_17 : Sum (page 1423) 480 64 (-28965) := join (a:=480) (n:=32) (m:=32) (z:=(-199283)) (w:=170318) p1423x15_16 p1423x16_17
private theorem p1423x17_18 : Sum (page 1423) 544 32 (-204246) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x18_19 : Sum (page 1423) 576 32 (-4043) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x19_20 : Sum (page 1423) 608 14 145707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1423x18_20 : Sum (page 1423) 576 46 141664 := join (a:=576) (n:=32) (m:=14) (z:=(-4043)) (w:=145707) p1423x18_19 p1423x19_20
private theorem p1423x17_20 : Sum (page 1423) 544 78 (-62582) := join (a:=544) (n:=32) (m:=46) (z:=(-204246)) (w:=141664) p1423x17_18 p1423x18_20
private theorem p1423x15_20 : Sum (page 1423) 480 142 (-91547) := join (a:=480) (n:=64) (m:=78) (z:=(-28965)) (w:=(-62582)) p1423x15_17 p1423x17_20
private theorem p1423x10_20 : Sum (page 1423) 320 302 106172 := join (a:=320) (n:=160) (m:=142) (z:=197719) (w:=(-91547)) p1423x10_15 p1423x15_20
private theorem p1423x0_20 : Sum (page 1423) 0 622 (-50671) := join (a:=0) (n:=320) (m:=302) (z:=(-156843)) (w:=106172) p1423x0_10 p1423x10_20
private theorem r1423 : Mixed 1423 1424 := rect_one (certify (K:=1103) (blocks:=622) (s:=13170) (t:=(-50671)) (by decide +kernel) s1423x0_6 p1423x0_20 (by decide +kernel))
private theorem g1423 : Mixed 1424 1427 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s1427x0_1 : Sum (candidate 1427) 1 192 3272 := checked (by decide +kernel)
private theorem s1427x1_2 : Sum (candidate 1427) 193 192 (-10128) := checked (by decide +kernel)
private theorem s1427x2_3 : Sum (candidate 1427) 385 192 699 := checked (by decide +kernel)
private theorem s1427x1_3 : Sum (candidate 1427) 193 384 (-9429) := join (a:=193) (n:=192) (m:=192) (z:=(-10128)) (w:=699) s1427x1_2 s1427x2_3
private theorem s1427x0_3 : Sum (candidate 1427) 1 576 (-6157) := join (a:=1) (n:=192) (m:=384) (z:=3272) (w:=(-9429)) s1427x0_1 s1427x1_3
private theorem s1427x3_4 : Sum (candidate 1427) 577 192 9682 := checked (by decide +kernel)
private theorem s1427x4_5 : Sum (candidate 1427) 769 192 (-11704) := checked (by decide +kernel)
private theorem s1427x5_6 : Sum (candidate 1427) 961 142 21265 := checked (by decide +kernel)
private theorem s1427x4_6 : Sum (candidate 1427) 769 334 9561 := join (a:=769) (n:=192) (m:=142) (z:=(-11704)) (w:=21265) s1427x4_5 s1427x5_6
private theorem s1427x3_6 : Sum (candidate 1427) 577 526 19243 := join (a:=577) (n:=192) (m:=334) (z:=9682) (w:=9561) s1427x3_4 s1427x4_6
private theorem s1427x0_6 : Sum (candidate 1427) 1 1102 13086 := join (a:=1) (n:=576) (m:=526) (z:=(-6157)) (w:=19243) s1427x0_3 s1427x3_6
private theorem p1427x0_1 : Sum (page 1427) 0 32 645516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x1_2 : Sum (page 1427) 32 32 (-520192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x0_2 : Sum (page 1427) 0 64 125324 := join (a:=0) (n:=32) (m:=32) (z:=645516) (w:=(-520192)) p1427x0_1 p1427x1_2
private theorem p1427x2_3 : Sum (page 1427) 64 32 (-664675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x3_4 : Sum (page 1427) 96 32 471451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x4_5 : Sum (page 1427) 128 32 70014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x3_5 : Sum (page 1427) 96 64 541465 := join (a:=96) (n:=32) (m:=32) (z:=471451) (w:=70014) p1427x3_4 p1427x4_5
private theorem p1427x2_5 : Sum (page 1427) 64 96 (-123210) := join (a:=64) (n:=32) (m:=64) (z:=(-664675)) (w:=541465) p1427x2_3 p1427x3_5
private theorem p1427x0_5 : Sum (page 1427) 0 160 2114 := join (a:=0) (n:=64) (m:=96) (z:=125324) (w:=(-123210)) p1427x0_2 p1427x2_5
private theorem p1427x5_6 : Sum (page 1427) 160 32 22686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x6_7 : Sum (page 1427) 192 32 (-307054) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x5_7 : Sum (page 1427) 160 64 (-284368) := join (a:=160) (n:=32) (m:=32) (z:=22686) (w:=(-307054)) p1427x5_6 p1427x6_7
private theorem p1427x7_8 : Sum (page 1427) 224 32 338976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x8_9 : Sum (page 1427) 256 32 275090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x9_10 : Sum (page 1427) 288 32 (-488298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x8_10 : Sum (page 1427) 256 64 (-213208) := join (a:=256) (n:=32) (m:=32) (z:=275090) (w:=(-488298)) p1427x8_9 p1427x9_10
private theorem p1427x7_10 : Sum (page 1427) 224 96 125768 := join (a:=224) (n:=32) (m:=64) (z:=338976) (w:=(-213208)) p1427x7_8 p1427x8_10
private theorem p1427x5_10 : Sum (page 1427) 160 160 (-158600) := join (a:=160) (n:=64) (m:=96) (z:=(-284368)) (w:=125768) p1427x5_7 p1427x7_10
private theorem p1427x0_10 : Sum (page 1427) 0 320 (-156486) := join (a:=0) (n:=160) (m:=160) (z:=2114) (w:=(-158600)) p1427x0_5 p1427x5_10
private theorem p1427x10_11 : Sum (page 1427) 320 32 (-157544) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x11_12 : Sum (page 1427) 352 32 293517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x10_12 : Sum (page 1427) 320 64 135973 := join (a:=320) (n:=32) (m:=32) (z:=(-157544)) (w:=293517) p1427x10_11 p1427x11_12
private theorem p1427x12_13 : Sum (page 1427) 384 32 224354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x13_14 : Sum (page 1427) 416 32 (-6992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x14_15 : Sum (page 1427) 448 32 (-156062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x13_15 : Sum (page 1427) 416 64 (-163054) := join (a:=416) (n:=32) (m:=32) (z:=(-6992)) (w:=(-156062)) p1427x13_14 p1427x14_15
private theorem p1427x12_15 : Sum (page 1427) 384 96 61300 := join (a:=384) (n:=32) (m:=64) (z:=224354) (w:=(-163054)) p1427x12_13 p1427x13_15
private theorem p1427x10_15 : Sum (page 1427) 320 160 197273 := join (a:=320) (n:=64) (m:=96) (z:=135973) (w:=61300) p1427x10_12 p1427x12_15
private theorem p1427x15_16 : Sum (page 1427) 480 32 (-198724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x16_17 : Sum (page 1427) 512 32 169886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x15_17 : Sum (page 1427) 480 64 (-28838) := join (a:=480) (n:=32) (m:=32) (z:=(-198724)) (w:=169886) p1427x15_16 p1427x16_17
private theorem p1427x17_18 : Sum (page 1427) 544 32 (-203735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x18_19 : Sum (page 1427) 576 32 (-4040) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x19_20 : Sum (page 1427) 608 13 137559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1427x18_20 : Sum (page 1427) 576 45 133519 := join (a:=576) (n:=32) (m:=13) (z:=(-4040)) (w:=137559) p1427x18_19 p1427x19_20
private theorem p1427x17_20 : Sum (page 1427) 544 77 (-70216) := join (a:=544) (n:=32) (m:=45) (z:=(-203735)) (w:=133519) p1427x17_18 p1427x18_20
private theorem p1427x15_20 : Sum (page 1427) 480 141 (-99054) := join (a:=480) (n:=64) (m:=77) (z:=(-28838)) (w:=(-70216)) p1427x15_17 p1427x17_20
private theorem p1427x10_20 : Sum (page 1427) 320 301 98219 := join (a:=320) (n:=160) (m:=141) (z:=197273) (w:=(-99054)) p1427x10_15 p1427x15_20
private theorem p1427x0_20 : Sum (page 1427) 0 621 (-58267) := join (a:=0) (n:=320) (m:=301) (z:=(-156486)) (w:=98219) p1427x0_10 p1427x10_20
private theorem r1427 : Mixed 1427 1428 := rect_one (certify (K:=1102) (blocks:=621) (s:=13086) (t:=(-58267)) (by decide +kernel) s1427x0_6 p1427x0_20 (by decide +kernel))
private theorem g1427 : Mixed 1428 1429 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s1429x0_1 : Sum (candidate 1429) 1 192 3114 := checked (by decide +kernel)
private theorem s1429x1_2 : Sum (candidate 1429) 193 192 (-10226) := checked (by decide +kernel)
private theorem s1429x2_3 : Sum (candidate 1429) 385 192 506 := checked (by decide +kernel)
private theorem s1429x1_3 : Sum (candidate 1429) 193 384 (-9720) := join (a:=193) (n:=192) (m:=192) (z:=(-10226)) (w:=506) s1429x1_2 s1429x2_3
private theorem s1429x0_3 : Sum (candidate 1429) 1 576 (-6606) := join (a:=1) (n:=192) (m:=384) (z:=3114) (w:=(-9720)) s1429x0_1 s1429x1_3
private theorem s1429x3_4 : Sum (candidate 1429) 577 192 9550 := checked (by decide +kernel)
private theorem s1429x4_5 : Sum (candidate 1429) 769 192 (-11205) := checked (by decide +kernel)
private theorem s1429x5_6 : Sum (candidate 1429) 961 142 21146 := checked (by decide +kernel)
private theorem s1429x4_6 : Sum (candidate 1429) 769 334 9941 := join (a:=769) (n:=192) (m:=142) (z:=(-11205)) (w:=21146) s1429x4_5 s1429x5_6
private theorem s1429x3_6 : Sum (candidate 1429) 577 526 19491 := join (a:=577) (n:=192) (m:=334) (z:=9550) (w:=9941) s1429x3_4 s1429x4_6
private theorem s1429x0_6 : Sum (candidate 1429) 1 1102 12885 := join (a:=1) (n:=576) (m:=526) (z:=(-6606)) (w:=19491) s1429x0_3 s1429x3_6
private theorem p1429x0_1 : Sum (page 1429) 0 32 644695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x1_2 : Sum (page 1429) 32 32 (-519536) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x0_2 : Sum (page 1429) 0 64 125159 := join (a:=0) (n:=32) (m:=32) (z:=644695) (w:=(-519536)) p1429x0_1 p1429x1_2
private theorem p1429x2_3 : Sum (page 1429) 64 32 (-663799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x3_4 : Sum (page 1429) 96 32 470842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x4_5 : Sum (page 1429) 128 32 70008 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x3_5 : Sum (page 1429) 96 64 540850 := join (a:=96) (n:=32) (m:=32) (z:=470842) (w:=70008) p1429x3_4 p1429x4_5
private theorem p1429x2_5 : Sum (page 1429) 64 96 (-122949) := join (a:=64) (n:=32) (m:=64) (z:=(-663799)) (w:=540850) p1429x2_3 p1429x3_5
private theorem p1429x0_5 : Sum (page 1429) 0 160 2210 := join (a:=0) (n:=64) (m:=96) (z:=125159) (w:=(-122949)) p1429x0_2 p1429x2_5
private theorem p1429x5_6 : Sum (page 1429) 160 32 22701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x6_7 : Sum (page 1429) 192 32 (-306633) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x5_7 : Sum (page 1429) 160 64 (-283932) := join (a:=160) (n:=32) (m:=32) (z:=22701) (w:=(-306633)) p1429x5_6 p1429x6_7
private theorem p1429x7_8 : Sum (page 1429) 224 32 338452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x8_9 : Sum (page 1429) 256 32 274630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x9_10 : Sum (page 1429) 288 32 (-487644) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x8_10 : Sum (page 1429) 256 64 (-213014) := join (a:=256) (n:=32) (m:=32) (z:=274630) (w:=(-487644)) p1429x8_9 p1429x9_10
private theorem p1429x7_10 : Sum (page 1429) 224 96 125438 := join (a:=224) (n:=32) (m:=64) (z:=338452) (w:=(-213014)) p1429x7_8 p1429x8_10
private theorem p1429x5_10 : Sum (page 1429) 160 160 (-158494) := join (a:=160) (n:=64) (m:=96) (z:=(-283932)) (w:=125438) p1429x5_7 p1429x7_10
private theorem p1429x0_10 : Sum (page 1429) 0 320 (-156284) := join (a:=0) (n:=160) (m:=160) (z:=2210) (w:=(-158494)) p1429x0_5 p1429x5_10
private theorem p1429x10_11 : Sum (page 1429) 320 32 (-157238) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x11_12 : Sum (page 1429) 352 32 293071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x10_12 : Sum (page 1429) 320 64 135833 := join (a:=320) (n:=32) (m:=32) (z:=(-157238)) (w:=293071) p1429x10_11 p1429x11_12
private theorem p1429x12_13 : Sum (page 1429) 384 32 223980 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x13_14 : Sum (page 1429) 416 32 (-6988) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x14_15 : Sum (page 1429) 448 32 (-155821) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x13_15 : Sum (page 1429) 416 64 (-162809) := join (a:=416) (n:=32) (m:=32) (z:=(-6988)) (w:=(-155821)) p1429x13_14 p1429x14_15
private theorem p1429x12_15 : Sum (page 1429) 384 96 61171 := join (a:=384) (n:=32) (m:=64) (z:=223980) (w:=(-162809)) p1429x12_13 p1429x13_15
private theorem p1429x10_15 : Sum (page 1429) 320 160 197004 := join (a:=320) (n:=64) (m:=96) (z:=135833) (w:=61171) p1429x10_12 p1429x12_15
private theorem p1429x15_16 : Sum (page 1429) 480 32 (-198439) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x16_17 : Sum (page 1429) 512 32 169637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x15_17 : Sum (page 1429) 480 64 (-28802) := join (a:=480) (n:=32) (m:=32) (z:=(-198439)) (w:=169637) p1429x15_16 p1429x16_17
private theorem p1429x17_18 : Sum (page 1429) 544 32 (-203355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x18_19 : Sum (page 1429) 576 32 (-3979) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x19_20 : Sum (page 1429) 608 12 141758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1429x18_20 : Sum (page 1429) 576 44 137779 := join (a:=576) (n:=32) (m:=12) (z:=(-3979)) (w:=141758) p1429x18_19 p1429x19_20
private theorem p1429x17_20 : Sum (page 1429) 544 76 (-65576) := join (a:=544) (n:=32) (m:=44) (z:=(-203355)) (w:=137779) p1429x17_18 p1429x18_20
private theorem p1429x15_20 : Sum (page 1429) 480 140 (-94378) := join (a:=480) (n:=64) (m:=76) (z:=(-28802)) (w:=(-65576)) p1429x15_17 p1429x17_20
private theorem p1429x10_20 : Sum (page 1429) 320 300 102626 := join (a:=320) (n:=160) (m:=140) (z:=197004) (w:=(-94378)) p1429x10_15 p1429x15_20
private theorem p1429x0_20 : Sum (page 1429) 0 620 (-53658) := join (a:=0) (n:=320) (m:=300) (z:=(-156284)) (w:=102626) p1429x0_10 p1429x10_20
private theorem r1429 : Mixed 1429 1430 := rect_one (certify (K:=1102) (blocks:=620) (s:=12885) (t:=(-53658)) (by decide +kernel) s1429x0_6 p1429x0_20 (by decide +kernel))
private theorem g1429 : Mixed 1430 1433 := from_sparse (skip_interval (n:=3) (w:=0x203602) (by decide +kernel))
private theorem s1433x0_1 : Sum (candidate 1433) 1 192 3473 := checked (by decide +kernel)
private theorem s1433x1_2 : Sum (candidate 1433) 193 192 (-9589) := checked (by decide +kernel)
private theorem s1433x2_3 : Sum (candidate 1433) 385 192 69 := checked (by decide +kernel)
private theorem s1433x1_3 : Sum (candidate 1433) 193 384 (-9520) := join (a:=193) (n:=192) (m:=192) (z:=(-9589)) (w:=69) s1433x1_2 s1433x2_3
private theorem s1433x0_3 : Sum (candidate 1433) 1 576 (-6047) := join (a:=1) (n:=192) (m:=384) (z:=3473) (w:=(-9520)) s1433x0_1 s1433x1_3
private theorem s1433x3_4 : Sum (candidate 1433) 577 192 8973 := checked (by decide +kernel)
private theorem s1433x4_5 : Sum (candidate 1433) 769 192 (-10558) := checked (by decide +kernel)
private theorem s1433x5_6 : Sum (candidate 1433) 961 139 20924 := checked (by decide +kernel)
private theorem s1433x4_6 : Sum (candidate 1433) 769 331 10366 := join (a:=769) (n:=192) (m:=139) (z:=(-10558)) (w:=20924) s1433x4_5 s1433x5_6
private theorem s1433x3_6 : Sum (candidate 1433) 577 523 19339 := join (a:=577) (n:=192) (m:=331) (z:=8973) (w:=10366) s1433x3_4 s1433x4_6
private theorem s1433x0_6 : Sum (candidate 1433) 1 1099 13292 := join (a:=1) (n:=576) (m:=523) (z:=(-6047)) (w:=19339) s1433x0_3 s1433x3_6
private theorem p1433x0_1 : Sum (page 1433) 0 32 642842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x1_2 : Sum (page 1433) 32 32 (-518063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x0_2 : Sum (page 1433) 0 64 124779 := join (a:=0) (n:=32) (m:=32) (z:=642842) (w:=(-518063)) p1433x0_1 p1433x1_2
private theorem p1433x2_3 : Sum (page 1433) 64 32 (-661939) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x3_4 : Sum (page 1433) 96 32 469438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x4_5 : Sum (page 1433) 128 32 69692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x3_5 : Sum (page 1433) 96 64 539130 := join (a:=96) (n:=32) (m:=32) (z:=469438) (w:=69692) p1433x3_4 p1433x4_5
private theorem p1433x2_5 : Sum (page 1433) 64 96 (-122809) := join (a:=64) (n:=32) (m:=64) (z:=(-661939)) (w:=539130) p1433x2_3 p1433x3_5
private theorem p1433x0_5 : Sum (page 1433) 0 160 1970 := join (a:=0) (n:=64) (m:=96) (z:=124779) (w:=(-122809)) p1433x0_2 p1433x2_5
private theorem p1433x5_6 : Sum (page 1433) 160 32 22521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x6_7 : Sum (page 1433) 192 32 (-305779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x5_7 : Sum (page 1433) 160 64 (-283258) := join (a:=160) (n:=32) (m:=32) (z:=22521) (w:=(-305779)) p1433x5_6 p1433x6_7
private theorem p1433x7_8 : Sum (page 1433) 224 32 337545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x8_9 : Sum (page 1433) 256 32 273930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x9_10 : Sum (page 1433) 288 32 (-486253) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x8_10 : Sum (page 1433) 256 64 (-212323) := join (a:=256) (n:=32) (m:=32) (z:=273930) (w:=(-486253)) p1433x8_9 p1433x9_10
private theorem p1433x7_10 : Sum (page 1433) 224 96 125222 := join (a:=224) (n:=32) (m:=64) (z:=337545) (w:=(-212323)) p1433x7_8 p1433x8_10
private theorem p1433x5_10 : Sum (page 1433) 160 160 (-158036) := join (a:=160) (n:=64) (m:=96) (z:=(-283258)) (w:=125222) p1433x5_7 p1433x7_10
private theorem p1433x0_10 : Sum (page 1433) 0 320 (-156066) := join (a:=0) (n:=160) (m:=160) (z:=1970) (w:=(-158036)) p1433x0_5 p1433x5_10
private theorem p1433x10_11 : Sum (page 1433) 320 32 (-156823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x11_12 : Sum (page 1433) 352 32 292264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x10_12 : Sum (page 1433) 320 64 135441 := join (a:=320) (n:=32) (m:=32) (z:=(-156823)) (w:=292264) p1433x10_11 p1433x11_12
private theorem p1433x12_13 : Sum (page 1433) 384 32 223403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x13_14 : Sum (page 1433) 416 32 (-6985) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x14_15 : Sum (page 1433) 448 32 (-155380) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x13_15 : Sum (page 1433) 416 64 (-162365) := join (a:=416) (n:=32) (m:=32) (z:=(-6985)) (w:=(-155380)) p1433x13_14 p1433x14_15
private theorem p1433x12_15 : Sum (page 1433) 384 96 61038 := join (a:=384) (n:=32) (m:=64) (z:=223403) (w:=(-162365)) p1433x12_13 p1433x13_15
private theorem p1433x10_15 : Sum (page 1433) 320 160 196479 := join (a:=320) (n:=64) (m:=96) (z:=135441) (w:=61038) p1433x10_12 p1433x12_15
private theorem p1433x15_16 : Sum (page 1433) 480 32 (-197886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x16_17 : Sum (page 1433) 512 32 169137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x15_17 : Sum (page 1433) 480 64 (-28749) := join (a:=480) (n:=32) (m:=32) (z:=(-197886)) (w:=169137) p1433x15_16 p1433x16_17
private theorem p1433x17_18 : Sum (page 1433) 544 32 (-202932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x18_19 : Sum (page 1433) 576 32 (-4050) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x19_20 : Sum (page 1433) 608 12 141364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1433x18_20 : Sum (page 1433) 576 44 137314 := join (a:=576) (n:=32) (m:=12) (z:=(-4050)) (w:=141364) p1433x18_19 p1433x19_20
private theorem p1433x17_20 : Sum (page 1433) 544 76 (-65618) := join (a:=544) (n:=32) (m:=44) (z:=(-202932)) (w:=137314) p1433x17_18 p1433x18_20
private theorem p1433x15_20 : Sum (page 1433) 480 140 (-94367) := join (a:=480) (n:=64) (m:=76) (z:=(-28749)) (w:=(-65618)) p1433x15_17 p1433x17_20
private theorem p1433x10_20 : Sum (page 1433) 320 300 102112 := join (a:=320) (n:=160) (m:=140) (z:=196479) (w:=(-94367)) p1433x10_15 p1433x15_20
private theorem p1433x0_20 : Sum (page 1433) 0 620 (-53954) := join (a:=0) (n:=320) (m:=300) (z:=(-156066)) (w:=102112) p1433x0_10 p1433x10_20
private theorem r1433 : Mixed 1433 1434 := rect_one (certify (K:=1099) (blocks:=620) (s:=13292) (t:=(-53954)) (by decide +kernel) s1433x0_6 p1433x0_20 (by decide +kernel))
private theorem g1433 : Mixed 1434 1439 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s1439x0_1 : Sum (candidate 1439) 1 192 3483 := checked (by decide +kernel)
private theorem s1439x1_2 : Sum (candidate 1439) 193 192 (-9123) := checked (by decide +kernel)
private theorem s1439x2_3 : Sum (candidate 1439) 385 192 (-838) := checked (by decide +kernel)
private theorem s1439x1_3 : Sum (candidate 1439) 193 384 (-9961) := join (a:=193) (n:=192) (m:=192) (z:=(-9123)) (w:=(-838)) s1439x1_2 s1439x2_3
private theorem s1439x0_3 : Sum (candidate 1439) 1 576 (-6478) := join (a:=1) (n:=192) (m:=384) (z:=3483) (w:=(-9961)) s1439x0_1 s1439x1_3
private theorem s1439x3_4 : Sum (candidate 1439) 577 192 8385 := checked (by decide +kernel)
private theorem s1439x4_5 : Sum (candidate 1439) 769 192 (-9800) := checked (by decide +kernel)
private theorem s1439x5_6 : Sum (candidate 1439) 961 138 20499 := checked (by decide +kernel)
private theorem s1439x4_6 : Sum (candidate 1439) 769 330 10699 := join (a:=769) (n:=192) (m:=138) (z:=(-9800)) (w:=20499) s1439x4_5 s1439x5_6
private theorem s1439x3_6 : Sum (candidate 1439) 577 522 19084 := join (a:=577) (n:=192) (m:=330) (z:=8385) (w:=10699) s1439x3_4 s1439x4_6
private theorem s1439x0_6 : Sum (candidate 1439) 1 1098 12606 := join (a:=1) (n:=576) (m:=522) (z:=(-6478)) (w:=19084) s1439x0_3 s1439x3_6
private theorem p1439x0_1 : Sum (page 1439) 0 32 640141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x1_2 : Sum (page 1439) 32 32 (-515850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x0_2 : Sum (page 1439) 0 64 124291 := join (a:=0) (n:=32) (m:=32) (z:=640141) (w:=(-515850)) p1439x0_1 p1439x1_2
private theorem p1439x2_3 : Sum (page 1439) 64 32 (-659111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x3_4 : Sum (page 1439) 96 32 467583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x4_5 : Sum (page 1439) 128 32 69385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x3_5 : Sum (page 1439) 96 64 536968 := join (a:=96) (n:=32) (m:=32) (z:=467583) (w:=69385) p1439x3_4 p1439x4_5
private theorem p1439x2_5 : Sum (page 1439) 64 96 (-122143) := join (a:=64) (n:=32) (m:=64) (z:=(-659111)) (w:=536968) p1439x2_3 p1439x3_5
private theorem p1439x0_5 : Sum (page 1439) 0 160 2148 := join (a:=0) (n:=64) (m:=96) (z:=124291) (w:=(-122143)) p1439x0_2 p1439x2_5
private theorem p1439x5_6 : Sum (page 1439) 160 32 22578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x6_7 : Sum (page 1439) 192 32 (-304553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x5_7 : Sum (page 1439) 160 64 (-281975) := join (a:=160) (n:=32) (m:=32) (z:=22578) (w:=(-304553)) p1439x5_6 p1439x6_7
private theorem p1439x7_8 : Sum (page 1439) 224 32 336117 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x8_9 : Sum (page 1439) 256 32 272747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x9_10 : Sum (page 1439) 288 32 (-484220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x8_10 : Sum (page 1439) 256 64 (-211473) := join (a:=256) (n:=32) (m:=32) (z:=272747) (w:=(-484220)) p1439x8_9 p1439x9_10
private theorem p1439x7_10 : Sum (page 1439) 224 96 124644 := join (a:=224) (n:=32) (m:=64) (z:=336117) (w:=(-211473)) p1439x7_8 p1439x8_10
private theorem p1439x5_10 : Sum (page 1439) 160 160 (-157331) := join (a:=160) (n:=64) (m:=96) (z:=(-281975)) (w:=124644) p1439x5_7 p1439x7_10
private theorem p1439x0_10 : Sum (page 1439) 0 320 (-155183) := join (a:=0) (n:=160) (m:=160) (z:=2148) (w:=(-157331)) p1439x0_5 p1439x5_10
private theorem p1439x10_11 : Sum (page 1439) 320 32 (-156234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x11_12 : Sum (page 1439) 352 32 291046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x10_12 : Sum (page 1439) 320 64 134812 := join (a:=320) (n:=32) (m:=32) (z:=(-156234)) (w:=291046) p1439x10_11 p1439x11_12
private theorem p1439x12_13 : Sum (page 1439) 384 32 222595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x13_14 : Sum (page 1439) 416 32 (-6883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x14_15 : Sum (page 1439) 448 32 (-154720) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x13_15 : Sum (page 1439) 416 64 (-161603) := join (a:=416) (n:=32) (m:=32) (z:=(-6883)) (w:=(-154720)) p1439x13_14 p1439x14_15
private theorem p1439x12_15 : Sum (page 1439) 384 96 60992 := join (a:=384) (n:=32) (m:=64) (z:=222595) (w:=(-161603)) p1439x12_13 p1439x13_15
private theorem p1439x10_15 : Sum (page 1439) 320 160 195804 := join (a:=320) (n:=64) (m:=96) (z:=134812) (w:=60992) p1439x10_12 p1439x12_15
private theorem p1439x15_16 : Sum (page 1439) 480 32 (-197089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x16_17 : Sum (page 1439) 512 32 168471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x15_17 : Sum (page 1439) 480 64 (-28618) := join (a:=480) (n:=32) (m:=32) (z:=(-197089)) (w:=168471) p1439x15_16 p1439x16_17
private theorem p1439x17_18 : Sum (page 1439) 544 32 (-202063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x18_19 : Sum (page 1439) 576 32 (-3929) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x19_20 : Sum (page 1439) 608 10 149542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1439x18_20 : Sum (page 1439) 576 42 145613 := join (a:=576) (n:=32) (m:=10) (z:=(-3929)) (w:=149542) p1439x18_19 p1439x19_20
private theorem p1439x17_20 : Sum (page 1439) 544 74 (-56450) := join (a:=544) (n:=32) (m:=42) (z:=(-202063)) (w:=145613) p1439x17_18 p1439x18_20
private theorem p1439x15_20 : Sum (page 1439) 480 138 (-85068) := join (a:=480) (n:=64) (m:=74) (z:=(-28618)) (w:=(-56450)) p1439x15_17 p1439x17_20
private theorem p1439x10_20 : Sum (page 1439) 320 298 110736 := join (a:=320) (n:=160) (m:=138) (z:=195804) (w:=(-85068)) p1439x10_15 p1439x15_20
private theorem p1439x0_20 : Sum (page 1439) 0 618 (-44447) := join (a:=0) (n:=320) (m:=298) (z:=(-155183)) (w:=110736) p1439x0_10 p1439x10_20
private theorem r1439 : Mixed 1439 1440 := rect_one (certify (K:=1098) (blocks:=618) (s:=12606) (t:=(-44447)) (by decide +kernel) s1439x0_6 p1439x0_20 (by decide +kernel))
private theorem g1439 : Mixed 1440 1447 := from_sparse (skip_interval (n:=7) (w:=0x80a04018081620) (by decide +kernel))
private theorem s1447x0_1 : Sum (candidate 1447) 1 192 3732 := checked (by decide +kernel)
private theorem s1447x1_2 : Sum (candidate 1447) 193 192 (-8741) := checked (by decide +kernel)
private theorem s1447x2_3 : Sum (candidate 1447) 385 192 (-1907) := checked (by decide +kernel)
private theorem s1447x1_3 : Sum (candidate 1447) 193 384 (-10648) := join (a:=193) (n:=192) (m:=192) (z:=(-8741)) (w:=(-1907)) s1447x1_2 s1447x2_3
private theorem s1447x0_3 : Sum (candidate 1447) 1 576 (-6916) := join (a:=1) (n:=192) (m:=384) (z:=3732) (w:=(-10648)) s1447x0_1 s1447x1_3
private theorem s1447x3_4 : Sum (candidate 1447) 577 192 8025 := checked (by decide +kernel)
private theorem s1447x4_5 : Sum (candidate 1447) 769 192 (-8305) := checked (by decide +kernel)
private theorem s1447x5_6 : Sum (candidate 1447) 961 133 19939 := checked (by decide +kernel)
private theorem s1447x4_6 : Sum (candidate 1447) 769 325 11634 := join (a:=769) (n:=192) (m:=133) (z:=(-8305)) (w:=19939) s1447x4_5 s1447x5_6
private theorem s1447x3_6 : Sum (candidate 1447) 577 517 19659 := join (a:=577) (n:=192) (m:=325) (z:=8025) (w:=11634) s1447x3_4 s1447x4_6
private theorem s1447x0_6 : Sum (candidate 1447) 1 1093 12743 := join (a:=1) (n:=576) (m:=517) (z:=(-6916)) (w:=19659) s1447x0_3 s1447x3_6
private theorem p1447x0_1 : Sum (page 1447) 0 32 636635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x1_2 : Sum (page 1447) 32 32 (-513025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x0_2 : Sum (page 1447) 0 64 123610 := join (a:=0) (n:=32) (m:=32) (z:=636635) (w:=(-513025)) p1447x0_1 p1447x1_2
private theorem p1447x2_3 : Sum (page 1447) 64 32 (-655570) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x3_4 : Sum (page 1447) 96 32 464884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x4_5 : Sum (page 1447) 128 32 69124 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x3_5 : Sum (page 1447) 96 64 534008 := join (a:=96) (n:=32) (m:=32) (z:=464884) (w:=69124) p1447x3_4 p1447x4_5
private theorem p1447x2_5 : Sum (page 1447) 64 96 (-121562) := join (a:=64) (n:=32) (m:=64) (z:=(-655570)) (w:=534008) p1447x2_3 p1447x3_5
private theorem p1447x0_5 : Sum (page 1447) 0 160 2048 := join (a:=0) (n:=64) (m:=96) (z:=123610) (w:=(-121562)) p1447x0_2 p1447x2_5
private theorem p1447x5_6 : Sum (page 1447) 160 32 22457 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x6_7 : Sum (page 1447) 192 32 (-302828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x5_7 : Sum (page 1447) 160 64 (-280371) := join (a:=160) (n:=32) (m:=32) (z:=22457) (w:=(-302828)) p1447x5_6 p1447x6_7
private theorem p1447x7_8 : Sum (page 1447) 224 32 334330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x8_9 : Sum (page 1447) 256 32 271265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x9_10 : Sum (page 1447) 288 32 (-481575) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x8_10 : Sum (page 1447) 256 64 (-210310) := join (a:=256) (n:=32) (m:=32) (z:=271265) (w:=(-481575)) p1447x8_9 p1447x9_10
private theorem p1447x7_10 : Sum (page 1447) 224 96 124020 := join (a:=224) (n:=32) (m:=64) (z:=334330) (w:=(-210310)) p1447x7_8 p1447x8_10
private theorem p1447x5_10 : Sum (page 1447) 160 160 (-156351) := join (a:=160) (n:=64) (m:=96) (z:=(-280371)) (w:=124020) p1447x5_7 p1447x7_10
private theorem p1447x0_10 : Sum (page 1447) 0 320 (-154303) := join (a:=0) (n:=160) (m:=160) (z:=2048) (w:=(-156351)) p1447x0_5 p1447x5_10
private theorem p1447x10_11 : Sum (page 1447) 320 32 (-155365) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x11_12 : Sum (page 1447) 352 32 289397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x10_12 : Sum (page 1447) 320 64 134032 := join (a:=320) (n:=32) (m:=32) (z:=(-155365)) (w:=289397) p1447x10_11 p1447x11_12
private theorem p1447x12_13 : Sum (page 1447) 384 32 221241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x13_14 : Sum (page 1447) 416 32 (-6866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x14_15 : Sum (page 1447) 448 32 (-153871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x13_15 : Sum (page 1447) 416 64 (-160737) := join (a:=416) (n:=32) (m:=32) (z:=(-6866)) (w:=(-153871)) p1447x13_14 p1447x14_15
private theorem p1447x12_15 : Sum (page 1447) 384 96 60504 := join (a:=384) (n:=32) (m:=64) (z:=221241) (w:=(-160737)) p1447x12_13 p1447x13_15
private theorem p1447x10_15 : Sum (page 1447) 320 160 194536 := join (a:=320) (n:=64) (m:=96) (z:=134032) (w:=60504) p1447x10_12 p1447x12_15
private theorem p1447x15_16 : Sum (page 1447) 480 32 (-196007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x16_17 : Sum (page 1447) 512 32 167547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x15_17 : Sum (page 1447) 480 64 (-28460) := join (a:=480) (n:=32) (m:=32) (z:=(-196007)) (w:=167547) p1447x15_16 p1447x16_17
private theorem p1447x17_18 : Sum (page 1447) 544 32 (-200933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x18_19 : Sum (page 1447) 576 32 (-4008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x19_20 : Sum (page 1447) 608 9 158566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1447x18_20 : Sum (page 1447) 576 41 154558 := join (a:=576) (n:=32) (m:=9) (z:=(-4008)) (w:=158566) p1447x18_19 p1447x19_20
private theorem p1447x17_20 : Sum (page 1447) 544 73 (-46375) := join (a:=544) (n:=32) (m:=41) (z:=(-200933)) (w:=154558) p1447x17_18 p1447x18_20
private theorem p1447x15_20 : Sum (page 1447) 480 137 (-74835) := join (a:=480) (n:=64) (m:=73) (z:=(-28460)) (w:=(-46375)) p1447x15_17 p1447x17_20
private theorem p1447x10_20 : Sum (page 1447) 320 297 119701 := join (a:=320) (n:=160) (m:=137) (z:=194536) (w:=(-74835)) p1447x10_15 p1447x15_20
private theorem p1447x0_20 : Sum (page 1447) 0 617 (-34602) := join (a:=0) (n:=320) (m:=297) (z:=(-154303)) (w:=119701) p1447x0_10 p1447x10_20
private theorem r1447 : Mixed 1447 1448 := rect_one (certify (K:=1093) (blocks:=617) (s:=12743) (t:=(-34602)) (by decide +kernel) s1447x0_6 p1447x0_20 (by decide +kernel))
private theorem g1447 : Mixed 1448 1451 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s1451x0_1 : Sum (candidate 1451) 1 192 3618 := checked (by decide +kernel)
private theorem s1451x1_2 : Sum (candidate 1451) 193 192 (-8176) := checked (by decide +kernel)
private theorem s1451x2_3 : Sum (candidate 1451) 385 192 (-2811) := checked (by decide +kernel)
private theorem s1451x1_3 : Sum (candidate 1451) 193 384 (-10987) := join (a:=193) (n:=192) (m:=192) (z:=(-8176)) (w:=(-2811)) s1451x1_2 s1451x2_3
private theorem s1451x0_3 : Sum (candidate 1451) 1 576 (-7369) := join (a:=1) (n:=192) (m:=384) (z:=3618) (w:=(-10987)) s1451x0_1 s1451x1_3
private theorem s1451x3_4 : Sum (candidate 1451) 577 192 7575 := checked (by decide +kernel)
private theorem s1451x4_5 : Sum (candidate 1451) 769 192 (-7163) := checked (by decide +kernel)
private theorem s1451x5_6 : Sum (candidate 1451) 961 132 19385 := checked (by decide +kernel)
private theorem s1451x4_6 : Sum (candidate 1451) 769 324 12222 := join (a:=769) (n:=192) (m:=132) (z:=(-7163)) (w:=19385) s1451x4_5 s1451x5_6
private theorem s1451x3_6 : Sum (candidate 1451) 577 516 19797 := join (a:=577) (n:=192) (m:=324) (z:=7575) (w:=12222) s1451x3_4 s1451x4_6
private theorem s1451x0_6 : Sum (candidate 1451) 1 1092 12428 := join (a:=1) (n:=576) (m:=516) (z:=(-7369)) (w:=19797) s1451x0_3 s1451x3_6
private theorem p1451x0_1 : Sum (page 1451) 0 32 634851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x1_2 : Sum (page 1451) 32 32 (-511572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x0_2 : Sum (page 1451) 0 64 123279 := join (a:=0) (n:=32) (m:=32) (z:=634851) (w:=(-511572)) p1451x0_1 p1451x1_2
private theorem p1451x2_3 : Sum (page 1451) 64 32 (-653734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x3_4 : Sum (page 1451) 96 32 463715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x4_5 : Sum (page 1451) 128 32 68972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x3_5 : Sum (page 1451) 96 64 532687 := join (a:=96) (n:=32) (m:=32) (z:=463715) (w:=68972) p1451x3_4 p1451x4_5
private theorem p1451x2_5 : Sum (page 1451) 64 96 (-121047) := join (a:=64) (n:=32) (m:=64) (z:=(-653734)) (w:=532687) p1451x2_3 p1451x3_5
private theorem p1451x0_5 : Sum (page 1451) 0 160 2232 := join (a:=0) (n:=64) (m:=96) (z:=123279) (w:=(-121047)) p1451x0_2 p1451x2_5
private theorem p1451x5_6 : Sum (page 1451) 160 32 22373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x6_7 : Sum (page 1451) 192 32 (-302059) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x5_7 : Sum (page 1451) 160 64 (-279686) := join (a:=160) (n:=32) (m:=32) (z:=22373) (w:=(-302059)) p1451x5_6 p1451x6_7
private theorem p1451x7_8 : Sum (page 1451) 224 32 333285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x8_9 : Sum (page 1451) 256 32 270469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x9_10 : Sum (page 1451) 288 32 (-480259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x8_10 : Sum (page 1451) 256 64 (-209790) := join (a:=256) (n:=32) (m:=32) (z:=270469) (w:=(-480259)) p1451x8_9 p1451x9_10
private theorem p1451x7_10 : Sum (page 1451) 224 96 123495 := join (a:=224) (n:=32) (m:=64) (z:=333285) (w:=(-209790)) p1451x7_8 p1451x8_10
private theorem p1451x5_10 : Sum (page 1451) 160 160 (-156191) := join (a:=160) (n:=64) (m:=96) (z:=(-279686)) (w:=123495) p1451x5_7 p1451x7_10
private theorem p1451x0_10 : Sum (page 1451) 0 320 (-153959) := join (a:=0) (n:=160) (m:=160) (z:=2232) (w:=(-156191)) p1451x0_5 p1451x5_10
private theorem p1451x10_11 : Sum (page 1451) 320 32 (-154896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x11_12 : Sum (page 1451) 352 32 288627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x10_12 : Sum (page 1451) 320 64 133731 := join (a:=320) (n:=32) (m:=32) (z:=(-154896)) (w:=288627) p1451x10_11 p1451x11_12
private theorem p1451x12_13 : Sum (page 1451) 384 32 220738 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x13_14 : Sum (page 1451) 416 32 (-6822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x14_15 : Sum (page 1451) 448 32 (-153418) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x13_15 : Sum (page 1451) 416 64 (-160240) := join (a:=416) (n:=32) (m:=32) (z:=(-6822)) (w:=(-153418)) p1451x13_14 p1451x14_15
private theorem p1451x12_15 : Sum (page 1451) 384 96 60498 := join (a:=384) (n:=32) (m:=64) (z:=220738) (w:=(-160240)) p1451x12_13 p1451x13_15
private theorem p1451x10_15 : Sum (page 1451) 320 160 194229 := join (a:=320) (n:=64) (m:=96) (z:=133731) (w:=60498) p1451x10_12 p1451x12_15
private theorem p1451x15_16 : Sum (page 1451) 480 32 (-195424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x16_17 : Sum (page 1451) 512 32 167045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x15_17 : Sum (page 1451) 480 64 (-28379) := join (a:=480) (n:=32) (m:=32) (z:=(-195424)) (w:=167045) p1451x15_16 p1451x16_17
private theorem p1451x17_18 : Sum (page 1451) 544 32 (-200314) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x18_19 : Sum (page 1451) 576 32 (-3931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x19_20 : Sum (page 1451) 608 8 175559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1451x18_20 : Sum (page 1451) 576 40 171628 := join (a:=576) (n:=32) (m:=8) (z:=(-3931)) (w:=175559) p1451x18_19 p1451x19_20
private theorem p1451x17_20 : Sum (page 1451) 544 72 (-28686) := join (a:=544) (n:=32) (m:=40) (z:=(-200314)) (w:=171628) p1451x17_18 p1451x18_20
private theorem p1451x15_20 : Sum (page 1451) 480 136 (-57065) := join (a:=480) (n:=64) (m:=72) (z:=(-28379)) (w:=(-28686)) p1451x15_17 p1451x17_20
private theorem p1451x10_20 : Sum (page 1451) 320 296 137164 := join (a:=320) (n:=160) (m:=136) (z:=194229) (w:=(-57065)) p1451x10_15 p1451x15_20
private theorem p1451x0_20 : Sum (page 1451) 0 616 (-16795) := join (a:=0) (n:=320) (m:=296) (z:=(-153959)) (w:=137164) p1451x0_10 p1451x10_20
private theorem r1451 : Mixed 1451 1452 := rect_one (certify (K:=1092) (blocks:=616) (s:=12428) (t:=(-16795)) (by decide +kernel) s1451x0_6 p1451x0_20 (by decide +kernel))
private theorem g1451 : Mixed 1452 1453 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s1453x0_1 : Sum (candidate 1453) 1 192 3994 := checked (by decide +kernel)
private theorem s1453x1_2 : Sum (candidate 1453) 193 192 (-8162) := checked (by decide +kernel)
private theorem s1453x2_3 : Sum (candidate 1453) 385 192 (-3139) := checked (by decide +kernel)
private theorem s1453x1_3 : Sum (candidate 1453) 193 384 (-11301) := join (a:=193) (n:=192) (m:=192) (z:=(-8162)) (w:=(-3139)) s1453x1_2 s1453x2_3
private theorem s1453x0_3 : Sum (candidate 1453) 1 576 (-7307) := join (a:=1) (n:=192) (m:=384) (z:=3994) (w:=(-11301)) s1453x0_1 s1453x1_3
private theorem s1453x3_4 : Sum (candidate 1453) 577 192 7531 := checked (by decide +kernel)
private theorem s1453x4_5 : Sum (candidate 1453) 769 192 (-6752) := checked (by decide +kernel)
private theorem s1453x5_6 : Sum (candidate 1453) 961 132 19057 := checked (by decide +kernel)
private theorem s1453x4_6 : Sum (candidate 1453) 769 324 12305 := join (a:=769) (n:=192) (m:=132) (z:=(-6752)) (w:=19057) s1453x4_5 s1453x5_6
private theorem s1453x3_6 : Sum (candidate 1453) 577 516 19836 := join (a:=577) (n:=192) (m:=324) (z:=7531) (w:=12305) s1453x3_4 s1453x4_6
private theorem s1453x0_6 : Sum (candidate 1453) 1 1092 12529 := join (a:=1) (n:=576) (m:=516) (z:=(-7307)) (w:=19836) s1453x0_3 s1453x3_6
private theorem p1453x0_1 : Sum (page 1453) 0 32 634039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x1_2 : Sum (page 1453) 32 32 (-510984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x0_2 : Sum (page 1453) 0 64 123055 := join (a:=0) (n:=32) (m:=32) (z:=634039) (w:=(-510984)) p1453x0_1 p1453x1_2
private theorem p1453x2_3 : Sum (page 1453) 64 32 (-652789) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x3_4 : Sum (page 1453) 96 32 463003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x4_5 : Sum (page 1453) 128 32 68872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x3_5 : Sum (page 1453) 96 64 531875 := join (a:=96) (n:=32) (m:=32) (z:=463003) (w:=68872) p1453x3_4 p1453x4_5
private theorem p1453x2_5 : Sum (page 1453) 64 96 (-120914) := join (a:=64) (n:=32) (m:=64) (z:=(-652789)) (w:=531875) p1453x2_3 p1453x3_5
private theorem p1453x0_5 : Sum (page 1453) 0 160 2141 := join (a:=0) (n:=64) (m:=96) (z:=123055) (w:=(-120914)) p1453x0_2 p1453x2_5
private theorem p1453x5_6 : Sum (page 1453) 160 32 22366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x6_7 : Sum (page 1453) 192 32 (-301548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x5_7 : Sum (page 1453) 160 64 (-279182) := join (a:=160) (n:=32) (m:=32) (z:=22366) (w:=(-301548)) p1453x5_6 p1453x6_7
private theorem p1453x7_8 : Sum (page 1453) 224 32 332786 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x8_9 : Sum (page 1453) 256 32 270157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x9_10 : Sum (page 1453) 288 32 (-479571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x8_10 : Sum (page 1453) 256 64 (-209414) := join (a:=256) (n:=32) (m:=32) (z:=270157) (w:=(-479571)) p1453x8_9 p1453x9_10
private theorem p1453x7_10 : Sum (page 1453) 224 96 123372 := join (a:=224) (n:=32) (m:=64) (z:=332786) (w:=(-209414)) p1453x7_8 p1453x8_10
private theorem p1453x5_10 : Sum (page 1453) 160 160 (-155810) := join (a:=160) (n:=64) (m:=96) (z:=(-279182)) (w:=123372) p1453x5_7 p1453x7_10
private theorem p1453x0_10 : Sum (page 1453) 0 320 (-153669) := join (a:=0) (n:=160) (m:=160) (z:=2141) (w:=(-155810)) p1453x0_5 p1453x5_10
private theorem p1453x10_11 : Sum (page 1453) 320 32 (-154694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x11_12 : Sum (page 1453) 352 32 288178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x10_12 : Sum (page 1453) 320 64 133484 := join (a:=320) (n:=32) (m:=32) (z:=(-154694)) (w:=288178) p1453x10_11 p1453x11_12
private theorem p1453x12_13 : Sum (page 1453) 384 32 220320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x13_14 : Sum (page 1453) 416 32 (-6799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x14_15 : Sum (page 1453) 448 32 (-153195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x13_15 : Sum (page 1453) 416 64 (-159994) := join (a:=416) (n:=32) (m:=32) (z:=(-6799)) (w:=(-153195)) p1453x13_14 p1453x14_15
private theorem p1453x12_15 : Sum (page 1453) 384 96 60326 := join (a:=384) (n:=32) (m:=64) (z:=220320) (w:=(-159994)) p1453x12_13 p1453x13_15
private theorem p1453x10_15 : Sum (page 1453) 320 160 193810 := join (a:=320) (n:=64) (m:=96) (z:=133484) (w:=60326) p1453x10_12 p1453x12_15
private theorem p1453x15_16 : Sum (page 1453) 480 32 (-195132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x16_17 : Sum (page 1453) 512 32 166798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x15_17 : Sum (page 1453) 480 64 (-28334) := join (a:=480) (n:=32) (m:=32) (z:=(-195132)) (w:=166798) p1453x15_16 p1453x16_17
private theorem p1453x17_18 : Sum (page 1453) 544 32 (-200163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x18_19 : Sum (page 1453) 576 32 (-3893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x19_20 : Sum (page 1453) 608 7 125121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1453x18_20 : Sum (page 1453) 576 39 121228 := join (a:=576) (n:=32) (m:=7) (z:=(-3893)) (w:=125121) p1453x18_19 p1453x19_20
private theorem p1453x17_20 : Sum (page 1453) 544 71 (-78935) := join (a:=544) (n:=32) (m:=39) (z:=(-200163)) (w:=121228) p1453x17_18 p1453x18_20
private theorem p1453x15_20 : Sum (page 1453) 480 135 (-107269) := join (a:=480) (n:=64) (m:=71) (z:=(-28334)) (w:=(-78935)) p1453x15_17 p1453x17_20
private theorem p1453x10_20 : Sum (page 1453) 320 295 86541 := join (a:=320) (n:=160) (m:=135) (z:=193810) (w:=(-107269)) p1453x10_15 p1453x15_20
private theorem p1453x0_20 : Sum (page 1453) 0 615 (-67128) := join (a:=0) (n:=320) (m:=295) (z:=(-153669)) (w:=86541) p1453x0_10 p1453x10_20
private theorem r1453 : Mixed 1453 1454 := rect_one (certify (K:=1092) (blocks:=615) (s:=12529) (t:=(-67128)) (by decide +kernel) s1453x0_6 p1453x0_20 (by decide +kernel))
private theorem g1453 : Mixed 1454 1459 := from_sparse (skip_interval (n:=5) (w:=0x20f8400602) (by decide +kernel))
private theorem s1459x0_1 : Sum (candidate 1459) 1 192 3745 := checked (by decide +kernel)
private theorem s1459x1_2 : Sum (candidate 1459) 193 192 (-6910) := checked (by decide +kernel)
private theorem s1459x2_3 : Sum (candidate 1459) 385 192 (-4254) := checked (by decide +kernel)
private theorem s1459x1_3 : Sum (candidate 1459) 193 384 (-11164) := join (a:=193) (n:=192) (m:=192) (z:=(-6910)) (w:=(-4254)) s1459x1_2 s1459x2_3
private theorem s1459x0_3 : Sum (candidate 1459) 1 576 (-7419) := join (a:=1) (n:=192) (m:=384) (z:=3745) (w:=(-11164)) s1459x0_1 s1459x1_3
private theorem s1459x3_4 : Sum (candidate 1459) 577 192 7224 := checked (by decide +kernel)
private theorem s1459x4_5 : Sum (candidate 1459) 769 192 (-5728) := checked (by decide +kernel)
private theorem s1459x5_6 : Sum (candidate 1459) 961 130 18499 := checked (by decide +kernel)
private theorem s1459x4_6 : Sum (candidate 1459) 769 322 12771 := join (a:=769) (n:=192) (m:=130) (z:=(-5728)) (w:=18499) s1459x4_5 s1459x5_6
private theorem s1459x3_6 : Sum (candidate 1459) 577 514 19995 := join (a:=577) (n:=192) (m:=322) (z:=7224) (w:=12771) s1459x3_4 s1459x4_6
private theorem s1459x0_6 : Sum (candidate 1459) 1 1090 12576 := join (a:=1) (n:=576) (m:=514) (z:=(-7419)) (w:=19995) s1459x0_3 s1459x3_6
private theorem p1459x0_1 : Sum (page 1459) 0 32 631407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x1_2 : Sum (page 1459) 32 32 (-508787) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x0_2 : Sum (page 1459) 0 64 122620 := join (a:=0) (n:=32) (m:=32) (z:=631407) (w:=(-508787)) p1459x0_1 p1459x1_2
private theorem p1459x2_3 : Sum (page 1459) 64 32 (-650219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x3_4 : Sum (page 1459) 96 32 461139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x4_5 : Sum (page 1459) 128 32 68464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x3_5 : Sum (page 1459) 96 64 529603 := join (a:=96) (n:=32) (m:=32) (z:=461139) (w:=68464) p1459x3_4 p1459x4_5
private theorem p1459x2_5 : Sum (page 1459) 64 96 (-120616) := join (a:=64) (n:=32) (m:=64) (z:=(-650219)) (w:=529603) p1459x2_3 p1459x3_5
private theorem p1459x0_5 : Sum (page 1459) 0 160 2004 := join (a:=0) (n:=64) (m:=96) (z:=122620) (w:=(-120616)) p1459x0_2 p1459x2_5
private theorem p1459x5_6 : Sum (page 1459) 160 32 22224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x6_7 : Sum (page 1459) 192 32 (-300344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x5_7 : Sum (page 1459) 160 64 (-278120) := join (a:=160) (n:=32) (m:=32) (z:=22224) (w:=(-300344)) p1459x5_6 p1459x6_7
private theorem p1459x7_8 : Sum (page 1459) 224 32 331473 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x8_9 : Sum (page 1459) 256 32 269061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x9_10 : Sum (page 1459) 288 32 (-477513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x8_10 : Sum (page 1459) 256 64 (-208452) := join (a:=256) (n:=32) (m:=32) (z:=269061) (w:=(-477513)) p1459x8_9 p1459x9_10
private theorem p1459x7_10 : Sum (page 1459) 224 96 123021 := join (a:=224) (n:=32) (m:=64) (z:=331473) (w:=(-208452)) p1459x7_8 p1459x8_10
private theorem p1459x5_10 : Sum (page 1459) 160 160 (-155099) := join (a:=160) (n:=64) (m:=96) (z:=(-278120)) (w:=123021) p1459x5_7 p1459x7_10
private theorem p1459x0_10 : Sum (page 1459) 0 320 (-153095) := join (a:=0) (n:=160) (m:=160) (z:=2004) (w:=(-155099)) p1459x0_5 p1459x5_10
private theorem p1459x10_11 : Sum (page 1459) 320 32 (-154083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x11_12 : Sum (page 1459) 352 32 287035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x10_12 : Sum (page 1459) 320 64 132952 := join (a:=320) (n:=32) (m:=32) (z:=(-154083)) (w:=287035) p1459x10_11 p1459x11_12
private theorem p1459x12_13 : Sum (page 1459) 384 32 219402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x13_14 : Sum (page 1459) 416 32 (-6811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x14_15 : Sum (page 1459) 448 32 (-152620) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x13_15 : Sum (page 1459) 416 64 (-159431) := join (a:=416) (n:=32) (m:=32) (z:=(-6811)) (w:=(-152620)) p1459x13_14 p1459x14_15
private theorem p1459x12_15 : Sum (page 1459) 384 96 59971 := join (a:=384) (n:=32) (m:=64) (z:=219402) (w:=(-159431)) p1459x12_13 p1459x13_15
private theorem p1459x10_15 : Sum (page 1459) 320 160 192923 := join (a:=320) (n:=64) (m:=96) (z:=132952) (w:=59971) p1459x10_12 p1459x12_15
private theorem p1459x15_16 : Sum (page 1459) 480 32 (-194365) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x16_17 : Sum (page 1459) 512 32 166158 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x15_17 : Sum (page 1459) 480 64 (-28207) := join (a:=480) (n:=32) (m:=32) (z:=(-194365)) (w:=166158) p1459x15_16 p1459x16_17
private theorem p1459x17_18 : Sum (page 1459) 544 32 (-199338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x18_19 : Sum (page 1459) 576 32 (-3963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x19_20 : Sum (page 1459) 608 6 147495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1459x18_20 : Sum (page 1459) 576 38 143532 := join (a:=576) (n:=32) (m:=6) (z:=(-3963)) (w:=147495) p1459x18_19 p1459x19_20
private theorem p1459x17_20 : Sum (page 1459) 544 70 (-55806) := join (a:=544) (n:=32) (m:=38) (z:=(-199338)) (w:=143532) p1459x17_18 p1459x18_20
private theorem p1459x15_20 : Sum (page 1459) 480 134 (-84013) := join (a:=480) (n:=64) (m:=70) (z:=(-28207)) (w:=(-55806)) p1459x15_17 p1459x17_20
private theorem p1459x10_20 : Sum (page 1459) 320 294 108910 := join (a:=320) (n:=160) (m:=134) (z:=192923) (w:=(-84013)) p1459x10_15 p1459x15_20
private theorem p1459x0_20 : Sum (page 1459) 0 614 (-44185) := join (a:=0) (n:=320) (m:=294) (z:=(-153095)) (w:=108910) p1459x0_10 p1459x10_20
private theorem r1459 : Mixed 1459 1460 := rect_one (certify (K:=1090) (blocks:=614) (s:=12576) (t:=(-44185)) (by decide +kernel) s1459x0_6 p1459x0_20 (by decide +kernel))
private theorem g1459 : Mixed 1460 1471 := from_sparse (skip_interval (n:=11) (w:=0x81a04048080a08038080604) (by decide +kernel))
private theorem s1471x0_1 : Sum (candidate 1471) 1 192 3604 := checked (by decide +kernel)
private theorem s1471x1_2 : Sum (candidate 1471) 193 192 (-5686) := checked (by decide +kernel)
private theorem s1471x2_3 : Sum (candidate 1471) 385 192 (-6056) := checked (by decide +kernel)
private theorem s1471x1_3 : Sum (candidate 1471) 193 384 (-11742) := join (a:=193) (n:=192) (m:=192) (z:=(-5686)) (w:=(-6056)) s1471x1_2 s1471x2_3
private theorem s1471x0_3 : Sum (candidate 1471) 1 576 (-8138) := join (a:=1) (n:=192) (m:=384) (z:=3604) (w:=(-11742)) s1471x0_1 s1471x1_3
private theorem s1471x3_4 : Sum (candidate 1471) 577 192 6950 := checked (by decide +kernel)
private theorem s1471x4_5 : Sum (candidate 1471) 769 192 (-3692) := checked (by decide +kernel)
private theorem s1471x5_6 : Sum (candidate 1471) 961 124 16988 := checked (by decide +kernel)
private theorem s1471x4_6 : Sum (candidate 1471) 769 316 13296 := join (a:=769) (n:=192) (m:=124) (z:=(-3692)) (w:=16988) s1471x4_5 s1471x5_6
private theorem s1471x3_6 : Sum (candidate 1471) 577 508 20246 := join (a:=577) (n:=192) (m:=316) (z:=6950) (w:=13296) s1471x3_4 s1471x4_6
private theorem s1471x0_6 : Sum (candidate 1471) 1 1084 12108 := join (a:=1) (n:=576) (m:=508) (z:=(-8138)) (w:=20246) s1471x0_3 s1471x3_6
private theorem p1471x0_1 : Sum (page 1471) 0 32 626241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x1_2 : Sum (page 1471) 32 32 (-504624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x0_2 : Sum (page 1471) 0 64 121617 := join (a:=0) (n:=32) (m:=32) (z:=626241) (w:=(-504624)) p1471x0_1 p1471x1_2
private theorem p1471x2_3 : Sum (page 1471) 64 32 (-644836) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x3_4 : Sum (page 1471) 96 32 457381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x4_5 : Sum (page 1471) 128 32 67992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x3_5 : Sum (page 1471) 96 64 525373 := join (a:=96) (n:=32) (m:=32) (z:=457381) (w:=67992) p1471x3_4 p1471x4_5
private theorem p1471x2_5 : Sum (page 1471) 64 96 (-119463) := join (a:=64) (n:=32) (m:=64) (z:=(-644836)) (w:=525373) p1471x2_3 p1471x3_5
private theorem p1471x0_5 : Sum (page 1471) 0 160 2154 := join (a:=0) (n:=64) (m:=96) (z:=121617) (w:=(-119463)) p1471x0_2 p1471x2_5
private theorem p1471x5_6 : Sum (page 1471) 160 32 22031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x6_7 : Sum (page 1471) 192 32 (-297819) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x5_7 : Sum (page 1471) 160 64 (-275788) := join (a:=160) (n:=32) (m:=32) (z:=22031) (w:=(-297819)) p1471x5_6 p1471x6_7
private theorem p1471x7_8 : Sum (page 1471) 224 32 328797 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x8_9 : Sum (page 1471) 256 32 266894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x9_10 : Sum (page 1471) 288 32 (-473717) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x8_10 : Sum (page 1471) 256 64 (-206823) := join (a:=256) (n:=32) (m:=32) (z:=266894) (w:=(-473717)) p1471x8_9 p1471x9_10
private theorem p1471x7_10 : Sum (page 1471) 224 96 121974 := join (a:=224) (n:=32) (m:=64) (z:=328797) (w:=(-206823)) p1471x7_8 p1471x8_10
private theorem p1471x5_10 : Sum (page 1471) 160 160 (-153814) := join (a:=160) (n:=64) (m:=96) (z:=(-275788)) (w:=121974) p1471x5_7 p1471x7_10
private theorem p1471x0_10 : Sum (page 1471) 0 320 (-151660) := join (a:=0) (n:=160) (m:=160) (z:=2154) (w:=(-153814)) p1471x0_5 p1471x5_10
private theorem p1471x10_11 : Sum (page 1471) 320 32 (-152807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x11_12 : Sum (page 1471) 352 32 284689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x10_12 : Sum (page 1471) 320 64 131882 := join (a:=320) (n:=32) (m:=32) (z:=(-152807)) (w:=284689) p1471x10_11 p1471x11_12
private theorem p1471x12_13 : Sum (page 1471) 384 32 217631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x13_14 : Sum (page 1471) 416 32 (-6961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x14_15 : Sum (page 1471) 448 32 (-151303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x13_15 : Sum (page 1471) 416 64 (-158264) := join (a:=416) (n:=32) (m:=32) (z:=(-6961)) (w:=(-151303)) p1471x13_14 p1471x14_15
private theorem p1471x12_15 : Sum (page 1471) 384 96 59367 := join (a:=384) (n:=32) (m:=64) (z:=217631) (w:=(-158264)) p1471x12_13 p1471x13_15
private theorem p1471x10_15 : Sum (page 1471) 320 160 191249 := join (a:=320) (n:=64) (m:=96) (z:=131882) (w:=59367) p1471x10_12 p1471x12_15
private theorem p1471x15_16 : Sum (page 1471) 480 32 (-192794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x16_17 : Sum (page 1471) 512 32 164735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x15_17 : Sum (page 1471) 480 64 (-28059) := join (a:=480) (n:=32) (m:=32) (z:=(-192794)) (w:=164735) p1471x15_16 p1471x16_17
private theorem p1471x17_18 : Sum (page 1471) 544 32 (-197626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x18_19 : Sum (page 1471) 576 32 (-3870) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x19_20 : Sum (page 1471) 608 4 59703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1471x18_20 : Sum (page 1471) 576 36 55833 := join (a:=576) (n:=32) (m:=4) (z:=(-3870)) (w:=59703) p1471x18_19 p1471x19_20
private theorem p1471x17_20 : Sum (page 1471) 544 68 (-141793) := join (a:=544) (n:=32) (m:=36) (z:=(-197626)) (w:=55833) p1471x17_18 p1471x18_20
private theorem p1471x15_20 : Sum (page 1471) 480 132 (-169852) := join (a:=480) (n:=64) (m:=68) (z:=(-28059)) (w:=(-141793)) p1471x15_17 p1471x17_20
private theorem p1471x10_20 : Sum (page 1471) 320 292 21397 := join (a:=320) (n:=160) (m:=132) (z:=191249) (w:=(-169852)) p1471x10_15 p1471x15_20
private theorem p1471x0_20 : Sum (page 1471) 0 612 (-130263) := join (a:=0) (n:=320) (m:=292) (z:=(-151660)) (w:=21397) p1471x0_10 p1471x10_20
private theorem r1471 : Mixed 1471 1472 := rect_one (certify (K:=1084) (blocks:=612) (s:=12108) (t:=(-130263)) (by decide +kernel) s1471x0_6 p1471x0_20 (by decide +kernel))
private theorem g1471 : Mixed 1472 1481 := from_sparse (skip_interval (n:=9) (w:=0x8018080e040c8080617) (by decide +kernel))
private theorem s1481x0_1 : Sum (candidate 1481) 1 192 4023 := checked (by decide +kernel)
private theorem s1481x1_2 : Sum (candidate 1481) 193 192 (-5114) := checked (by decide +kernel)
private theorem s1481x2_3 : Sum (candidate 1481) 385 192 (-7243) := checked (by decide +kernel)
private theorem s1481x1_3 : Sum (candidate 1481) 193 384 (-12357) := join (a:=193) (n:=192) (m:=192) (z:=(-5114)) (w:=(-7243)) s1481x1_2 s1481x2_3
private theorem s1481x0_3 : Sum (candidate 1481) 1 576 (-8334) := join (a:=1) (n:=192) (m:=384) (z:=4023) (w:=(-12357)) s1481x0_1 s1481x1_3
private theorem s1481x3_4 : Sum (candidate 1481) 577 192 6217 := checked (by decide +kernel)
private theorem s1481x4_5 : Sum (candidate 1481) 769 192 (-1675) := checked (by decide +kernel)
private theorem s1481x5_6 : Sum (candidate 1481) 961 122 14970 := checked (by decide +kernel)
private theorem s1481x4_6 : Sum (candidate 1481) 769 314 13295 := join (a:=769) (n:=192) (m:=122) (z:=(-1675)) (w:=14970) s1481x4_5 s1481x5_6
private theorem s1481x3_6 : Sum (candidate 1481) 577 506 19512 := join (a:=577) (n:=192) (m:=314) (z:=6217) (w:=13295) s1481x3_4 s1481x4_6
private theorem s1481x0_6 : Sum (candidate 1481) 1 1082 11178 := join (a:=1) (n:=576) (m:=506) (z:=(-8334)) (w:=19512) s1481x0_3 s1481x3_6
private theorem p1481x0_1 : Sum (page 1481) 0 32 622035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x1_2 : Sum (page 1481) 32 32 (-501244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x0_2 : Sum (page 1481) 0 64 120791 := join (a:=0) (n:=32) (m:=32) (z:=622035) (w:=(-501244)) p1481x0_1 p1481x1_2
private theorem p1481x2_3 : Sum (page 1481) 64 32 (-640524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x3_4 : Sum (page 1481) 96 32 454310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x4_5 : Sum (page 1481) 128 32 67536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x3_5 : Sum (page 1481) 96 64 521846 := join (a:=96) (n:=32) (m:=32) (z:=454310) (w:=67536) p1481x3_4 p1481x4_5
private theorem p1481x2_5 : Sum (page 1481) 64 96 (-118678) := join (a:=64) (n:=32) (m:=64) (z:=(-640524)) (w:=521846) p1481x2_3 p1481x3_5
private theorem p1481x0_5 : Sum (page 1481) 0 160 2113 := join (a:=0) (n:=64) (m:=96) (z:=120791) (w:=(-118678)) p1481x0_2 p1481x2_5
private theorem p1481x5_6 : Sum (page 1481) 160 32 21842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x6_7 : Sum (page 1481) 192 32 (-295859) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x5_7 : Sum (page 1481) 160 64 (-274017) := join (a:=160) (n:=32) (m:=32) (z:=21842) (w:=(-295859)) p1481x5_6 p1481x6_7
private theorem p1481x7_8 : Sum (page 1481) 224 32 326576 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x8_9 : Sum (page 1481) 256 32 265061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x9_10 : Sum (page 1481) 288 32 (-470481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x8_10 : Sum (page 1481) 256 64 (-205420) := join (a:=256) (n:=32) (m:=32) (z:=265061) (w:=(-470481)) p1481x8_9 p1481x9_10
private theorem p1481x7_10 : Sum (page 1481) 224 96 121156 := join (a:=224) (n:=32) (m:=64) (z:=326576) (w:=(-205420)) p1481x7_8 p1481x8_10
private theorem p1481x5_10 : Sum (page 1481) 160 160 (-152861) := join (a:=160) (n:=64) (m:=96) (z:=(-274017)) (w:=121156) p1481x5_7 p1481x7_10
private theorem p1481x0_10 : Sum (page 1481) 0 320 (-150748) := join (a:=0) (n:=160) (m:=160) (z:=2113) (w:=(-152861)) p1481x0_5 p1481x5_10
private theorem p1481x10_11 : Sum (page 1481) 320 32 (-151757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x11_12 : Sum (page 1481) 352 32 282711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x10_12 : Sum (page 1481) 320 64 130954 := join (a:=320) (n:=32) (m:=32) (z:=(-151757)) (w:=282711) p1481x10_11 p1481x11_12
private theorem p1481x12_13 : Sum (page 1481) 384 32 216051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x13_14 : Sum (page 1481) 416 32 (-6732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x14_15 : Sum (page 1481) 448 32 (-150310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x13_15 : Sum (page 1481) 416 64 (-157042) := join (a:=416) (n:=32) (m:=32) (z:=(-6732)) (w:=(-150310)) p1481x13_14 p1481x14_15
private theorem p1481x12_15 : Sum (page 1481) 384 96 59009 := join (a:=384) (n:=32) (m:=64) (z:=216051) (w:=(-157042)) p1481x12_13 p1481x13_15
private theorem p1481x10_15 : Sum (page 1481) 320 160 189963 := join (a:=320) (n:=64) (m:=96) (z:=130954) (w:=59009) p1481x10_12 p1481x12_15
private theorem p1481x15_16 : Sum (page 1481) 480 32 (-191466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x16_17 : Sum (page 1481) 512 32 163762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x15_17 : Sum (page 1481) 480 64 (-27704) := join (a:=480) (n:=32) (m:=32) (z:=(-191466)) (w:=163762) p1481x15_16 p1481x16_17
private theorem p1481x17_18 : Sum (page 1481) 544 32 (-196295) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x18_19 : Sum (page 1481) 576 32 (-3861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x19_20 : Sum (page 1481) 608 1 37890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1481x18_20 : Sum (page 1481) 576 33 34029 := join (a:=576) (n:=32) (m:=1) (z:=(-3861)) (w:=37890) p1481x18_19 p1481x19_20
private theorem p1481x17_20 : Sum (page 1481) 544 65 (-162266) := join (a:=544) (n:=32) (m:=33) (z:=(-196295)) (w:=34029) p1481x17_18 p1481x18_20
private theorem p1481x15_20 : Sum (page 1481) 480 129 (-189970) := join (a:=480) (n:=64) (m:=65) (z:=(-27704)) (w:=(-162266)) p1481x15_17 p1481x17_20
private theorem p1481x10_20 : Sum (page 1481) 320 289 (-7) := join (a:=320) (n:=160) (m:=129) (z:=189963) (w:=(-189970)) p1481x10_15 p1481x15_20
private theorem p1481x0_20 : Sum (page 1481) 0 609 (-150755) := join (a:=0) (n:=320) (m:=289) (z:=(-150748)) (w:=(-7)) p1481x0_10 p1481x10_20
private theorem r1481 : Mixed 1481 1482 := rect_one (certify (K:=1082) (blocks:=609) (s:=11178) (t:=(-150755)) (by decide +kernel) s1481x0_6 p1481x0_20 (by decide +kernel))
private theorem g1481 : Mixed 1482 1483 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s1483x0_1 : Sum (candidate 1483) 1 192 3988 := checked (by decide +kernel)
private theorem s1483x1_2 : Sum (candidate 1483) 193 192 (-4468) := checked (by decide +kernel)
private theorem s1483x2_3 : Sum (candidate 1483) 385 192 (-7235) := checked (by decide +kernel)
private theorem s1483x1_3 : Sum (candidate 1483) 193 384 (-11703) := join (a:=193) (n:=192) (m:=192) (z:=(-4468)) (w:=(-7235)) s1483x1_2 s1483x2_3
private theorem s1483x0_3 : Sum (candidate 1483) 1 576 (-7715) := join (a:=1) (n:=192) (m:=384) (z:=3988) (w:=(-11703)) s1483x0_1 s1483x1_3
private theorem s1483x3_4 : Sum (candidate 1483) 577 192 5975 := checked (by decide +kernel)
private theorem s1483x4_5 : Sum (candidate 1483) 769 192 (-1464) := checked (by decide +kernel)
private theorem s1483x5_6 : Sum (candidate 1483) 961 121 14415 := checked (by decide +kernel)
private theorem s1483x4_6 : Sum (candidate 1483) 769 313 12951 := join (a:=769) (n:=192) (m:=121) (z:=(-1464)) (w:=14415) s1483x4_5 s1483x5_6
private theorem s1483x3_6 : Sum (candidate 1483) 577 505 18926 := join (a:=577) (n:=192) (m:=313) (z:=5975) (w:=12951) s1483x3_4 s1483x4_6
private theorem s1483x0_6 : Sum (candidate 1483) 1 1081 11211 := join (a:=1) (n:=576) (m:=505) (z:=(-7715)) (w:=18926) s1483x0_3 s1483x3_6
private theorem p1483x0_1 : Sum (page 1483) 0 32 621141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x1_2 : Sum (page 1483) 32 32 (-500571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x0_2 : Sum (page 1483) 0 64 120570 := join (a:=0) (n:=32) (m:=32) (z:=621141) (w:=(-500571)) p1483x0_1 p1483x1_2
private theorem p1483x2_3 : Sum (page 1483) 64 32 (-639577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x3_4 : Sum (page 1483) 96 32 453696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x4_5 : Sum (page 1483) 128 32 67383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x3_5 : Sum (page 1483) 96 64 521079 := join (a:=96) (n:=32) (m:=32) (z:=453696) (w:=67383) p1483x3_4 p1483x4_5
private theorem p1483x2_5 : Sum (page 1483) 64 96 (-118498) := join (a:=64) (n:=32) (m:=64) (z:=(-639577)) (w:=521079) p1483x2_3 p1483x3_5
private theorem p1483x0_5 : Sum (page 1483) 0 160 2072 := join (a:=0) (n:=64) (m:=96) (z:=120570) (w:=(-118498)) p1483x0_2 p1483x2_5
private theorem p1483x5_6 : Sum (page 1483) 160 32 21846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x6_7 : Sum (page 1483) 192 32 (-295527) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x5_7 : Sum (page 1483) 160 64 (-273681) := join (a:=160) (n:=32) (m:=32) (z:=21846) (w:=(-295527)) p1483x5_6 p1483x6_7
private theorem p1483x7_8 : Sum (page 1483) 224 32 326082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x8_9 : Sum (page 1483) 256 32 264736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x9_10 : Sum (page 1483) 288 32 (-469838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x8_10 : Sum (page 1483) 256 64 (-205102) := join (a:=256) (n:=32) (m:=32) (z:=264736) (w:=(-469838)) p1483x8_9 p1483x9_10
private theorem p1483x7_10 : Sum (page 1483) 224 96 120980 := join (a:=224) (n:=32) (m:=64) (z:=326082) (w:=(-205102)) p1483x7_8 p1483x8_10
private theorem p1483x5_10 : Sum (page 1483) 160 160 (-152701) := join (a:=160) (n:=64) (m:=96) (z:=(-273681)) (w:=120980) p1483x5_7 p1483x7_10
private theorem p1483x0_10 : Sum (page 1483) 0 320 (-150629) := join (a:=0) (n:=160) (m:=160) (z:=2072) (w:=(-152701)) p1483x0_5 p1483x5_10
private theorem p1483x10_11 : Sum (page 1483) 320 32 (-151580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x11_12 : Sum (page 1483) 352 32 282387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x10_12 : Sum (page 1483) 320 64 130807 := join (a:=320) (n:=32) (m:=32) (z:=(-151580)) (w:=282387) p1483x10_11 p1483x11_12
private theorem p1483x12_13 : Sum (page 1483) 384 32 215865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x13_14 : Sum (page 1483) 416 32 (-6725) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x14_15 : Sum (page 1483) 448 32 (-150109) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x13_15 : Sum (page 1483) 416 64 (-156834) := join (a:=416) (n:=32) (m:=32) (z:=(-6725)) (w:=(-150109)) p1483x13_14 p1483x14_15
private theorem p1483x12_15 : Sum (page 1483) 384 96 59031 := join (a:=384) (n:=32) (m:=64) (z:=215865) (w:=(-156834)) p1483x12_13 p1483x13_15
private theorem p1483x10_15 : Sum (page 1483) 320 160 189838 := join (a:=320) (n:=64) (m:=96) (z:=130807) (w:=59031) p1483x10_12 p1483x12_15
private theorem p1483x15_16 : Sum (page 1483) 480 32 (-191234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x16_17 : Sum (page 1483) 512 32 163347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x15_17 : Sum (page 1483) 480 64 (-27887) := join (a:=480) (n:=32) (m:=32) (z:=(-191234)) (w:=163347) p1483x15_16 p1483x16_17
private theorem p1483x17_18 : Sum (page 1483) 544 32 (-195990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x18_19 : Sum (page 1483) 576 32 (-3829) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x19_20 : Sum (page 1483) 608 1 37838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1483x18_20 : Sum (page 1483) 576 33 34009 := join (a:=576) (n:=32) (m:=1) (z:=(-3829)) (w:=37838) p1483x18_19 p1483x19_20
private theorem p1483x17_20 : Sum (page 1483) 544 65 (-161981) := join (a:=544) (n:=32) (m:=33) (z:=(-195990)) (w:=34009) p1483x17_18 p1483x18_20
private theorem p1483x15_20 : Sum (page 1483) 480 129 (-189868) := join (a:=480) (n:=64) (m:=65) (z:=(-27887)) (w:=(-161981)) p1483x15_17 p1483x17_20
private theorem p1483x10_20 : Sum (page 1483) 320 289 (-30) := join (a:=320) (n:=160) (m:=129) (z:=189838) (w:=(-189868)) p1483x10_15 p1483x15_20
private theorem p1483x0_20 : Sum (page 1483) 0 609 (-150659) := join (a:=0) (n:=320) (m:=289) (z:=(-150629)) (w:=(-30)) p1483x0_10 p1483x10_20
private theorem r1483 : Mixed 1483 1484 := rect_one (certify (K:=1081) (blocks:=609) (s:=11211) (t:=(-150659)) (by decide +kernel) s1483x0_6 p1483x0_20 (by decide +kernel))
private theorem g1483 : Mixed 1484 1487 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s1487x0_1 : Sum (candidate 1487) 1 192 4283 := checked (by decide +kernel)
private theorem s1487x1_2 : Sum (candidate 1487) 193 192 (-4427) := checked (by decide +kernel)
private theorem s1487x2_3 : Sum (candidate 1487) 385 192 (-7993) := checked (by decide +kernel)
private theorem s1487x1_3 : Sum (candidate 1487) 193 384 (-12420) := join (a:=193) (n:=192) (m:=192) (z:=(-4427)) (w:=(-7993)) s1487x1_2 s1487x2_3
private theorem s1487x0_3 : Sum (candidate 1487) 1 576 (-8137) := join (a:=1) (n:=192) (m:=384) (z:=4283) (w:=(-12420)) s1487x0_1 s1487x1_3
private theorem s1487x3_4 : Sum (candidate 1487) 577 192 5528 := checked (by decide +kernel)
private theorem s1487x4_5 : Sum (candidate 1487) 769 192 (-305) := checked (by decide +kernel)
private theorem s1487x5_6 : Sum (candidate 1487) 961 120 13699 := checked (by decide +kernel)
private theorem s1487x4_6 : Sum (candidate 1487) 769 312 13394 := join (a:=769) (n:=192) (m:=120) (z:=(-305)) (w:=13699) s1487x4_5 s1487x5_6
private theorem s1487x3_6 : Sum (candidate 1487) 577 504 18922 := join (a:=577) (n:=192) (m:=312) (z:=5528) (w:=13394) s1487x3_4 s1487x4_6
private theorem s1487x0_6 : Sum (candidate 1487) 1 1080 10785 := join (a:=1) (n:=576) (m:=504) (z:=(-8137)) (w:=18922) s1487x0_3 s1487x3_6
private theorem p1487x0_1 : Sum (page 1487) 0 32 619477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x1_2 : Sum (page 1487) 32 32 (-499231) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x0_2 : Sum (page 1487) 0 64 120246 := join (a:=0) (n:=32) (m:=32) (z:=619477) (w:=(-499231)) p1487x0_1 p1487x1_2
private theorem p1487x2_3 : Sum (page 1487) 64 32 (-637902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x3_4 : Sum (page 1487) 96 32 452450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x2_4 : Sum (page 1487) 64 64 (-185452) := join (a:=64) (n:=32) (m:=32) (z:=(-637902)) (w:=452450) p1487x2_3 p1487x3_4
private theorem p1487x0_4 : Sum (page 1487) 0 128 (-65206) := join (a:=0) (n:=64) (m:=64) (z:=120246) (w:=(-185452)) p1487x0_2 p1487x2_4
private theorem p1487x4_5 : Sum (page 1487) 128 32 67264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x5_6 : Sum (page 1487) 160 32 21820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x4_6 : Sum (page 1487) 128 64 89084 := join (a:=128) (n:=32) (m:=32) (z:=67264) (w:=21820) p1487x4_5 p1487x5_6
private theorem p1487x6_7 : Sum (page 1487) 192 32 (-294671) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x7_8 : Sum (page 1487) 224 32 325320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x8_9 : Sum (page 1487) 256 32 263905 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x7_9 : Sum (page 1487) 224 64 589225 := join (a:=224) (n:=32) (m:=32) (z:=325320) (w:=263905) p1487x7_8 p1487x8_9
private theorem p1487x6_9 : Sum (page 1487) 192 96 294554 := join (a:=192) (n:=32) (m:=64) (z:=(-294671)) (w:=589225) p1487x6_7 p1487x7_9
private theorem p1487x4_9 : Sum (page 1487) 128 160 383638 := join (a:=128) (n:=64) (m:=96) (z:=89084) (w:=294554) p1487x4_6 p1487x6_9
private theorem p1487x0_9 : Sum (page 1487) 0 288 318432 := join (a:=0) (n:=128) (m:=160) (z:=(-65206)) (w:=383638) p1487x0_4 p1487x4_9
private theorem p1487x9_10 : Sum (page 1487) 288 32 (-468599) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x10_11 : Sum (page 1487) 320 32 (-151152) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x9_11 : Sum (page 1487) 288 64 (-619751) := join (a:=288) (n:=32) (m:=32) (z:=(-468599)) (w:=(-151152)) p1487x9_10 p1487x10_11
private theorem p1487x11_12 : Sum (page 1487) 352 32 281620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x12_13 : Sum (page 1487) 384 32 215314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x13_14 : Sum (page 1487) 416 32 (-6729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x12_14 : Sum (page 1487) 384 64 208585 := join (a:=384) (n:=32) (m:=32) (z:=215314) (w:=(-6729)) p1487x12_13 p1487x13_14
private theorem p1487x11_14 : Sum (page 1487) 352 96 490205 := join (a:=352) (n:=32) (m:=64) (z:=281620) (w:=208585) p1487x11_12 p1487x12_14
private theorem p1487x9_14 : Sum (page 1487) 288 160 (-129546) := join (a:=288) (n:=64) (m:=96) (z:=(-619751)) (w:=490205) p1487x9_11 p1487x11_14
private theorem p1487x14_15 : Sum (page 1487) 448 32 (-149737) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x15_16 : Sum (page 1487) 480 32 (-190712) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x14_16 : Sum (page 1487) 448 64 (-340449) := join (a:=448) (n:=32) (m:=32) (z:=(-149737)) (w:=(-190712)) p1487x14_15 p1487x15_16
private theorem p1487x16_17 : Sum (page 1487) 512 32 163050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x17_18 : Sum (page 1487) 544 32 (-195532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x18_19 : Sum (page 1487) 576 32 (-3859) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1487x17_19 : Sum (page 1487) 544 64 (-199391) := join (a:=544) (n:=32) (m:=32) (z:=(-195532)) (w:=(-3859)) p1487x17_18 p1487x18_19
private theorem p1487x16_19 : Sum (page 1487) 512 96 (-36341) := join (a:=512) (n:=32) (m:=64) (z:=163050) (w:=(-199391)) p1487x16_17 p1487x17_19
private theorem p1487x14_19 : Sum (page 1487) 448 160 (-376790) := join (a:=448) (n:=64) (m:=96) (z:=(-340449)) (w:=(-36341)) p1487x14_16 p1487x16_19
private theorem p1487x9_19 : Sum (page 1487) 288 320 (-506336) := join (a:=288) (n:=160) (m:=160) (z:=(-129546)) (w:=(-376790)) p1487x9_14 p1487x14_19
private theorem p1487x0_19 : Sum (page 1487) 0 608 (-187904) := join (a:=0) (n:=288) (m:=320) (z:=318432) (w:=(-506336)) p1487x0_9 p1487x9_19
private theorem r1487 : Mixed 1487 1488 := rect_one (certify (K:=1080) (blocks:=608) (s:=10785) (t:=(-187904)) (by decide +kernel) s1487x0_6 p1487x0_19 (by decide +kernel))
private theorem g1487 : Mixed 1488 1489 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s1489x0_1 : Sum (candidate 1489) 1 192 3938 := checked (by decide +kernel)
private theorem s1489x1_2 : Sum (candidate 1489) 193 192 (-4103) := checked (by decide +kernel)
private theorem s1489x2_3 : Sum (candidate 1489) 385 192 (-7642) := checked (by decide +kernel)
private theorem s1489x1_3 : Sum (candidate 1489) 193 384 (-11745) := join (a:=193) (n:=192) (m:=192) (z:=(-4103)) (w:=(-7642)) s1489x1_2 s1489x2_3
private theorem s1489x0_3 : Sum (candidate 1489) 1 576 (-7807) := join (a:=1) (n:=192) (m:=384) (z:=3938) (w:=(-11745)) s1489x0_1 s1489x1_3
private theorem s1489x3_4 : Sum (candidate 1489) 577 192 5723 := checked (by decide +kernel)
private theorem s1489x4_5 : Sum (candidate 1489) 769 192 (-173) := checked (by decide +kernel)
private theorem s1489x5_6 : Sum (candidate 1489) 961 118 13319 := checked (by decide +kernel)
private theorem s1489x4_6 : Sum (candidate 1489) 769 310 13146 := join (a:=769) (n:=192) (m:=118) (z:=(-173)) (w:=13319) s1489x4_5 s1489x5_6
private theorem s1489x3_6 : Sum (candidate 1489) 577 502 18869 := join (a:=577) (n:=192) (m:=310) (z:=5723) (w:=13146) s1489x3_4 s1489x4_6
private theorem s1489x0_6 : Sum (candidate 1489) 1 1078 11062 := join (a:=1) (n:=576) (m:=502) (z:=(-7807)) (w:=18869) s1489x0_3 s1489x3_6
private theorem p1489x0_1 : Sum (page 1489) 0 32 618699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x1_2 : Sum (page 1489) 32 32 (-498541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x0_2 : Sum (page 1489) 0 64 120158 := join (a:=0) (n:=32) (m:=32) (z:=618699) (w:=(-498541)) p1489x0_1 p1489x1_2
private theorem p1489x2_3 : Sum (page 1489) 64 32 (-637051) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x3_4 : Sum (page 1489) 96 32 451798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x2_4 : Sum (page 1489) 64 64 (-185253) := join (a:=64) (n:=32) (m:=32) (z:=(-637051)) (w:=451798) p1489x2_3 p1489x3_4
private theorem p1489x0_4 : Sum (page 1489) 0 128 (-65095) := join (a:=0) (n:=64) (m:=64) (z:=120158) (w:=(-185253)) p1489x0_2 p1489x2_4
private theorem p1489x4_5 : Sum (page 1489) 128 32 67114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x5_6 : Sum (page 1489) 160 32 21777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x4_6 : Sum (page 1489) 128 64 88891 := join (a:=128) (n:=32) (m:=32) (z:=67114) (w:=21777) p1489x4_5 p1489x5_6
private theorem p1489x6_7 : Sum (page 1489) 192 32 (-294258) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x7_8 : Sum (page 1489) 224 32 324833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x8_9 : Sum (page 1489) 256 32 263544 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x7_9 : Sum (page 1489) 224 64 588377 := join (a:=224) (n:=32) (m:=32) (z:=324833) (w:=263544) p1489x7_8 p1489x8_9
private theorem p1489x6_9 : Sum (page 1489) 192 96 294119 := join (a:=192) (n:=32) (m:=64) (z:=(-294258)) (w:=588377) p1489x6_7 p1489x7_9
private theorem p1489x4_9 : Sum (page 1489) 128 160 383010 := join (a:=128) (n:=64) (m:=96) (z:=88891) (w:=294119) p1489x4_6 p1489x6_9
private theorem p1489x0_9 : Sum (page 1489) 0 288 317915 := join (a:=0) (n:=128) (m:=160) (z:=(-65095)) (w:=383010) p1489x0_4 p1489x4_9
private theorem p1489x9_10 : Sum (page 1489) 288 32 (-467944) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x10_11 : Sum (page 1489) 320 32 (-150941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x9_11 : Sum (page 1489) 288 64 (-618885) := join (a:=288) (n:=32) (m:=32) (z:=(-467944)) (w:=(-150941)) p1489x9_10 p1489x10_11
private theorem p1489x11_12 : Sum (page 1489) 352 32 281183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x12_13 : Sum (page 1489) 384 32 214927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x13_14 : Sum (page 1489) 416 32 (-6708) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x12_14 : Sum (page 1489) 384 64 208219 := join (a:=384) (n:=32) (m:=32) (z:=214927) (w:=(-6708)) p1489x12_13 p1489x13_14
private theorem p1489x11_14 : Sum (page 1489) 352 96 489402 := join (a:=352) (n:=32) (m:=64) (z:=281183) (w:=208219) p1489x11_12 p1489x12_14
private theorem p1489x9_14 : Sum (page 1489) 288 160 (-129483) := join (a:=288) (n:=64) (m:=96) (z:=(-618885)) (w:=489402) p1489x9_11 p1489x11_14
private theorem p1489x14_15 : Sum (page 1489) 448 32 (-149526) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x15_16 : Sum (page 1489) 480 32 (-190490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x14_16 : Sum (page 1489) 448 64 (-340016) := join (a:=448) (n:=32) (m:=32) (z:=(-149526)) (w:=(-190490)) p1489x14_15 p1489x15_16
private theorem p1489x16_17 : Sum (page 1489) 512 32 162795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x17_18 : Sum (page 1489) 544 32 (-195188) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x18_19 : Sum (page 1489) 576 32 (-3876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1489x17_19 : Sum (page 1489) 544 64 (-199064) := join (a:=544) (n:=32) (m:=32) (z:=(-195188)) (w:=(-3876)) p1489x17_18 p1489x18_19
private theorem p1489x16_19 : Sum (page 1489) 512 96 (-36269) := join (a:=512) (n:=32) (m:=64) (z:=162795) (w:=(-199064)) p1489x16_17 p1489x17_19
private theorem p1489x14_19 : Sum (page 1489) 448 160 (-376285) := join (a:=448) (n:=64) (m:=96) (z:=(-340016)) (w:=(-36269)) p1489x14_16 p1489x16_19
private theorem p1489x9_19 : Sum (page 1489) 288 320 (-505768) := join (a:=288) (n:=160) (m:=160) (z:=(-129483)) (w:=(-376285)) p1489x9_14 p1489x14_19
private theorem p1489x0_19 : Sum (page 1489) 0 608 (-187853) := join (a:=0) (n:=288) (m:=320) (z:=317915) (w:=(-505768)) p1489x0_9 p1489x9_19
private theorem r1489 : Mixed 1489 1490 := rect_one (certify (K:=1078) (blocks:=608) (s:=11062) (t:=(-187853)) (by decide +kernel) s1489x0_6 p1489x0_19 (by decide +kernel))
private theorem g1489 : Mixed 1490 1493 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s1493x0_1 : Sum (candidate 1493) 1 192 3626 := checked (by decide +kernel)
private theorem s1493x1_2 : Sum (candidate 1493) 193 192 (-3444) := checked (by decide +kernel)
private theorem s1493x2_3 : Sum (candidate 1493) 385 192 (-8144) := checked (by decide +kernel)
private theorem s1493x1_3 : Sum (candidate 1493) 193 384 (-11588) := join (a:=193) (n:=192) (m:=192) (z:=(-3444)) (w:=(-8144)) s1493x1_2 s1493x2_3
private theorem s1493x0_3 : Sum (candidate 1493) 1 576 (-7962) := join (a:=1) (n:=192) (m:=384) (z:=3626) (w:=(-11588)) s1493x0_1 s1493x1_3
private theorem s1493x3_4 : Sum (candidate 1493) 577 192 5554 := checked (by decide +kernel)
private theorem s1493x4_5 : Sum (candidate 1493) 769 192 488 := checked (by decide +kernel)
private theorem s1493x5_6 : Sum (candidate 1493) 961 117 12579 := checked (by decide +kernel)
private theorem s1493x4_6 : Sum (candidate 1493) 769 309 13067 := join (a:=769) (n:=192) (m:=117) (z:=488) (w:=12579) s1493x4_5 s1493x5_6
private theorem s1493x3_6 : Sum (candidate 1493) 577 501 18621 := join (a:=577) (n:=192) (m:=309) (z:=5554) (w:=13067) s1493x3_4 s1493x4_6
private theorem s1493x0_6 : Sum (candidate 1493) 1 1077 10659 := join (a:=1) (n:=576) (m:=501) (z:=(-7962)) (w:=18621) s1493x0_3 s1493x3_6
private theorem p1493x0_1 : Sum (page 1493) 0 32 617028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x1_2 : Sum (page 1493) 32 32 (-497235) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x0_2 : Sum (page 1493) 0 64 119793 := join (a:=0) (n:=32) (m:=32) (z:=617028) (w:=(-497235)) p1493x0_1 p1493x1_2
private theorem p1493x2_3 : Sum (page 1493) 64 32 (-635285) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x3_4 : Sum (page 1493) 96 32 450665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x2_4 : Sum (page 1493) 64 64 (-184620) := join (a:=64) (n:=32) (m:=32) (z:=(-635285)) (w:=450665) p1493x2_3 p1493x3_4
private theorem p1493x0_4 : Sum (page 1493) 0 128 (-64827) := join (a:=0) (n:=64) (m:=64) (z:=119793) (w:=(-184620)) p1493x0_2 p1493x2_4
private theorem p1493x4_5 : Sum (page 1493) 128 32 66931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x5_6 : Sum (page 1493) 160 32 21590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x4_6 : Sum (page 1493) 128 64 88521 := join (a:=128) (n:=32) (m:=32) (z:=66931) (w:=21590) p1493x4_5 p1493x5_6
private theorem p1493x6_7 : Sum (page 1493) 192 32 (-293494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x7_8 : Sum (page 1493) 224 32 323948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x8_9 : Sum (page 1493) 256 32 262890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x7_9 : Sum (page 1493) 224 64 586838 := join (a:=224) (n:=32) (m:=32) (z:=323948) (w:=262890) p1493x7_8 p1493x8_9
private theorem p1493x6_9 : Sum (page 1493) 192 96 293344 := join (a:=192) (n:=32) (m:=64) (z:=(-293494)) (w:=586838) p1493x6_7 p1493x7_9
private theorem p1493x4_9 : Sum (page 1493) 128 160 381865 := join (a:=128) (n:=64) (m:=96) (z:=88521) (w:=293344) p1493x4_6 p1493x6_9
private theorem p1493x0_9 : Sum (page 1493) 0 288 317038 := join (a:=0) (n:=128) (m:=160) (z:=(-64827)) (w:=381865) p1493x0_4 p1493x4_9
private theorem p1493x9_10 : Sum (page 1493) 288 32 (-466732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x10_11 : Sum (page 1493) 320 32 (-150610) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x9_11 : Sum (page 1493) 288 64 (-617342) := join (a:=288) (n:=32) (m:=32) (z:=(-466732)) (w:=(-150610)) p1493x9_10 p1493x10_11
private theorem p1493x11_12 : Sum (page 1493) 352 32 280507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x12_13 : Sum (page 1493) 384 32 214476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x13_14 : Sum (page 1493) 416 32 (-6672) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x12_14 : Sum (page 1493) 384 64 207804 := join (a:=384) (n:=32) (m:=32) (z:=214476) (w:=(-6672)) p1493x12_13 p1493x13_14
private theorem p1493x11_14 : Sum (page 1493) 352 96 488311 := join (a:=352) (n:=32) (m:=64) (z:=280507) (w:=207804) p1493x11_12 p1493x12_14
private theorem p1493x9_14 : Sum (page 1493) 288 160 (-129031) := join (a:=288) (n:=64) (m:=96) (z:=(-617342)) (w:=488311) p1493x9_11 p1493x11_14
private theorem p1493x14_15 : Sum (page 1493) 448 32 (-149165) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x15_16 : Sum (page 1493) 480 32 (-189979) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x14_16 : Sum (page 1493) 448 64 (-339144) := join (a:=448) (n:=32) (m:=32) (z:=(-149165)) (w:=(-189979)) p1493x14_15 p1493x15_16
private theorem p1493x16_17 : Sum (page 1493) 512 32 162386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x17_18 : Sum (page 1493) 544 32 (-194645) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x18_19 : Sum (page 1493) 576 31 (-52355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1493x17_19 : Sum (page 1493) 544 63 (-247000) := join (a:=544) (n:=32) (m:=31) (z:=(-194645)) (w:=(-52355)) p1493x17_18 p1493x18_19
private theorem p1493x16_19 : Sum (page 1493) 512 95 (-84614) := join (a:=512) (n:=32) (m:=63) (z:=162386) (w:=(-247000)) p1493x16_17 p1493x17_19
private theorem p1493x14_19 : Sum (page 1493) 448 159 (-423758) := join (a:=448) (n:=64) (m:=95) (z:=(-339144)) (w:=(-84614)) p1493x14_16 p1493x16_19
private theorem p1493x9_19 : Sum (page 1493) 288 319 (-552789) := join (a:=288) (n:=160) (m:=159) (z:=(-129031)) (w:=(-423758)) p1493x9_14 p1493x14_19
private theorem p1493x0_19 : Sum (page 1493) 0 607 (-235751) := join (a:=0) (n:=288) (m:=319) (z:=317038) (w:=(-552789)) p1493x0_9 p1493x9_19
private theorem r1493 : Mixed 1493 1494 := rect_one (certify (K:=1077) (blocks:=607) (s:=10659) (t:=(-235751)) (by decide +kernel) s1493x0_6 p1493x0_19 (by decide +kernel))
private theorem g1493 : Mixed 1494 1499 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s1499x0_1 : Sum (candidate 1499) 1 192 3182 := checked (by decide +kernel)
private theorem s1499x1_2 : Sum (candidate 1499) 193 192 (-2730) := checked (by decide +kernel)
private theorem s1499x2_3 : Sum (candidate 1499) 385 192 (-8528) := checked (by decide +kernel)
private theorem s1499x1_3 : Sum (candidate 1499) 193 384 (-11258) := join (a:=193) (n:=192) (m:=192) (z:=(-2730)) (w:=(-8528)) s1499x1_2 s1499x2_3
private theorem s1499x0_3 : Sum (candidate 1499) 1 576 (-8076) := join (a:=1) (n:=192) (m:=384) (z:=3182) (w:=(-11258)) s1499x0_1 s1499x1_3
private theorem s1499x3_4 : Sum (candidate 1499) 577 192 5060 := checked (by decide +kernel)
private theorem s1499x4_5 : Sum (candidate 1499) 769 192 1879 := checked (by decide +kernel)
private theorem s1499x5_6 : Sum (candidate 1499) 961 115 11118 := checked (by decide +kernel)
private theorem s1499x4_6 : Sum (candidate 1499) 769 307 12997 := join (a:=769) (n:=192) (m:=115) (z:=1879) (w:=11118) s1499x4_5 s1499x5_6
private theorem s1499x3_6 : Sum (candidate 1499) 577 499 18057 := join (a:=577) (n:=192) (m:=307) (z:=5060) (w:=12997) s1499x3_4 s1499x4_6
private theorem s1499x0_6 : Sum (candidate 1499) 1 1075 9981 := join (a:=1) (n:=576) (m:=499) (z:=(-8076)) (w:=18057) s1499x0_3 s1499x3_6
private theorem p1499x0_1 : Sum (page 1499) 0 32 614552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x1_2 : Sum (page 1499) 32 32 (-495158) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x0_2 : Sum (page 1499) 0 64 119394 := join (a:=0) (n:=32) (m:=32) (z:=614552) (w:=(-495158)) p1499x0_1 p1499x1_2
private theorem p1499x2_3 : Sum (page 1499) 64 32 (-632800) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x3_4 : Sum (page 1499) 96 32 448821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x2_4 : Sum (page 1499) 64 64 (-183979) := join (a:=64) (n:=32) (m:=32) (z:=(-632800)) (w:=448821) p1499x2_3 p1499x3_4
private theorem p1499x0_4 : Sum (page 1499) 0 128 (-64585) := join (a:=0) (n:=64) (m:=64) (z:=119394) (w:=(-183979)) p1499x0_2 p1499x2_4
private theorem p1499x4_5 : Sum (page 1499) 128 32 66646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x5_6 : Sum (page 1499) 160 32 21681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x4_6 : Sum (page 1499) 128 64 88327 := join (a:=128) (n:=32) (m:=32) (z:=66646) (w:=21681) p1499x4_5 p1499x5_6
private theorem p1499x6_7 : Sum (page 1499) 192 32 (-292362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x7_8 : Sum (page 1499) 224 32 322634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x8_9 : Sum (page 1499) 256 32 261838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x7_9 : Sum (page 1499) 224 64 584472 := join (a:=224) (n:=32) (m:=32) (z:=322634) (w:=261838) p1499x7_8 p1499x8_9
private theorem p1499x6_9 : Sum (page 1499) 192 96 292110 := join (a:=192) (n:=32) (m:=64) (z:=(-292362)) (w:=584472) p1499x6_7 p1499x7_9
private theorem p1499x4_9 : Sum (page 1499) 128 160 380437 := join (a:=128) (n:=64) (m:=96) (z:=88327) (w:=292110) p1499x4_6 p1499x6_9
private theorem p1499x0_9 : Sum (page 1499) 0 288 315852 := join (a:=0) (n:=128) (m:=160) (z:=(-64585)) (w:=380437) p1499x0_4 p1499x4_9
private theorem p1499x9_10 : Sum (page 1499) 288 32 (-464816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x10_11 : Sum (page 1499) 320 32 (-149947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x9_11 : Sum (page 1499) 288 64 (-614763) := join (a:=288) (n:=32) (m:=32) (z:=(-464816)) (w:=(-149947)) p1499x9_10 p1499x10_11
private theorem p1499x11_12 : Sum (page 1499) 352 32 279309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x12_13 : Sum (page 1499) 384 32 213545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x13_14 : Sum (page 1499) 416 32 (-6615) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x12_14 : Sum (page 1499) 384 64 206930 := join (a:=384) (n:=32) (m:=32) (z:=213545) (w:=(-6615)) p1499x12_13 p1499x13_14
private theorem p1499x11_14 : Sum (page 1499) 352 96 486239 := join (a:=352) (n:=32) (m:=64) (z:=279309) (w:=206930) p1499x11_12 p1499x12_14
private theorem p1499x9_14 : Sum (page 1499) 288 160 (-128524) := join (a:=288) (n:=64) (m:=96) (z:=(-614763)) (w:=486239) p1499x9_11 p1499x11_14
private theorem p1499x14_15 : Sum (page 1499) 448 32 (-148537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x15_16 : Sum (page 1499) 480 32 (-189234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x14_16 : Sum (page 1499) 448 64 (-337771) := join (a:=448) (n:=32) (m:=32) (z:=(-148537)) (w:=(-189234)) p1499x14_15 p1499x15_16
private theorem p1499x16_17 : Sum (page 1499) 512 32 161688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x17_18 : Sum (page 1499) 544 32 (-193916) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x18_19 : Sum (page 1499) 576 30 (-59509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1499x17_19 : Sum (page 1499) 544 62 (-253425) := join (a:=544) (n:=32) (m:=30) (z:=(-193916)) (w:=(-59509)) p1499x17_18 p1499x18_19
private theorem p1499x16_19 : Sum (page 1499) 512 94 (-91737) := join (a:=512) (n:=32) (m:=62) (z:=161688) (w:=(-253425)) p1499x16_17 p1499x17_19
private theorem p1499x14_19 : Sum (page 1499) 448 158 (-429508) := join (a:=448) (n:=64) (m:=94) (z:=(-337771)) (w:=(-91737)) p1499x14_16 p1499x16_19
private theorem p1499x9_19 : Sum (page 1499) 288 318 (-558032) := join (a:=288) (n:=160) (m:=158) (z:=(-128524)) (w:=(-429508)) p1499x9_14 p1499x14_19
private theorem p1499x0_19 : Sum (page 1499) 0 606 (-242180) := join (a:=0) (n:=288) (m:=318) (z:=315852) (w:=(-558032)) p1499x0_9 p1499x9_19
private theorem r1499 : Mixed 1499 1500 := rect_one (certify (K:=1075) (blocks:=606) (s:=9981) (t:=(-242180)) (by decide +kernel) s1499x0_6 p1499x0_19 (by decide +kernel))
private theorem g1499 : Mixed 1500 1511 := from_sparse (skip_interval (n:=11) (w:=0x80604058080a20048082604) (by decide +kernel))
private theorem s1511x0_1 : Sum (candidate 1511) 1 192 2195 := checked (by decide +kernel)
private theorem s1511x1_2 : Sum (candidate 1511) 193 192 (-912) := checked (by decide +kernel)
private theorem s1511x2_3 : Sum (candidate 1511) 385 192 (-9101) := checked (by decide +kernel)
private theorem s1511x1_3 : Sum (candidate 1511) 193 384 (-10013) := join (a:=193) (n:=192) (m:=192) (z:=(-912)) (w:=(-9101)) s1511x1_2 s1511x2_3
private theorem s1511x0_3 : Sum (candidate 1511) 1 576 (-7818) := join (a:=1) (n:=192) (m:=384) (z:=2195) (w:=(-10013)) s1511x0_1 s1511x1_3
private theorem s1511x3_4 : Sum (candidate 1511) 577 192 3905 := checked (by decide +kernel)
private theorem s1511x4_5 : Sum (candidate 1511) 769 192 4346 := checked (by decide +kernel)
private theorem s1511x5_6 : Sum (candidate 1511) 961 111 8412 := checked (by decide +kernel)
private theorem s1511x4_6 : Sum (candidate 1511) 769 303 12758 := join (a:=769) (n:=192) (m:=111) (z:=4346) (w:=8412) s1511x4_5 s1511x5_6
private theorem s1511x3_6 : Sum (candidate 1511) 577 495 16663 := join (a:=577) (n:=192) (m:=303) (z:=3905) (w:=12758) s1511x3_4 s1511x4_6
private theorem s1511x0_6 : Sum (candidate 1511) 1 1071 8845 := join (a:=1) (n:=576) (m:=495) (z:=(-7818)) (w:=16663) s1511x0_3 s1511x3_6
private theorem p1511x0_1 : Sum (page 1511) 0 32 609704 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x1_2 : Sum (page 1511) 32 32 (-491297) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x0_2 : Sum (page 1511) 0 64 118407 := join (a:=0) (n:=32) (m:=32) (z:=609704) (w:=(-491297)) p1511x0_1 p1511x1_2
private theorem p1511x2_3 : Sum (page 1511) 64 32 (-627739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x3_4 : Sum (page 1511) 96 32 445177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x2_4 : Sum (page 1511) 64 64 (-182562) := join (a:=64) (n:=32) (m:=32) (z:=(-627739)) (w:=445177) p1511x2_3 p1511x3_4
private theorem p1511x0_4 : Sum (page 1511) 0 128 (-64155) := join (a:=0) (n:=64) (m:=64) (z:=118407) (w:=(-182562)) p1511x0_2 p1511x2_4
private theorem p1511x4_5 : Sum (page 1511) 128 32 66164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x5_6 : Sum (page 1511) 160 32 21436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x4_6 : Sum (page 1511) 128 64 87600 := join (a:=128) (n:=32) (m:=32) (z:=66164) (w:=21436) p1511x4_5 p1511x5_6
private theorem p1511x6_7 : Sum (page 1511) 192 32 (-290016) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x7_8 : Sum (page 1511) 224 32 320112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x8_9 : Sum (page 1511) 256 32 259736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x7_9 : Sum (page 1511) 224 64 579848 := join (a:=224) (n:=32) (m:=32) (z:=320112) (w:=259736) p1511x7_8 p1511x8_9
private theorem p1511x6_9 : Sum (page 1511) 192 96 289832 := join (a:=192) (n:=32) (m:=64) (z:=(-290016)) (w:=579848) p1511x6_7 p1511x7_9
private theorem p1511x4_9 : Sum (page 1511) 128 160 377432 := join (a:=128) (n:=64) (m:=96) (z:=87600) (w:=289832) p1511x4_6 p1511x6_9
private theorem p1511x0_9 : Sum (page 1511) 0 288 313277 := join (a:=0) (n:=128) (m:=160) (z:=(-64155)) (w:=377432) p1511x0_4 p1511x4_9
private theorem p1511x9_10 : Sum (page 1511) 288 32 (-461163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x10_11 : Sum (page 1511) 320 32 (-148770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x9_11 : Sum (page 1511) 288 64 (-609933) := join (a:=288) (n:=32) (m:=32) (z:=(-461163)) (w:=(-148770)) p1511x9_10 p1511x10_11
private theorem p1511x11_12 : Sum (page 1511) 352 32 277144 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x12_13 : Sum (page 1511) 384 32 211880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x13_14 : Sum (page 1511) 416 32 (-6626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x12_14 : Sum (page 1511) 384 64 205254 := join (a:=384) (n:=32) (m:=32) (z:=211880) (w:=(-6626)) p1511x12_13 p1511x13_14
private theorem p1511x11_14 : Sum (page 1511) 352 96 482398 := join (a:=352) (n:=32) (m:=64) (z:=277144) (w:=205254) p1511x11_12 p1511x12_14
private theorem p1511x9_14 : Sum (page 1511) 288 160 (-127535) := join (a:=288) (n:=64) (m:=96) (z:=(-609933)) (w:=482398) p1511x9_11 p1511x11_14
private theorem p1511x14_15 : Sum (page 1511) 448 32 (-147321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x15_16 : Sum (page 1511) 480 32 (-187621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x14_16 : Sum (page 1511) 448 64 (-334942) := join (a:=448) (n:=32) (m:=32) (z:=(-147321)) (w:=(-187621)) p1511x14_15 p1511x15_16
private theorem p1511x16_17 : Sum (page 1511) 512 32 160410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x17_18 : Sum (page 1511) 544 32 (-192361) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x18_19 : Sum (page 1511) 576 27 (-104011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1511x17_19 : Sum (page 1511) 544 59 (-296372) := join (a:=544) (n:=32) (m:=27) (z:=(-192361)) (w:=(-104011)) p1511x17_18 p1511x18_19
private theorem p1511x16_19 : Sum (page 1511) 512 91 (-135962) := join (a:=512) (n:=32) (m:=59) (z:=160410) (w:=(-296372)) p1511x16_17 p1511x17_19
private theorem p1511x14_19 : Sum (page 1511) 448 155 (-470904) := join (a:=448) (n:=64) (m:=91) (z:=(-334942)) (w:=(-135962)) p1511x14_16 p1511x16_19
private theorem p1511x9_19 : Sum (page 1511) 288 315 (-598439) := join (a:=288) (n:=160) (m:=155) (z:=(-127535)) (w:=(-470904)) p1511x9_14 p1511x14_19
private theorem p1511x0_19 : Sum (page 1511) 0 603 (-285162) := join (a:=0) (n:=288) (m:=315) (z:=313277) (w:=(-598439)) p1511x0_9 p1511x9_19
private theorem r1511 : Mixed 1511 1512 := rect_one (certify (K:=1071) (blocks:=603) (s:=8845) (t:=(-285162)) (by decide +kernel) s1511x0_6 p1511x0_19 (by decide +kernel))
private theorem g1511 : Mixed 1512 1523 := from_sparse (skip_interval (n:=11) (w:=0x812100f8084a04018082208) (by decide +kernel))
private theorem s1523x0_1 : Sum (candidate 1523) 1 192 1806 := checked (by decide +kernel)
private theorem s1523x1_2 : Sum (candidate 1523) 193 192 (-217) := checked (by decide +kernel)
private theorem s1523x2_3 : Sum (candidate 1523) 385 192 (-9122) := checked (by decide +kernel)
private theorem s1523x1_3 : Sum (candidate 1523) 193 384 (-9339) := join (a:=193) (n:=192) (m:=192) (z:=(-217)) (w:=(-9122)) s1523x1_2 s1523x2_3
private theorem s1523x0_3 : Sum (candidate 1523) 1 576 (-7533) := join (a:=1) (n:=192) (m:=384) (z:=1806) (w:=(-9339)) s1523x0_1 s1523x1_3
private theorem s1523x3_4 : Sum (candidate 1523) 577 192 3148 := checked (by decide +kernel)
private theorem s1523x4_5 : Sum (candidate 1523) 769 192 6112 := checked (by decide +kernel)
private theorem s1523x5_6 : Sum (candidate 1523) 961 106 6263 := checked (by decide +kernel)
private theorem s1523x4_6 : Sum (candidate 1523) 769 298 12375 := join (a:=769) (n:=192) (m:=106) (z:=6112) (w:=6263) s1523x4_5 s1523x5_6
private theorem s1523x3_6 : Sum (candidate 1523) 577 490 15523 := join (a:=577) (n:=192) (m:=298) (z:=3148) (w:=12375) s1523x3_4 s1523x4_6
private theorem s1523x0_6 : Sum (candidate 1523) 1 1066 7990 := join (a:=1) (n:=576) (m:=490) (z:=(-7533)) (w:=15523) s1523x0_3 s1523x3_6
private theorem p1523x0_1 : Sum (page 1523) 0 32 604813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x1_2 : Sum (page 1523) 32 32 (-487325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x0_2 : Sum (page 1523) 0 64 117488 := join (a:=0) (n:=32) (m:=32) (z:=604813) (w:=(-487325)) p1523x0_1 p1523x1_2
private theorem p1523x2_3 : Sum (page 1523) 64 32 (-622727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x3_4 : Sum (page 1523) 96 32 441730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x2_4 : Sum (page 1523) 64 64 (-180997) := join (a:=64) (n:=32) (m:=32) (z:=(-622727)) (w:=441730) p1523x2_3 p1523x3_4
private theorem p1523x0_4 : Sum (page 1523) 0 128 (-63509) := join (a:=0) (n:=64) (m:=64) (z:=117488) (w:=(-180997)) p1523x0_2 p1523x2_4
private theorem p1523x4_5 : Sum (page 1523) 128 32 65611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x5_6 : Sum (page 1523) 160 32 21334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x4_6 : Sum (page 1523) 128 64 86945 := join (a:=128) (n:=32) (m:=32) (z:=65611) (w:=21334) p1523x4_5 p1523x5_6
private theorem p1523x6_7 : Sum (page 1523) 192 32 (-287842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x7_8 : Sum (page 1523) 224 32 317558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x8_9 : Sum (page 1523) 256 32 257724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x7_9 : Sum (page 1523) 224 64 575282 := join (a:=224) (n:=32) (m:=32) (z:=317558) (w:=257724) p1523x7_8 p1523x8_9
private theorem p1523x6_9 : Sum (page 1523) 192 96 287440 := join (a:=192) (n:=32) (m:=64) (z:=(-287842)) (w:=575282) p1523x6_7 p1523x7_9
private theorem p1523x4_9 : Sum (page 1523) 128 160 374385 := join (a:=128) (n:=64) (m:=96) (z:=86945) (w:=287440) p1523x4_6 p1523x6_9
private theorem p1523x0_9 : Sum (page 1523) 0 288 310876 := join (a:=0) (n:=128) (m:=160) (z:=(-63509)) (w:=374385) p1523x0_4 p1523x4_9
private theorem p1523x9_10 : Sum (page 1523) 288 32 (-457475) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x10_11 : Sum (page 1523) 320 32 (-147578) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x9_11 : Sum (page 1523) 288 64 (-605053) := join (a:=288) (n:=32) (m:=32) (z:=(-457475)) (w:=(-147578)) p1523x9_10 p1523x10_11
private theorem p1523x11_12 : Sum (page 1523) 352 32 274970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x12_13 : Sum (page 1523) 384 32 210212 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x13_14 : Sum (page 1523) 416 32 (-6503) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x12_14 : Sum (page 1523) 384 64 203709 := join (a:=384) (n:=32) (m:=32) (z:=210212) (w:=(-6503)) p1523x12_13 p1523x13_14
private theorem p1523x11_14 : Sum (page 1523) 352 96 478679 := join (a:=352) (n:=32) (m:=64) (z:=274970) (w:=203709) p1523x11_12 p1523x12_14
private theorem p1523x9_14 : Sum (page 1523) 288 160 (-126374) := join (a:=288) (n:=64) (m:=96) (z:=(-605053)) (w:=478679) p1523x9_11 p1523x11_14
private theorem p1523x14_15 : Sum (page 1523) 448 32 (-146177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x15_16 : Sum (page 1523) 480 32 (-186179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x14_16 : Sum (page 1523) 448 64 (-332356) := join (a:=448) (n:=32) (m:=32) (z:=(-146177)) (w:=(-186179)) p1523x14_15 p1523x15_16
private theorem p1523x16_17 : Sum (page 1523) 512 32 159082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x17_18 : Sum (page 1523) 544 32 (-190848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x18_19 : Sum (page 1523) 576 25 (-35173) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1523x17_19 : Sum (page 1523) 544 57 (-226021) := join (a:=544) (n:=32) (m:=25) (z:=(-190848)) (w:=(-35173)) p1523x17_18 p1523x18_19
private theorem p1523x16_19 : Sum (page 1523) 512 89 (-66939) := join (a:=512) (n:=32) (m:=57) (z:=159082) (w:=(-226021)) p1523x16_17 p1523x17_19
private theorem p1523x14_19 : Sum (page 1523) 448 153 (-399295) := join (a:=448) (n:=64) (m:=89) (z:=(-332356)) (w:=(-66939)) p1523x14_16 p1523x16_19
private theorem p1523x9_19 : Sum (page 1523) 288 313 (-525669) := join (a:=288) (n:=160) (m:=153) (z:=(-126374)) (w:=(-399295)) p1523x9_14 p1523x14_19
private theorem p1523x0_19 : Sum (page 1523) 0 601 (-214793) := join (a:=0) (n:=288) (m:=313) (z:=310876) (w:=(-525669)) p1523x0_9 p1523x9_19
private theorem r1523 : Mixed 1523 1524 := rect_one (certify (K:=1066) (blocks:=601) (s:=7990) (t:=(-214793)) (by decide +kernel) s1523x0_6 p1523x0_19 (by decide +kernel))
private theorem g1523 : Mixed 1524 1531 := from_sparse (skip_interval (n:=7) (w:=0x81608018083204) (by decide +kernel))
private theorem s1531x0_1 : Sum (candidate 1531) 1 192 1623 := checked (by decide +kernel)
private theorem s1531x1_2 : Sum (candidate 1531) 193 192 368 := checked (by decide +kernel)
private theorem s1531x2_3 : Sum (candidate 1531) 385 192 (-9348) := checked (by decide +kernel)
private theorem s1531x1_3 : Sum (candidate 1531) 193 384 (-8980) := join (a:=193) (n:=192) (m:=192) (z:=368) (w:=(-9348)) s1531x1_2 s1531x2_3
private theorem s1531x0_3 : Sum (candidate 1531) 1 576 (-7357) := join (a:=1) (n:=192) (m:=384) (z:=1623) (w:=(-8980)) s1531x0_1 s1531x1_3
private theorem s1531x3_4 : Sum (candidate 1531) 577 192 2506 := checked (by decide +kernel)
private theorem s1531x4_5 : Sum (candidate 1531) 769 192 7605 := checked (by decide +kernel)
private theorem s1531x5_6 : Sum (candidate 1531) 961 104 4531 := checked (by decide +kernel)
private theorem s1531x4_6 : Sum (candidate 1531) 769 296 12136 := join (a:=769) (n:=192) (m:=104) (z:=7605) (w:=4531) s1531x4_5 s1531x5_6
private theorem s1531x3_6 : Sum (candidate 1531) 577 488 14642 := join (a:=577) (n:=192) (m:=296) (z:=2506) (w:=12136) s1531x3_4 s1531x4_6
private theorem s1531x0_6 : Sum (candidate 1531) 1 1064 7285 := join (a:=1) (n:=576) (m:=488) (z:=(-7357)) (w:=14642) s1531x0_3 s1531x3_6
private theorem p1531x0_1 : Sum (page 1531) 0 32 601713 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x1_2 : Sum (page 1531) 32 32 (-484883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x0_2 : Sum (page 1531) 0 64 116830 := join (a:=0) (n:=32) (m:=32) (z:=601713) (w:=(-484883)) p1531x0_1 p1531x1_2
private theorem p1531x2_3 : Sum (page 1531) 64 32 (-619585) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x3_4 : Sum (page 1531) 96 32 439470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x2_4 : Sum (page 1531) 64 64 (-180115) := join (a:=64) (n:=32) (m:=32) (z:=(-619585)) (w:=439470) p1531x2_3 p1531x3_4
private theorem p1531x0_4 : Sum (page 1531) 0 128 (-63285) := join (a:=0) (n:=64) (m:=64) (z:=116830) (w:=(-180115)) p1531x0_2 p1531x2_4
private theorem p1531x4_5 : Sum (page 1531) 128 32 65342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x5_6 : Sum (page 1531) 160 32 21197 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x4_6 : Sum (page 1531) 128 64 86539 := join (a:=128) (n:=32) (m:=32) (z:=65342) (w:=21197) p1531x4_5 p1531x5_6
private theorem p1531x6_7 : Sum (page 1531) 192 32 (-286225) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x7_8 : Sum (page 1531) 224 32 315851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x8_9 : Sum (page 1531) 256 32 256398 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x7_9 : Sum (page 1531) 224 64 572249 := join (a:=224) (n:=32) (m:=32) (z:=315851) (w:=256398) p1531x7_8 p1531x8_9
private theorem p1531x6_9 : Sum (page 1531) 192 96 286024 := join (a:=192) (n:=32) (m:=64) (z:=(-286225)) (w:=572249) p1531x6_7 p1531x7_9
private theorem p1531x4_9 : Sum (page 1531) 128 160 372563 := join (a:=128) (n:=64) (m:=96) (z:=86539) (w:=286024) p1531x4_6 p1531x6_9
private theorem p1531x0_9 : Sum (page 1531) 0 288 309278 := join (a:=0) (n:=128) (m:=160) (z:=(-63285)) (w:=372563) p1531x0_4 p1531x4_9
private theorem p1531x9_10 : Sum (page 1531) 288 32 (-455148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x10_11 : Sum (page 1531) 320 32 (-146830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x9_11 : Sum (page 1531) 288 64 (-601978) := join (a:=288) (n:=32) (m:=32) (z:=(-455148)) (w:=(-146830)) p1531x9_10 p1531x10_11
private theorem p1531x11_12 : Sum (page 1531) 352 32 273562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x12_13 : Sum (page 1531) 384 32 209108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x13_14 : Sum (page 1531) 416 32 (-6516) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x12_14 : Sum (page 1531) 384 64 202592 := join (a:=384) (n:=32) (m:=32) (z:=209108) (w:=(-6516)) p1531x12_13 p1531x13_14
private theorem p1531x11_14 : Sum (page 1531) 352 96 476154 := join (a:=352) (n:=32) (m:=64) (z:=273562) (w:=202592) p1531x11_12 p1531x12_14
private theorem p1531x9_14 : Sum (page 1531) 288 160 (-125824) := join (a:=288) (n:=64) (m:=96) (z:=(-601978)) (w:=476154) p1531x9_11 p1531x11_14
private theorem p1531x14_15 : Sum (page 1531) 448 32 (-145470) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x15_16 : Sum (page 1531) 480 32 (-185224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x14_16 : Sum (page 1531) 448 64 (-330694) := join (a:=448) (n:=32) (m:=32) (z:=(-145470)) (w:=(-185224)) p1531x14_15 p1531x15_16
private theorem p1531x16_17 : Sum (page 1531) 512 32 158239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x17_18 : Sum (page 1531) 544 32 (-189894) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x18_19 : Sum (page 1531) 576 23 (-65661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1531x17_19 : Sum (page 1531) 544 55 (-255555) := join (a:=544) (n:=32) (m:=23) (z:=(-189894)) (w:=(-65661)) p1531x17_18 p1531x18_19
private theorem p1531x16_19 : Sum (page 1531) 512 87 (-97316) := join (a:=512) (n:=32) (m:=55) (z:=158239) (w:=(-255555)) p1531x16_17 p1531x17_19
private theorem p1531x14_19 : Sum (page 1531) 448 151 (-428010) := join (a:=448) (n:=64) (m:=87) (z:=(-330694)) (w:=(-97316)) p1531x14_16 p1531x16_19
private theorem p1531x9_19 : Sum (page 1531) 288 311 (-553834) := join (a:=288) (n:=160) (m:=151) (z:=(-125824)) (w:=(-428010)) p1531x9_14 p1531x14_19
private theorem p1531x0_19 : Sum (page 1531) 0 599 (-244556) := join (a:=0) (n:=288) (m:=311) (z:=309278) (w:=(-553834)) p1531x0_9 p1531x9_19
private theorem r1531 : Mixed 1531 1532 := rect_one (certify (K:=1064) (blocks:=599) (s:=7285) (t:=(-244556)) (by decide +kernel) s1531x0_6 p1531x0_19 (by decide +kernel))
private theorem g1531 : Mixed 1532 1543 := from_sparse (skip_interval (n:=11) (w:=0x82e04098083a03028080604) (by decide +kernel))
private theorem s1543x0_1 : Sum (candidate 1543) 1 192 801 := checked (by decide +kernel)
private theorem s1543x1_2 : Sum (candidate 1543) 193 192 1468 := checked (by decide +kernel)
private theorem s1543x2_3 : Sum (candidate 1543) 385 192 (-9525) := checked (by decide +kernel)
private theorem s1543x1_3 : Sum (candidate 1543) 193 384 (-8057) := join (a:=193) (n:=192) (m:=192) (z:=1468) (w:=(-9525)) s1543x1_2 s1543x2_3
private theorem s1543x0_3 : Sum (candidate 1543) 1 576 (-7256) := join (a:=1) (n:=192) (m:=384) (z:=801) (w:=(-8057)) s1543x0_1 s1543x1_3
private theorem s1543x3_4 : Sum (candidate 1543) 577 192 1137 := checked (by decide +kernel)
private theorem s1543x4_5 : Sum (candidate 1543) 769 192 10337 := checked (by decide +kernel)
private theorem s1543x5_6 : Sum (candidate 1543) 961 100 2121 := checked (by decide +kernel)
private theorem s1543x4_6 : Sum (candidate 1543) 769 292 12458 := join (a:=769) (n:=192) (m:=100) (z:=10337) (w:=2121) s1543x4_5 s1543x5_6
private theorem s1543x3_6 : Sum (candidate 1543) 577 484 13595 := join (a:=577) (n:=192) (m:=292) (z:=1137) (w:=12458) s1543x3_4 s1543x4_6
private theorem s1543x0_6 : Sum (candidate 1543) 1 1060 6339 := join (a:=1) (n:=576) (m:=484) (z:=(-7256)) (w:=13595) s1543x0_3 s1543x3_6
private theorem p1543x0_1 : Sum (page 1543) 0 32 597031 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x1_2 : Sum (page 1543) 32 32 (-481151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x0_2 : Sum (page 1543) 0 64 115880 := join (a:=0) (n:=32) (m:=32) (z:=597031) (w:=(-481151)) p1543x0_1 p1543x1_2
private theorem p1543x2_3 : Sum (page 1543) 64 32 (-614750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x3_4 : Sum (page 1543) 96 32 436030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x2_4 : Sum (page 1543) 64 64 (-178720) := join (a:=64) (n:=32) (m:=32) (z:=(-614750)) (w:=436030) p1543x2_3 p1543x3_4
private theorem p1543x0_4 : Sum (page 1543) 0 128 (-62840) := join (a:=0) (n:=64) (m:=64) (z:=115880) (w:=(-178720)) p1543x0_2 p1543x2_4
private theorem p1543x4_5 : Sum (page 1543) 128 32 64741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x5_6 : Sum (page 1543) 160 32 21014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x4_6 : Sum (page 1543) 128 64 85755 := join (a:=128) (n:=32) (m:=32) (z:=64741) (w:=21014) p1543x4_5 p1543x5_6
private theorem p1543x6_7 : Sum (page 1543) 192 32 (-283984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x7_8 : Sum (page 1543) 224 32 313427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x8_9 : Sum (page 1543) 256 32 254390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x7_9 : Sum (page 1543) 224 64 567817 := join (a:=224) (n:=32) (m:=32) (z:=313427) (w:=254390) p1543x7_8 p1543x8_9
private theorem p1543x6_9 : Sum (page 1543) 192 96 283833 := join (a:=192) (n:=32) (m:=64) (z:=(-283984)) (w:=567817) p1543x6_7 p1543x7_9
private theorem p1543x4_9 : Sum (page 1543) 128 160 369588 := join (a:=128) (n:=64) (m:=96) (z:=85755) (w:=283833) p1543x4_6 p1543x6_9
private theorem p1543x0_9 : Sum (page 1543) 0 288 306748 := join (a:=0) (n:=128) (m:=160) (z:=(-62840)) (w:=369588) p1543x0_4 p1543x4_9
private theorem p1543x9_10 : Sum (page 1543) 288 32 (-451503) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x10_11 : Sum (page 1543) 320 32 (-145696) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x9_11 : Sum (page 1543) 288 64 (-597199) := join (a:=288) (n:=32) (m:=32) (z:=(-451503)) (w:=(-145696)) p1543x9_10 p1543x10_11
private theorem p1543x11_12 : Sum (page 1543) 352 32 271453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x12_13 : Sum (page 1543) 384 32 207485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x13_14 : Sum (page 1543) 416 32 (-6501) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x12_14 : Sum (page 1543) 384 64 200984 := join (a:=384) (n:=32) (m:=32) (z:=207485) (w:=(-6501)) p1543x12_13 p1543x13_14
private theorem p1543x11_14 : Sum (page 1543) 352 96 472437 := join (a:=352) (n:=32) (m:=64) (z:=271453) (w:=200984) p1543x11_12 p1543x12_14
private theorem p1543x9_14 : Sum (page 1543) 288 160 (-124762) := join (a:=288) (n:=64) (m:=96) (z:=(-597199)) (w:=472437) p1543x9_11 p1543x11_14
private theorem p1543x14_15 : Sum (page 1543) 448 32 (-144278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x15_16 : Sum (page 1543) 480 32 (-183753) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x14_16 : Sum (page 1543) 448 64 (-328031) := join (a:=448) (n:=32) (m:=32) (z:=(-144278)) (w:=(-183753)) p1543x14_15 p1543x15_16
private theorem p1543x16_17 : Sum (page 1543) 512 32 157077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x17_18 : Sum (page 1543) 544 32 (-188448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x18_19 : Sum (page 1543) 576 21 (-55762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1543x17_19 : Sum (page 1543) 544 53 (-244210) := join (a:=544) (n:=32) (m:=21) (z:=(-188448)) (w:=(-55762)) p1543x17_18 p1543x18_19
private theorem p1543x16_19 : Sum (page 1543) 512 85 (-87133) := join (a:=512) (n:=32) (m:=53) (z:=157077) (w:=(-244210)) p1543x16_17 p1543x17_19
private theorem p1543x14_19 : Sum (page 1543) 448 149 (-415164) := join (a:=448) (n:=64) (m:=85) (z:=(-328031)) (w:=(-87133)) p1543x14_16 p1543x16_19
private theorem p1543x9_19 : Sum (page 1543) 288 309 (-539926) := join (a:=288) (n:=160) (m:=149) (z:=(-124762)) (w:=(-415164)) p1543x9_14 p1543x14_19
private theorem p1543x0_19 : Sum (page 1543) 0 597 (-233178) := join (a:=0) (n:=288) (m:=309) (z:=306748) (w:=(-539926)) p1543x0_9 p1543x9_19
private theorem r1543 : Mixed 1543 1544 := rect_one (certify (K:=1060) (blocks:=597) (s:=6339) (t:=(-233178)) (by decide +kernel) s1543x0_6 p1543x0_19 (by decide +kernel))
private theorem g1543 : Mixed 1544 1549 := from_sparse (skip_interval (n:=5) (w:=0x4038080608) (by decide +kernel))
private theorem s1549x0_1 : Sum (candidate 1549) 1 192 377 := checked (by decide +kernel)
private theorem s1549x1_2 : Sum (candidate 1549) 193 192 1952 := checked (by decide +kernel)
private theorem s1549x2_3 : Sum (candidate 1549) 385 192 (-9753) := checked (by decide +kernel)
private theorem s1549x1_3 : Sum (candidate 1549) 193 384 (-7801) := join (a:=193) (n:=192) (m:=192) (z:=1952) (w:=(-9753)) s1549x1_2 s1549x2_3
private theorem s1549x0_3 : Sum (candidate 1549) 1 576 (-7424) := join (a:=1) (n:=192) (m:=384) (z:=377) (w:=(-7801)) s1549x0_1 s1549x1_3
private theorem s1549x3_4 : Sum (candidate 1549) 577 192 437 := checked (by decide +kernel)
private theorem s1549x4_5 : Sum (candidate 1549) 769 192 11611 := checked (by decide +kernel)
private theorem s1549x5_6 : Sum (candidate 1549) 961 97 1180 := checked (by decide +kernel)
private theorem s1549x4_6 : Sum (candidate 1549) 769 289 12791 := join (a:=769) (n:=192) (m:=97) (z:=11611) (w:=1180) s1549x4_5 s1549x5_6
private theorem s1549x3_6 : Sum (candidate 1549) 577 481 13228 := join (a:=577) (n:=192) (m:=289) (z:=437) (w:=12791) s1549x3_4 s1549x4_6
private theorem s1549x0_6 : Sum (candidate 1549) 1 1057 5804 := join (a:=1) (n:=576) (m:=481) (z:=(-7424)) (w:=13228) s1549x0_3 s1549x3_6
private theorem p1549x0_1 : Sum (page 1549) 0 32 594711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x1_2 : Sum (page 1549) 32 32 (-479168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x0_2 : Sum (page 1549) 0 64 115543 := join (a:=0) (n:=32) (m:=32) (z:=594711) (w:=(-479168)) p1549x0_1 p1549x1_2
private theorem p1549x2_3 : Sum (page 1549) 64 32 (-612385) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x3_4 : Sum (page 1549) 96 32 434322 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x2_4 : Sum (page 1549) 64 64 (-178063) := join (a:=64) (n:=32) (m:=32) (z:=(-612385)) (w:=434322) p1549x2_3 p1549x3_4
private theorem p1549x0_4 : Sum (page 1549) 0 128 (-62520) := join (a:=0) (n:=64) (m:=64) (z:=115543) (w:=(-178063)) p1549x0_2 p1549x2_4
private theorem p1549x4_5 : Sum (page 1549) 128 32 64579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x5_6 : Sum (page 1549) 160 32 20938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x4_6 : Sum (page 1549) 128 64 85517 := join (a:=128) (n:=32) (m:=32) (z:=64579) (w:=20938) p1549x4_5 p1549x5_6
private theorem p1549x6_7 : Sum (page 1549) 192 32 (-282958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x7_8 : Sum (page 1549) 224 32 312151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x8_9 : Sum (page 1549) 256 32 253482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x7_9 : Sum (page 1549) 224 64 565633 := join (a:=224) (n:=32) (m:=32) (z:=312151) (w:=253482) p1549x7_8 p1549x8_9
private theorem p1549x6_9 : Sum (page 1549) 192 96 282675 := join (a:=192) (n:=32) (m:=64) (z:=(-282958)) (w:=565633) p1549x6_7 p1549x7_9
private theorem p1549x4_9 : Sum (page 1549) 128 160 368192 := join (a:=128) (n:=64) (m:=96) (z:=85517) (w:=282675) p1549x4_6 p1549x6_9
private theorem p1549x0_9 : Sum (page 1549) 0 288 305672 := join (a:=0) (n:=128) (m:=160) (z:=(-62520)) (w:=368192) p1549x0_4 p1549x4_9
private theorem p1549x9_10 : Sum (page 1549) 288 32 (-449869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x10_11 : Sum (page 1549) 320 32 (-145072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x9_11 : Sum (page 1549) 288 64 (-594941) := join (a:=288) (n:=32) (m:=32) (z:=(-449869)) (w:=(-145072)) p1549x9_10 p1549x10_11
private theorem p1549x11_12 : Sum (page 1549) 352 32 270406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x12_13 : Sum (page 1549) 384 32 206749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x13_14 : Sum (page 1549) 416 32 (-6398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x12_14 : Sum (page 1549) 384 64 200351 := join (a:=384) (n:=32) (m:=32) (z:=206749) (w:=(-6398)) p1549x12_13 p1549x13_14
private theorem p1549x11_14 : Sum (page 1549) 352 96 470757 := join (a:=352) (n:=32) (m:=64) (z:=270406) (w:=200351) p1549x11_12 p1549x12_14
private theorem p1549x9_14 : Sum (page 1549) 288 160 (-124184) := join (a:=288) (n:=64) (m:=96) (z:=(-594941)) (w:=470757) p1549x9_11 p1549x11_14
private theorem p1549x14_15 : Sum (page 1549) 448 32 (-143728) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x15_16 : Sum (page 1549) 480 32 (-183036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x14_16 : Sum (page 1549) 448 64 (-326764) := join (a:=448) (n:=32) (m:=32) (z:=(-143728)) (w:=(-183036)) p1549x14_15 p1549x15_16
private theorem p1549x16_17 : Sum (page 1549) 512 32 156479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x17_18 : Sum (page 1549) 544 32 (-187665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x18_19 : Sum (page 1549) 576 20 (-41798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1549x17_19 : Sum (page 1549) 544 52 (-229463) := join (a:=544) (n:=32) (m:=20) (z:=(-187665)) (w:=(-41798)) p1549x17_18 p1549x18_19
private theorem p1549x16_19 : Sum (page 1549) 512 84 (-72984) := join (a:=512) (n:=32) (m:=52) (z:=156479) (w:=(-229463)) p1549x16_17 p1549x17_19
private theorem p1549x14_19 : Sum (page 1549) 448 148 (-399748) := join (a:=448) (n:=64) (m:=84) (z:=(-326764)) (w:=(-72984)) p1549x14_16 p1549x16_19
private theorem p1549x9_19 : Sum (page 1549) 288 308 (-523932) := join (a:=288) (n:=160) (m:=148) (z:=(-124184)) (w:=(-399748)) p1549x9_14 p1549x14_19
private theorem p1549x0_19 : Sum (page 1549) 0 596 (-218260) := join (a:=0) (n:=288) (m:=308) (z:=305672) (w:=(-523932)) p1549x0_9 p1549x9_19
private theorem r1549 : Mixed 1549 1550 := rect_one (certify (K:=1057) (blocks:=596) (s:=5804) (t:=(-218260)) (by decide +kernel) s1549x0_6 p1549x0_19 (by decide +kernel))
private theorem g1549 : Mixed 1550 1553 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s1553x0_1 : Sum (candidate 1553) 1 192 788 := checked (by decide +kernel)
private theorem s1553x1_2 : Sum (candidate 1553) 193 192 1854 := checked (by decide +kernel)
private theorem s1553x2_3 : Sum (candidate 1553) 385 192 (-9840) := checked (by decide +kernel)
private theorem s1553x1_3 : Sum (candidate 1553) 193 384 (-7986) := join (a:=193) (n:=192) (m:=192) (z:=1854) (w:=(-9840)) s1553x1_2 s1553x2_3
private theorem s1553x0_3 : Sum (candidate 1553) 1 576 (-7198) := join (a:=1) (n:=192) (m:=384) (z:=788) (w:=(-7986)) s1553x0_1 s1553x1_3
private theorem s1553x3_4 : Sum (candidate 1553) 577 192 352 := checked (by decide +kernel)
private theorem s1553x4_5 : Sum (candidate 1553) 769 192 12360 := checked (by decide +kernel)
private theorem s1553x5_6 : Sum (candidate 1553) 961 96 (-52) := checked (by decide +kernel)
private theorem s1553x4_6 : Sum (candidate 1553) 769 288 12308 := join (a:=769) (n:=192) (m:=96) (z:=12360) (w:=(-52)) s1553x4_5 s1553x5_6
private theorem s1553x3_6 : Sum (candidate 1553) 577 480 12660 := join (a:=577) (n:=192) (m:=288) (z:=352) (w:=12308) s1553x3_4 s1553x4_6
private theorem s1553x0_6 : Sum (candidate 1553) 1 1056 5462 := join (a:=1) (n:=576) (m:=480) (z:=(-7198)) (w:=12660) s1553x0_3 s1553x3_6
private theorem p1553x0_1 : Sum (page 1553) 0 32 593210 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x1_2 : Sum (page 1553) 32 32 (-478081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x0_2 : Sum (page 1553) 0 64 115129 := join (a:=0) (n:=32) (m:=32) (z:=593210) (w:=(-478081)) p1553x0_1 p1553x1_2
private theorem p1553x2_3 : Sum (page 1553) 64 32 (-610758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x3_4 : Sum (page 1553) 96 32 433154 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x2_4 : Sum (page 1553) 64 64 (-177604) := join (a:=64) (n:=32) (m:=32) (z:=(-610758)) (w:=433154) p1553x2_3 p1553x3_4
private theorem p1553x0_4 : Sum (page 1553) 0 128 (-62475) := join (a:=0) (n:=64) (m:=64) (z:=115129) (w:=(-177604)) p1553x0_2 p1553x2_4
private theorem p1553x4_5 : Sum (page 1553) 128 32 64402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x5_6 : Sum (page 1553) 160 32 20838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x4_6 : Sum (page 1553) 128 64 85240 := join (a:=128) (n:=32) (m:=32) (z:=64402) (w:=20838) p1553x4_5 p1553x5_6
private theorem p1553x6_7 : Sum (page 1553) 192 32 (-282098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x7_8 : Sum (page 1553) 224 32 311486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x8_9 : Sum (page 1553) 256 32 252725 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x7_9 : Sum (page 1553) 224 64 564211 := join (a:=224) (n:=32) (m:=32) (z:=311486) (w:=252725) p1553x7_8 p1553x8_9
private theorem p1553x6_9 : Sum (page 1553) 192 96 282113 := join (a:=192) (n:=32) (m:=64) (z:=(-282098)) (w:=564211) p1553x6_7 p1553x7_9
private theorem p1553x4_9 : Sum (page 1553) 128 160 367353 := join (a:=128) (n:=64) (m:=96) (z:=85240) (w:=282113) p1553x4_6 p1553x6_9
private theorem p1553x0_9 : Sum (page 1553) 0 288 304878 := join (a:=0) (n:=128) (m:=160) (z:=(-62475)) (w:=367353) p1553x0_4 p1553x4_9
private theorem p1553x9_10 : Sum (page 1553) 288 32 (-448655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x10_11 : Sum (page 1553) 320 32 (-144747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x9_11 : Sum (page 1553) 288 64 (-593402) := join (a:=288) (n:=32) (m:=32) (z:=(-448655)) (w:=(-144747)) p1553x9_10 p1553x10_11
private theorem p1553x11_12 : Sum (page 1553) 352 32 269668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x12_13 : Sum (page 1553) 384 32 206192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x13_14 : Sum (page 1553) 416 32 (-6400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x12_14 : Sum (page 1553) 384 64 199792 := join (a:=384) (n:=32) (m:=32) (z:=206192) (w:=(-6400)) p1553x12_13 p1553x13_14
private theorem p1553x11_14 : Sum (page 1553) 352 96 469460 := join (a:=352) (n:=32) (m:=64) (z:=269668) (w:=199792) p1553x11_12 p1553x12_14
private theorem p1553x9_14 : Sum (page 1553) 288 160 (-123942) := join (a:=288) (n:=64) (m:=96) (z:=(-593402)) (w:=469460) p1553x9_11 p1553x11_14
private theorem p1553x14_15 : Sum (page 1553) 448 32 (-143390) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x15_16 : Sum (page 1553) 480 32 (-182611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x14_16 : Sum (page 1553) 448 64 (-326001) := join (a:=448) (n:=32) (m:=32) (z:=(-143390)) (w:=(-182611)) p1553x14_15 p1553x15_16
private theorem p1553x16_17 : Sum (page 1553) 512 32 156105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x17_18 : Sum (page 1553) 544 32 (-187099) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x18_19 : Sum (page 1553) 576 19 (-57498) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1553x17_19 : Sum (page 1553) 544 51 (-244597) := join (a:=544) (n:=32) (m:=19) (z:=(-187099)) (w:=(-57498)) p1553x17_18 p1553x18_19
private theorem p1553x16_19 : Sum (page 1553) 512 83 (-88492) := join (a:=512) (n:=32) (m:=51) (z:=156105) (w:=(-244597)) p1553x16_17 p1553x17_19
private theorem p1553x14_19 : Sum (page 1553) 448 147 (-414493) := join (a:=448) (n:=64) (m:=83) (z:=(-326001)) (w:=(-88492)) p1553x14_16 p1553x16_19
private theorem p1553x9_19 : Sum (page 1553) 288 307 (-538435) := join (a:=288) (n:=160) (m:=147) (z:=(-123942)) (w:=(-414493)) p1553x9_14 p1553x14_19
private theorem p1553x0_19 : Sum (page 1553) 0 595 (-233557) := join (a:=0) (n:=288) (m:=307) (z:=304878) (w:=(-538435)) p1553x0_9 p1553x9_19
private theorem r1553 : Mixed 1553 1554 := rect_one (certify (K:=1056) (blocks:=595) (s:=5462) (t:=(-233557)) (by decide +kernel) s1553x0_6 p1553x0_19 (by decide +kernel))
private theorem g1553 : Mixed 1554 1559 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s1559x0_1 : Sum (candidate 1559) 1 192 82 := checked (by decide +kernel)
private theorem s1559x1_2 : Sum (candidate 1559) 193 192 2556 := checked (by decide +kernel)
private theorem s1559x2_3 : Sum (candidate 1559) 385 192 (-9936) := checked (by decide +kernel)
private theorem s1559x1_3 : Sum (candidate 1559) 193 384 (-7380) := join (a:=193) (n:=192) (m:=192) (z:=2556) (w:=(-9936)) s1559x1_2 s1559x2_3
private theorem s1559x0_3 : Sum (candidate 1559) 1 576 (-7298) := join (a:=1) (n:=192) (m:=384) (z:=82) (w:=(-7380)) s1559x0_1 s1559x1_3
private theorem s1559x3_4 : Sum (candidate 1559) 577 192 (-140) := checked (by decide +kernel)
private theorem s1559x4_5 : Sum (candidate 1559) 769 192 13535 := checked (by decide +kernel)
private theorem s1559x5_6 : Sum (candidate 1559) 961 94 (-1101) := checked (by decide +kernel)
private theorem s1559x4_6 : Sum (candidate 1559) 769 286 12434 := join (a:=769) (n:=192) (m:=94) (z:=13535) (w:=(-1101)) s1559x4_5 s1559x5_6
private theorem s1559x3_6 : Sum (candidate 1559) 577 478 12294 := join (a:=577) (n:=192) (m:=286) (z:=(-140)) (w:=12434) s1559x3_4 s1559x4_6
private theorem s1559x0_6 : Sum (candidate 1559) 1 1054 4996 := join (a:=1) (n:=576) (m:=478) (z:=(-7298)) (w:=12294) s1559x0_3 s1559x3_6
private theorem p1559x0_1 : Sum (page 1559) 0 32 590865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x1_2 : Sum (page 1559) 32 32 (-476224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x0_2 : Sum (page 1559) 0 64 114641 := join (a:=0) (n:=32) (m:=32) (z:=590865) (w:=(-476224)) p1559x0_1 p1559x1_2
private theorem p1559x2_3 : Sum (page 1559) 64 32 (-608452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x3_4 : Sum (page 1559) 96 32 431618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x2_4 : Sum (page 1559) 64 64 (-176834) := join (a:=64) (n:=32) (m:=32) (z:=(-608452)) (w:=431618) p1559x2_3 p1559x3_4
private theorem p1559x0_4 : Sum (page 1559) 0 128 (-62193) := join (a:=0) (n:=64) (m:=64) (z:=114641) (w:=(-176834)) p1559x0_2 p1559x2_4
private theorem p1559x4_5 : Sum (page 1559) 128 32 64123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x5_6 : Sum (page 1559) 160 32 20793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x4_6 : Sum (page 1559) 128 64 84916 := join (a:=128) (n:=32) (m:=32) (z:=64123) (w:=20793) p1559x4_5 p1559x5_6
private theorem p1559x6_7 : Sum (page 1559) 192 32 (-281027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x7_8 : Sum (page 1559) 224 32 310293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x8_9 : Sum (page 1559) 256 32 251806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x7_9 : Sum (page 1559) 224 64 562099 := join (a:=224) (n:=32) (m:=32) (z:=310293) (w:=251806) p1559x7_8 p1559x8_9
private theorem p1559x6_9 : Sum (page 1559) 192 96 281072 := join (a:=192) (n:=32) (m:=64) (z:=(-281027)) (w:=562099) p1559x6_7 p1559x7_9
private theorem p1559x4_9 : Sum (page 1559) 128 160 365988 := join (a:=128) (n:=64) (m:=96) (z:=84916) (w:=281072) p1559x4_6 p1559x6_9
private theorem p1559x0_9 : Sum (page 1559) 0 288 303795 := join (a:=0) (n:=128) (m:=160) (z:=(-62193)) (w:=365988) p1559x0_4 p1559x4_9
private theorem p1559x9_10 : Sum (page 1559) 288 32 (-446940) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x10_11 : Sum (page 1559) 320 32 (-144178) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x9_11 : Sum (page 1559) 288 64 (-591118) := join (a:=288) (n:=32) (m:=32) (z:=(-446940)) (w:=(-144178)) p1559x9_10 p1559x10_11
private theorem p1559x11_12 : Sum (page 1559) 352 32 268607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x12_13 : Sum (page 1559) 384 32 205394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x13_14 : Sum (page 1559) 416 32 (-6357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x12_14 : Sum (page 1559) 384 64 199037 := join (a:=384) (n:=32) (m:=32) (z:=205394) (w:=(-6357)) p1559x12_13 p1559x13_14
private theorem p1559x11_14 : Sum (page 1559) 352 96 467644 := join (a:=352) (n:=32) (m:=64) (z:=268607) (w:=199037) p1559x11_12 p1559x12_14
private theorem p1559x9_14 : Sum (page 1559) 288 160 (-123474) := join (a:=288) (n:=64) (m:=96) (z:=(-591118)) (w:=467644) p1559x9_11 p1559x11_14
private theorem p1559x14_15 : Sum (page 1559) 448 32 (-142848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x15_16 : Sum (page 1559) 480 32 (-181881) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x14_16 : Sum (page 1559) 448 64 (-324729) := join (a:=448) (n:=32) (m:=32) (z:=(-142848)) (w:=(-181881)) p1559x14_15 p1559x15_16
private theorem p1559x16_17 : Sum (page 1559) 512 32 155484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x17_18 : Sum (page 1559) 544 32 (-186415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x18_19 : Sum (page 1559) 576 18 (-16214) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1559x17_19 : Sum (page 1559) 544 50 (-202629) := join (a:=544) (n:=32) (m:=18) (z:=(-186415)) (w:=(-16214)) p1559x17_18 p1559x18_19
private theorem p1559x16_19 : Sum (page 1559) 512 82 (-47145) := join (a:=512) (n:=32) (m:=50) (z:=155484) (w:=(-202629)) p1559x16_17 p1559x17_19
private theorem p1559x14_19 : Sum (page 1559) 448 146 (-371874) := join (a:=448) (n:=64) (m:=82) (z:=(-324729)) (w:=(-47145)) p1559x14_16 p1559x16_19
private theorem p1559x9_19 : Sum (page 1559) 288 306 (-495348) := join (a:=288) (n:=160) (m:=146) (z:=(-123474)) (w:=(-371874)) p1559x9_14 p1559x14_19
private theorem p1559x0_19 : Sum (page 1559) 0 594 (-191553) := join (a:=0) (n:=288) (m:=306) (z:=303795) (w:=(-495348)) p1559x0_9 p1559x9_19
private theorem r1559 : Mixed 1559 1560 := rect_one (certify (K:=1054) (blocks:=594) (s:=4996) (t:=(-191553)) (by decide +kernel) s1559x0_6 p1559x0_19 (by decide +kernel))
private theorem g1559 : Mixed 1560 1567 := from_sparse (skip_interval (n:=7) (w:=0x80a04018080e08) (by decide +kernel))
private theorem s1567x0_1 : Sum (candidate 1567) 1 192 (-160) := checked (by decide +kernel)
private theorem s1567x1_2 : Sum (candidate 1567) 193 192 3256 := checked (by decide +kernel)
private theorem s1567x2_3 : Sum (candidate 1567) 385 192 (-10018) := checked (by decide +kernel)
private theorem s1567x1_3 : Sum (candidate 1567) 193 384 (-6762) := join (a:=193) (n:=192) (m:=192) (z:=3256) (w:=(-10018)) s1567x1_2 s1567x2_3
private theorem s1567x0_3 : Sum (candidate 1567) 1 576 (-6922) := join (a:=1) (n:=192) (m:=384) (z:=(-160)) (w:=(-6762)) s1567x0_1 s1567x1_3
private theorem s1567x3_4 : Sum (candidate 1567) 577 192 (-1280) := checked (by decide +kernel)
private theorem s1567x4_5 : Sum (candidate 1567) 769 192 15329 := checked (by decide +kernel)
private theorem s1567x5_6 : Sum (candidate 1567) 961 90 (-2258) := checked (by decide +kernel)
private theorem s1567x4_6 : Sum (candidate 1567) 769 282 13071 := join (a:=769) (n:=192) (m:=90) (z:=15329) (w:=(-2258)) s1567x4_5 s1567x5_6
private theorem s1567x3_6 : Sum (candidate 1567) 577 474 11791 := join (a:=577) (n:=192) (m:=282) (z:=(-1280)) (w:=13071) s1567x3_4 s1567x4_6
private theorem s1567x0_6 : Sum (candidate 1567) 1 1050 4869 := join (a:=1) (n:=576) (m:=474) (z:=(-6922)) (w:=11791) s1567x0_3 s1567x3_6
private theorem p1567x0_1 : Sum (page 1567) 0 32 587852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x1_2 : Sum (page 1567) 32 32 (-473687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x0_2 : Sum (page 1567) 0 64 114165 := join (a:=0) (n:=32) (m:=32) (z:=587852) (w:=(-473687)) p1567x0_1 p1567x1_2
private theorem p1567x2_3 : Sum (page 1567) 64 32 (-605334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x3_4 : Sum (page 1567) 96 32 429304 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x2_4 : Sum (page 1567) 64 64 (-176030) := join (a:=64) (n:=32) (m:=32) (z:=(-605334)) (w:=429304) p1567x2_3 p1567x3_4
private theorem p1567x0_4 : Sum (page 1567) 0 128 (-61865) := join (a:=0) (n:=64) (m:=64) (z:=114165) (w:=(-176030)) p1567x0_2 p1567x2_4
private theorem p1567x4_5 : Sum (page 1567) 128 32 63746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x5_6 : Sum (page 1567) 160 32 20697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x4_6 : Sum (page 1567) 128 64 84443 := join (a:=128) (n:=32) (m:=32) (z:=63746) (w:=20697) p1567x4_5 p1567x5_6
private theorem p1567x6_7 : Sum (page 1567) 192 32 (-279615) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x7_8 : Sum (page 1567) 224 32 308579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x8_9 : Sum (page 1567) 256 32 250508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x7_9 : Sum (page 1567) 224 64 559087 := join (a:=224) (n:=32) (m:=32) (z:=308579) (w:=250508) p1567x7_8 p1567x8_9
private theorem p1567x6_9 : Sum (page 1567) 192 96 279472 := join (a:=192) (n:=32) (m:=64) (z:=(-279615)) (w:=559087) p1567x6_7 p1567x7_9
private theorem p1567x4_9 : Sum (page 1567) 128 160 363915 := join (a:=128) (n:=64) (m:=96) (z:=84443) (w:=279472) p1567x4_6 p1567x6_9
private theorem p1567x0_9 : Sum (page 1567) 0 288 302050 := join (a:=0) (n:=128) (m:=160) (z:=(-61865)) (w:=363915) p1567x0_4 p1567x4_9
private theorem p1567x9_10 : Sum (page 1567) 288 32 (-444682) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x10_11 : Sum (page 1567) 320 32 (-143506) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x9_11 : Sum (page 1567) 288 64 (-588188) := join (a:=288) (n:=32) (m:=32) (z:=(-444682)) (w:=(-143506)) p1567x9_10 p1567x10_11
private theorem p1567x11_12 : Sum (page 1567) 352 32 267334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x12_13 : Sum (page 1567) 384 32 204310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x13_14 : Sum (page 1567) 416 32 (-6354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x12_14 : Sum (page 1567) 384 64 197956 := join (a:=384) (n:=32) (m:=32) (z:=204310) (w:=(-6354)) p1567x12_13 p1567x13_14
private theorem p1567x11_14 : Sum (page 1567) 352 96 465290 := join (a:=352) (n:=32) (m:=64) (z:=267334) (w:=197956) p1567x11_12 p1567x12_14
private theorem p1567x9_14 : Sum (page 1567) 288 160 (-122898) := join (a:=288) (n:=64) (m:=96) (z:=(-588188)) (w:=465290) p1567x9_11 p1567x11_14
private theorem p1567x14_15 : Sum (page 1567) 448 32 (-142068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x15_16 : Sum (page 1567) 480 32 (-180908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x14_16 : Sum (page 1567) 448 64 (-322976) := join (a:=448) (n:=32) (m:=32) (z:=(-142068)) (w:=(-180908)) p1567x14_15 p1567x15_16
private theorem p1567x16_17 : Sum (page 1567) 512 32 154677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x17_18 : Sum (page 1567) 544 32 (-185479) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x18_19 : Sum (page 1567) 576 17 (-50742) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1567x17_19 : Sum (page 1567) 544 49 (-236221) := join (a:=544) (n:=32) (m:=17) (z:=(-185479)) (w:=(-50742)) p1567x17_18 p1567x18_19
private theorem p1567x16_19 : Sum (page 1567) 512 81 (-81544) := join (a:=512) (n:=32) (m:=49) (z:=154677) (w:=(-236221)) p1567x16_17 p1567x17_19
private theorem p1567x14_19 : Sum (page 1567) 448 145 (-404520) := join (a:=448) (n:=64) (m:=81) (z:=(-322976)) (w:=(-81544)) p1567x14_16 p1567x16_19
private theorem p1567x9_19 : Sum (page 1567) 288 305 (-527418) := join (a:=288) (n:=160) (m:=145) (z:=(-122898)) (w:=(-404520)) p1567x9_14 p1567x14_19
private theorem p1567x0_19 : Sum (page 1567) 0 593 (-225368) := join (a:=0) (n:=288) (m:=305) (z:=302050) (w:=(-527418)) p1567x0_9 p1567x9_19
private theorem r1567 : Mixed 1567 1568 := rect_one (certify (K:=1050) (blocks:=593) (s:=4869) (t:=(-225368)) (by decide +kernel) s1567x0_6 p1567x0_19 (by decide +kernel))
private theorem g1567 : Mixed 1568 1571 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s1571x0_1 : Sum (candidate 1571) 1 192 (-774) := checked (by decide +kernel)
private theorem s1571x1_2 : Sum (candidate 1571) 193 192 3890 := checked (by decide +kernel)
private theorem s1571x2_3 : Sum (candidate 1571) 385 192 (-9755) := checked (by decide +kernel)
private theorem s1571x1_3 : Sum (candidate 1571) 193 384 (-5865) := join (a:=193) (n:=192) (m:=192) (z:=3890) (w:=(-9755)) s1571x1_2 s1571x2_3
private theorem s1571x0_3 : Sum (candidate 1571) 1 576 (-6639) := join (a:=1) (n:=192) (m:=384) (z:=(-774)) (w:=(-5865)) s1571x0_1 s1571x1_3
private theorem s1571x3_4 : Sum (candidate 1571) 577 192 (-1719) := checked (by decide +kernel)
private theorem s1571x4_5 : Sum (candidate 1571) 769 192 15856 := checked (by decide +kernel)
private theorem s1571x5_6 : Sum (candidate 1571) 961 90 (-3298) := checked (by decide +kernel)
private theorem s1571x4_6 : Sum (candidate 1571) 769 282 12558 := join (a:=769) (n:=192) (m:=90) (z:=15856) (w:=(-3298)) s1571x4_5 s1571x5_6
private theorem s1571x3_6 : Sum (candidate 1571) 577 474 10839 := join (a:=577) (n:=192) (m:=282) (z:=(-1719)) (w:=12558) s1571x3_4 s1571x4_6
private theorem s1571x0_6 : Sum (candidate 1571) 1 1050 4200 := join (a:=1) (n:=576) (m:=474) (z:=(-6639)) (w:=10839) s1571x0_3 s1571x3_6
private theorem p1571x0_1 : Sum (page 1571) 0 32 586414 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x1_2 : Sum (page 1571) 32 32 (-472565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x0_2 : Sum (page 1571) 0 64 113849 := join (a:=0) (n:=32) (m:=32) (z:=586414) (w:=(-472565)) p1571x0_1 p1571x1_2
private theorem p1571x2_3 : Sum (page 1571) 64 32 (-603824) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x3_4 : Sum (page 1571) 96 32 428292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x2_4 : Sum (page 1571) 64 64 (-175532) := join (a:=64) (n:=32) (m:=32) (z:=(-603824)) (w:=428292) p1571x2_3 p1571x3_4
private theorem p1571x0_4 : Sum (page 1571) 0 128 (-61683) := join (a:=0) (n:=64) (m:=64) (z:=113849) (w:=(-175532)) p1571x0_2 p1571x2_4
private theorem p1571x4_5 : Sum (page 1571) 128 32 63651 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x5_6 : Sum (page 1571) 160 32 20671 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x4_6 : Sum (page 1571) 128 64 84322 := join (a:=128) (n:=32) (m:=32) (z:=63651) (w:=20671) p1571x4_5 p1571x5_6
private theorem p1571x6_7 : Sum (page 1571) 192 32 (-278931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x7_8 : Sum (page 1571) 224 32 307886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x8_9 : Sum (page 1571) 256 32 249867 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x7_9 : Sum (page 1571) 224 64 557753 := join (a:=224) (n:=32) (m:=32) (z:=307886) (w:=249867) p1571x7_8 p1571x8_9
private theorem p1571x6_9 : Sum (page 1571) 192 96 278822 := join (a:=192) (n:=32) (m:=64) (z:=(-278931)) (w:=557753) p1571x6_7 p1571x7_9
private theorem p1571x4_9 : Sum (page 1571) 128 160 363144 := join (a:=128) (n:=64) (m:=96) (z:=84322) (w:=278822) p1571x4_6 p1571x6_9
private theorem p1571x0_9 : Sum (page 1571) 0 288 301461 := join (a:=0) (n:=128) (m:=160) (z:=(-61683)) (w:=363144) p1571x0_4 p1571x4_9
private theorem p1571x9_10 : Sum (page 1571) 288 32 (-443552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x10_11 : Sum (page 1571) 320 32 (-143097) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x9_11 : Sum (page 1571) 288 64 (-586649) := join (a:=288) (n:=32) (m:=32) (z:=(-443552)) (w:=(-143097)) p1571x9_10 p1571x10_11
private theorem p1571x11_12 : Sum (page 1571) 352 32 266607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x12_13 : Sum (page 1571) 384 32 203790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x13_14 : Sum (page 1571) 416 32 (-6321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x12_14 : Sum (page 1571) 384 64 197469 := join (a:=384) (n:=32) (m:=32) (z:=203790) (w:=(-6321)) p1571x12_13 p1571x13_14
private theorem p1571x11_14 : Sum (page 1571) 352 96 464076 := join (a:=352) (n:=32) (m:=64) (z:=266607) (w:=197469) p1571x11_12 p1571x12_14
private theorem p1571x9_14 : Sum (page 1571) 288 160 (-122573) := join (a:=288) (n:=64) (m:=96) (z:=(-586649)) (w:=464076) p1571x9_11 p1571x11_14
private theorem p1571x14_15 : Sum (page 1571) 448 32 (-141686) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x15_16 : Sum (page 1571) 480 32 (-180517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x14_16 : Sum (page 1571) 448 64 (-322203) := join (a:=448) (n:=32) (m:=32) (z:=(-141686)) (w:=(-180517)) p1571x14_15 p1571x15_16
private theorem p1571x16_17 : Sum (page 1571) 512 32 154291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x17_18 : Sum (page 1571) 544 32 (-185086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x18_19 : Sum (page 1571) 576 16 (-32739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1571x17_19 : Sum (page 1571) 544 48 (-217825) := join (a:=544) (n:=32) (m:=16) (z:=(-185086)) (w:=(-32739)) p1571x17_18 p1571x18_19
private theorem p1571x16_19 : Sum (page 1571) 512 80 (-63534) := join (a:=512) (n:=32) (m:=48) (z:=154291) (w:=(-217825)) p1571x16_17 p1571x17_19
private theorem p1571x14_19 : Sum (page 1571) 448 144 (-385737) := join (a:=448) (n:=64) (m:=80) (z:=(-322203)) (w:=(-63534)) p1571x14_16 p1571x16_19
private theorem p1571x9_19 : Sum (page 1571) 288 304 (-508310) := join (a:=288) (n:=160) (m:=144) (z:=(-122573)) (w:=(-385737)) p1571x9_14 p1571x14_19
private theorem p1571x0_19 : Sum (page 1571) 0 592 (-206849) := join (a:=0) (n:=288) (m:=304) (z:=301461) (w:=(-508310)) p1571x0_9 p1571x9_19
private theorem r1571 : Mixed 1571 1572 := rect_one (certify (K:=1050) (blocks:=592) (s:=4200) (t:=(-206849)) (by decide +kernel) s1571x0_6 p1571x0_19 (by decide +kernel))
private theorem g1571 : Mixed 1572 1579 := from_sparse (skip_interval (n:=7) (w:=0x82608048081a04) (by decide +kernel))
private theorem s1579x0_1 : Sum (candidate 1579) 1 192 (-918) := checked (by decide +kernel)
private theorem s1579x1_2 : Sum (candidate 1579) 193 192 4360 := checked (by decide +kernel)
private theorem s1579x2_3 : Sum (candidate 1579) 385 192 (-9636) := checked (by decide +kernel)
private theorem s1579x1_3 : Sum (candidate 1579) 193 384 (-5276) := join (a:=193) (n:=192) (m:=192) (z:=4360) (w:=(-9636)) s1579x1_2 s1579x2_3
private theorem s1579x0_3 : Sum (candidate 1579) 1 576 (-6194) := join (a:=1) (n:=192) (m:=384) (z:=(-918)) (w:=(-5276)) s1579x0_1 s1579x1_3
private theorem s1579x3_4 : Sum (candidate 1579) 577 192 (-2955) := checked (by decide +kernel)
private theorem s1579x4_5 : Sum (candidate 1579) 769 192 17683 := checked (by decide +kernel)
private theorem s1579x5_6 : Sum (candidate 1579) 961 88 (-4874) := checked (by decide +kernel)
private theorem s1579x4_6 : Sum (candidate 1579) 769 280 12809 := join (a:=769) (n:=192) (m:=88) (z:=17683) (w:=(-4874)) s1579x4_5 s1579x5_6
private theorem s1579x3_6 : Sum (candidate 1579) 577 472 9854 := join (a:=577) (n:=192) (m:=280) (z:=(-2955)) (w:=12809) s1579x3_4 s1579x4_6
private theorem s1579x0_6 : Sum (candidate 1579) 1 1048 3660 := join (a:=1) (n:=576) (m:=472) (z:=(-6194)) (w:=9854) s1579x0_3 s1579x3_6
private theorem p1579x0_1 : Sum (page 1579) 0 32 583375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x1_2 : Sum (page 1579) 32 32 (-470085) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x0_2 : Sum (page 1579) 0 64 113290 := join (a:=0) (n:=32) (m:=32) (z:=583375) (w:=(-470085)) p1579x0_1 p1579x1_2
private theorem p1579x2_3 : Sum (page 1579) 64 32 (-600759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x3_4 : Sum (page 1579) 96 32 426061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x2_4 : Sum (page 1579) 64 64 (-174698) := join (a:=64) (n:=32) (m:=32) (z:=(-600759)) (w:=426061) p1579x2_3 p1579x3_4
private theorem p1579x0_4 : Sum (page 1579) 0 128 (-61408) := join (a:=0) (n:=64) (m:=64) (z:=113290) (w:=(-174698)) p1579x0_2 p1579x2_4
private theorem p1579x4_5 : Sum (page 1579) 128 32 63270 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x5_6 : Sum (page 1579) 160 32 20514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x4_6 : Sum (page 1579) 128 64 83784 := join (a:=128) (n:=32) (m:=32) (z:=63270) (w:=20514) p1579x4_5 p1579x5_6
private theorem p1579x6_7 : Sum (page 1579) 192 32 (-277568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x7_8 : Sum (page 1579) 224 32 306302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x8_9 : Sum (page 1579) 256 32 248609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x7_9 : Sum (page 1579) 224 64 554911 := join (a:=224) (n:=32) (m:=32) (z:=306302) (w:=248609) p1579x7_8 p1579x8_9
private theorem p1579x6_9 : Sum (page 1579) 192 96 277343 := join (a:=192) (n:=32) (m:=64) (z:=(-277568)) (w:=554911) p1579x6_7 p1579x7_9
private theorem p1579x4_9 : Sum (page 1579) 128 160 361127 := join (a:=128) (n:=64) (m:=96) (z:=83784) (w:=277343) p1579x4_6 p1579x6_9
private theorem p1579x0_9 : Sum (page 1579) 0 288 299719 := join (a:=0) (n:=128) (m:=160) (z:=(-61408)) (w:=361127) p1579x0_4 p1579x4_9
private theorem p1579x9_10 : Sum (page 1579) 288 32 (-441306) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x10_11 : Sum (page 1579) 320 32 (-142372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x9_11 : Sum (page 1579) 288 64 (-583678) := join (a:=288) (n:=32) (m:=32) (z:=(-441306)) (w:=(-142372)) p1579x9_10 p1579x10_11
private theorem p1579x11_12 : Sum (page 1579) 352 32 265175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x12_13 : Sum (page 1579) 384 32 202771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x13_14 : Sum (page 1579) 416 32 (-6228) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x12_14 : Sum (page 1579) 384 64 196543 := join (a:=384) (n:=32) (m:=32) (z:=202771) (w:=(-6228)) p1579x12_13 p1579x13_14
private theorem p1579x11_14 : Sum (page 1579) 352 96 461718 := join (a:=352) (n:=32) (m:=64) (z:=265175) (w:=196543) p1579x11_12 p1579x12_14
private theorem p1579x9_14 : Sum (page 1579) 288 160 (-121960) := join (a:=288) (n:=64) (m:=96) (z:=(-583678)) (w:=461718) p1579x9_11 p1579x11_14
private theorem p1579x14_15 : Sum (page 1579) 448 32 (-140929) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x15_16 : Sum (page 1579) 480 32 (-179652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x14_16 : Sum (page 1579) 448 64 (-320581) := join (a:=448) (n:=32) (m:=32) (z:=(-140929)) (w:=(-179652)) p1579x14_15 p1579x15_16
private theorem p1579x16_17 : Sum (page 1579) 512 32 153469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x17_18 : Sum (page 1579) 544 32 (-184047) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x18_19 : Sum (page 1579) 576 14 (-100643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1579x17_19 : Sum (page 1579) 544 46 (-284690) := join (a:=544) (n:=32) (m:=14) (z:=(-184047)) (w:=(-100643)) p1579x17_18 p1579x18_19
private theorem p1579x16_19 : Sum (page 1579) 512 78 (-131221) := join (a:=512) (n:=32) (m:=46) (z:=153469) (w:=(-284690)) p1579x16_17 p1579x17_19
private theorem p1579x14_19 : Sum (page 1579) 448 142 (-451802) := join (a:=448) (n:=64) (m:=78) (z:=(-320581)) (w:=(-131221)) p1579x14_16 p1579x16_19
private theorem p1579x9_19 : Sum (page 1579) 288 302 (-573762) := join (a:=288) (n:=160) (m:=142) (z:=(-121960)) (w:=(-451802)) p1579x9_14 p1579x14_19
private theorem p1579x0_19 : Sum (page 1579) 0 590 (-274043) := join (a:=0) (n:=288) (m:=302) (z:=299719) (w:=(-573762)) p1579x0_9 p1579x9_19
private theorem r1579 : Mixed 1579 1580 := rect_one (certify (K:=1048) (blocks:=590) (s:=3660) (t:=(-274043)) (by decide +kernel) s1579x0_6 p1579x0_19 (by decide +kernel))
private theorem g1579 : Mixed 1580 1583 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s1583x0_1 : Sum (candidate 1583) 1 192 (-1595) := checked (by decide +kernel)
private theorem s1583x1_2 : Sum (candidate 1583) 193 192 5173 := checked (by decide +kernel)
private theorem s1583x2_3 : Sum (candidate 1583) 385 192 (-9419) := checked (by decide +kernel)
private theorem s1583x1_3 : Sum (candidate 1583) 193 384 (-4246) := join (a:=193) (n:=192) (m:=192) (z:=5173) (w:=(-9419)) s1583x1_2 s1583x2_3
private theorem s1583x0_3 : Sum (candidate 1583) 1 576 (-5841) := join (a:=1) (n:=192) (m:=384) (z:=(-1595)) (w:=(-4246)) s1583x0_1 s1583x1_3
private theorem s1583x3_4 : Sum (candidate 1583) 577 192 (-3725) := checked (by decide +kernel)
private theorem s1583x4_5 : Sum (candidate 1583) 769 192 18569 := checked (by decide +kernel)
private theorem s1583x5_6 : Sum (candidate 1583) 961 85 (-5217) := checked (by decide +kernel)
private theorem s1583x4_6 : Sum (candidate 1583) 769 277 13352 := join (a:=769) (n:=192) (m:=85) (z:=18569) (w:=(-5217)) s1583x4_5 s1583x5_6
private theorem s1583x3_6 : Sum (candidate 1583) 577 469 9627 := join (a:=577) (n:=192) (m:=277) (z:=(-3725)) (w:=13352) s1583x3_4 s1583x4_6
private theorem s1583x0_6 : Sum (candidate 1583) 1 1045 3786 := join (a:=1) (n:=576) (m:=469) (z:=(-5841)) (w:=9627) s1583x0_3 s1583x3_6
private theorem p1583x0_1 : Sum (page 1583) 0 32 581965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x1_2 : Sum (page 1583) 32 32 (-468970) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x0_2 : Sum (page 1583) 0 64 112995 := join (a:=0) (n:=32) (m:=32) (z:=581965) (w:=(-468970)) p1583x0_1 p1583x1_2
private theorem p1583x2_3 : Sum (page 1583) 64 32 (-599261) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x3_4 : Sum (page 1583) 96 32 425015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x2_4 : Sum (page 1583) 64 64 (-174246) := join (a:=64) (n:=32) (m:=32) (z:=(-599261)) (w:=425015) p1583x2_3 p1583x3_4
private theorem p1583x0_4 : Sum (page 1583) 0 128 (-61251) := join (a:=0) (n:=64) (m:=64) (z:=112995) (w:=(-174246)) p1583x0_2 p1583x2_4
private theorem p1583x4_5 : Sum (page 1583) 128 32 63159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x5_6 : Sum (page 1583) 160 32 20486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x4_6 : Sum (page 1583) 128 64 83645 := join (a:=128) (n:=32) (m:=32) (z:=63159) (w:=20486) p1583x4_5 p1583x5_6
private theorem p1583x6_7 : Sum (page 1583) 192 32 (-276787) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x7_8 : Sum (page 1583) 224 32 305508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x8_9 : Sum (page 1583) 256 32 247970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x7_9 : Sum (page 1583) 224 64 553478 := join (a:=224) (n:=32) (m:=32) (z:=305508) (w:=247970) p1583x7_8 p1583x8_9
private theorem p1583x6_9 : Sum (page 1583) 192 96 276691 := join (a:=192) (n:=32) (m:=64) (z:=(-276787)) (w:=553478) p1583x6_7 p1583x7_9
private theorem p1583x4_9 : Sum (page 1583) 128 160 360336 := join (a:=128) (n:=64) (m:=96) (z:=83645) (w:=276691) p1583x4_6 p1583x6_9
private theorem p1583x0_9 : Sum (page 1583) 0 288 299085 := join (a:=0) (n:=128) (m:=160) (z:=(-61251)) (w:=360336) p1583x0_4 p1583x4_9
private theorem p1583x9_10 : Sum (page 1583) 288 32 (-440174) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x10_11 : Sum (page 1583) 320 32 (-141968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x9_11 : Sum (page 1583) 288 64 (-582142) := join (a:=288) (n:=32) (m:=32) (z:=(-440174)) (w:=(-141968)) p1583x9_10 p1583x10_11
private theorem p1583x11_12 : Sum (page 1583) 352 32 264495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x12_13 : Sum (page 1583) 384 32 202224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x13_14 : Sum (page 1583) 416 32 (-6362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x12_14 : Sum (page 1583) 384 64 195862 := join (a:=384) (n:=32) (m:=32) (z:=202224) (w:=(-6362)) p1583x12_13 p1583x13_14
private theorem p1583x11_14 : Sum (page 1583) 352 96 460357 := join (a:=352) (n:=32) (m:=64) (z:=264495) (w:=195862) p1583x11_12 p1583x12_14
private theorem p1583x9_14 : Sum (page 1583) 288 160 (-121785) := join (a:=288) (n:=64) (m:=96) (z:=(-582142)) (w:=460357) p1583x9_11 p1583x11_14
private theorem p1583x14_15 : Sum (page 1583) 448 32 (-140638) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x15_16 : Sum (page 1583) 480 32 (-179173) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x14_16 : Sum (page 1583) 448 64 (-319811) := join (a:=448) (n:=32) (m:=32) (z:=(-140638)) (w:=(-179173)) p1583x14_15 p1583x15_16
private theorem p1583x16_17 : Sum (page 1583) 512 32 153077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x17_18 : Sum (page 1583) 544 32 (-183609) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x18_19 : Sum (page 1583) 576 14 (-100352) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1583x17_19 : Sum (page 1583) 544 46 (-283961) := join (a:=544) (n:=32) (m:=14) (z:=(-183609)) (w:=(-100352)) p1583x17_18 p1583x18_19
private theorem p1583x16_19 : Sum (page 1583) 512 78 (-130884) := join (a:=512) (n:=32) (m:=46) (z:=153077) (w:=(-283961)) p1583x16_17 p1583x17_19
private theorem p1583x14_19 : Sum (page 1583) 448 142 (-450695) := join (a:=448) (n:=64) (m:=78) (z:=(-319811)) (w:=(-130884)) p1583x14_16 p1583x16_19
private theorem p1583x9_19 : Sum (page 1583) 288 302 (-572480) := join (a:=288) (n:=160) (m:=142) (z:=(-121785)) (w:=(-450695)) p1583x9_14 p1583x14_19
private theorem p1583x0_19 : Sum (page 1583) 0 590 (-273395) := join (a:=0) (n:=288) (m:=302) (z:=299085) (w:=(-572480)) p1583x0_9 p1583x9_19
private theorem r1583 : Mixed 1583 1584 := rect_one (certify (K:=1045) (blocks:=590) (s:=3786) (t:=(-273395)) (by decide +kernel) s1583x0_6 p1583x0_19 (by decide +kernel))
private theorem g1583 : Mixed 1584 1597 := from_sparse (skip_interval (n:=13) (w:=0x4028083608128080e04018080a10) (by decide +kernel))
private theorem s1597x0_1 : Sum (candidate 1597) 1 192 (-2536) := checked (by decide +kernel)
private theorem s1597x1_2 : Sum (candidate 1597) 193 192 6577 := checked (by decide +kernel)
private theorem s1597x2_3 : Sum (candidate 1597) 385 192 (-8691) := checked (by decide +kernel)
private theorem s1597x1_3 : Sum (candidate 1597) 193 384 (-2114) := join (a:=193) (n:=192) (m:=192) (z:=6577) (w:=(-8691)) s1597x1_2 s1597x2_3
private theorem s1597x0_3 : Sum (candidate 1597) 1 576 (-4650) := join (a:=1) (n:=192) (m:=384) (z:=(-2536)) (w:=(-2114)) s1597x0_1 s1597x1_3
private theorem s1597x3_4 : Sum (candidate 1597) 577 192 (-5470) := checked (by decide +kernel)
private theorem s1597x4_5 : Sum (candidate 1597) 769 192 20242 := checked (by decide +kernel)
private theorem s1597x5_6 : Sum (candidate 1597) 961 81 (-7759) := checked (by decide +kernel)
private theorem s1597x4_6 : Sum (candidate 1597) 769 273 12483 := join (a:=769) (n:=192) (m:=81) (z:=20242) (w:=(-7759)) s1597x4_5 s1597x5_6
private theorem s1597x3_6 : Sum (candidate 1597) 577 465 7013 := join (a:=577) (n:=192) (m:=273) (z:=(-5470)) (w:=12483) s1597x3_4 s1597x4_6
private theorem s1597x0_6 : Sum (candidate 1597) 1 1041 2363 := join (a:=1) (n:=576) (m:=465) (z:=(-4650)) (w:=7013) s1597x0_3 s1597x3_6
private theorem p1597x0_1 : Sum (page 1597) 0 32 576858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x1_2 : Sum (page 1597) 32 32 (-464814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x0_2 : Sum (page 1597) 0 64 112044 := join (a:=0) (n:=32) (m:=32) (z:=576858) (w:=(-464814)) p1597x0_1 p1597x1_2
private theorem p1597x2_3 : Sum (page 1597) 64 32 (-593992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x3_4 : Sum (page 1597) 96 32 421200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x2_4 : Sum (page 1597) 64 64 (-172792) := join (a:=64) (n:=32) (m:=32) (z:=(-593992)) (w:=421200) p1597x2_3 p1597x3_4
private theorem p1597x0_4 : Sum (page 1597) 0 128 (-60748) := join (a:=0) (n:=64) (m:=64) (z:=112044) (w:=(-172792)) p1597x0_2 p1597x2_4
private theorem p1597x4_5 : Sum (page 1597) 128 32 62601 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x5_6 : Sum (page 1597) 160 32 20338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x4_6 : Sum (page 1597) 128 64 82939 := join (a:=128) (n:=32) (m:=32) (z:=62601) (w:=20338) p1597x4_5 p1597x5_6
private theorem p1597x6_7 : Sum (page 1597) 192 32 (-274357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x7_8 : Sum (page 1597) 224 32 302869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x8_9 : Sum (page 1597) 256 32 245834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x7_9 : Sum (page 1597) 224 64 548703 := join (a:=224) (n:=32) (m:=32) (z:=302869) (w:=245834) p1597x7_8 p1597x8_9
private theorem p1597x6_9 : Sum (page 1597) 192 96 274346 := join (a:=192) (n:=32) (m:=64) (z:=(-274357)) (w:=548703) p1597x6_7 p1597x7_9
private theorem p1597x4_9 : Sum (page 1597) 128 160 357285 := join (a:=128) (n:=64) (m:=96) (z:=82939) (w:=274346) p1597x4_6 p1597x6_9
private theorem p1597x0_9 : Sum (page 1597) 0 288 296537 := join (a:=0) (n:=128) (m:=160) (z:=(-60748)) (w:=357285) p1597x0_4 p1597x4_9
private theorem p1597x9_10 : Sum (page 1597) 288 32 (-436344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x10_11 : Sum (page 1597) 320 32 (-140771) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x9_11 : Sum (page 1597) 288 64 (-577115) := join (a:=288) (n:=32) (m:=32) (z:=(-436344)) (w:=(-140771)) p1597x9_10 p1597x10_11
private theorem p1597x11_12 : Sum (page 1597) 352 32 262256 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x12_13 : Sum (page 1597) 384 32 200442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x13_14 : Sum (page 1597) 416 32 (-6221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x12_14 : Sum (page 1597) 384 64 194221 := join (a:=384) (n:=32) (m:=32) (z:=200442) (w:=(-6221)) p1597x12_13 p1597x13_14
private theorem p1597x11_14 : Sum (page 1597) 352 96 456477 := join (a:=352) (n:=32) (m:=64) (z:=262256) (w:=194221) p1597x11_12 p1597x12_14
private theorem p1597x9_14 : Sum (page 1597) 288 160 (-120638) := join (a:=288) (n:=64) (m:=96) (z:=(-577115)) (w:=456477) p1597x9_11 p1597x11_14
private theorem p1597x14_15 : Sum (page 1597) 448 32 (-139400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x15_16 : Sum (page 1597) 480 32 (-177584) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x14_16 : Sum (page 1597) 448 64 (-316984) := join (a:=448) (n:=32) (m:=32) (z:=(-139400)) (w:=(-177584)) p1597x14_15 p1597x15_16
private theorem p1597x16_17 : Sum (page 1597) 512 32 151738 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x17_18 : Sum (page 1597) 544 32 (-182078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x18_19 : Sum (page 1597) 576 11 (-85982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1597x17_19 : Sum (page 1597) 544 43 (-268060) := join (a:=544) (n:=32) (m:=11) (z:=(-182078)) (w:=(-85982)) p1597x17_18 p1597x18_19
private theorem p1597x16_19 : Sum (page 1597) 512 75 (-116322) := join (a:=512) (n:=32) (m:=43) (z:=151738) (w:=(-268060)) p1597x16_17 p1597x17_19
private theorem p1597x14_19 : Sum (page 1597) 448 139 (-433306) := join (a:=448) (n:=64) (m:=75) (z:=(-316984)) (w:=(-116322)) p1597x14_16 p1597x16_19
private theorem p1597x9_19 : Sum (page 1597) 288 299 (-553944) := join (a:=288) (n:=160) (m:=139) (z:=(-120638)) (w:=(-433306)) p1597x9_14 p1597x14_19
private theorem p1597x0_19 : Sum (page 1597) 0 587 (-257407) := join (a:=0) (n:=288) (m:=299) (z:=296537) (w:=(-553944)) p1597x0_9 p1597x9_19
private theorem r1597 : Mixed 1597 1598 := rect_one (certify (K:=1041) (blocks:=587) (s:=2363) (t:=(-257407)) (by decide +kernel) s1597x0_6 p1597x0_19 (by decide +kernel))
private theorem g1597 : Mixed 1598 1601 := from_sparse (skip_interval (n:=3) (w:=0x640602) (by decide +kernel))
private theorem s1601x0_1 : Sum (candidate 1601) 1 192 (-2600) := checked (by decide +kernel)
private theorem s1601x1_2 : Sum (candidate 1601) 193 192 7206 := checked (by decide +kernel)
private theorem s1601x2_3 : Sum (candidate 1601) 385 192 (-8561) := checked (by decide +kernel)
private theorem s1601x1_3 : Sum (candidate 1601) 193 384 (-1355) := join (a:=193) (n:=192) (m:=192) (z:=7206) (w:=(-8561)) s1601x1_2 s1601x2_3
private theorem s1601x0_3 : Sum (candidate 1601) 1 576 (-3955) := join (a:=1) (n:=192) (m:=384) (z:=(-2600)) (w:=(-1355)) s1601x0_1 s1601x1_3
private theorem s1601x3_4 : Sum (candidate 1601) 577 192 (-6138) := checked (by decide +kernel)
private theorem s1601x4_5 : Sum (candidate 1601) 769 192 20521 := checked (by decide +kernel)
private theorem s1601x5_6 : Sum (candidate 1601) 961 80 (-8489) := checked (by decide +kernel)
private theorem s1601x4_6 : Sum (candidate 1601) 769 272 12032 := join (a:=769) (n:=192) (m:=80) (z:=20521) (w:=(-8489)) s1601x4_5 s1601x5_6
private theorem s1601x3_6 : Sum (candidate 1601) 577 464 5894 := join (a:=577) (n:=192) (m:=272) (z:=(-6138)) (w:=12032) s1601x3_4 s1601x4_6
private theorem s1601x0_6 : Sum (candidate 1601) 1 1040 1939 := join (a:=1) (n:=576) (m:=464) (z:=(-3955)) (w:=5894) s1601x0_3 s1601x3_6
private theorem p1601x0_1 : Sum (page 1601) 0 32 575396 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x1_2 : Sum (page 1601) 32 32 (-463685) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x0_2 : Sum (page 1601) 0 64 111711 := join (a:=0) (n:=32) (m:=32) (z:=575396) (w:=(-463685)) p1601x0_1 p1601x1_2
private theorem p1601x2_3 : Sum (page 1601) 64 32 (-592513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x3_4 : Sum (page 1601) 96 32 420146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x2_4 : Sum (page 1601) 64 64 (-172367) := join (a:=64) (n:=32) (m:=32) (z:=(-592513)) (w:=420146) p1601x2_3 p1601x3_4
private theorem p1601x0_4 : Sum (page 1601) 0 128 (-60656) := join (a:=0) (n:=64) (m:=64) (z:=111711) (w:=(-172367)) p1601x0_2 p1601x2_4
private theorem p1601x4_5 : Sum (page 1601) 128 32 62478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x5_6 : Sum (page 1601) 160 32 20258 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x4_6 : Sum (page 1601) 128 64 82736 := join (a:=128) (n:=32) (m:=32) (z:=62478) (w:=20258) p1601x4_5 p1601x5_6
private theorem p1601x6_7 : Sum (page 1601) 192 32 (-273722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x7_8 : Sum (page 1601) 224 32 302111 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x8_9 : Sum (page 1601) 256 32 245152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x7_9 : Sum (page 1601) 224 64 547263 := join (a:=224) (n:=32) (m:=32) (z:=302111) (w:=245152) p1601x7_8 p1601x8_9
private theorem p1601x6_9 : Sum (page 1601) 192 96 273541 := join (a:=192) (n:=32) (m:=64) (z:=(-273722)) (w:=547263) p1601x6_7 p1601x7_9
private theorem p1601x4_9 : Sum (page 1601) 128 160 356277 := join (a:=128) (n:=64) (m:=96) (z:=82736) (w:=273541) p1601x4_6 p1601x6_9
private theorem p1601x0_9 : Sum (page 1601) 0 288 295621 := join (a:=0) (n:=128) (m:=160) (z:=(-60656)) (w:=356277) p1601x0_4 p1601x4_9
private theorem p1601x9_10 : Sum (page 1601) 288 32 (-435232) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x10_11 : Sum (page 1601) 320 32 (-140404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x9_11 : Sum (page 1601) 288 64 (-575636) := join (a:=288) (n:=32) (m:=32) (z:=(-435232)) (w:=(-140404)) p1601x9_10 p1601x10_11
private theorem p1601x11_12 : Sum (page 1601) 352 32 261626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x12_13 : Sum (page 1601) 384 32 199955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x13_14 : Sum (page 1601) 416 32 (-6242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x12_14 : Sum (page 1601) 384 64 193713 := join (a:=384) (n:=32) (m:=32) (z:=199955) (w:=(-6242)) p1601x12_13 p1601x13_14
private theorem p1601x11_14 : Sum (page 1601) 352 96 455339 := join (a:=352) (n:=32) (m:=64) (z:=261626) (w:=193713) p1601x11_12 p1601x12_14
private theorem p1601x9_14 : Sum (page 1601) 288 160 (-120297) := join (a:=288) (n:=64) (m:=96) (z:=(-575636)) (w:=455339) p1601x9_11 p1601x11_14
private theorem p1601x14_15 : Sum (page 1601) 448 32 (-139057) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x15_16 : Sum (page 1601) 480 32 (-177129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x14_16 : Sum (page 1601) 448 64 (-316186) := join (a:=448) (n:=32) (m:=32) (z:=(-139057)) (w:=(-177129)) p1601x14_15 p1601x15_16
private theorem p1601x16_17 : Sum (page 1601) 512 32 151395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x17_18 : Sum (page 1601) 544 32 (-181512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x18_19 : Sum (page 1601) 576 10 (-67039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1601x17_19 : Sum (page 1601) 544 42 (-248551) := join (a:=544) (n:=32) (m:=10) (z:=(-181512)) (w:=(-67039)) p1601x17_18 p1601x18_19
private theorem p1601x16_19 : Sum (page 1601) 512 74 (-97156) := join (a:=512) (n:=32) (m:=42) (z:=151395) (w:=(-248551)) p1601x16_17 p1601x17_19
private theorem p1601x14_19 : Sum (page 1601) 448 138 (-413342) := join (a:=448) (n:=64) (m:=74) (z:=(-316186)) (w:=(-97156)) p1601x14_16 p1601x16_19
private theorem p1601x9_19 : Sum (page 1601) 288 298 (-533639) := join (a:=288) (n:=160) (m:=138) (z:=(-120297)) (w:=(-413342)) p1601x9_14 p1601x14_19
private theorem p1601x0_19 : Sum (page 1601) 0 586 (-238018) := join (a:=0) (n:=288) (m:=298) (z:=295621) (w:=(-533639)) p1601x0_9 p1601x9_19
private theorem r1601 : Mixed 1601 1602 := rect_one (certify (K:=1040) (blocks:=586) (s:=1939) (t:=(-238018)) (by decide +kernel) s1601x0_6 p1601x0_19 (by decide +kernel))
private theorem g1601 : Mixed 1602 1607 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s1607x0_1 : Sum (candidate 1607) 1 192 (-3533) := checked (by decide +kernel)
private theorem s1607x1_2 : Sum (candidate 1607) 193 192 8206 := checked (by decide +kernel)
private theorem s1607x2_3 : Sum (candidate 1607) 385 192 (-8087) := checked (by decide +kernel)
private theorem s1607x1_3 : Sum (candidate 1607) 193 384 119 := join (a:=193) (n:=192) (m:=192) (z:=8206) (w:=(-8087)) s1607x1_2 s1607x2_3
private theorem s1607x0_3 : Sum (candidate 1607) 1 576 (-3414) := join (a:=1) (n:=192) (m:=384) (z:=(-3533)) (w:=119) s1607x0_1 s1607x1_3
private theorem s1607x3_4 : Sum (candidate 1607) 577 192 (-6872) := checked (by decide +kernel)
private theorem s1607x4_5 : Sum (candidate 1607) 769 192 21146 := checked (by decide +kernel)
private theorem s1607x5_6 : Sum (candidate 1607) 961 78 (-9285) := checked (by decide +kernel)
private theorem s1607x4_6 : Sum (candidate 1607) 769 270 11861 := join (a:=769) (n:=192) (m:=78) (z:=21146) (w:=(-9285)) s1607x4_5 s1607x5_6
private theorem s1607x3_6 : Sum (candidate 1607) 577 462 4989 := join (a:=577) (n:=192) (m:=270) (z:=(-6872)) (w:=11861) s1607x3_4 s1607x4_6
private theorem s1607x0_6 : Sum (candidate 1607) 1 1038 1575 := join (a:=1) (n:=576) (m:=462) (z:=(-3414)) (w:=4989) s1607x0_3 s1607x3_6
private theorem p1607x0_1 : Sum (page 1607) 0 32 573259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x1_2 : Sum (page 1607) 32 32 (-461984) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x0_2 : Sum (page 1607) 0 64 111275 := join (a:=0) (n:=32) (m:=32) (z:=573259) (w:=(-461984)) p1607x0_1 p1607x1_2
private theorem p1607x2_3 : Sum (page 1607) 64 32 (-590356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x3_4 : Sum (page 1607) 96 32 418613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x2_4 : Sum (page 1607) 64 64 (-171743) := join (a:=64) (n:=32) (m:=32) (z:=(-590356)) (w:=418613) p1607x2_3 p1607x3_4
private theorem p1607x0_4 : Sum (page 1607) 0 128 (-60468) := join (a:=0) (n:=64) (m:=64) (z:=111275) (w:=(-171743)) p1607x0_2 p1607x2_4
private theorem p1607x4_5 : Sum (page 1607) 128 32 62200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x5_6 : Sum (page 1607) 160 32 20150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x4_6 : Sum (page 1607) 128 64 82350 := join (a:=128) (n:=32) (m:=32) (z:=62200) (w:=20150) p1607x4_5 p1607x5_6
private theorem p1607x6_7 : Sum (page 1607) 192 32 (-272662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x7_8 : Sum (page 1607) 224 32 300928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x8_9 : Sum (page 1607) 256 32 244296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x7_9 : Sum (page 1607) 224 64 545224 := join (a:=224) (n:=32) (m:=32) (z:=300928) (w:=244296) p1607x7_8 p1607x8_9
private theorem p1607x6_9 : Sum (page 1607) 192 96 272562 := join (a:=192) (n:=32) (m:=64) (z:=(-272662)) (w:=545224) p1607x6_7 p1607x7_9
private theorem p1607x4_9 : Sum (page 1607) 128 160 354912 := join (a:=128) (n:=64) (m:=96) (z:=82350) (w:=272562) p1607x4_6 p1607x6_9
private theorem p1607x0_9 : Sum (page 1607) 0 288 294444 := join (a:=0) (n:=128) (m:=160) (z:=(-60468)) (w:=354912) p1607x0_4 p1607x4_9
private theorem p1607x9_10 : Sum (page 1607) 288 32 (-433655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x10_11 : Sum (page 1607) 320 32 (-139871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x9_11 : Sum (page 1607) 288 64 (-573526) := join (a:=288) (n:=32) (m:=32) (z:=(-433655)) (w:=(-139871)) p1607x9_10 p1607x10_11
private theorem p1607x11_12 : Sum (page 1607) 352 32 260627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x12_13 : Sum (page 1607) 384 32 199208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x13_14 : Sum (page 1607) 416 32 (-6142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x12_14 : Sum (page 1607) 384 64 193066 := join (a:=384) (n:=32) (m:=32) (z:=199208) (w:=(-6142)) p1607x12_13 p1607x13_14
private theorem p1607x11_14 : Sum (page 1607) 352 96 453693 := join (a:=352) (n:=32) (m:=64) (z:=260627) (w:=193066) p1607x11_12 p1607x12_14
private theorem p1607x9_14 : Sum (page 1607) 288 160 (-119833) := join (a:=288) (n:=64) (m:=96) (z:=(-573526)) (w:=453693) p1607x9_11 p1607x11_14
private theorem p1607x14_15 : Sum (page 1607) 448 32 (-138481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x15_16 : Sum (page 1607) 480 32 (-176517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x14_16 : Sum (page 1607) 448 64 (-314998) := join (a:=448) (n:=32) (m:=32) (z:=(-138481)) (w:=(-176517)) p1607x14_15 p1607x15_16
private theorem p1607x16_17 : Sum (page 1607) 512 32 150893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x17_18 : Sum (page 1607) 544 32 (-180889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x18_19 : Sum (page 1607) 576 9 (-84463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1607x17_19 : Sum (page 1607) 544 41 (-265352) := join (a:=544) (n:=32) (m:=9) (z:=(-180889)) (w:=(-84463)) p1607x17_18 p1607x18_19
private theorem p1607x16_19 : Sum (page 1607) 512 73 (-114459) := join (a:=512) (n:=32) (m:=41) (z:=150893) (w:=(-265352)) p1607x16_17 p1607x17_19
private theorem p1607x14_19 : Sum (page 1607) 448 137 (-429457) := join (a:=448) (n:=64) (m:=73) (z:=(-314998)) (w:=(-114459)) p1607x14_16 p1607x16_19
private theorem p1607x9_19 : Sum (page 1607) 288 297 (-549290) := join (a:=288) (n:=160) (m:=137) (z:=(-119833)) (w:=(-429457)) p1607x9_14 p1607x14_19
private theorem p1607x0_19 : Sum (page 1607) 0 585 (-254846) := join (a:=0) (n:=288) (m:=297) (z:=294444) (w:=(-549290)) p1607x0_9 p1607x9_19
private theorem r1607 : Mixed 1607 1608 := rect_one (certify (K:=1038) (blocks:=585) (s:=1575) (t:=(-254846)) (by decide +kernel) s1607x0_6 p1607x0_19 (by decide +kernel))
private theorem g1607 : Mixed 1608 1609 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s1609x0_1 : Sum (candidate 1609) 1 192 (-3062) := checked (by decide +kernel)
private theorem s1609x1_2 : Sum (candidate 1609) 193 192 7559 := checked (by decide +kernel)
private theorem s1609x2_3 : Sum (candidate 1609) 385 192 (-7807) := checked (by decide +kernel)
private theorem s1609x1_3 : Sum (candidate 1609) 193 384 (-248) := join (a:=193) (n:=192) (m:=192) (z:=7559) (w:=(-7807)) s1609x1_2 s1609x2_3
private theorem s1609x0_3 : Sum (candidate 1609) 1 576 (-3310) := join (a:=1) (n:=192) (m:=384) (z:=(-3062)) (w:=(-248)) s1609x0_1 s1609x1_3
private theorem s1609x3_4 : Sum (candidate 1609) 577 192 (-7080) := checked (by decide +kernel)
private theorem s1609x4_5 : Sum (candidate 1609) 769 192 21295 := checked (by decide +kernel)
private theorem s1609x5_6 : Sum (candidate 1609) 961 77 (-9422) := checked (by decide +kernel)
private theorem s1609x4_6 : Sum (candidate 1609) 769 269 11873 := join (a:=769) (n:=192) (m:=77) (z:=21295) (w:=(-9422)) s1609x4_5 s1609x5_6
private theorem s1609x3_6 : Sum (candidate 1609) 577 461 4793 := join (a:=577) (n:=192) (m:=269) (z:=(-7080)) (w:=11873) s1609x3_4 s1609x4_6
private theorem s1609x0_6 : Sum (candidate 1609) 1 1037 1483 := join (a:=1) (n:=576) (m:=461) (z:=(-3310)) (w:=4793) s1609x0_3 s1609x3_6
private theorem p1609x0_1 : Sum (page 1609) 0 32 572495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x1_2 : Sum (page 1609) 32 32 (-461335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x0_2 : Sum (page 1609) 0 64 111160 := join (a:=0) (n:=32) (m:=32) (z:=572495) (w:=(-461335)) p1609x0_1 p1609x1_2
private theorem p1609x2_3 : Sum (page 1609) 64 32 (-589531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x3_4 : Sum (page 1609) 96 32 418125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x2_4 : Sum (page 1609) 64 64 (-171406) := join (a:=64) (n:=32) (m:=32) (z:=(-589531)) (w:=418125) p1609x2_3 p1609x3_4
private theorem p1609x0_4 : Sum (page 1609) 0 128 (-60246) := join (a:=0) (n:=64) (m:=64) (z:=111160) (w:=(-171406)) p1609x0_2 p1609x2_4
private theorem p1609x4_5 : Sum (page 1609) 128 32 62180 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x5_6 : Sum (page 1609) 160 32 20088 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x4_6 : Sum (page 1609) 128 64 82268 := join (a:=128) (n:=32) (m:=32) (z:=62180) (w:=20088) p1609x4_5 p1609x5_6
private theorem p1609x6_7 : Sum (page 1609) 192 32 (-272369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x7_8 : Sum (page 1609) 224 32 300601 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x8_9 : Sum (page 1609) 256 32 243993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x7_9 : Sum (page 1609) 224 64 544594 := join (a:=224) (n:=32) (m:=32) (z:=300601) (w:=243993) p1609x7_8 p1609x8_9
private theorem p1609x6_9 : Sum (page 1609) 192 96 272225 := join (a:=192) (n:=32) (m:=64) (z:=(-272369)) (w:=544594) p1609x6_7 p1609x7_9
private theorem p1609x4_9 : Sum (page 1609) 128 160 354493 := join (a:=128) (n:=64) (m:=96) (z:=82268) (w:=272225) p1609x4_6 p1609x6_9
private theorem p1609x0_9 : Sum (page 1609) 0 288 294247 := join (a:=0) (n:=128) (m:=160) (z:=(-60246)) (w:=354493) p1609x0_4 p1609x4_9
private theorem p1609x9_10 : Sum (page 1609) 288 32 (-433004) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x10_11 : Sum (page 1609) 320 32 (-139704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x9_11 : Sum (page 1609) 288 64 (-572708) := join (a:=288) (n:=32) (m:=32) (z:=(-433004)) (w:=(-139704)) p1609x9_10 p1609x10_11
private theorem p1609x11_12 : Sum (page 1609) 352 32 260293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x12_13 : Sum (page 1609) 384 32 199023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x13_14 : Sum (page 1609) 416 32 (-6259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x12_14 : Sum (page 1609) 384 64 192764 := join (a:=384) (n:=32) (m:=32) (z:=199023) (w:=(-6259)) p1609x12_13 p1609x13_14
private theorem p1609x11_14 : Sum (page 1609) 352 96 453057 := join (a:=352) (n:=32) (m:=64) (z:=260293) (w:=192764) p1609x11_12 p1609x12_14
private theorem p1609x9_14 : Sum (page 1609) 288 160 (-119651) := join (a:=288) (n:=64) (m:=96) (z:=(-572708)) (w:=453057) p1609x9_11 p1609x11_14
private theorem p1609x14_15 : Sum (page 1609) 448 32 (-138426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x15_16 : Sum (page 1609) 480 32 (-176215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x14_16 : Sum (page 1609) 448 64 (-314641) := join (a:=448) (n:=32) (m:=32) (z:=(-138426)) (w:=(-176215)) p1609x14_15 p1609x15_16
private theorem p1609x16_17 : Sum (page 1609) 512 32 150570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x17_18 : Sum (page 1609) 544 32 (-180676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x18_19 : Sum (page 1609) 576 9 (-84359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1609x17_19 : Sum (page 1609) 544 41 (-265035) := join (a:=544) (n:=32) (m:=9) (z:=(-180676)) (w:=(-84359)) p1609x17_18 p1609x18_19
private theorem p1609x16_19 : Sum (page 1609) 512 73 (-114465) := join (a:=512) (n:=32) (m:=41) (z:=150570) (w:=(-265035)) p1609x16_17 p1609x17_19
private theorem p1609x14_19 : Sum (page 1609) 448 137 (-429106) := join (a:=448) (n:=64) (m:=73) (z:=(-314641)) (w:=(-114465)) p1609x14_16 p1609x16_19
private theorem p1609x9_19 : Sum (page 1609) 288 297 (-548757) := join (a:=288) (n:=160) (m:=137) (z:=(-119651)) (w:=(-429106)) p1609x9_14 p1609x14_19
private theorem p1609x0_19 : Sum (page 1609) 0 585 (-254510) := join (a:=0) (n:=288) (m:=297) (z:=294247) (w:=(-548757)) p1609x0_9 p1609x9_19
private theorem r1609 : Mixed 1609 1610 := rect_one (certify (K:=1037) (blocks:=585) (s:=1483) (t:=(-254510)) (by decide +kernel) s1609x0_6 p1609x0_19 (by decide +kernel))
private theorem g1609 : Mixed 1610 1613 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s1613x0_1 : Sum (candidate 1613) 1 192 (-3799) := checked (by decide +kernel)
private theorem s1613x1_2 : Sum (candidate 1613) 193 192 8666 := checked (by decide +kernel)
private theorem s1613x2_3 : Sum (candidate 1613) 385 192 (-7614) := checked (by decide +kernel)
private theorem s1613x1_3 : Sum (candidate 1613) 193 384 1052 := join (a:=193) (n:=192) (m:=192) (z:=8666) (w:=(-7614)) s1613x1_2 s1613x2_3
private theorem s1613x0_3 : Sum (candidate 1613) 1 576 (-2747) := join (a:=1) (n:=192) (m:=384) (z:=(-3799)) (w:=1052) s1613x0_1 s1613x1_3
private theorem s1613x3_4 : Sum (candidate 1613) 577 192 (-7704) := checked (by decide +kernel)
private theorem s1613x4_5 : Sum (candidate 1613) 769 192 21515 := checked (by decide +kernel)
private theorem s1613x5_6 : Sum (candidate 1613) 961 76 (-10085) := checked (by decide +kernel)
private theorem s1613x4_6 : Sum (candidate 1613) 769 268 11430 := join (a:=769) (n:=192) (m:=76) (z:=21515) (w:=(-10085)) s1613x4_5 s1613x5_6
private theorem s1613x3_6 : Sum (candidate 1613) 577 460 3726 := join (a:=577) (n:=192) (m:=268) (z:=(-7704)) (w:=11430) s1613x3_4 s1613x4_6
private theorem s1613x0_6 : Sum (candidate 1613) 1 1036 979 := join (a:=1) (n:=576) (m:=460) (z:=(-2747)) (w:=3726) s1613x0_3 s1613x3_6
private theorem p1613x0_1 : Sum (page 1613) 0 32 571068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x1_2 : Sum (page 1613) 32 32 (-460131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x0_2 : Sum (page 1613) 0 64 110937 := join (a:=0) (n:=32) (m:=32) (z:=571068) (w:=(-460131)) p1613x0_1 p1613x1_2
private theorem p1613x2_3 : Sum (page 1613) 64 32 (-588111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x3_4 : Sum (page 1613) 96 32 417032 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x2_4 : Sum (page 1613) 64 64 (-171079) := join (a:=64) (n:=32) (m:=32) (z:=(-588111)) (w:=417032) p1613x2_3 p1613x3_4
private theorem p1613x0_4 : Sum (page 1613) 0 128 (-60142) := join (a:=0) (n:=64) (m:=64) (z:=110937) (w:=(-171079)) p1613x0_2 p1613x2_4
private theorem p1613x4_5 : Sum (page 1613) 128 32 62008 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x5_6 : Sum (page 1613) 160 32 20037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x4_6 : Sum (page 1613) 128 64 82045 := join (a:=128) (n:=32) (m:=32) (z:=62008) (w:=20037) p1613x4_5 p1613x5_6
private theorem p1613x6_7 : Sum (page 1613) 192 32 (-271660) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x7_8 : Sum (page 1613) 224 32 299801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x8_9 : Sum (page 1613) 256 32 243342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x7_9 : Sum (page 1613) 224 64 543143 := join (a:=224) (n:=32) (m:=32) (z:=299801) (w:=243342) p1613x7_8 p1613x8_9
private theorem p1613x6_9 : Sum (page 1613) 192 96 271483 := join (a:=192) (n:=32) (m:=64) (z:=(-271660)) (w:=543143) p1613x6_7 p1613x7_9
private theorem p1613x4_9 : Sum (page 1613) 128 160 353528 := join (a:=128) (n:=64) (m:=96) (z:=82045) (w:=271483) p1613x4_6 p1613x6_9
private theorem p1613x0_9 : Sum (page 1613) 0 288 293386 := join (a:=0) (n:=128) (m:=160) (z:=(-60142)) (w:=353528) p1613x0_4 p1613x4_9
private theorem p1613x9_10 : Sum (page 1613) 288 32 (-431976) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x10_11 : Sum (page 1613) 320 32 (-139312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x9_11 : Sum (page 1613) 288 64 (-571288) := join (a:=288) (n:=32) (m:=32) (z:=(-431976)) (w:=(-139312)) p1613x9_10 p1613x10_11
private theorem p1613x11_12 : Sum (page 1613) 352 32 259614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x12_13 : Sum (page 1613) 384 32 198435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x13_14 : Sum (page 1613) 416 32 (-6076) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x12_14 : Sum (page 1613) 384 64 192359 := join (a:=384) (n:=32) (m:=32) (z:=198435) (w:=(-6076)) p1613x12_13 p1613x13_14
private theorem p1613x11_14 : Sum (page 1613) 352 96 451973 := join (a:=352) (n:=32) (m:=64) (z:=259614) (w:=192359) p1613x11_12 p1613x12_14
private theorem p1613x9_14 : Sum (page 1613) 288 160 (-119315) := join (a:=288) (n:=64) (m:=96) (z:=(-571288)) (w:=451973) p1613x9_11 p1613x11_14
private theorem p1613x14_15 : Sum (page 1613) 448 32 (-138016) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x15_16 : Sum (page 1613) 480 32 (-175761) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x14_16 : Sum (page 1613) 448 64 (-313777) := join (a:=448) (n:=32) (m:=32) (z:=(-138016)) (w:=(-175761)) p1613x14_15 p1613x15_16
private theorem p1613x16_17 : Sum (page 1613) 512 32 150318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x17_18 : Sum (page 1613) 544 32 (-180177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x18_19 : Sum (page 1613) 576 8 (-94557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1613x17_19 : Sum (page 1613) 544 40 (-274734) := join (a:=544) (n:=32) (m:=8) (z:=(-180177)) (w:=(-94557)) p1613x17_18 p1613x18_19
private theorem p1613x16_19 : Sum (page 1613) 512 72 (-124416) := join (a:=512) (n:=32) (m:=40) (z:=150318) (w:=(-274734)) p1613x16_17 p1613x17_19
private theorem p1613x14_19 : Sum (page 1613) 448 136 (-438193) := join (a:=448) (n:=64) (m:=72) (z:=(-313777)) (w:=(-124416)) p1613x14_16 p1613x16_19
private theorem p1613x9_19 : Sum (page 1613) 288 296 (-557508) := join (a:=288) (n:=160) (m:=136) (z:=(-119315)) (w:=(-438193)) p1613x9_14 p1613x14_19
private theorem p1613x0_19 : Sum (page 1613) 0 584 (-264122) := join (a:=0) (n:=288) (m:=296) (z:=293386) (w:=(-557508)) p1613x0_9 p1613x9_19
private theorem r1613 : Mixed 1613 1614 := rect_one (certify (K:=1036) (blocks:=584) (s:=979) (t:=(-264122)) (by decide +kernel) s1613x0_6 p1613x0_19 (by decide +kernel))
private theorem g1613 : Mixed 1614 1619 := from_sparse (skip_interval (n:=5) (w:=0x2018400a02) (by decide +kernel))
private theorem s1619x0_1 : Sum (candidate 1619) 1 192 (-3369) := checked (by decide +kernel)
private theorem s1619x1_2 : Sum (candidate 1619) 193 192 8544 := checked (by decide +kernel)
private theorem s1619x2_3 : Sum (candidate 1619) 385 192 (-7226) := checked (by decide +kernel)
private theorem s1619x1_3 : Sum (candidate 1619) 193 384 1318 := join (a:=193) (n:=192) (m:=192) (z:=8544) (w:=(-7226)) s1619x1_2 s1619x2_3
private theorem s1619x0_3 : Sum (candidate 1619) 1 576 (-2051) := join (a:=1) (n:=192) (m:=384) (z:=(-3369)) (w:=1318) s1619x0_1 s1619x1_3
private theorem s1619x3_4 : Sum (candidate 1619) 577 192 (-8378) := checked (by decide +kernel)
private theorem s1619x4_5 : Sum (candidate 1619) 769 192 21818 := checked (by decide +kernel)
private theorem s1619x5_6 : Sum (candidate 1619) 961 74 (-10776) := checked (by decide +kernel)
private theorem s1619x4_6 : Sum (candidate 1619) 769 266 11042 := join (a:=769) (n:=192) (m:=74) (z:=21818) (w:=(-10776)) s1619x4_5 s1619x5_6
private theorem s1619x3_6 : Sum (candidate 1619) 577 458 2664 := join (a:=577) (n:=192) (m:=266) (z:=(-8378)) (w:=11042) s1619x3_4 s1619x4_6
private theorem s1619x0_6 : Sum (candidate 1619) 1 1034 613 := join (a:=1) (n:=576) (m:=458) (z:=(-2051)) (w:=2664) s1619x0_3 s1619x3_6
private theorem p1619x0_1 : Sum (page 1619) 0 32 568998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x1_2 : Sum (page 1619) 32 32 (-458458) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x0_2 : Sum (page 1619) 0 64 110540 := join (a:=0) (n:=32) (m:=32) (z:=568998) (w:=(-458458)) p1619x0_1 p1619x1_2
private theorem p1619x2_3 : Sum (page 1619) 64 32 (-585858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x3_4 : Sum (page 1619) 96 32 415518 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x2_4 : Sum (page 1619) 64 64 (-170340) := join (a:=64) (n:=32) (m:=32) (z:=(-585858)) (w:=415518) p1619x2_3 p1619x3_4
private theorem p1619x0_4 : Sum (page 1619) 0 128 (-59800) := join (a:=0) (n:=64) (m:=64) (z:=110540) (w:=(-170340)) p1619x0_2 p1619x2_4
private theorem p1619x4_5 : Sum (page 1619) 128 32 61751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x5_6 : Sum (page 1619) 160 32 20014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x4_6 : Sum (page 1619) 128 64 81765 := join (a:=128) (n:=32) (m:=32) (z:=61751) (w:=20014) p1619x4_5 p1619x5_6
private theorem p1619x6_7 : Sum (page 1619) 192 32 (-270672) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x7_8 : Sum (page 1619) 224 32 298736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x8_9 : Sum (page 1619) 256 32 242441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x7_9 : Sum (page 1619) 224 64 541177 := join (a:=224) (n:=32) (m:=32) (z:=298736) (w:=242441) p1619x7_8 p1619x8_9
private theorem p1619x6_9 : Sum (page 1619) 192 96 270505 := join (a:=192) (n:=32) (m:=64) (z:=(-270672)) (w:=541177) p1619x6_7 p1619x7_9
private theorem p1619x4_9 : Sum (page 1619) 128 160 352270 := join (a:=128) (n:=64) (m:=96) (z:=81765) (w:=270505) p1619x4_6 p1619x6_9
private theorem p1619x0_9 : Sum (page 1619) 0 288 292470 := join (a:=0) (n:=128) (m:=160) (z:=(-59800)) (w:=352270) p1619x0_4 p1619x4_9
private theorem p1619x9_10 : Sum (page 1619) 288 32 (-430350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x10_11 : Sum (page 1619) 320 32 (-138778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x9_11 : Sum (page 1619) 288 64 (-569128) := join (a:=288) (n:=32) (m:=32) (z:=(-430350)) (w:=(-138778)) p1619x9_10 p1619x10_11
private theorem p1619x11_12 : Sum (page 1619) 352 32 258696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x12_13 : Sum (page 1619) 384 32 197737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x13_14 : Sum (page 1619) 416 32 (-6151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x12_14 : Sum (page 1619) 384 64 191586 := join (a:=384) (n:=32) (m:=32) (z:=197737) (w:=(-6151)) p1619x12_13 p1619x13_14
private theorem p1619x11_14 : Sum (page 1619) 352 96 450282 := join (a:=352) (n:=32) (m:=64) (z:=258696) (w:=191586) p1619x11_12 p1619x12_14
private theorem p1619x9_14 : Sum (page 1619) 288 160 (-118846) := join (a:=288) (n:=64) (m:=96) (z:=(-569128)) (w:=450282) p1619x9_11 p1619x11_14
private theorem p1619x14_15 : Sum (page 1619) 448 32 (-137555) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x15_16 : Sum (page 1619) 480 32 (-175190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x14_16 : Sum (page 1619) 448 64 (-312745) := join (a:=448) (n:=32) (m:=32) (z:=(-137555)) (w:=(-175190)) p1619x14_15 p1619x15_16
private theorem p1619x16_17 : Sum (page 1619) 512 32 149673 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x17_18 : Sum (page 1619) 544 32 (-179570) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x18_19 : Sum (page 1619) 576 7 (-43564) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1619x17_19 : Sum (page 1619) 544 39 (-223134) := join (a:=544) (n:=32) (m:=7) (z:=(-179570)) (w:=(-43564)) p1619x17_18 p1619x18_19
private theorem p1619x16_19 : Sum (page 1619) 512 71 (-73461) := join (a:=512) (n:=32) (m:=39) (z:=149673) (w:=(-223134)) p1619x16_17 p1619x17_19
private theorem p1619x14_19 : Sum (page 1619) 448 135 (-386206) := join (a:=448) (n:=64) (m:=71) (z:=(-312745)) (w:=(-73461)) p1619x14_16 p1619x16_19
private theorem p1619x9_19 : Sum (page 1619) 288 295 (-505052) := join (a:=288) (n:=160) (m:=135) (z:=(-118846)) (w:=(-386206)) p1619x9_14 p1619x14_19
private theorem p1619x0_19 : Sum (page 1619) 0 583 (-212582) := join (a:=0) (n:=288) (m:=295) (z:=292470) (w:=(-505052)) p1619x0_9 p1619x9_19
private theorem r1619 : Mixed 1619 1620 := rect_one (certify (K:=1034) (blocks:=583) (s:=613) (t:=(-212582)) (by decide +kernel) s1619x0_6 p1619x0_19 (by decide +kernel))
private theorem g1619 : Mixed 1620 1621 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s1621x0_1 : Sum (candidate 1621) 1 192 (-4365) := checked (by decide +kernel)
private theorem s1621x1_2 : Sum (candidate 1621) 193 192 9260 := checked (by decide +kernel)
private theorem s1621x2_3 : Sum (candidate 1621) 385 192 (-6766) := checked (by decide +kernel)
private theorem s1621x1_3 : Sum (candidate 1621) 193 384 2494 := join (a:=193) (n:=192) (m:=192) (z:=9260) (w:=(-6766)) s1621x1_2 s1621x2_3
private theorem s1621x0_3 : Sum (candidate 1621) 1 576 (-1871) := join (a:=1) (n:=192) (m:=384) (z:=(-4365)) (w:=2494) s1621x0_1 s1621x1_3
private theorem s1621x3_4 : Sum (candidate 1621) 577 192 (-8898) := checked (by decide +kernel)
private theorem s1621x4_5 : Sum (candidate 1621) 769 192 21984 := checked (by decide +kernel)
private theorem s1621x5_6 : Sum (candidate 1621) 961 73 (-10879) := checked (by decide +kernel)
private theorem s1621x4_6 : Sum (candidate 1621) 769 265 11105 := join (a:=769) (n:=192) (m:=73) (z:=21984) (w:=(-10879)) s1621x4_5 s1621x5_6
private theorem s1621x3_6 : Sum (candidate 1621) 577 457 2207 := join (a:=577) (n:=192) (m:=265) (z:=(-8898)) (w:=11105) s1621x3_4 s1621x4_6
private theorem s1621x0_6 : Sum (candidate 1621) 1 1033 336 := join (a:=1) (n:=576) (m:=457) (z:=(-1871)) (w:=2207) s1621x0_3 s1621x3_6
private theorem p1621x0_1 : Sum (page 1621) 0 32 568255 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x1_2 : Sum (page 1621) 32 32 (-457974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x0_2 : Sum (page 1621) 0 64 110281 := join (a:=0) (n:=32) (m:=32) (z:=568255) (w:=(-457974)) p1621x0_1 p1621x1_2
private theorem p1621x2_3 : Sum (page 1621) 64 32 (-585109) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x3_4 : Sum (page 1621) 96 32 415079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x2_4 : Sum (page 1621) 64 64 (-170030) := join (a:=64) (n:=32) (m:=32) (z:=(-585109)) (w:=415079) p1621x2_3 p1621x3_4
private theorem p1621x0_4 : Sum (page 1621) 0 128 (-59749) := join (a:=0) (n:=64) (m:=64) (z:=110281) (w:=(-170030)) p1621x0_2 p1621x2_4
private theorem p1621x4_5 : Sum (page 1621) 128 32 61694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x5_6 : Sum (page 1621) 160 32 19991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x4_6 : Sum (page 1621) 128 64 81685 := join (a:=128) (n:=32) (m:=32) (z:=61694) (w:=19991) p1621x4_5 p1621x5_6
private theorem p1621x6_7 : Sum (page 1621) 192 32 (-270337) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x7_8 : Sum (page 1621) 224 32 298364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x8_9 : Sum (page 1621) 256 32 242106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x7_9 : Sum (page 1621) 224 64 540470 := join (a:=224) (n:=32) (m:=32) (z:=298364) (w:=242106) p1621x7_8 p1621x8_9
private theorem p1621x6_9 : Sum (page 1621) 192 96 270133 := join (a:=192) (n:=32) (m:=64) (z:=(-270337)) (w:=540470) p1621x6_7 p1621x7_9
private theorem p1621x4_9 : Sum (page 1621) 128 160 351818 := join (a:=128) (n:=64) (m:=96) (z:=81685) (w:=270133) p1621x4_6 p1621x6_9
private theorem p1621x0_9 : Sum (page 1621) 0 288 292069 := join (a:=0) (n:=128) (m:=160) (z:=(-59749)) (w:=351818) p1621x0_4 p1621x4_9
private theorem p1621x9_10 : Sum (page 1621) 288 32 (-429877) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x10_11 : Sum (page 1621) 320 32 (-138653) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x9_11 : Sum (page 1621) 288 64 (-568530) := join (a:=288) (n:=32) (m:=32) (z:=(-429877)) (w:=(-138653)) p1621x9_10 p1621x10_11
private theorem p1621x11_12 : Sum (page 1621) 352 32 258363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x12_13 : Sum (page 1621) 384 32 197515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x13_14 : Sum (page 1621) 416 32 (-6117) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x12_14 : Sum (page 1621) 384 64 191398 := join (a:=384) (n:=32) (m:=32) (z:=197515) (w:=(-6117)) p1621x12_13 p1621x13_14
private theorem p1621x11_14 : Sum (page 1621) 352 96 449761 := join (a:=352) (n:=32) (m:=64) (z:=258363) (w:=191398) p1621x11_12 p1621x12_14
private theorem p1621x9_14 : Sum (page 1621) 288 160 (-118769) := join (a:=288) (n:=64) (m:=96) (z:=(-568530)) (w:=449761) p1621x9_11 p1621x11_14
private theorem p1621x14_15 : Sum (page 1621) 448 32 (-137252) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x15_16 : Sum (page 1621) 480 32 (-174931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x14_16 : Sum (page 1621) 448 64 (-312183) := join (a:=448) (n:=32) (m:=32) (z:=(-137252)) (w:=(-174931)) p1621x14_15 p1621x15_16
private theorem p1621x16_17 : Sum (page 1621) 512 32 149562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x17_18 : Sum (page 1621) 544 32 (-179289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x18_19 : Sum (page 1621) 576 7 (-43490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1621x17_19 : Sum (page 1621) 544 39 (-222779) := join (a:=544) (n:=32) (m:=7) (z:=(-179289)) (w:=(-43490)) p1621x17_18 p1621x18_19
private theorem p1621x16_19 : Sum (page 1621) 512 71 (-73217) := join (a:=512) (n:=32) (m:=39) (z:=149562) (w:=(-222779)) p1621x16_17 p1621x17_19
private theorem p1621x14_19 : Sum (page 1621) 448 135 (-385400) := join (a:=448) (n:=64) (m:=71) (z:=(-312183)) (w:=(-73217)) p1621x14_16 p1621x16_19
private theorem p1621x9_19 : Sum (page 1621) 288 295 (-504169) := join (a:=288) (n:=160) (m:=135) (z:=(-118769)) (w:=(-385400)) p1621x9_14 p1621x14_19
private theorem p1621x0_19 : Sum (page 1621) 0 583 (-212100) := join (a:=0) (n:=288) (m:=295) (z:=292069) (w:=(-504169)) p1621x0_9 p1621x9_19
private theorem r1621 : Mixed 1621 1622 := rect_one (certify (K:=1033) (blocks:=583) (s:=336) (t:=(-212100)) (by decide +kernel) s1621x0_6 p1621x0_19 (by decide +kernel))
private theorem g1621 : Mixed 1622 1627 := from_sparse (skip_interval (n:=5) (w:=0x2068200602) (by decide +kernel))
private theorem s1627x0_1 : Sum (candidate 1627) 1 192 (-3780) := checked (by decide +kernel)
private theorem s1627x1_2 : Sum (candidate 1627) 193 192 9231 := checked (by decide +kernel)
private theorem s1627x2_3 : Sum (candidate 1627) 385 192 (-6258) := checked (by decide +kernel)
private theorem s1627x1_3 : Sum (candidate 1627) 193 384 2973 := join (a:=193) (n:=192) (m:=192) (z:=9231) (w:=(-6258)) s1627x1_2 s1627x2_3
private theorem s1627x0_3 : Sum (candidate 1627) 1 576 (-807) := join (a:=1) (n:=192) (m:=384) (z:=(-3780)) (w:=2973) s1627x0_1 s1627x1_3
private theorem s1627x3_4 : Sum (candidate 1627) 577 192 (-9697) := checked (by decide +kernel)
private theorem s1627x4_5 : Sum (candidate 1627) 769 192 22153 := checked (by decide +kernel)
private theorem s1627x5_6 : Sum (candidate 1627) 961 71 (-11493) := checked (by decide +kernel)
private theorem s1627x4_6 : Sum (candidate 1627) 769 263 10660 := join (a:=769) (n:=192) (m:=71) (z:=22153) (w:=(-11493)) s1627x4_5 s1627x5_6
private theorem s1627x3_6 : Sum (candidate 1627) 577 455 963 := join (a:=577) (n:=192) (m:=263) (z:=(-9697)) (w:=10660) s1627x3_4 s1627x4_6
private theorem s1627x0_6 : Sum (candidate 1627) 1 1031 156 := join (a:=1) (n:=576) (m:=455) (z:=(-807)) (w:=963) s1627x0_3 s1627x3_6
private theorem p1627x0_1 : Sum (page 1627) 0 32 566201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x1_2 : Sum (page 1627) 32 32 (-456341) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x0_2 : Sum (page 1627) 0 64 109860 := join (a:=0) (n:=32) (m:=32) (z:=566201) (w:=(-456341)) p1627x0_1 p1627x1_2
private theorem p1627x2_3 : Sum (page 1627) 64 32 (-583019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x3_4 : Sum (page 1627) 96 32 413505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x2_4 : Sum (page 1627) 64 64 (-169514) := join (a:=64) (n:=32) (m:=32) (z:=(-583019)) (w:=413505) p1627x2_3 p1627x3_4
private theorem p1627x0_4 : Sum (page 1627) 0 128 (-59654) := join (a:=0) (n:=64) (m:=64) (z:=109860) (w:=(-169514)) p1627x0_2 p1627x2_4
private theorem p1627x4_5 : Sum (page 1627) 128 32 61395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x5_6 : Sum (page 1627) 160 32 19952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x4_6 : Sum (page 1627) 128 64 81347 := join (a:=128) (n:=32) (m:=32) (z:=61395) (w:=19952) p1627x4_5 p1627x5_6
private theorem p1627x6_7 : Sum (page 1627) 192 32 (-269317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x7_8 : Sum (page 1627) 224 32 297280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x8_9 : Sum (page 1627) 256 32 241227 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x7_9 : Sum (page 1627) 224 64 538507 := join (a:=224) (n:=32) (m:=32) (z:=297280) (w:=241227) p1627x7_8 p1627x8_9
private theorem p1627x6_9 : Sum (page 1627) 192 96 269190 := join (a:=192) (n:=32) (m:=64) (z:=(-269317)) (w:=538507) p1627x6_7 p1627x7_9
private theorem p1627x4_9 : Sum (page 1627) 128 160 350537 := join (a:=128) (n:=64) (m:=96) (z:=81347) (w:=269190) p1627x4_6 p1627x6_9
private theorem p1627x0_9 : Sum (page 1627) 0 288 290883 := join (a:=0) (n:=128) (m:=160) (z:=(-59654)) (w:=350537) p1627x0_4 p1627x4_9
private theorem p1627x9_10 : Sum (page 1627) 288 32 (-428289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x10_11 : Sum (page 1627) 320 32 (-138142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x9_11 : Sum (page 1627) 288 64 (-566431) := join (a:=288) (n:=32) (m:=32) (z:=(-428289)) (w:=(-138142)) p1627x9_10 p1627x10_11
private theorem p1627x11_12 : Sum (page 1627) 352 32 257412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x12_13 : Sum (page 1627) 384 32 196822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x13_14 : Sum (page 1627) 416 32 (-6037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x12_14 : Sum (page 1627) 384 64 190785 := join (a:=384) (n:=32) (m:=32) (z:=196822) (w:=(-6037)) p1627x12_13 p1627x13_14
private theorem p1627x11_14 : Sum (page 1627) 352 96 448197 := join (a:=352) (n:=32) (m:=64) (z:=257412) (w:=190785) p1627x11_12 p1627x12_14
private theorem p1627x9_14 : Sum (page 1627) 288 160 (-118234) := join (a:=288) (n:=64) (m:=96) (z:=(-566431)) (w:=448197) p1627x9_11 p1627x11_14
private theorem p1627x14_15 : Sum (page 1627) 448 32 (-136848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x15_16 : Sum (page 1627) 480 32 (-174317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x14_16 : Sum (page 1627) 448 64 (-311165) := join (a:=448) (n:=32) (m:=32) (z:=(-136848)) (w:=(-174317)) p1627x14_15 p1627x15_16
private theorem p1627x16_17 : Sum (page 1627) 512 32 149021 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x17_18 : Sum (page 1627) 544 32 (-178663) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x18_19 : Sum (page 1627) 576 6 (-50569) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1627x17_19 : Sum (page 1627) 544 38 (-229232) := join (a:=544) (n:=32) (m:=6) (z:=(-178663)) (w:=(-50569)) p1627x17_18 p1627x18_19
private theorem p1627x16_19 : Sum (page 1627) 512 70 (-80211) := join (a:=512) (n:=32) (m:=38) (z:=149021) (w:=(-229232)) p1627x16_17 p1627x17_19
private theorem p1627x14_19 : Sum (page 1627) 448 134 (-391376) := join (a:=448) (n:=64) (m:=70) (z:=(-311165)) (w:=(-80211)) p1627x14_16 p1627x16_19
private theorem p1627x9_19 : Sum (page 1627) 288 294 (-509610) := join (a:=288) (n:=160) (m:=134) (z:=(-118234)) (w:=(-391376)) p1627x9_14 p1627x14_19
private theorem p1627x0_19 : Sum (page 1627) 0 582 (-218727) := join (a:=0) (n:=288) (m:=294) (z:=290883) (w:=(-509610)) p1627x0_9 p1627x9_19
private theorem r1627 : Mixed 1627 1628 := rect_one (certify (K:=1031) (blocks:=582) (s:=156) (t:=(-218727)) (by decide +kernel) s1627x0_6 p1627x0_19 (by decide +kernel))
private theorem g1627 : Mixed 1628 1637 := from_sparse (skip_interval (n:=9) (w:=0x4018082e20038081204) (by decide +kernel))
private theorem s1637x0_1 : Sum (candidate 1637) 1 192 (-5386) := checked (by decide +kernel)
private theorem s1637x1_2 : Sum (candidate 1637) 193 192 10983 := checked (by decide +kernel)
private theorem s1637x2_3 : Sum (candidate 1637) 385 192 (-4918) := checked (by decide +kernel)
private theorem s1637x1_3 : Sum (candidate 1637) 193 384 6065 := join (a:=193) (n:=192) (m:=192) (z:=10983) (w:=(-4918)) s1637x1_2 s1637x2_3
private theorem s1637x0_3 : Sum (candidate 1637) 1 576 679 := join (a:=1) (n:=192) (m:=384) (z:=(-5386)) (w:=6065) s1637x0_1 s1637x1_3
private theorem s1637x3_4 : Sum (candidate 1637) 577 192 (-11389) := checked (by decide +kernel)
private theorem s1637x4_5 : Sum (candidate 1637) 769 192 22190 := checked (by decide +kernel)
private theorem s1637x5_6 : Sum (candidate 1637) 961 68 (-11854) := checked (by decide +kernel)
private theorem s1637x4_6 : Sum (candidate 1637) 769 260 10336 := join (a:=769) (n:=192) (m:=68) (z:=22190) (w:=(-11854)) s1637x4_5 s1637x5_6
private theorem s1637x3_6 : Sum (candidate 1637) 577 452 (-1053) := join (a:=577) (n:=192) (m:=260) (z:=(-11389)) (w:=10336) s1637x3_4 s1637x4_6
private theorem s1637x0_6 : Sum (candidate 1637) 1 1028 (-374) := join (a:=1) (n:=576) (m:=452) (z:=679) (w:=(-1053)) s1637x0_3 s1637x3_6
private theorem p1637x0_1 : Sum (page 1637) 0 32 562768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x1_2 : Sum (page 1637) 32 32 (-453453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x0_2 : Sum (page 1637) 0 64 109315 := join (a:=0) (n:=32) (m:=32) (z:=562768) (w:=(-453453)) p1637x0_1 p1637x1_2
private theorem p1637x2_3 : Sum (page 1637) 64 32 (-579436) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x3_4 : Sum (page 1637) 96 32 410899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x2_4 : Sum (page 1637) 64 64 (-168537) := join (a:=64) (n:=32) (m:=32) (z:=(-579436)) (w:=410899) p1637x2_3 p1637x3_4
private theorem p1637x0_4 : Sum (page 1637) 0 128 (-59222) := join (a:=0) (n:=64) (m:=64) (z:=109315) (w:=(-168537)) p1637x0_2 p1637x2_4
private theorem p1637x4_5 : Sum (page 1637) 128 32 61077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x5_6 : Sum (page 1637) 160 32 19719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x4_6 : Sum (page 1637) 128 64 80796 := join (a:=128) (n:=32) (m:=32) (z:=61077) (w:=19719) p1637x4_5 p1637x5_6
private theorem p1637x6_7 : Sum (page 1637) 192 32 (-267669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x7_8 : Sum (page 1637) 224 32 295458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x8_9 : Sum (page 1637) 256 32 239772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x7_9 : Sum (page 1637) 224 64 535230 := join (a:=224) (n:=32) (m:=32) (z:=295458) (w:=239772) p1637x7_8 p1637x8_9
private theorem p1637x6_9 : Sum (page 1637) 192 96 267561 := join (a:=192) (n:=32) (m:=64) (z:=(-267669)) (w:=535230) p1637x6_7 p1637x7_9
private theorem p1637x4_9 : Sum (page 1637) 128 160 348357 := join (a:=128) (n:=64) (m:=96) (z:=80796) (w:=267561) p1637x4_6 p1637x6_9
private theorem p1637x0_9 : Sum (page 1637) 0 288 289135 := join (a:=0) (n:=128) (m:=160) (z:=(-59222)) (w:=348357) p1637x0_4 p1637x4_9
private theorem p1637x9_10 : Sum (page 1637) 288 32 (-425681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x10_11 : Sum (page 1637) 320 32 (-137223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x9_11 : Sum (page 1637) 288 64 (-562904) := join (a:=288) (n:=32) (m:=32) (z:=(-425681)) (w:=(-137223)) p1637x9_10 p1637x10_11
private theorem p1637x11_12 : Sum (page 1637) 352 32 255826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x12_13 : Sum (page 1637) 384 32 195527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x13_14 : Sum (page 1637) 416 32 (-6067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x12_14 : Sum (page 1637) 384 64 189460 := join (a:=384) (n:=32) (m:=32) (z:=195527) (w:=(-6067)) p1637x12_13 p1637x13_14
private theorem p1637x11_14 : Sum (page 1637) 352 96 445286 := join (a:=352) (n:=32) (m:=64) (z:=255826) (w:=189460) p1637x11_12 p1637x12_14
private theorem p1637x9_14 : Sum (page 1637) 288 160 (-117618) := join (a:=288) (n:=64) (m:=96) (z:=(-562904)) (w:=445286) p1637x9_11 p1637x11_14
private theorem p1637x14_15 : Sum (page 1637) 448 32 (-136058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x15_16 : Sum (page 1637) 480 32 (-173180) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x14_16 : Sum (page 1637) 448 64 (-309238) := join (a:=448) (n:=32) (m:=32) (z:=(-136058)) (w:=(-173180)) p1637x14_15 p1637x15_16
private theorem p1637x16_17 : Sum (page 1637) 512 32 148012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x17_18 : Sum (page 1637) 544 32 (-177582) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x18_19 : Sum (page 1637) 576 4 (-4010) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1637x17_19 : Sum (page 1637) 544 36 (-181592) := join (a:=544) (n:=32) (m:=4) (z:=(-177582)) (w:=(-4010)) p1637x17_18 p1637x18_19
private theorem p1637x16_19 : Sum (page 1637) 512 68 (-33580) := join (a:=512) (n:=32) (m:=36) (z:=148012) (w:=(-181592)) p1637x16_17 p1637x17_19
private theorem p1637x14_19 : Sum (page 1637) 448 132 (-342818) := join (a:=448) (n:=64) (m:=68) (z:=(-309238)) (w:=(-33580)) p1637x14_16 p1637x16_19
private theorem p1637x9_19 : Sum (page 1637) 288 292 (-460436) := join (a:=288) (n:=160) (m:=132) (z:=(-117618)) (w:=(-342818)) p1637x9_14 p1637x14_19
private theorem p1637x0_19 : Sum (page 1637) 0 580 (-171301) := join (a:=0) (n:=288) (m:=292) (z:=289135) (w:=(-460436)) p1637x0_9 p1637x9_19
private theorem r1637 : Mixed 1637 1638 := rect_one (certify (K:=1028) (blocks:=580) (s:=(-374)) (t:=(-171301)) (by decide +kernel) s1637x0_6 p1637x0_19 (by decide +kernel))
private theorem g1637 : Mixed 1638 1657 := from_sparse (skip_interval (n:=19) (w:=0x200a02018101a02088403602028103e02018201602) (by decide +kernel))
private theorem s1657x0_1 : Sum (candidate 1657) 1 192 (-4728) := checked (by decide +kernel)
private theorem s1657x1_2 : Sum (candidate 1657) 193 192 10406 := checked (by decide +kernel)
private theorem s1657x2_3 : Sum (candidate 1657) 385 192 (-3032) := checked (by decide +kernel)
private theorem s1657x1_3 : Sum (candidate 1657) 193 384 7374 := join (a:=193) (n:=192) (m:=192) (z:=10406) (w:=(-3032)) s1657x1_2 s1657x2_3
private theorem s1657x0_3 : Sum (candidate 1657) 1 576 2646 := join (a:=1) (n:=192) (m:=384) (z:=(-4728)) (w:=7374) s1657x0_1 s1657x1_3
private theorem s1657x3_4 : Sum (candidate 1657) 577 192 (-13293) := checked (by decide +kernel)
private theorem s1657x4_5 : Sum (candidate 1657) 769 192 21624 := checked (by decide +kernel)
private theorem s1657x5_6 : Sum (candidate 1657) 961 63 (-12549) := checked (by decide +kernel)
private theorem s1657x4_6 : Sum (candidate 1657) 769 255 9075 := join (a:=769) (n:=192) (m:=63) (z:=21624) (w:=(-12549)) s1657x4_5 s1657x5_6
private theorem s1657x3_6 : Sum (candidate 1657) 577 447 (-4218) := join (a:=577) (n:=192) (m:=255) (z:=(-13293)) (w:=9075) s1657x3_4 s1657x4_6
private theorem s1657x0_6 : Sum (candidate 1657) 1 1023 (-1572) := join (a:=1) (n:=576) (m:=447) (z:=2646) (w:=(-4218)) s1657x0_3 s1657x3_6
private theorem p1657x0_1 : Sum (page 1657) 0 32 555954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x1_2 : Sum (page 1657) 32 32 (-448102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x0_2 : Sum (page 1657) 0 64 107852 := join (a:=0) (n:=32) (m:=32) (z:=555954) (w:=(-448102)) p1657x0_1 p1657x1_2
private theorem p1657x2_3 : Sum (page 1657) 64 32 (-572438) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x3_4 : Sum (page 1657) 96 32 406079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x2_4 : Sum (page 1657) 64 64 (-166359) := join (a:=64) (n:=32) (m:=32) (z:=(-572438)) (w:=406079) p1657x2_3 p1657x3_4
private theorem p1657x0_4 : Sum (page 1657) 0 128 (-58507) := join (a:=0) (n:=64) (m:=64) (z:=107852) (w:=(-166359)) p1657x0_2 p1657x2_4
private theorem p1657x4_5 : Sum (page 1657) 128 32 60305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x5_6 : Sum (page 1657) 160 32 19520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x4_6 : Sum (page 1657) 128 64 79825 := join (a:=128) (n:=32) (m:=32) (z:=60305) (w:=19520) p1657x4_5 p1657x5_6
private theorem p1657x6_7 : Sum (page 1657) 192 32 (-264475) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x7_8 : Sum (page 1657) 224 32 291891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x8_9 : Sum (page 1657) 256 32 236911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x7_9 : Sum (page 1657) 224 64 528802 := join (a:=224) (n:=32) (m:=32) (z:=291891) (w:=236911) p1657x7_8 p1657x8_9
private theorem p1657x6_9 : Sum (page 1657) 192 96 264327 := join (a:=192) (n:=32) (m:=64) (z:=(-264475)) (w:=528802) p1657x6_7 p1657x7_9
private theorem p1657x4_9 : Sum (page 1657) 128 160 344152 := join (a:=128) (n:=64) (m:=96) (z:=79825) (w:=264327) p1657x4_6 p1657x6_9
private theorem p1657x0_9 : Sum (page 1657) 0 288 285645 := join (a:=0) (n:=128) (m:=160) (z:=(-58507)) (w:=344152) p1657x0_4 p1657x4_9
private theorem p1657x9_10 : Sum (page 1657) 288 32 (-420527) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x10_11 : Sum (page 1657) 320 32 (-135623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x9_11 : Sum (page 1657) 288 64 (-556150) := join (a:=288) (n:=32) (m:=32) (z:=(-420527)) (w:=(-135623)) p1657x9_10 p1657x10_11
private theorem p1657x11_12 : Sum (page 1657) 352 32 252756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x12_13 : Sum (page 1657) 384 32 193234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x11_13 : Sum (page 1657) 352 64 445990 := join (a:=352) (n:=32) (m:=32) (z:=252756) (w:=193234) p1657x11_12 p1657x12_13
private theorem p1657x9_13 : Sum (page 1657) 288 128 (-110160) := join (a:=288) (n:=64) (m:=64) (z:=(-556150)) (w:=445990) p1657x9_11 p1657x11_13
private theorem p1657x13_14 : Sum (page 1657) 416 32 (-5982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x14_15 : Sum (page 1657) 448 32 (-134393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x13_15 : Sum (page 1657) 416 64 (-140375) := join (a:=416) (n:=32) (m:=32) (z:=(-5982)) (w:=(-134393)) p1657x13_14 p1657x14_15
private theorem p1657x15_16 : Sum (page 1657) 480 32 (-171165) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x16_17 : Sum (page 1657) 512 32 146338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x17_18 : Sum (page 1657) 544 32 (-175459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p1657x16_18 : Sum (page 1657) 512 64 (-29121) := join (a:=512) (n:=32) (m:=32) (z:=146338) (w:=(-175459)) p1657x16_17 p1657x17_18
private theorem p1657x15_18 : Sum (page 1657) 480 96 (-200286) := join (a:=480) (n:=32) (m:=64) (z:=(-171165)) (w:=(-29121)) p1657x15_16 p1657x16_18
private theorem p1657x13_18 : Sum (page 1657) 416 160 (-340661) := join (a:=416) (n:=64) (m:=96) (z:=(-140375)) (w:=(-200286)) p1657x13_15 p1657x15_18
private theorem p1657x9_18 : Sum (page 1657) 288 288 (-450821) := join (a:=288) (n:=128) (m:=160) (z:=(-110160)) (w:=(-340661)) p1657x9_13 p1657x13_18
private theorem p1657x0_18 : Sum (page 1657) 0 576 (-165176) := join (a:=0) (n:=288) (m:=288) (z:=285645) (w:=(-450821)) p1657x0_9 p1657x9_18
private theorem r1657 : Mixed 1657 1658 := rect_one (certify (K:=1023) (blocks:=576) (s:=(-1572)) (t:=(-165176)) (by decide +kernel) s1657x0_6 p1657x0_18 (by decide +kernel))
private theorem g1657 : Mixed 1658 1663 := from_sparse (skip_interval (n:=5) (w:=0x2058100602) (by decide +kernel))
private theorem h0_1 : Mixed 1319 1320 := r1319
private theorem h1_2 : Mixed 1320 1321 := g1319
private theorem h2_3 : Mixed 1321 1322 := r1321
private theorem h1_3 : Mixed 1320 1322 := mixed_join (b:=1321) h1_2 h2_3
private theorem h0_3 : Mixed 1319 1322 := mixed_join (b:=1320) h0_1 h1_3
private theorem h3_4 : Mixed 1322 1327 := g1321
private theorem h4_5 : Mixed 1327 1328 := r1327
private theorem h5_6 : Mixed 1328 1331 := g1327
private theorem h4_6 : Mixed 1327 1331 := mixed_join (b:=1328) h4_5 h5_6
private theorem h3_6 : Mixed 1322 1331 := mixed_join (b:=1327) h3_4 h4_6
private theorem h0_6 : Mixed 1319 1331 := mixed_join (b:=1322) h0_3 h3_6
private theorem h6_7 : Mixed 1331 1332 := r1331
private theorem h7_8 : Mixed 1332 1361 := g1331
private theorem h8_9 : Mixed 1361 1362 := r1361
private theorem h7_9 : Mixed 1332 1362 := mixed_join (b:=1361) h7_8 h8_9
private theorem h6_9 : Mixed 1331 1362 := mixed_join (b:=1332) h6_7 h7_9
private theorem h9_10 : Mixed 1362 1367 := g1361
private theorem h10_11 : Mixed 1367 1368 := r1367
private theorem h11_12 : Mixed 1368 1369 := g1367
private theorem h10_12 : Mixed 1367 1369 := mixed_join (b:=1368) h10_11 h11_12
private theorem h9_12 : Mixed 1362 1369 := mixed_join (b:=1367) h9_10 h10_12
private theorem h6_12 : Mixed 1331 1369 := mixed_join (b:=1362) h6_9 h9_12
private theorem h0_12 : Mixed 1319 1369 := mixed_join (b:=1331) h0_6 h6_12
private theorem h12_13 : Mixed 1369 1370 := r1369
private theorem h13_14 : Mixed 1370 1373 := g1369
private theorem h14_15 : Mixed 1373 1374 := r1373
private theorem h13_15 : Mixed 1370 1374 := mixed_join (b:=1373) h13_14 h14_15
private theorem h12_15 : Mixed 1369 1374 := mixed_join (b:=1370) h12_13 h13_15
private theorem h15_16 : Mixed 1374 1381 := g1373
private theorem h16_17 : Mixed 1381 1382 := r1381
private theorem h17_18 : Mixed 1382 1399 := g1381
private theorem h16_18 : Mixed 1381 1399 := mixed_join (b:=1382) h16_17 h17_18
private theorem h15_18 : Mixed 1374 1399 := mixed_join (b:=1381) h15_16 h16_18
private theorem h12_18 : Mixed 1369 1399 := mixed_join (b:=1374) h12_15 h15_18
private theorem h18_19 : Mixed 1399 1400 := r1399
private theorem h19_20 : Mixed 1400 1409 := g1399
private theorem h20_21 : Mixed 1409 1410 := r1409
private theorem h19_21 : Mixed 1400 1410 := mixed_join (b:=1409) h19_20 h20_21
private theorem h18_21 : Mixed 1399 1410 := mixed_join (b:=1400) h18_19 h19_21
private theorem h21_22 : Mixed 1410 1423 := g1409
private theorem h22_23 : Mixed 1423 1424 := r1423
private theorem h23_24 : Mixed 1424 1427 := g1423
private theorem h22_24 : Mixed 1423 1427 := mixed_join (b:=1424) h22_23 h23_24
private theorem h21_24 : Mixed 1410 1427 := mixed_join (b:=1423) h21_22 h22_24
private theorem h18_24 : Mixed 1399 1427 := mixed_join (b:=1410) h18_21 h21_24
private theorem h12_24 : Mixed 1369 1427 := mixed_join (b:=1399) h12_18 h18_24
private theorem h0_24 : Mixed 1319 1427 := mixed_join (b:=1369) h0_12 h12_24
private theorem h24_25 : Mixed 1427 1428 := r1427
private theorem h25_26 : Mixed 1428 1429 := g1427
private theorem h26_27 : Mixed 1429 1430 := r1429
private theorem h25_27 : Mixed 1428 1430 := mixed_join (b:=1429) h25_26 h26_27
private theorem h24_27 : Mixed 1427 1430 := mixed_join (b:=1428) h24_25 h25_27
private theorem h27_28 : Mixed 1430 1433 := g1429
private theorem h28_29 : Mixed 1433 1434 := r1433
private theorem h29_30 : Mixed 1434 1439 := g1433
private theorem h28_30 : Mixed 1433 1439 := mixed_join (b:=1434) h28_29 h29_30
private theorem h27_30 : Mixed 1430 1439 := mixed_join (b:=1433) h27_28 h28_30
private theorem h24_30 : Mixed 1427 1439 := mixed_join (b:=1430) h24_27 h27_30
private theorem h30_31 : Mixed 1439 1440 := r1439
private theorem h31_32 : Mixed 1440 1447 := g1439
private theorem h32_33 : Mixed 1447 1448 := r1447
private theorem h31_33 : Mixed 1440 1448 := mixed_join (b:=1447) h31_32 h32_33
private theorem h30_33 : Mixed 1439 1448 := mixed_join (b:=1440) h30_31 h31_33
private theorem h33_34 : Mixed 1448 1451 := g1447
private theorem h34_35 : Mixed 1451 1452 := r1451
private theorem h35_36 : Mixed 1452 1453 := g1451
private theorem h34_36 : Mixed 1451 1453 := mixed_join (b:=1452) h34_35 h35_36
private theorem h33_36 : Mixed 1448 1453 := mixed_join (b:=1451) h33_34 h34_36
private theorem h30_36 : Mixed 1439 1453 := mixed_join (b:=1448) h30_33 h33_36
private theorem h24_36 : Mixed 1427 1453 := mixed_join (b:=1439) h24_30 h30_36
private theorem h36_37 : Mixed 1453 1454 := r1453
private theorem h37_38 : Mixed 1454 1459 := g1453
private theorem h38_39 : Mixed 1459 1460 := r1459
private theorem h37_39 : Mixed 1454 1460 := mixed_join (b:=1459) h37_38 h38_39
private theorem h36_39 : Mixed 1453 1460 := mixed_join (b:=1454) h36_37 h37_39
private theorem h39_40 : Mixed 1460 1471 := g1459
private theorem h40_41 : Mixed 1471 1472 := r1471
private theorem h41_42 : Mixed 1472 1481 := g1471
private theorem h40_42 : Mixed 1471 1481 := mixed_join (b:=1472) h40_41 h41_42
private theorem h39_42 : Mixed 1460 1481 := mixed_join (b:=1471) h39_40 h40_42
private theorem h36_42 : Mixed 1453 1481 := mixed_join (b:=1460) h36_39 h39_42
private theorem h42_43 : Mixed 1481 1482 := r1481
private theorem h43_44 : Mixed 1482 1483 := g1481
private theorem h44_45 : Mixed 1483 1484 := r1483
private theorem h43_45 : Mixed 1482 1484 := mixed_join (b:=1483) h43_44 h44_45
private theorem h42_45 : Mixed 1481 1484 := mixed_join (b:=1482) h42_43 h43_45
private theorem h45_46 : Mixed 1484 1487 := g1483
private theorem h46_47 : Mixed 1487 1488 := r1487
private theorem h47_48 : Mixed 1488 1489 := g1487
private theorem h46_48 : Mixed 1487 1489 := mixed_join (b:=1488) h46_47 h47_48
private theorem h45_48 : Mixed 1484 1489 := mixed_join (b:=1487) h45_46 h46_48
private theorem h42_48 : Mixed 1481 1489 := mixed_join (b:=1484) h42_45 h45_48
private theorem h36_48 : Mixed 1453 1489 := mixed_join (b:=1481) h36_42 h42_48
private theorem h24_48 : Mixed 1427 1489 := mixed_join (b:=1453) h24_36 h36_48
private theorem h0_48 : Mixed 1319 1489 := mixed_join (b:=1427) h0_24 h24_48
private theorem h48_49 : Mixed 1489 1490 := r1489
private theorem h49_50 : Mixed 1490 1493 := g1489
private theorem h50_51 : Mixed 1493 1494 := r1493
private theorem h49_51 : Mixed 1490 1494 := mixed_join (b:=1493) h49_50 h50_51
private theorem h48_51 : Mixed 1489 1494 := mixed_join (b:=1490) h48_49 h49_51
private theorem h51_52 : Mixed 1494 1499 := g1493
private theorem h52_53 : Mixed 1499 1500 := r1499
private theorem h53_54 : Mixed 1500 1511 := g1499
private theorem h52_54 : Mixed 1499 1511 := mixed_join (b:=1500) h52_53 h53_54
private theorem h51_54 : Mixed 1494 1511 := mixed_join (b:=1499) h51_52 h52_54
private theorem h48_54 : Mixed 1489 1511 := mixed_join (b:=1494) h48_51 h51_54
private theorem h54_55 : Mixed 1511 1512 := r1511
private theorem h55_56 : Mixed 1512 1523 := g1511
private theorem h56_57 : Mixed 1523 1524 := r1523
private theorem h55_57 : Mixed 1512 1524 := mixed_join (b:=1523) h55_56 h56_57
private theorem h54_57 : Mixed 1511 1524 := mixed_join (b:=1512) h54_55 h55_57
private theorem h57_58 : Mixed 1524 1531 := g1523
private theorem h58_59 : Mixed 1531 1532 := r1531
private theorem h59_60 : Mixed 1532 1543 := g1531
private theorem h58_60 : Mixed 1531 1543 := mixed_join (b:=1532) h58_59 h59_60
private theorem h57_60 : Mixed 1524 1543 := mixed_join (b:=1531) h57_58 h58_60
private theorem h54_60 : Mixed 1511 1543 := mixed_join (b:=1524) h54_57 h57_60
private theorem h48_60 : Mixed 1489 1543 := mixed_join (b:=1511) h48_54 h54_60
private theorem h60_61 : Mixed 1543 1544 := r1543
private theorem h61_62 : Mixed 1544 1549 := g1543
private theorem h62_63 : Mixed 1549 1550 := r1549
private theorem h61_63 : Mixed 1544 1550 := mixed_join (b:=1549) h61_62 h62_63
private theorem h60_63 : Mixed 1543 1550 := mixed_join (b:=1544) h60_61 h61_63
private theorem h63_64 : Mixed 1550 1553 := g1549
private theorem h64_65 : Mixed 1553 1554 := r1553
private theorem h65_66 : Mixed 1554 1559 := g1553
private theorem h64_66 : Mixed 1553 1559 := mixed_join (b:=1554) h64_65 h65_66
private theorem h63_66 : Mixed 1550 1559 := mixed_join (b:=1553) h63_64 h64_66
private theorem h60_66 : Mixed 1543 1559 := mixed_join (b:=1550) h60_63 h63_66
private theorem h66_67 : Mixed 1559 1560 := r1559
private theorem h67_68 : Mixed 1560 1567 := g1559
private theorem h68_69 : Mixed 1567 1568 := r1567
private theorem h67_69 : Mixed 1560 1568 := mixed_join (b:=1567) h67_68 h68_69
private theorem h66_69 : Mixed 1559 1568 := mixed_join (b:=1560) h66_67 h67_69
private theorem h69_70 : Mixed 1568 1571 := g1567
private theorem h70_71 : Mixed 1571 1572 := r1571
private theorem h71_72 : Mixed 1572 1579 := g1571
private theorem h70_72 : Mixed 1571 1579 := mixed_join (b:=1572) h70_71 h71_72
private theorem h69_72 : Mixed 1568 1579 := mixed_join (b:=1571) h69_70 h70_72
private theorem h66_72 : Mixed 1559 1579 := mixed_join (b:=1568) h66_69 h69_72
private theorem h60_72 : Mixed 1543 1579 := mixed_join (b:=1559) h60_66 h66_72
private theorem h48_72 : Mixed 1489 1579 := mixed_join (b:=1543) h48_60 h60_72
private theorem h72_73 : Mixed 1579 1580 := r1579
private theorem h73_74 : Mixed 1580 1583 := g1579
private theorem h74_75 : Mixed 1583 1584 := r1583
private theorem h73_75 : Mixed 1580 1584 := mixed_join (b:=1583) h73_74 h74_75
private theorem h72_75 : Mixed 1579 1584 := mixed_join (b:=1580) h72_73 h73_75
private theorem h75_76 : Mixed 1584 1597 := g1583
private theorem h76_77 : Mixed 1597 1598 := r1597
private theorem h77_78 : Mixed 1598 1601 := g1597
private theorem h76_78 : Mixed 1597 1601 := mixed_join (b:=1598) h76_77 h77_78
private theorem h75_78 : Mixed 1584 1601 := mixed_join (b:=1597) h75_76 h76_78
private theorem h72_78 : Mixed 1579 1601 := mixed_join (b:=1584) h72_75 h75_78
private theorem h78_79 : Mixed 1601 1602 := r1601
private theorem h79_80 : Mixed 1602 1607 := g1601
private theorem h80_81 : Mixed 1607 1608 := r1607
private theorem h79_81 : Mixed 1602 1608 := mixed_join (b:=1607) h79_80 h80_81
private theorem h78_81 : Mixed 1601 1608 := mixed_join (b:=1602) h78_79 h79_81
private theorem h81_82 : Mixed 1608 1609 := g1607
private theorem h82_83 : Mixed 1609 1610 := r1609
private theorem h83_84 : Mixed 1610 1613 := g1609
private theorem h82_84 : Mixed 1609 1613 := mixed_join (b:=1610) h82_83 h83_84
private theorem h81_84 : Mixed 1608 1613 := mixed_join (b:=1609) h81_82 h82_84
private theorem h78_84 : Mixed 1601 1613 := mixed_join (b:=1608) h78_81 h81_84
private theorem h72_84 : Mixed 1579 1613 := mixed_join (b:=1601) h72_78 h78_84
private theorem h84_85 : Mixed 1613 1614 := r1613
private theorem h85_86 : Mixed 1614 1619 := g1613
private theorem h86_87 : Mixed 1619 1620 := r1619
private theorem h85_87 : Mixed 1614 1620 := mixed_join (b:=1619) h85_86 h86_87
private theorem h84_87 : Mixed 1613 1620 := mixed_join (b:=1614) h84_85 h85_87
private theorem h87_88 : Mixed 1620 1621 := g1619
private theorem h88_89 : Mixed 1621 1622 := r1621
private theorem h89_90 : Mixed 1622 1627 := g1621
private theorem h88_90 : Mixed 1621 1627 := mixed_join (b:=1622) h88_89 h89_90
private theorem h87_90 : Mixed 1620 1627 := mixed_join (b:=1621) h87_88 h88_90
private theorem h84_90 : Mixed 1613 1627 := mixed_join (b:=1620) h84_87 h87_90
private theorem h90_91 : Mixed 1627 1628 := r1627
private theorem h91_92 : Mixed 1628 1637 := g1627
private theorem h92_93 : Mixed 1637 1638 := r1637
private theorem h91_93 : Mixed 1628 1638 := mixed_join (b:=1637) h91_92 h92_93
private theorem h90_93 : Mixed 1627 1638 := mixed_join (b:=1628) h90_91 h91_93
private theorem h93_94 : Mixed 1638 1657 := g1637
private theorem h94_95 : Mixed 1657 1658 := r1657
private theorem h95_96 : Mixed 1658 1663 := g1657
private theorem h94_96 : Mixed 1657 1663 := mixed_join (b:=1658) h94_95 h95_96
private theorem h93_96 : Mixed 1638 1663 := mixed_join (b:=1657) h93_94 h94_96
private theorem h90_96 : Mixed 1627 1663 := mixed_join (b:=1638) h90_93 h93_96
private theorem h84_96 : Mixed 1613 1663 := mixed_join (b:=1627) h84_90 h90_96
private theorem h72_96 : Mixed 1579 1663 := mixed_join (b:=1613) h72_84 h84_96
private theorem h48_96 : Mixed 1489 1663 := mixed_join (b:=1579) h48_72 h72_96
private theorem h0_96 : Mixed 1319 1663 := mixed_join (b:=1489) h0_48 h48_96
public theorem rows : Mixed 1319 1663 := h0_96
end ButheNumeric.Rect.RectGroup005
