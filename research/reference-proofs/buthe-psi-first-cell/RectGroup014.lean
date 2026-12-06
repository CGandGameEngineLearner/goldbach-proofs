module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup014
private theorem s4673x0_1 : Sum (candidate 4673) 1 192 (-2219) := checked (by decide +kernel)
private theorem s4673x1_2 : Sum (candidate 4673) 193 192 815 := checked (by decide +kernel)
private theorem s4673x0_2 : Sum (candidate 4673) 1 384 (-1404) := join (a:=1) (n:=192) (m:=192) (z:=(-2219)) (w:=815) s4673x0_1 s4673x1_2
private theorem s4673x2_3 : Sum (candidate 4673) 385 192 5116 := checked (by decide +kernel)
private theorem s4673x3_4 : Sum (candidate 4673) 577 33 (-5548) := checked (by decide +kernel)
private theorem s4673x2_4 : Sum (candidate 4673) 385 225 (-432) := join (a:=385) (n:=192) (m:=33) (z:=5116) (w:=(-5548)) s4673x2_3 s4673x3_4
private theorem s4673x0_4 : Sum (candidate 4673) 1 609 (-1836) := join (a:=1) (n:=384) (m:=225) (z:=(-1404)) (w:=(-432)) s4673x0_2 s4673x2_4
private theorem p4673x0_1 : Sum (page 4673) 0 32 197124 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4673x1_2 : Sum (page 4673) 32 32 (-158837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4673x0_2 : Sum (page 4673) 0 64 38287 := join (a:=0) (n:=32) (m:=32) (z:=197124) (w:=(-158837)) p4673x0_1 p4673x1_2
private theorem p4673x2_3 : Sum (page 4673) 64 32 (-202944) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4673x3_4 : Sum (page 4673) 96 32 143911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4673x4_5 : Sum (page 4673) 128 32 21468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4673x3_5 : Sum (page 4673) 96 64 165379 := join (a:=96) (n:=32) (m:=32) (z:=143911) (w:=21468) p4673x3_4 p4673x4_5
private theorem p4673x2_5 : Sum (page 4673) 64 96 (-37565) := join (a:=64) (n:=32) (m:=64) (z:=(-202944)) (w:=165379) p4673x2_3 p4673x3_5
private theorem p4673x0_5 : Sum (page 4673) 0 160 722 := join (a:=0) (n:=64) (m:=96) (z:=38287) (w:=(-37565)) p4673x0_2 p4673x2_5
private theorem p4673x5_6 : Sum (page 4673) 160 32 6878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4673x6_7 : Sum (page 4673) 192 32 (-93785) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4673x7_8 : Sum (page 4673) 224 32 103434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4673x6_8 : Sum (page 4673) 192 64 9649 := join (a:=192) (n:=32) (m:=32) (z:=(-93785)) (w:=103434) p4673x6_7 p4673x7_8
private theorem p4673x5_8 : Sum (page 4673) 160 96 16527 := join (a:=160) (n:=32) (m:=64) (z:=6878) (w:=9649) p4673x5_6 p4673x6_8
private theorem p4673x8_9 : Sum (page 4673) 256 32 83956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4673x9_10 : Sum (page 4673) 288 32 (-149031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4673x10_11 : Sum (page 4673) 320 23 (-92843) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4673x9_11 : Sum (page 4673) 288 55 (-241874) := join (a:=288) (n:=32) (m:=23) (z:=(-149031)) (w:=(-92843)) p4673x9_10 p4673x10_11
private theorem p4673x8_11 : Sum (page 4673) 256 87 (-157918) := join (a:=256) (n:=32) (m:=55) (z:=83956) (w:=(-241874)) p4673x8_9 p4673x9_11
private theorem p4673x5_11 : Sum (page 4673) 160 183 (-141391) := join (a:=160) (n:=96) (m:=87) (z:=16527) (w:=(-157918)) p4673x5_8 p4673x8_11
private theorem p4673x0_11 : Sum (page 4673) 0 343 (-140669) := join (a:=0) (n:=160) (m:=183) (z:=722) (w:=(-141391)) p4673x0_5 p4673x5_11
private theorem r4673 : Mixed 4673 4674 := rect_one (certify (K:=609) (blocks:=343) (s:=(-1836)) (t:=(-140669)) (by decide +kernel) s4673x0_4 p4673x0_11 (by decide +kernel))
private theorem g4673 : Mixed 4674 4679 := from_sparse (skip_interval (n:=5) (w:=0x2018103202) (by decide +kernel))
private theorem s4679x0_1 : Sum (candidate 4679) 1 192 (-2256) := checked (by decide +kernel)
private theorem s4679x1_2 : Sum (candidate 4679) 193 192 820 := checked (by decide +kernel)
private theorem s4679x0_2 : Sum (candidate 4679) 1 384 (-1436) := join (a:=1) (n:=192) (m:=192) (z:=(-2256)) (w:=820) s4679x0_1 s4679x1_2
private theorem s4679x2_3 : Sum (candidate 4679) 385 192 4833 := checked (by decide +kernel)
private theorem s4679x3_4 : Sum (candidate 4679) 577 32 (-5383) := checked (by decide +kernel)
private theorem s4679x2_4 : Sum (candidate 4679) 385 224 (-550) := join (a:=385) (n:=192) (m:=32) (z:=4833) (w:=(-5383)) s4679x2_3 s4679x3_4
private theorem s4679x0_4 : Sum (candidate 4679) 1 608 (-1986) := join (a:=1) (n:=384) (m:=224) (z:=(-1436)) (w:=(-550)) s4679x0_2 s4679x2_4
private theorem p4679x0_1 : Sum (page 4679) 0 32 196892 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4679x1_2 : Sum (page 4679) 32 32 (-158663) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4679x0_2 : Sum (page 4679) 0 64 38229 := join (a:=0) (n:=32) (m:=32) (z:=196892) (w:=(-158663)) p4679x0_1 p4679x1_2
private theorem p4679x2_3 : Sum (page 4679) 64 32 (-202723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4679x3_4 : Sum (page 4679) 96 32 143813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4679x4_5 : Sum (page 4679) 128 32 21362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4679x3_5 : Sum (page 4679) 96 64 165175 := join (a:=96) (n:=32) (m:=32) (z:=143813) (w:=21362) p4679x3_4 p4679x4_5
private theorem p4679x2_5 : Sum (page 4679) 64 96 (-37548) := join (a:=64) (n:=32) (m:=64) (z:=(-202723)) (w:=165175) p4679x2_3 p4679x3_5
private theorem p4679x0_5 : Sum (page 4679) 0 160 681 := join (a:=0) (n:=64) (m:=96) (z:=38229) (w:=(-37548)) p4679x0_2 p4679x2_5
private theorem p4679x5_6 : Sum (page 4679) 160 32 6942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4679x6_7 : Sum (page 4679) 192 32 (-93589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4679x7_8 : Sum (page 4679) 224 32 103332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4679x6_8 : Sum (page 4679) 192 64 9743 := join (a:=192) (n:=32) (m:=32) (z:=(-93589)) (w:=103332) p4679x6_7 p4679x7_8
private theorem p4679x5_8 : Sum (page 4679) 160 96 16685 := join (a:=160) (n:=32) (m:=64) (z:=6942) (w:=9743) p4679x5_6 p4679x6_8
private theorem p4679x8_9 : Sum (page 4679) 256 32 83868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4679x9_10 : Sum (page 4679) 288 32 (-148825) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4679x10_11 : Sum (page 4679) 320 23 (-92694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4679x9_11 : Sum (page 4679) 288 55 (-241519) := join (a:=288) (n:=32) (m:=23) (z:=(-148825)) (w:=(-92694)) p4679x9_10 p4679x10_11
private theorem p4679x8_11 : Sum (page 4679) 256 87 (-157651) := join (a:=256) (n:=32) (m:=55) (z:=83868) (w:=(-241519)) p4679x8_9 p4679x9_11
private theorem p4679x5_11 : Sum (page 4679) 160 183 (-140966) := join (a:=160) (n:=96) (m:=87) (z:=16685) (w:=(-157651)) p4679x5_8 p4679x8_11
private theorem p4679x0_11 : Sum (page 4679) 0 343 (-140285) := join (a:=0) (n:=160) (m:=183) (z:=681) (w:=(-140966)) p4679x0_5 p4679x5_11
private theorem r4679 : Mixed 4679 4680 := rect_one (certify (K:=608) (blocks:=343) (s:=(-1986)) (t:=(-140285)) (by decide +kernel) s4679x0_4 p4679x0_11 (by decide +kernel))
private theorem g4679 : Mixed 4680 4691 := from_sparse (skip_interval (n:=11) (w:=0x81210158080a04018083e08) (by decide +kernel))
private theorem s4691x0_1 : Sum (candidate 4691) 1 192 (-2284) := checked (by decide +kernel)
private theorem s4691x1_2 : Sum (candidate 4691) 193 192 1022 := checked (by decide +kernel)
private theorem s4691x0_2 : Sum (candidate 4691) 1 384 (-1262) := join (a:=1) (n:=192) (m:=192) (z:=(-2284)) (w:=1022) s4691x0_1 s4691x1_2
private theorem s4691x2_3 : Sum (candidate 4691) 385 192 4762 := checked (by decide +kernel)
private theorem s4691x3_4 : Sum (candidate 4691) 577 30 (-5194) := checked (by decide +kernel)
private theorem s4691x2_4 : Sum (candidate 4691) 385 222 (-432) := join (a:=385) (n:=192) (m:=30) (z:=4762) (w:=(-5194)) s4691x2_3 s4691x3_4
private theorem s4691x0_4 : Sum (candidate 4691) 1 606 (-1694) := join (a:=1) (n:=384) (m:=222) (z:=(-1262)) (w:=(-432)) s4691x0_2 s4691x2_4
private theorem p4691x0_1 : Sum (page 4691) 0 32 196348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4691x1_2 : Sum (page 4691) 32 32 (-158298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4691x0_2 : Sum (page 4691) 0 64 38050 := join (a:=0) (n:=32) (m:=32) (z:=196348) (w:=(-158298)) p4691x0_1 p4691x1_2
private theorem p4691x2_3 : Sum (page 4691) 64 32 (-202273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4691x3_4 : Sum (page 4691) 96 32 143425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4691x4_5 : Sum (page 4691) 128 32 21323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4691x3_5 : Sum (page 4691) 96 64 164748 := join (a:=96) (n:=32) (m:=32) (z:=143425) (w:=21323) p4691x3_4 p4691x4_5
private theorem p4691x2_5 : Sum (page 4691) 64 96 (-37525) := join (a:=64) (n:=32) (m:=64) (z:=(-202273)) (w:=164748) p4691x2_3 p4691x3_5
private theorem p4691x0_5 : Sum (page 4691) 0 160 525 := join (a:=0) (n:=64) (m:=96) (z:=38050) (w:=(-37525)) p4691x0_2 p4691x2_5
private theorem p4691x5_6 : Sum (page 4691) 160 32 7000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4691x6_7 : Sum (page 4691) 192 32 (-93405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4691x7_8 : Sum (page 4691) 224 32 103120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4691x6_8 : Sum (page 4691) 192 64 9715 := join (a:=192) (n:=32) (m:=32) (z:=(-93405)) (w:=103120) p4691x6_7 p4691x7_8
private theorem p4691x5_8 : Sum (page 4691) 160 96 16715 := join (a:=160) (n:=32) (m:=64) (z:=7000) (w:=9715) p4691x5_6 p4691x6_8
private theorem p4691x8_9 : Sum (page 4691) 256 32 83611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4691x9_10 : Sum (page 4691) 288 32 (-148400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4691x10_11 : Sum (page 4691) 320 23 (-92560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4691x9_11 : Sum (page 4691) 288 55 (-240960) := join (a:=288) (n:=32) (m:=23) (z:=(-148400)) (w:=(-92560)) p4691x9_10 p4691x10_11
private theorem p4691x8_11 : Sum (page 4691) 256 87 (-157349) := join (a:=256) (n:=32) (m:=55) (z:=83611) (w:=(-240960)) p4691x8_9 p4691x9_11
private theorem p4691x5_11 : Sum (page 4691) 160 183 (-140634) := join (a:=160) (n:=96) (m:=87) (z:=16715) (w:=(-157349)) p4691x5_8 p4691x8_11
private theorem p4691x0_11 : Sum (page 4691) 0 343 (-140109) := join (a:=0) (n:=160) (m:=183) (z:=525) (w:=(-140634)) p4691x0_5 p4691x5_11
private theorem r4691 : Mixed 4691 4692 := rect_one (certify (K:=606) (blocks:=343) (s:=(-1694)) (t:=(-140109)) (by decide +kernel) s4691x0_4 p4691x0_11 (by decide +kernel))
private theorem g4691 : Mixed 4692 4703 := from_sparse (skip_interval (n:=11) (w:=0x80604128080e08018081a04) (by decide +kernel))
private theorem s4703x0_1 : Sum (candidate 4703) 1 192 (-2370) := checked (by decide +kernel)
private theorem s4703x1_2 : Sum (candidate 4703) 193 192 990 := checked (by decide +kernel)
private theorem s4703x0_2 : Sum (candidate 4703) 1 384 (-1380) := join (a:=1) (n:=192) (m:=192) (z:=(-2370)) (w:=990) s4703x0_1 s4703x1_2
private theorem s4703x2_3 : Sum (candidate 4703) 385 192 4701 := checked (by decide +kernel)
private theorem s4703x3_4 : Sum (candidate 4703) 577 31 (-5602) := checked (by decide +kernel)
private theorem s4703x2_4 : Sum (candidate 4703) 385 223 (-901) := join (a:=385) (n:=192) (m:=31) (z:=4701) (w:=(-5602)) s4703x2_3 s4703x3_4
private theorem s4703x0_4 : Sum (candidate 4703) 1 607 (-2281) := join (a:=1) (n:=384) (m:=223) (z:=(-1380)) (w:=(-901)) s4703x0_2 s4703x2_4
private theorem p4703x0_1 : Sum (page 4703) 0 32 195855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4703x1_2 : Sum (page 4703) 32 32 (-157824) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4703x0_2 : Sum (page 4703) 0 64 38031 := join (a:=0) (n:=32) (m:=32) (z:=195855) (w:=(-157824)) p4703x0_1 p4703x1_2
private theorem p4703x2_3 : Sum (page 4703) 64 32 (-201603) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4703x3_4 : Sum (page 4703) 96 32 143038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4703x4_5 : Sum (page 4703) 128 32 21245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4703x3_5 : Sum (page 4703) 96 64 164283 := join (a:=96) (n:=32) (m:=32) (z:=143038) (w:=21245) p4703x3_4 p4703x4_5
private theorem p4703x2_5 : Sum (page 4703) 64 96 (-37320) := join (a:=64) (n:=32) (m:=64) (z:=(-201603)) (w:=164283) p4703x2_3 p4703x3_5
private theorem p4703x0_5 : Sum (page 4703) 0 160 711 := join (a:=0) (n:=64) (m:=96) (z:=38031) (w:=(-37320)) p4703x0_2 p4703x2_5
private theorem p4703x5_6 : Sum (page 4703) 160 32 6915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4703x6_7 : Sum (page 4703) 192 32 (-93203) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4703x7_8 : Sum (page 4703) 224 32 102855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4703x6_8 : Sum (page 4703) 192 64 9652 := join (a:=192) (n:=32) (m:=32) (z:=(-93203)) (w:=102855) p4703x6_7 p4703x7_8
private theorem p4703x5_8 : Sum (page 4703) 160 96 16567 := join (a:=160) (n:=32) (m:=64) (z:=6915) (w:=9652) p4703x5_6 p4703x6_8
private theorem p4703x8_9 : Sum (page 4703) 256 32 83377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4703x9_10 : Sum (page 4703) 288 32 (-148135) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4703x10_11 : Sum (page 4703) 320 22 (-81350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4703x9_11 : Sum (page 4703) 288 54 (-229485) := join (a:=288) (n:=32) (m:=22) (z:=(-148135)) (w:=(-81350)) p4703x9_10 p4703x10_11
private theorem p4703x8_11 : Sum (page 4703) 256 86 (-146108) := join (a:=256) (n:=32) (m:=54) (z:=83377) (w:=(-229485)) p4703x8_9 p4703x9_11
private theorem p4703x5_11 : Sum (page 4703) 160 182 (-129541) := join (a:=160) (n:=96) (m:=86) (z:=16567) (w:=(-146108)) p4703x5_8 p4703x8_11
private theorem p4703x0_11 : Sum (page 4703) 0 342 (-128830) := join (a:=0) (n:=160) (m:=182) (z:=711) (w:=(-129541)) p4703x0_5 p4703x5_11
private theorem r4703 : Mixed 4703 4704 := rect_one (certify (K:=607) (blocks:=342) (s:=(-2281)) (t:=(-128830)) (by decide +kernel) s4703x0_4 p4703x0_11 (by decide +kernel))
private theorem g4703 : Mixed 4704 4721 := from_sparse (skip_interval (n:=17) (w:=0x10018086a04028080608038082204048080a20) (by decide +kernel))
private theorem s4721x0_1 : Sum (candidate 4721) 1 192 (-2033) := checked (by decide +kernel)
private theorem s4721x1_2 : Sum (candidate 4721) 193 192 865 := checked (by decide +kernel)
private theorem s4721x0_2 : Sum (candidate 4721) 1 384 (-1168) := join (a:=1) (n:=192) (m:=192) (z:=(-2033)) (w:=865) s4721x0_1 s4721x1_2
private theorem s4721x2_3 : Sum (candidate 4721) 385 192 4345 := checked (by decide +kernel)
private theorem s4721x3_4 : Sum (candidate 4721) 577 28 (-5190) := checked (by decide +kernel)
private theorem s4721x2_4 : Sum (candidate 4721) 385 220 (-845) := join (a:=385) (n:=192) (m:=28) (z:=4345) (w:=(-5190)) s4721x2_3 s4721x3_4
private theorem s4721x0_4 : Sum (candidate 4721) 1 604 (-2013) := join (a:=1) (n:=384) (m:=220) (z:=(-1168)) (w:=(-845)) s4721x0_2 s4721x2_4
private theorem p4721x0_1 : Sum (page 4721) 0 32 195148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4721x1_2 : Sum (page 4721) 32 32 (-157314) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4721x0_2 : Sum (page 4721) 0 64 37834 := join (a:=0) (n:=32) (m:=32) (z:=195148) (w:=(-157314)) p4721x0_1 p4721x1_2
private theorem p4721x2_3 : Sum (page 4721) 64 32 (-200918) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4721x3_4 : Sum (page 4721) 96 32 142439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4721x4_5 : Sum (page 4721) 128 32 21213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4721x3_5 : Sum (page 4721) 96 64 163652 := join (a:=96) (n:=32) (m:=32) (z:=142439) (w:=21213) p4721x3_4 p4721x4_5
private theorem p4721x2_5 : Sum (page 4721) 64 96 (-37266) := join (a:=64) (n:=32) (m:=64) (z:=(-200918)) (w:=163652) p4721x2_3 p4721x3_5
private theorem p4721x0_5 : Sum (page 4721) 0 160 568 := join (a:=0) (n:=64) (m:=96) (z:=37834) (w:=(-37266)) p4721x0_2 p4721x2_5
private theorem p4721x5_6 : Sum (page 4721) 160 32 6862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4721x6_7 : Sum (page 4721) 192 32 (-92806) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4721x7_8 : Sum (page 4721) 224 32 102390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4721x6_8 : Sum (page 4721) 192 64 9584 := join (a:=192) (n:=32) (m:=32) (z:=(-92806)) (w:=102390) p4721x6_7 p4721x7_8
private theorem p4721x5_8 : Sum (page 4721) 160 96 16446 := join (a:=160) (n:=32) (m:=64) (z:=6862) (w:=9584) p4721x5_6 p4721x6_8
private theorem p4721x8_9 : Sum (page 4721) 256 32 83149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4721x9_10 : Sum (page 4721) 288 32 (-147531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4721x10_11 : Sum (page 4721) 320 22 (-81082) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4721x9_11 : Sum (page 4721) 288 54 (-228613) := join (a:=288) (n:=32) (m:=22) (z:=(-147531)) (w:=(-81082)) p4721x9_10 p4721x10_11
private theorem p4721x8_11 : Sum (page 4721) 256 86 (-145464) := join (a:=256) (n:=32) (m:=54) (z:=83149) (w:=(-228613)) p4721x8_9 p4721x9_11
private theorem p4721x5_11 : Sum (page 4721) 160 182 (-129018) := join (a:=160) (n:=96) (m:=86) (z:=16446) (w:=(-145464)) p4721x5_8 p4721x8_11
private theorem p4721x0_11 : Sum (page 4721) 0 342 (-128450) := join (a:=0) (n:=160) (m:=182) (z:=568) (w:=(-129018)) p4721x0_5 p4721x5_11
private theorem r4721 : Mixed 4721 4722 := rect_one (certify (K:=604) (blocks:=342) (s:=(-2013)) (t:=(-128450)) (by decide +kernel) s4721x0_4 p4721x0_11 (by decide +kernel))
private theorem g4721 : Mixed 4722 4723 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s4723x0_1 : Sum (candidate 4723) 1 192 (-2139) := checked (by decide +kernel)
private theorem s4723x1_2 : Sum (candidate 4723) 193 192 785 := checked (by decide +kernel)
private theorem s4723x0_2 : Sum (candidate 4723) 1 384 (-1354) := join (a:=1) (n:=192) (m:=192) (z:=(-2139)) (w:=785) s4723x0_1 s4723x1_2
private theorem s4723x2_3 : Sum (candidate 4723) 385 192 4311 := checked (by decide +kernel)
private theorem s4723x3_4 : Sum (candidate 4723) 577 28 (-5207) := checked (by decide +kernel)
private theorem s4723x2_4 : Sum (candidate 4723) 385 220 (-896) := join (a:=385) (n:=192) (m:=28) (z:=4311) (w:=(-5207)) s4723x2_3 s4723x3_4
private theorem s4723x0_4 : Sum (candidate 4723) 1 604 (-2250) := join (a:=1) (n:=384) (m:=220) (z:=(-1354)) (w:=(-896)) s4723x0_2 s4723x2_4
private theorem p4723x0_1 : Sum (page 4723) 0 32 195033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4723x1_2 : Sum (page 4723) 32 32 (-157166) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4723x0_2 : Sum (page 4723) 0 64 37867 := join (a:=0) (n:=32) (m:=32) (z:=195033) (w:=(-157166)) p4723x0_1 p4723x1_2
private theorem p4723x2_3 : Sum (page 4723) 64 32 (-200852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4723x3_4 : Sum (page 4723) 96 32 142466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4723x4_5 : Sum (page 4723) 128 32 21156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4723x3_5 : Sum (page 4723) 96 64 163622 := join (a:=96) (n:=32) (m:=32) (z:=142466) (w:=21156) p4723x3_4 p4723x4_5
private theorem p4723x2_5 : Sum (page 4723) 64 96 (-37230) := join (a:=64) (n:=32) (m:=64) (z:=(-200852)) (w:=163622) p4723x2_3 p4723x3_5
private theorem p4723x0_5 : Sum (page 4723) 0 160 637 := join (a:=0) (n:=64) (m:=96) (z:=37867) (w:=(-37230)) p4723x0_2 p4723x2_5
private theorem p4723x5_6 : Sum (page 4723) 160 32 6881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4723x6_7 : Sum (page 4723) 192 32 (-92787) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4723x7_8 : Sum (page 4723) 224 32 102423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4723x6_8 : Sum (page 4723) 192 64 9636 := join (a:=192) (n:=32) (m:=32) (z:=(-92787)) (w:=102423) p4723x6_7 p4723x7_8
private theorem p4723x5_8 : Sum (page 4723) 160 96 16517 := join (a:=160) (n:=32) (m:=64) (z:=6881) (w:=9636) p4723x5_6 p4723x6_8
private theorem p4723x8_9 : Sum (page 4723) 256 32 83081 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4723x9_10 : Sum (page 4723) 288 32 (-147455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4723x10_11 : Sum (page 4723) 320 22 (-80993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4723x9_11 : Sum (page 4723) 288 54 (-228448) := join (a:=288) (n:=32) (m:=22) (z:=(-147455)) (w:=(-80993)) p4723x9_10 p4723x10_11
private theorem p4723x8_11 : Sum (page 4723) 256 86 (-145367) := join (a:=256) (n:=32) (m:=54) (z:=83081) (w:=(-228448)) p4723x8_9 p4723x9_11
private theorem p4723x5_11 : Sum (page 4723) 160 182 (-128850) := join (a:=160) (n:=96) (m:=86) (z:=16517) (w:=(-145367)) p4723x5_8 p4723x8_11
private theorem p4723x0_11 : Sum (page 4723) 0 342 (-128213) := join (a:=0) (n:=160) (m:=182) (z:=637) (w:=(-128850)) p4723x0_5 p4723x5_11
private theorem r4723 : Mixed 4723 4724 := rect_one (certify (K:=604) (blocks:=342) (s:=(-2250)) (t:=(-128213)) (by decide +kernel) s4723x0_4 p4723x0_11 (by decide +kernel))
private theorem g4723 : Mixed 4724 4729 := from_sparse (skip_interval (n:=5) (w:=0x80e8083604) (by decide +kernel))
private theorem s4729x0_1 : Sum (candidate 4729) 1 192 (-2066) := checked (by decide +kernel)
private theorem s4729x1_2 : Sum (candidate 4729) 193 192 964 := checked (by decide +kernel)
private theorem s4729x0_2 : Sum (candidate 4729) 1 384 (-1102) := join (a:=1) (n:=192) (m:=192) (z:=(-2066)) (w:=964) s4729x0_1 s4729x1_2
private theorem s4729x2_3 : Sum (candidate 4729) 385 192 4013 := checked (by decide +kernel)
private theorem s4729x3_4 : Sum (candidate 4729) 577 29 (-5496) := checked (by decide +kernel)
private theorem s4729x2_4 : Sum (candidate 4729) 385 221 (-1483) := join (a:=385) (n:=192) (m:=29) (z:=4013) (w:=(-5496)) s4729x2_3 s4729x3_4
private theorem s4729x0_4 : Sum (candidate 4729) 1 605 (-2585) := join (a:=1) (n:=384) (m:=221) (z:=(-1102)) (w:=(-1483)) s4729x0_2 s4729x2_4
private theorem p4729x0_1 : Sum (page 4729) 0 32 194847 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4729x1_2 : Sum (page 4729) 32 32 (-156991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4729x0_2 : Sum (page 4729) 0 64 37856 := join (a:=0) (n:=32) (m:=32) (z:=194847) (w:=(-156991)) p4729x0_1 p4729x1_2
private theorem p4729x2_3 : Sum (page 4729) 64 32 (-200596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4729x3_4 : Sum (page 4729) 96 32 142184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4729x4_5 : Sum (page 4729) 128 32 21130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4729x3_5 : Sum (page 4729) 96 64 163314 := join (a:=96) (n:=32) (m:=32) (z:=142184) (w:=21130) p4729x3_4 p4729x4_5
private theorem p4729x2_5 : Sum (page 4729) 64 96 (-37282) := join (a:=64) (n:=32) (m:=64) (z:=(-200596)) (w:=163314) p4729x2_3 p4729x3_5
private theorem p4729x0_5 : Sum (page 4729) 0 160 574 := join (a:=0) (n:=64) (m:=96) (z:=37856) (w:=(-37282)) p4729x0_2 p4729x2_5
private theorem p4729x5_6 : Sum (page 4729) 160 32 6876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4729x6_7 : Sum (page 4729) 192 32 (-92619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4729x7_8 : Sum (page 4729) 224 32 102287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4729x6_8 : Sum (page 4729) 192 64 9668 := join (a:=192) (n:=32) (m:=32) (z:=(-92619)) (w:=102287) p4729x6_7 p4729x7_8
private theorem p4729x5_8 : Sum (page 4729) 160 96 16544 := join (a:=160) (n:=32) (m:=64) (z:=6876) (w:=9668) p4729x5_6 p4729x6_8
private theorem p4729x8_9 : Sum (page 4729) 256 32 82979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4729x9_10 : Sum (page 4729) 288 32 (-147248) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4729x10_11 : Sum (page 4729) 320 21 (-69448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4729x9_11 : Sum (page 4729) 288 53 (-216696) := join (a:=288) (n:=32) (m:=21) (z:=(-147248)) (w:=(-69448)) p4729x9_10 p4729x10_11
private theorem p4729x8_11 : Sum (page 4729) 256 85 (-133717) := join (a:=256) (n:=32) (m:=53) (z:=82979) (w:=(-216696)) p4729x8_9 p4729x9_11
private theorem p4729x5_11 : Sum (page 4729) 160 181 (-117173) := join (a:=160) (n:=96) (m:=85) (z:=16544) (w:=(-133717)) p4729x5_8 p4729x8_11
private theorem p4729x0_11 : Sum (page 4729) 0 341 (-116599) := join (a:=0) (n:=160) (m:=181) (z:=574) (w:=(-117173)) p4729x0_5 p4729x5_11
private theorem r4729 : Mixed 4729 4730 := rect_one (certify (K:=605) (blocks:=341) (s:=(-2585)) (t:=(-116599)) (by decide +kernel) s4729x0_4 p4729x0_11 (by decide +kernel))
private theorem g4729 : Mixed 4730 4733 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s4733x0_1 : Sum (candidate 4733) 1 192 (-2115) := checked (by decide +kernel)
private theorem s4733x1_2 : Sum (candidate 4733) 193 192 673 := checked (by decide +kernel)
private theorem s4733x0_2 : Sum (candidate 4733) 1 384 (-1442) := join (a:=1) (n:=192) (m:=192) (z:=(-2115)) (w:=673) s4733x0_1 s4733x1_2
private theorem s4733x2_3 : Sum (candidate 4733) 385 192 4162 := checked (by decide +kernel)
private theorem s4733x3_4 : Sum (candidate 4733) 577 29 (-5474) := checked (by decide +kernel)
private theorem s4733x2_4 : Sum (candidate 4733) 385 221 (-1312) := join (a:=385) (n:=192) (m:=29) (z:=4162) (w:=(-5474)) s4733x2_3 s4733x3_4
private theorem s4733x0_4 : Sum (candidate 4733) 1 605 (-2754) := join (a:=1) (n:=384) (m:=221) (z:=(-1442)) (w:=(-1312)) s4733x0_2 s4733x2_4
private theorem p4733x0_1 : Sum (page 4733) 0 32 194640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4733x1_2 : Sum (page 4733) 32 32 (-156810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4733x0_2 : Sum (page 4733) 0 64 37830 := join (a:=0) (n:=32) (m:=32) (z:=194640) (w:=(-156810)) p4733x0_1 p4733x1_2
private theorem p4733x2_3 : Sum (page 4733) 64 32 (-200442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4733x3_4 : Sum (page 4733) 96 32 142155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4733x4_5 : Sum (page 4733) 128 32 21092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4733x3_5 : Sum (page 4733) 96 64 163247 := join (a:=96) (n:=32) (m:=32) (z:=142155) (w:=21092) p4733x3_4 p4733x4_5
private theorem p4733x2_5 : Sum (page 4733) 64 96 (-37195) := join (a:=64) (n:=32) (m:=64) (z:=(-200442)) (w:=163247) p4733x2_3 p4733x3_5
private theorem p4733x0_5 : Sum (page 4733) 0 160 635 := join (a:=0) (n:=64) (m:=96) (z:=37830) (w:=(-37195)) p4733x0_2 p4733x2_5
private theorem p4733x5_6 : Sum (page 4733) 160 32 6836 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4733x6_7 : Sum (page 4733) 192 32 (-92538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4733x7_8 : Sum (page 4733) 224 32 102137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4733x6_8 : Sum (page 4733) 192 64 9599 := join (a:=192) (n:=32) (m:=32) (z:=(-92538)) (w:=102137) p4733x6_7 p4733x7_8
private theorem p4733x5_8 : Sum (page 4733) 160 96 16435 := join (a:=160) (n:=32) (m:=64) (z:=6836) (w:=9599) p4733x5_6 p4733x6_8
private theorem p4733x8_9 : Sum (page 4733) 256 32 82930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4733x9_10 : Sum (page 4733) 288 32 (-147095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4733x10_11 : Sum (page 4733) 320 21 (-69335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4733x9_11 : Sum (page 4733) 288 53 (-216430) := join (a:=288) (n:=32) (m:=21) (z:=(-147095)) (w:=(-69335)) p4733x9_10 p4733x10_11
private theorem p4733x8_11 : Sum (page 4733) 256 85 (-133500) := join (a:=256) (n:=32) (m:=53) (z:=82930) (w:=(-216430)) p4733x8_9 p4733x9_11
private theorem p4733x5_11 : Sum (page 4733) 160 181 (-117065) := join (a:=160) (n:=96) (m:=85) (z:=16435) (w:=(-133500)) p4733x5_8 p4733x8_11
private theorem p4733x0_11 : Sum (page 4733) 0 341 (-116430) := join (a:=0) (n:=160) (m:=181) (z:=635) (w:=(-117065)) p4733x0_5 p4733x5_11
private theorem r4733 : Mixed 4733 4734 := rect_one (certify (K:=605) (blocks:=341) (s:=(-2754)) (t:=(-116430)) (by decide +kernel) s4733x0_4 p4733x0_11 (by decide +kernel))
private theorem g4733 : Mixed 4734 4751 := from_sparse (skip_interval (n:=17) (w:=0x2018105e02028201202058100e02018940a02) (by decide +kernel))
private theorem s4751x0_1 : Sum (candidate 4751) 1 192 (-1880) := checked (by decide +kernel)
private theorem s4751x1_2 : Sum (candidate 4751) 193 192 648 := checked (by decide +kernel)
private theorem s4751x0_2 : Sum (candidate 4751) 1 384 (-1232) := join (a:=1) (n:=192) (m:=192) (z:=(-1880)) (w:=648) s4751x0_1 s4751x1_2
private theorem s4751x2_3 : Sum (candidate 4751) 385 192 3792 := checked (by decide +kernel)
private theorem s4751x3_4 : Sum (candidate 4751) 577 26 (-5043) := checked (by decide +kernel)
private theorem s4751x2_4 : Sum (candidate 4751) 385 218 (-1251) := join (a:=385) (n:=192) (m:=26) (z:=3792) (w:=(-5043)) s4751x2_3 s4751x3_4
private theorem s4751x0_4 : Sum (candidate 4751) 1 602 (-2483) := join (a:=1) (n:=384) (m:=218) (z:=(-1232)) (w:=(-1251)) s4751x0_2 s4751x2_4
private theorem p4751x0_1 : Sum (page 4751) 0 32 193853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4751x1_2 : Sum (page 4751) 32 32 (-156263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4751x0_2 : Sum (page 4751) 0 64 37590 := join (a:=0) (n:=32) (m:=32) (z:=193853) (w:=(-156263)) p4751x0_1 p4751x1_2
private theorem p4751x2_3 : Sum (page 4751) 64 32 (-199584) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4751x3_4 : Sum (page 4751) 96 32 141579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4751x4_5 : Sum (page 4751) 128 32 20976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4751x3_5 : Sum (page 4751) 96 64 162555 := join (a:=96) (n:=32) (m:=32) (z:=141579) (w:=20976) p4751x3_4 p4751x4_5
private theorem p4751x2_5 : Sum (page 4751) 64 96 (-37029) := join (a:=64) (n:=32) (m:=64) (z:=(-199584)) (w:=162555) p4751x2_3 p4751x3_5
private theorem p4751x0_5 : Sum (page 4751) 0 160 561 := join (a:=0) (n:=64) (m:=96) (z:=37590) (w:=(-37029)) p4751x0_2 p4751x2_5
private theorem p4751x5_6 : Sum (page 4751) 160 32 6765 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4751x6_7 : Sum (page 4751) 192 32 (-92112) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4751x7_8 : Sum (page 4751) 224 32 101837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4751x6_8 : Sum (page 4751) 192 64 9725 := join (a:=192) (n:=32) (m:=32) (z:=(-92112)) (w:=101837) p4751x6_7 p4751x7_8
private theorem p4751x5_8 : Sum (page 4751) 160 96 16490 := join (a:=160) (n:=32) (m:=64) (z:=6765) (w:=9725) p4751x5_6 p4751x6_8
private theorem p4751x8_9 : Sum (page 4751) 256 32 82575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4751x9_10 : Sum (page 4751) 288 32 (-146575) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4751x10_11 : Sum (page 4751) 320 21 (-69161) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4751x9_11 : Sum (page 4751) 288 53 (-215736) := join (a:=288) (n:=32) (m:=21) (z:=(-146575)) (w:=(-69161)) p4751x9_10 p4751x10_11
private theorem p4751x8_11 : Sum (page 4751) 256 85 (-133161) := join (a:=256) (n:=32) (m:=53) (z:=82575) (w:=(-215736)) p4751x8_9 p4751x9_11
private theorem p4751x5_11 : Sum (page 4751) 160 181 (-116671) := join (a:=160) (n:=96) (m:=85) (z:=16490) (w:=(-133161)) p4751x5_8 p4751x8_11
private theorem p4751x0_11 : Sum (page 4751) 0 341 (-116110) := join (a:=0) (n:=160) (m:=181) (z:=561) (w:=(-116671)) p4751x0_5 p4751x5_11
private theorem r4751 : Mixed 4751 4752 := rect_one (certify (K:=602) (blocks:=341) (s:=(-2483)) (t:=(-116110)) (by decide +kernel) s4751x0_4 p4751x0_11 (by decide +kernel))
private theorem g4751 : Mixed 4752 4759 := from_sparse (skip_interval (n:=7) (w:=0x88604018086210) (by decide +kernel))
private theorem s4759x0_1 : Sum (candidate 4759) 1 192 (-1549) := checked (by decide +kernel)
private theorem s4759x1_2 : Sum (candidate 4759) 193 192 507 := checked (by decide +kernel)
private theorem s4759x0_2 : Sum (candidate 4759) 1 384 (-1042) := join (a:=1) (n:=192) (m:=192) (z:=(-1549)) (w:=507) s4759x0_1 s4759x1_2
private theorem s4759x2_3 : Sum (candidate 4759) 385 192 3699 := checked (by decide +kernel)
private theorem s4759x3_4 : Sum (candidate 4759) 577 27 (-5355) := checked (by decide +kernel)
private theorem s4759x2_4 : Sum (candidate 4759) 385 219 (-1656) := join (a:=385) (n:=192) (m:=27) (z:=3699) (w:=(-5355)) s4759x2_3 s4759x3_4
private theorem s4759x0_4 : Sum (candidate 4759) 1 603 (-2698) := join (a:=1) (n:=384) (m:=219) (z:=(-1042)) (w:=(-1656)) s4759x0_2 s4759x2_4
private theorem p4759x0_1 : Sum (page 4759) 0 32 193586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4759x1_2 : Sum (page 4759) 32 32 (-156042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4759x0_2 : Sum (page 4759) 0 64 37544 := join (a:=0) (n:=32) (m:=32) (z:=193586) (w:=(-156042)) p4759x0_1 p4759x1_2
private theorem p4759x2_3 : Sum (page 4759) 64 32 (-199302) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4759x3_4 : Sum (page 4759) 96 32 141384 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4759x4_5 : Sum (page 4759) 128 32 21064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4759x3_5 : Sum (page 4759) 96 64 162448 := join (a:=96) (n:=32) (m:=32) (z:=141384) (w:=21064) p4759x3_4 p4759x4_5
private theorem p4759x2_5 : Sum (page 4759) 64 96 (-36854) := join (a:=64) (n:=32) (m:=64) (z:=(-199302)) (w:=162448) p4759x2_3 p4759x3_5
private theorem p4759x0_5 : Sum (page 4759) 0 160 690 := join (a:=0) (n:=64) (m:=96) (z:=37544) (w:=(-36854)) p4759x0_2 p4759x2_5
private theorem p4759x5_6 : Sum (page 4759) 160 32 6740 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4759x6_7 : Sum (page 4759) 192 32 (-92090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4759x7_8 : Sum (page 4759) 224 32 101523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4759x6_8 : Sum (page 4759) 192 64 9433 := join (a:=192) (n:=32) (m:=32) (z:=(-92090)) (w:=101523) p4759x6_7 p4759x7_8
private theorem p4759x5_8 : Sum (page 4759) 160 96 16173 := join (a:=160) (n:=32) (m:=64) (z:=6740) (w:=9433) p4759x5_6 p4759x6_8
private theorem p4759x8_9 : Sum (page 4759) 256 32 82489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4759x9_10 : Sum (page 4759) 288 32 (-146444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4759x10_11 : Sum (page 4759) 320 20 (-76839) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4759x9_11 : Sum (page 4759) 288 52 (-223283) := join (a:=288) (n:=32) (m:=20) (z:=(-146444)) (w:=(-76839)) p4759x9_10 p4759x10_11
private theorem p4759x8_11 : Sum (page 4759) 256 84 (-140794) := join (a:=256) (n:=32) (m:=52) (z:=82489) (w:=(-223283)) p4759x8_9 p4759x9_11
private theorem p4759x5_11 : Sum (page 4759) 160 180 (-124621) := join (a:=160) (n:=96) (m:=84) (z:=16173) (w:=(-140794)) p4759x5_8 p4759x8_11
private theorem p4759x0_11 : Sum (page 4759) 0 340 (-123931) := join (a:=0) (n:=160) (m:=180) (z:=690) (w:=(-124621)) p4759x0_5 p4759x5_11
private theorem r4759 : Mixed 4759 4760 := rect_one (certify (K:=603) (blocks:=340) (s:=(-2698)) (t:=(-123931)) (by decide +kernel) s4759x0_4 p4759x0_11 (by decide +kernel))
private theorem g4759 : Mixed 4760 4783 := from_sparse (skip_interval (n:=23) (w:=0x80e041d80822080c8080604068082620018080a04058081208) (by decide +kernel))
private theorem s4783x0_1 : Sum (candidate 4783) 1 192 (-1418) := checked (by decide +kernel)
private theorem s4783x1_2 : Sum (candidate 4783) 193 192 204 := checked (by decide +kernel)
private theorem s4783x0_2 : Sum (candidate 4783) 1 384 (-1214) := join (a:=1) (n:=192) (m:=192) (z:=(-1418)) (w:=204) s4783x0_1 s4783x1_2
private theorem s4783x2_3 : Sum (candidate 4783) 385 192 3363 := checked (by decide +kernel)
private theorem s4783x3_4 : Sum (candidate 4783) 577 26 (-5391) := checked (by decide +kernel)
private theorem s4783x2_4 : Sum (candidate 4783) 385 218 (-2028) := join (a:=385) (n:=192) (m:=26) (z:=3363) (w:=(-5391)) s4783x2_3 s4783x3_4
private theorem s4783x0_4 : Sum (candidate 4783) 1 602 (-3242) := join (a:=1) (n:=384) (m:=218) (z:=(-1214)) (w:=(-2028)) s4783x0_2 s4783x2_4
private theorem p4783x0_1 : Sum (page 4783) 0 32 192535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4783x1_2 : Sum (page 4783) 32 32 (-155150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4783x0_2 : Sum (page 4783) 0 64 37385 := join (a:=0) (n:=32) (m:=32) (z:=192535) (w:=(-155150)) p4783x0_1 p4783x1_2
private theorem p4783x2_3 : Sum (page 4783) 64 32 (-198233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4783x3_4 : Sum (page 4783) 96 32 140615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4783x4_5 : Sum (page 4783) 128 32 20858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4783x3_5 : Sum (page 4783) 96 64 161473 := join (a:=96) (n:=32) (m:=32) (z:=140615) (w:=20858) p4783x3_4 p4783x4_5
private theorem p4783x2_5 : Sum (page 4783) 64 96 (-36760) := join (a:=64) (n:=32) (m:=64) (z:=(-198233)) (w:=161473) p4783x2_3 p4783x3_5
private theorem p4783x0_5 : Sum (page 4783) 0 160 625 := join (a:=0) (n:=64) (m:=96) (z:=37385) (w:=(-36760)) p4783x0_2 p4783x2_5
private theorem p4783x5_6 : Sum (page 4783) 160 32 6708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4783x6_7 : Sum (page 4783) 192 32 (-91560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4783x7_8 : Sum (page 4783) 224 32 101052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4783x6_8 : Sum (page 4783) 192 64 9492 := join (a:=192) (n:=32) (m:=32) (z:=(-91560)) (w:=101052) p4783x6_7 p4783x7_8
private theorem p4783x5_8 : Sum (page 4783) 160 96 16200 := join (a:=160) (n:=32) (m:=64) (z:=6708) (w:=9492) p4783x5_6 p4783x6_8
private theorem p4783x8_9 : Sum (page 4783) 256 32 81973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4783x9_10 : Sum (page 4783) 288 32 (-145546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4783x10_11 : Sum (page 4783) 320 19 (-84857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4783x9_11 : Sum (page 4783) 288 51 (-230403) := join (a:=288) (n:=32) (m:=19) (z:=(-145546)) (w:=(-84857)) p4783x9_10 p4783x10_11
private theorem p4783x8_11 : Sum (page 4783) 256 83 (-148430) := join (a:=256) (n:=32) (m:=51) (z:=81973) (w:=(-230403)) p4783x8_9 p4783x9_11
private theorem p4783x5_11 : Sum (page 4783) 160 179 (-132230) := join (a:=160) (n:=96) (m:=83) (z:=16200) (w:=(-148430)) p4783x5_8 p4783x8_11
private theorem p4783x0_11 : Sum (page 4783) 0 339 (-131605) := join (a:=0) (n:=160) (m:=179) (z:=625) (w:=(-132230)) p4783x0_5 p4783x5_11
private theorem r4783 : Mixed 4783 4784 := rect_one (certify (K:=602) (blocks:=339) (s:=(-3242)) (t:=(-131605)) (by decide +kernel) s4783x0_4 p4783x0_11 (by decide +kernel))
private theorem g4783 : Mixed 4784 4787 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s4787x0_1 : Sum (candidate 4787) 1 192 (-1551) := checked (by decide +kernel)
private theorem s4787x1_2 : Sum (candidate 4787) 193 192 446 := checked (by decide +kernel)
private theorem s4787x0_2 : Sum (candidate 4787) 1 384 (-1105) := join (a:=1) (n:=192) (m:=192) (z:=(-1551)) (w:=446) s4787x0_1 s4787x1_2
private theorem s4787x2_3 : Sum (candidate 4787) 385 192 3219 := checked (by decide +kernel)
private theorem s4787x3_4 : Sum (candidate 4787) 577 25 (-5183) := checked (by decide +kernel)
private theorem s4787x2_4 : Sum (candidate 4787) 385 217 (-1964) := join (a:=385) (n:=192) (m:=25) (z:=3219) (w:=(-5183)) s4787x2_3 s4787x3_4
private theorem s4787x0_4 : Sum (candidate 4787) 1 601 (-3069) := join (a:=1) (n:=384) (m:=217) (z:=(-1105)) (w:=(-1964)) s4787x0_2 s4787x2_4
private theorem p4787x0_1 : Sum (page 4787) 0 32 192427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4787x1_2 : Sum (page 4787) 32 32 (-155037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4787x0_2 : Sum (page 4787) 0 64 37390 := join (a:=0) (n:=32) (m:=32) (z:=192427) (w:=(-155037)) p4787x0_1 p4787x1_2
private theorem p4787x2_3 : Sum (page 4787) 64 32 (-198132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4787x3_4 : Sum (page 4787) 96 32 140506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4787x4_5 : Sum (page 4787) 128 32 20808 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4787x3_5 : Sum (page 4787) 96 64 161314 := join (a:=96) (n:=32) (m:=32) (z:=140506) (w:=20808) p4787x3_4 p4787x4_5
private theorem p4787x2_5 : Sum (page 4787) 64 96 (-36818) := join (a:=64) (n:=32) (m:=64) (z:=(-198132)) (w:=161314) p4787x2_3 p4787x3_5
private theorem p4787x0_5 : Sum (page 4787) 0 160 572 := join (a:=0) (n:=64) (m:=96) (z:=37390) (w:=(-36818)) p4787x0_2 p4787x2_5
private theorem p4787x5_6 : Sum (page 4787) 160 32 6749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4787x6_7 : Sum (page 4787) 192 32 (-91489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4787x7_8 : Sum (page 4787) 224 32 100952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4787x6_8 : Sum (page 4787) 192 64 9463 := join (a:=192) (n:=32) (m:=32) (z:=(-91489)) (w:=100952) p4787x6_7 p4787x7_8
private theorem p4787x5_8 : Sum (page 4787) 160 96 16212 := join (a:=160) (n:=32) (m:=64) (z:=6749) (w:=9463) p4787x5_6 p4787x6_8
private theorem p4787x8_9 : Sum (page 4787) 256 32 81969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4787x9_10 : Sum (page 4787) 288 32 (-145550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4787x10_11 : Sum (page 4787) 320 19 (-84757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4787x9_11 : Sum (page 4787) 288 51 (-230307) := join (a:=288) (n:=32) (m:=19) (z:=(-145550)) (w:=(-84757)) p4787x9_10 p4787x10_11
private theorem p4787x8_11 : Sum (page 4787) 256 83 (-148338) := join (a:=256) (n:=32) (m:=51) (z:=81969) (w:=(-230307)) p4787x8_9 p4787x9_11
private theorem p4787x5_11 : Sum (page 4787) 160 179 (-132126) := join (a:=160) (n:=96) (m:=83) (z:=16212) (w:=(-148338)) p4787x5_8 p4787x8_11
private theorem p4787x0_11 : Sum (page 4787) 0 339 (-131554) := join (a:=0) (n:=160) (m:=179) (z:=572) (w:=(-132126)) p4787x0_5 p4787x5_11
private theorem r4787 : Mixed 4787 4788 := rect_one (certify (K:=601) (blocks:=339) (s:=(-3069)) (t:=(-131554)) (by decide +kernel) s4787x0_4 p4787x0_11 (by decide +kernel))
private theorem g4787 : Mixed 4788 4789 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s4789x0_1 : Sum (candidate 4789) 1 192 (-1461) := checked (by decide +kernel)
private theorem s4789x1_2 : Sum (candidate 4789) 193 192 209 := checked (by decide +kernel)
private theorem s4789x0_2 : Sum (candidate 4789) 1 384 (-1252) := join (a:=1) (n:=192) (m:=192) (z:=(-1461)) (w:=209) s4789x0_1 s4789x1_2
private theorem s4789x2_3 : Sum (candidate 4789) 385 192 3047 := checked (by decide +kernel)
private theorem s4789x3_4 : Sum (candidate 4789) 577 25 (-5169) := checked (by decide +kernel)
private theorem s4789x2_4 : Sum (candidate 4789) 385 217 (-2122) := join (a:=385) (n:=192) (m:=25) (z:=3047) (w:=(-5169)) s4789x2_3 s4789x3_4
private theorem s4789x0_4 : Sum (candidate 4789) 1 601 (-3374) := join (a:=1) (n:=384) (m:=217) (z:=(-1252)) (w:=(-2122)) s4789x0_2 s4789x2_4
private theorem p4789x0_1 : Sum (page 4789) 0 32 192380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4789x1_2 : Sum (page 4789) 32 32 (-155032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4789x0_2 : Sum (page 4789) 0 64 37348 := join (a:=0) (n:=32) (m:=32) (z:=192380) (w:=(-155032)) p4789x0_1 p4789x1_2
private theorem p4789x2_3 : Sum (page 4789) 64 32 (-198137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4789x3_4 : Sum (page 4789) 96 32 140509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4789x4_5 : Sum (page 4789) 128 32 20936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4789x3_5 : Sum (page 4789) 96 64 161445 := join (a:=96) (n:=32) (m:=32) (z:=140509) (w:=20936) p4789x3_4 p4789x4_5
private theorem p4789x2_5 : Sum (page 4789) 64 96 (-36692) := join (a:=64) (n:=32) (m:=64) (z:=(-198137)) (w:=161445) p4789x2_3 p4789x3_5
private theorem p4789x0_5 : Sum (page 4789) 0 160 656 := join (a:=0) (n:=64) (m:=96) (z:=37348) (w:=(-36692)) p4789x0_2 p4789x2_5
private theorem p4789x5_6 : Sum (page 4789) 160 32 6889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4789x6_7 : Sum (page 4789) 192 32 (-91484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4789x7_8 : Sum (page 4789) 224 32 100933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4789x6_8 : Sum (page 4789) 192 64 9449 := join (a:=192) (n:=32) (m:=32) (z:=(-91484)) (w:=100933) p4789x6_7 p4789x7_8
private theorem p4789x5_8 : Sum (page 4789) 160 96 16338 := join (a:=160) (n:=32) (m:=64) (z:=6889) (w:=9449) p4789x5_6 p4789x6_8
private theorem p4789x8_9 : Sum (page 4789) 256 32 81916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4789x9_10 : Sum (page 4789) 288 32 (-145380) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4789x10_11 : Sum (page 4789) 320 19 (-84779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4789x9_11 : Sum (page 4789) 288 51 (-230159) := join (a:=288) (n:=32) (m:=19) (z:=(-145380)) (w:=(-84779)) p4789x9_10 p4789x10_11
private theorem p4789x8_11 : Sum (page 4789) 256 83 (-148243) := join (a:=256) (n:=32) (m:=51) (z:=81916) (w:=(-230159)) p4789x8_9 p4789x9_11
private theorem p4789x5_11 : Sum (page 4789) 160 179 (-131905) := join (a:=160) (n:=96) (m:=83) (z:=16338) (w:=(-148243)) p4789x5_8 p4789x8_11
private theorem p4789x0_11 : Sum (page 4789) 0 339 (-131249) := join (a:=0) (n:=160) (m:=179) (z:=656) (w:=(-131905)) p4789x0_5 p4789x5_11
private theorem r4789 : Mixed 4789 4790 := rect_one (certify (K:=601) (blocks:=339) (s:=(-3374)) (t:=(-131249)) (by decide +kernel) s4789x0_4 p4789x0_11 (by decide +kernel))
private theorem g4789 : Mixed 4790 4793 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s4793x0_1 : Sum (candidate 4793) 1 192 (-1431) := checked (by decide +kernel)
private theorem s4793x1_2 : Sum (candidate 4793) 193 192 117 := checked (by decide +kernel)
private theorem s4793x0_2 : Sum (candidate 4793) 1 384 (-1314) := join (a:=1) (n:=192) (m:=192) (z:=(-1431)) (w:=117) s4793x0_1 s4793x1_2
private theorem s4793x2_3 : Sum (candidate 4793) 385 192 3192 := checked (by decide +kernel)
private theorem s4793x3_4 : Sum (candidate 4793) 577 25 (-5246) := checked (by decide +kernel)
private theorem s4793x2_4 : Sum (candidate 4793) 385 217 (-2054) := join (a:=385) (n:=192) (m:=25) (z:=3192) (w:=(-5246)) s4793x2_3 s4793x3_4
private theorem s4793x0_4 : Sum (candidate 4793) 1 601 (-3368) := join (a:=1) (n:=384) (m:=217) (z:=(-1314)) (w:=(-2054)) s4793x0_2 s4793x2_4
private theorem p4793x0_1 : Sum (page 4793) 0 32 192187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4793x1_2 : Sum (page 4793) 32 32 (-154916) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4793x0_2 : Sum (page 4793) 0 64 37271 := join (a:=0) (n:=32) (m:=32) (z:=192187) (w:=(-154916)) p4793x0_1 p4793x1_2
private theorem p4793x2_3 : Sum (page 4793) 64 32 (-197892) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4793x3_4 : Sum (page 4793) 96 32 140314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4793x4_5 : Sum (page 4793) 128 32 20817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4793x3_5 : Sum (page 4793) 96 64 161131 := join (a:=96) (n:=32) (m:=32) (z:=140314) (w:=20817) p4793x3_4 p4793x4_5
private theorem p4793x2_5 : Sum (page 4793) 64 96 (-36761) := join (a:=64) (n:=32) (m:=64) (z:=(-197892)) (w:=161131) p4793x2_3 p4793x3_5
private theorem p4793x0_5 : Sum (page 4793) 0 160 510 := join (a:=0) (n:=64) (m:=96) (z:=37271) (w:=(-36761)) p4793x0_2 p4793x2_5
private theorem p4793x5_6 : Sum (page 4793) 160 32 6903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4793x6_7 : Sum (page 4793) 192 32 (-91411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4793x7_8 : Sum (page 4793) 224 32 100825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4793x6_8 : Sum (page 4793) 192 64 9414 := join (a:=192) (n:=32) (m:=32) (z:=(-91411)) (w:=100825) p4793x6_7 p4793x7_8
private theorem p4793x5_8 : Sum (page 4793) 160 96 16317 := join (a:=160) (n:=32) (m:=64) (z:=6903) (w:=9414) p4793x5_6 p4793x6_8
private theorem p4793x8_9 : Sum (page 4793) 256 32 81923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4793x9_10 : Sum (page 4793) 288 32 (-145348) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4793x10_11 : Sum (page 4793) 320 19 (-84657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4793x9_11 : Sum (page 4793) 288 51 (-230005) := join (a:=288) (n:=32) (m:=19) (z:=(-145348)) (w:=(-84657)) p4793x9_10 p4793x10_11
private theorem p4793x8_11 : Sum (page 4793) 256 83 (-148082) := join (a:=256) (n:=32) (m:=51) (z:=81923) (w:=(-230005)) p4793x8_9 p4793x9_11
private theorem p4793x5_11 : Sum (page 4793) 160 179 (-131765) := join (a:=160) (n:=96) (m:=83) (z:=16317) (w:=(-148082)) p4793x5_8 p4793x8_11
private theorem p4793x0_11 : Sum (page 4793) 0 339 (-131255) := join (a:=0) (n:=160) (m:=179) (z:=510) (w:=(-131765)) p4793x0_5 p4793x5_11
private theorem r4793 : Mixed 4793 4794 := rect_one (certify (K:=601) (blocks:=339) (s:=(-3368)) (t:=(-131255)) (by decide +kernel) s4793x0_4 p4793x0_11 (by decide +kernel))
private theorem g4793 : Mixed 4794 4799 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s4799x0_1 : Sum (candidate 4799) 1 192 (-1190) := checked (by decide +kernel)
private theorem s4799x1_2 : Sum (candidate 4799) 193 192 10 := checked (by decide +kernel)
private theorem s4799x0_2 : Sum (candidate 4799) 1 384 (-1180) := join (a:=1) (n:=192) (m:=192) (z:=(-1190)) (w:=10) s4799x0_1 s4799x1_2
private theorem s4799x2_3 : Sum (candidate 4799) 385 192 2955 := checked (by decide +kernel)
private theorem s4799x3_4 : Sum (candidate 4799) 577 24 (-5032) := checked (by decide +kernel)
private theorem s4799x2_4 : Sum (candidate 4799) 385 216 (-2077) := join (a:=385) (n:=192) (m:=24) (z:=2955) (w:=(-5032)) s4799x2_3 s4799x3_4
private theorem s4799x0_4 : Sum (candidate 4799) 1 600 (-3257) := join (a:=1) (n:=384) (m:=216) (z:=(-1180)) (w:=(-2077)) s4799x0_2 s4799x2_4
private theorem p4799x0_1 : Sum (page 4799) 0 32 191937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4799x1_2 : Sum (page 4799) 32 32 (-154669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4799x0_2 : Sum (page 4799) 0 64 37268 := join (a:=0) (n:=32) (m:=32) (z:=191937) (w:=(-154669)) p4799x0_1 p4799x1_2
private theorem p4799x2_3 : Sum (page 4799) 64 32 (-197624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4799x3_4 : Sum (page 4799) 96 32 140193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4799x4_5 : Sum (page 4799) 128 32 20806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4799x3_5 : Sum (page 4799) 96 64 160999 := join (a:=96) (n:=32) (m:=32) (z:=140193) (w:=20806) p4799x3_4 p4799x4_5
private theorem p4799x2_5 : Sum (page 4799) 64 96 (-36625) := join (a:=64) (n:=32) (m:=64) (z:=(-197624)) (w:=160999) p4799x2_3 p4799x3_5
private theorem p4799x0_5 : Sum (page 4799) 0 160 643 := join (a:=0) (n:=64) (m:=96) (z:=37268) (w:=(-36625)) p4799x0_2 p4799x2_5
private theorem p4799x5_6 : Sum (page 4799) 160 32 6766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4799x6_7 : Sum (page 4799) 192 32 (-91277) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4799x7_8 : Sum (page 4799) 224 32 100668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4799x6_8 : Sum (page 4799) 192 64 9391 := join (a:=192) (n:=32) (m:=32) (z:=(-91277)) (w:=100668) p4799x6_7 p4799x7_8
private theorem p4799x5_8 : Sum (page 4799) 160 96 16157 := join (a:=160) (n:=32) (m:=64) (z:=6766) (w:=9391) p4799x5_6 p4799x6_8
private theorem p4799x8_9 : Sum (page 4799) 256 32 81797 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4799x9_10 : Sum (page 4799) 288 32 (-145142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4799x10_11 : Sum (page 4799) 320 19 (-84597) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4799x9_11 : Sum (page 4799) 288 51 (-229739) := join (a:=288) (n:=32) (m:=19) (z:=(-145142)) (w:=(-84597)) p4799x9_10 p4799x10_11
private theorem p4799x8_11 : Sum (page 4799) 256 83 (-147942) := join (a:=256) (n:=32) (m:=51) (z:=81797) (w:=(-229739)) p4799x8_9 p4799x9_11
private theorem p4799x5_11 : Sum (page 4799) 160 179 (-131785) := join (a:=160) (n:=96) (m:=83) (z:=16157) (w:=(-147942)) p4799x5_8 p4799x8_11
private theorem p4799x0_11 : Sum (page 4799) 0 339 (-131142) := join (a:=0) (n:=160) (m:=179) (z:=643) (w:=(-131785)) p4799x0_5 p4799x5_11
private theorem r4799 : Mixed 4799 4800 := rect_one (certify (K:=600) (blocks:=339) (s:=(-3257)) (t:=(-131142)) (by decide +kernel) s4799x0_4 p4799x0_11 (by decide +kernel))
private theorem g4799 : Mixed 4800 4801 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s4801x0_1 : Sum (candidate 4801) 1 192 (-1508) := checked (by decide +kernel)
private theorem s4801x1_2 : Sum (candidate 4801) 193 192 35 := checked (by decide +kernel)
private theorem s4801x0_2 : Sum (candidate 4801) 1 384 (-1473) := join (a:=1) (n:=192) (m:=192) (z:=(-1508)) (w:=35) s4801x0_1 s4801x1_2
private theorem s4801x2_3 : Sum (candidate 4801) 385 192 3085 := checked (by decide +kernel)
private theorem s4801x3_4 : Sum (candidate 4801) 577 24 (-5052) := checked (by decide +kernel)
private theorem s4801x2_4 : Sum (candidate 4801) 385 216 (-1967) := join (a:=385) (n:=192) (m:=24) (z:=3085) (w:=(-5052)) s4801x2_3 s4801x3_4
private theorem s4801x0_4 : Sum (candidate 4801) 1 600 (-3440) := join (a:=1) (n:=384) (m:=216) (z:=(-1473)) (w:=(-1967)) s4801x0_2 s4801x2_4
private theorem p4801x0_1 : Sum (page 4801) 0 32 191819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4801x1_2 : Sum (page 4801) 32 32 (-154621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4801x0_2 : Sum (page 4801) 0 64 37198 := join (a:=0) (n:=32) (m:=32) (z:=191819) (w:=(-154621)) p4801x0_1 p4801x1_2
private theorem p4801x2_3 : Sum (page 4801) 64 32 (-197522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4801x3_4 : Sum (page 4801) 96 32 140070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4801x4_5 : Sum (page 4801) 128 32 20844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4801x3_5 : Sum (page 4801) 96 64 160914 := join (a:=96) (n:=32) (m:=32) (z:=140070) (w:=20844) p4801x3_4 p4801x4_5
private theorem p4801x2_5 : Sum (page 4801) 64 96 (-36608) := join (a:=64) (n:=32) (m:=64) (z:=(-197522)) (w:=160914) p4801x2_3 p4801x3_5
private theorem p4801x0_5 : Sum (page 4801) 0 160 590 := join (a:=0) (n:=64) (m:=96) (z:=37198) (w:=(-36608)) p4801x0_2 p4801x2_5
private theorem p4801x5_6 : Sum (page 4801) 160 32 6825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4801x6_7 : Sum (page 4801) 192 32 (-91202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4801x7_8 : Sum (page 4801) 224 32 100709 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4801x6_8 : Sum (page 4801) 192 64 9507 := join (a:=192) (n:=32) (m:=32) (z:=(-91202)) (w:=100709) p4801x6_7 p4801x7_8
private theorem p4801x5_8 : Sum (page 4801) 160 96 16332 := join (a:=160) (n:=32) (m:=64) (z:=6825) (w:=9507) p4801x5_6 p4801x6_8
private theorem p4801x8_9 : Sum (page 4801) 256 32 81701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4801x9_10 : Sum (page 4801) 288 32 (-145103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4801x10_11 : Sum (page 4801) 320 19 (-84479) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4801x9_11 : Sum (page 4801) 288 51 (-229582) := join (a:=288) (n:=32) (m:=19) (z:=(-145103)) (w:=(-84479)) p4801x9_10 p4801x10_11
private theorem p4801x8_11 : Sum (page 4801) 256 83 (-147881) := join (a:=256) (n:=32) (m:=51) (z:=81701) (w:=(-229582)) p4801x8_9 p4801x9_11
private theorem p4801x5_11 : Sum (page 4801) 160 179 (-131549) := join (a:=160) (n:=96) (m:=83) (z:=16332) (w:=(-147881)) p4801x5_8 p4801x8_11
private theorem p4801x0_11 : Sum (page 4801) 0 339 (-130959) := join (a:=0) (n:=160) (m:=179) (z:=590) (w:=(-131549)) p4801x0_5 p4801x5_11
private theorem r4801 : Mixed 4801 4802 := rect_one (certify (K:=600) (blocks:=339) (s:=(-3440)) (t:=(-130959)) (by decide +kernel) s4801x0_4 p4801x0_11 (by decide +kernel))
private theorem g4801 : Mixed 4802 4813 := from_sparse (skip_interval (n:=11) (w:=0x102202018201602028100602) (by decide +kernel))
private theorem s4813x0_1 : Sum (candidate 4813) 1 192 (-1211) := checked (by decide +kernel)
private theorem s4813x1_2 : Sum (candidate 4813) 193 192 (-222) := checked (by decide +kernel)
private theorem s4813x0_2 : Sum (candidate 4813) 1 384 (-1433) := join (a:=1) (n:=192) (m:=192) (z:=(-1211)) (w:=(-222)) s4813x0_1 s4813x1_2
private theorem s4813x2_3 : Sum (candidate 4813) 385 192 2765 := checked (by decide +kernel)
private theorem s4813x3_4 : Sum (candidate 4813) 577 24 (-5114) := checked (by decide +kernel)
private theorem s4813x2_4 : Sum (candidate 4813) 385 216 (-2349) := join (a:=385) (n:=192) (m:=24) (z:=2765) (w:=(-5114)) s4813x2_3 s4813x3_4
private theorem s4813x0_4 : Sum (candidate 4813) 1 600 (-3782) := join (a:=1) (n:=384) (m:=216) (z:=(-1433)) (w:=(-2349)) s4813x0_2 s4813x2_4
private theorem p4813x0_1 : Sum (page 4813) 0 32 191347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4813x1_2 : Sum (page 4813) 32 32 (-154183) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4813x0_2 : Sum (page 4813) 0 64 37164 := join (a:=0) (n:=32) (m:=32) (z:=191347) (w:=(-154183)) p4813x0_1 p4813x1_2
private theorem p4813x2_3 : Sum (page 4813) 64 32 (-197049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4813x3_4 : Sum (page 4813) 96 32 139798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4813x4_5 : Sum (page 4813) 128 32 20768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4813x3_5 : Sum (page 4813) 96 64 160566 := join (a:=96) (n:=32) (m:=32) (z:=139798) (w:=20768) p4813x3_4 p4813x4_5
private theorem p4813x2_5 : Sum (page 4813) 64 96 (-36483) := join (a:=64) (n:=32) (m:=64) (z:=(-197049)) (w:=160566) p4813x2_3 p4813x3_5
private theorem p4813x0_5 : Sum (page 4813) 0 160 681 := join (a:=0) (n:=64) (m:=96) (z:=37164) (w:=(-36483)) p4813x0_2 p4813x2_5
private theorem p4813x5_6 : Sum (page 4813) 160 32 6722 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4813x6_7 : Sum (page 4813) 192 32 (-91051) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4813x7_8 : Sum (page 4813) 224 32 100519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4813x6_8 : Sum (page 4813) 192 64 9468 := join (a:=192) (n:=32) (m:=32) (z:=(-91051)) (w:=100519) p4813x6_7 p4813x7_8
private theorem p4813x5_8 : Sum (page 4813) 160 96 16190 := join (a:=160) (n:=32) (m:=64) (z:=6722) (w:=9468) p4813x5_6 p4813x6_8
private theorem p4813x8_9 : Sum (page 4813) 256 32 81562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4813x9_10 : Sum (page 4813) 288 32 (-144725) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4813x10_11 : Sum (page 4813) 320 18 (-65725) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4813x9_11 : Sum (page 4813) 288 50 (-210450) := join (a:=288) (n:=32) (m:=18) (z:=(-144725)) (w:=(-65725)) p4813x9_10 p4813x10_11
private theorem p4813x8_11 : Sum (page 4813) 256 82 (-128888) := join (a:=256) (n:=32) (m:=50) (z:=81562) (w:=(-210450)) p4813x8_9 p4813x9_11
private theorem p4813x5_11 : Sum (page 4813) 160 178 (-112698) := join (a:=160) (n:=96) (m:=82) (z:=16190) (w:=(-128888)) p4813x5_8 p4813x8_11
private theorem p4813x0_11 : Sum (page 4813) 0 338 (-112017) := join (a:=0) (n:=160) (m:=178) (z:=681) (w:=(-112698)) p4813x0_5 p4813x5_11
private theorem r4813 : Mixed 4813 4814 := rect_one (certify (K:=600) (blocks:=338) (s:=(-3782)) (t:=(-112017)) (by decide +kernel) s4813x0_4 p4813x0_11 (by decide +kernel))
private theorem g4813 : Mixed 4814 4817 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s4817x0_1 : Sum (candidate 4817) 1 192 (-1167) := checked (by decide +kernel)
private theorem s4817x1_2 : Sum (candidate 4817) 193 192 (-340) := checked (by decide +kernel)
private theorem s4817x0_2 : Sum (candidate 4817) 1 384 (-1507) := join (a:=1) (n:=192) (m:=192) (z:=(-1167)) (w:=(-340)) s4817x0_1 s4817x1_2
private theorem s4817x2_3 : Sum (candidate 4817) 385 192 2882 := checked (by decide +kernel)
private theorem s4817x3_4 : Sum (candidate 4817) 577 23 (-4950) := checked (by decide +kernel)
private theorem s4817x2_4 : Sum (candidate 4817) 385 215 (-2068) := join (a:=385) (n:=192) (m:=23) (z:=2882) (w:=(-4950)) s4817x2_3 s4817x3_4
private theorem s4817x0_4 : Sum (candidate 4817) 1 599 (-3575) := join (a:=1) (n:=384) (m:=215) (z:=(-1507)) (w:=(-2068)) s4817x0_2 s4817x2_4
private theorem p4817x0_1 : Sum (page 4817) 0 32 191238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4817x1_2 : Sum (page 4817) 32 32 (-154045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4817x0_2 : Sum (page 4817) 0 64 37193 := join (a:=0) (n:=32) (m:=32) (z:=191238) (w:=(-154045)) p4817x0_1 p4817x1_2
private theorem p4817x2_3 : Sum (page 4817) 64 32 (-196849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4817x3_4 : Sum (page 4817) 96 32 139582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4817x4_5 : Sum (page 4817) 128 32 20741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4817x3_5 : Sum (page 4817) 96 64 160323 := join (a:=96) (n:=32) (m:=32) (z:=139582) (w:=20741) p4817x3_4 p4817x4_5
private theorem p4817x2_5 : Sum (page 4817) 64 96 (-36526) := join (a:=64) (n:=32) (m:=64) (z:=(-196849)) (w:=160323) p4817x2_3 p4817x3_5
private theorem p4817x0_5 : Sum (page 4817) 0 160 667 := join (a:=0) (n:=64) (m:=96) (z:=37193) (w:=(-36526)) p4817x0_2 p4817x2_5
private theorem p4817x5_6 : Sum (page 4817) 160 32 6671 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4817x6_7 : Sum (page 4817) 192 32 (-90919) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4817x7_8 : Sum (page 4817) 224 32 100260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4817x6_8 : Sum (page 4817) 192 64 9341 := join (a:=192) (n:=32) (m:=32) (z:=(-90919)) (w:=100260) p4817x6_7 p4817x7_8
private theorem p4817x5_8 : Sum (page 4817) 160 96 16012 := join (a:=160) (n:=32) (m:=64) (z:=6671) (w:=9341) p4817x5_6 p4817x6_8
private theorem p4817x8_9 : Sum (page 4817) 256 32 81447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4817x9_10 : Sum (page 4817) 288 32 (-144503) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4817x10_11 : Sum (page 4817) 320 18 (-65654) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4817x9_11 : Sum (page 4817) 288 50 (-210157) := join (a:=288) (n:=32) (m:=18) (z:=(-144503)) (w:=(-65654)) p4817x9_10 p4817x10_11
private theorem p4817x8_11 : Sum (page 4817) 256 82 (-128710) := join (a:=256) (n:=32) (m:=50) (z:=81447) (w:=(-210157)) p4817x8_9 p4817x9_11
private theorem p4817x5_11 : Sum (page 4817) 160 178 (-112698) := join (a:=160) (n:=96) (m:=82) (z:=16012) (w:=(-128710)) p4817x5_8 p4817x8_11
private theorem p4817x0_11 : Sum (page 4817) 0 338 (-112031) := join (a:=0) (n:=160) (m:=178) (z:=667) (w:=(-112698)) p4817x0_5 p4817x5_11
private theorem r4817 : Mixed 4817 4818 := rect_one (certify (K:=599) (blocks:=338) (s:=(-3575)) (t:=(-112031)) (by decide +kernel) s4817x0_4 p4817x0_11 (by decide +kernel))
private theorem g4817 : Mixed 4818 4831 := from_sparse (skip_interval (n:=13) (w:=0x20581006020c8200e02018107a02) (by decide +kernel))
private theorem s4831x0_1 : Sum (candidate 4831) 1 192 (-1132) := checked (by decide +kernel)
private theorem s4831x1_2 : Sum (candidate 4831) 193 192 (-420) := checked (by decide +kernel)
private theorem s4831x0_2 : Sum (candidate 4831) 1 384 (-1552) := join (a:=1) (n:=192) (m:=192) (z:=(-1132)) (w:=(-420)) s4831x0_1 s4831x1_2
private theorem s4831x2_3 : Sum (candidate 4831) 385 192 2380 := checked (by decide +kernel)
private theorem s4831x3_4 : Sum (candidate 4831) 577 22 (-4771) := checked (by decide +kernel)
private theorem s4831x2_4 : Sum (candidate 4831) 385 214 (-2391) := join (a:=385) (n:=192) (m:=22) (z:=2380) (w:=(-4771)) s4831x2_3 s4831x3_4
private theorem s4831x0_4 : Sum (candidate 4831) 1 598 (-3943) := join (a:=1) (n:=384) (m:=214) (z:=(-1552)) (w:=(-2391)) s4831x0_2 s4831x2_4
private theorem p4831x0_1 : Sum (page 4831) 0 32 190656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4831x1_2 : Sum (page 4831) 32 32 (-153575) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4831x0_2 : Sum (page 4831) 0 64 37081 := join (a:=0) (n:=32) (m:=32) (z:=190656) (w:=(-153575)) p4831x0_1 p4831x1_2
private theorem p4831x2_3 : Sum (page 4831) 64 32 (-196289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4831x3_4 : Sum (page 4831) 96 32 139190 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4831x4_5 : Sum (page 4831) 128 32 20703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4831x3_5 : Sum (page 4831) 96 64 159893 := join (a:=96) (n:=32) (m:=32) (z:=139190) (w:=20703) p4831x3_4 p4831x4_5
private theorem p4831x2_5 : Sum (page 4831) 64 96 (-36396) := join (a:=64) (n:=32) (m:=64) (z:=(-196289)) (w:=159893) p4831x2_3 p4831x3_5
private theorem p4831x0_5 : Sum (page 4831) 0 160 685 := join (a:=0) (n:=64) (m:=96) (z:=37081) (w:=(-36396)) p4831x0_2 p4831x2_5
private theorem p4831x5_6 : Sum (page 4831) 160 32 6705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4831x6_7 : Sum (page 4831) 192 32 (-90672) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4831x7_8 : Sum (page 4831) 224 32 100194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4831x6_8 : Sum (page 4831) 192 64 9522 := join (a:=192) (n:=32) (m:=32) (z:=(-90672)) (w:=100194) p4831x6_7 p4831x7_8
private theorem p4831x5_8 : Sum (page 4831) 160 96 16227 := join (a:=160) (n:=32) (m:=64) (z:=6705) (w:=9522) p4831x5_6 p4831x6_8
private theorem p4831x8_9 : Sum (page 4831) 256 32 81260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4831x9_10 : Sum (page 4831) 288 32 (-144100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4831x10_11 : Sum (page 4831) 320 18 (-65542) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4831x9_11 : Sum (page 4831) 288 50 (-209642) := join (a:=288) (n:=32) (m:=18) (z:=(-144100)) (w:=(-65542)) p4831x9_10 p4831x10_11
private theorem p4831x8_11 : Sum (page 4831) 256 82 (-128382) := join (a:=256) (n:=32) (m:=50) (z:=81260) (w:=(-209642)) p4831x8_9 p4831x9_11
private theorem p4831x5_11 : Sum (page 4831) 160 178 (-112155) := join (a:=160) (n:=96) (m:=82) (z:=16227) (w:=(-128382)) p4831x5_8 p4831x8_11
private theorem p4831x0_11 : Sum (page 4831) 0 338 (-111470) := join (a:=0) (n:=160) (m:=178) (z:=685) (w:=(-112155)) p4831x0_5 p4831x5_11
private theorem r4831 : Mixed 4831 4832 := rect_one (certify (K:=598) (blocks:=338) (s:=(-3943)) (t:=(-111470)) (by decide +kernel) s4831x0_4 p4831x0_11 (by decide +kernel))
private theorem g4831 : Mixed 4832 4861 := from_sparse (skip_interval (n:=29) (w:=0x4158080608028082e04048081a101280806040e8085e08018080e04028083620) (by decide +kernel))
private theorem s4861x0_1 : Sum (candidate 4861) 1 192 (-493) := checked (by decide +kernel)
private theorem s4861x1_2 : Sum (candidate 4861) 193 192 (-1094) := checked (by decide +kernel)
private theorem s4861x0_2 : Sum (candidate 4861) 1 384 (-1587) := join (a:=1) (n:=192) (m:=192) (z:=(-493)) (w:=(-1094)) s4861x0_1 s4861x1_2
private theorem s4861x2_3 : Sum (candidate 4861) 385 192 1800 := checked (by decide +kernel)
private theorem s4861x3_4 : Sum (candidate 4861) 577 20 (-4327) := checked (by decide +kernel)
private theorem s4861x2_4 : Sum (candidate 4861) 385 212 (-2527) := join (a:=385) (n:=192) (m:=20) (z:=1800) (w:=(-4327)) s4861x2_3 s4861x3_4
private theorem s4861x0_4 : Sum (candidate 4861) 1 596 (-4114) := join (a:=1) (n:=384) (m:=212) (z:=(-1587)) (w:=(-2527)) s4861x0_2 s4861x2_4
private theorem p4861x0_1 : Sum (page 4861) 0 32 189467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4861x1_2 : Sum (page 4861) 32 32 (-152702) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4861x0_2 : Sum (page 4861) 0 64 36765 := join (a:=0) (n:=32) (m:=32) (z:=189467) (w:=(-152702)) p4861x0_1 p4861x1_2
private theorem p4861x2_3 : Sum (page 4861) 64 32 (-195017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4861x3_4 : Sum (page 4861) 96 32 138435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4861x4_5 : Sum (page 4861) 128 32 20557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4861x3_5 : Sum (page 4861) 96 64 158992 := join (a:=96) (n:=32) (m:=32) (z:=138435) (w:=20557) p4861x3_4 p4861x4_5
private theorem p4861x2_5 : Sum (page 4861) 64 96 (-36025) := join (a:=64) (n:=32) (m:=64) (z:=(-195017)) (w:=158992) p4861x2_3 p4861x3_5
private theorem p4861x0_5 : Sum (page 4861) 0 160 740 := join (a:=0) (n:=64) (m:=96) (z:=36765) (w:=(-36025)) p4861x0_2 p4861x2_5
private theorem p4861x5_6 : Sum (page 4861) 160 32 6599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4861x6_7 : Sum (page 4861) 192 32 (-90116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4861x7_8 : Sum (page 4861) 224 32 99444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4861x6_8 : Sum (page 4861) 192 64 9328 := join (a:=192) (n:=32) (m:=32) (z:=(-90116)) (w:=99444) p4861x6_7 p4861x7_8
private theorem p4861x5_8 : Sum (page 4861) 160 96 15927 := join (a:=160) (n:=32) (m:=64) (z:=6599) (w:=9328) p4861x5_6 p4861x6_8
private theorem p4861x8_9 : Sum (page 4861) 256 32 80699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4861x9_10 : Sum (page 4861) 288 32 (-143220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4861x10_11 : Sum (page 4861) 320 17 (-68039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4861x9_11 : Sum (page 4861) 288 49 (-211259) := join (a:=288) (n:=32) (m:=17) (z:=(-143220)) (w:=(-68039)) p4861x9_10 p4861x10_11
private theorem p4861x8_11 : Sum (page 4861) 256 81 (-130560) := join (a:=256) (n:=32) (m:=49) (z:=80699) (w:=(-211259)) p4861x8_9 p4861x9_11
private theorem p4861x5_11 : Sum (page 4861) 160 177 (-114633) := join (a:=160) (n:=96) (m:=81) (z:=15927) (w:=(-130560)) p4861x5_8 p4861x8_11
private theorem p4861x0_11 : Sum (page 4861) 0 337 (-113893) := join (a:=0) (n:=160) (m:=177) (z:=740) (w:=(-114633)) p4861x0_5 p4861x5_11
private theorem r4861 : Mixed 4861 4862 := rect_one (certify (K:=596) (blocks:=337) (s:=(-4114)) (t:=(-113893)) (by decide +kernel) s4861x0_4 p4861x0_11 (by decide +kernel))
private theorem g4861 : Mixed 4862 4871 := from_sparse (skip_interval (n:=9) (w:=0x2048103e020284c0602) (by decide +kernel))
private theorem s4871x0_1 : Sum (candidate 4871) 1 192 (-170) := checked (by decide +kernel)
private theorem s4871x1_2 : Sum (candidate 4871) 193 192 (-1555) := checked (by decide +kernel)
private theorem s4871x0_2 : Sum (candidate 4871) 1 384 (-1725) := join (a:=1) (n:=192) (m:=192) (z:=(-170)) (w:=(-1555)) s4871x0_1 s4871x1_2
private theorem s4871x2_3 : Sum (candidate 4871) 385 192 1787 := checked (by decide +kernel)
private theorem s4871x3_4 : Sum (candidate 4871) 577 20 (-4274) := checked (by decide +kernel)
private theorem s4871x2_4 : Sum (candidate 4871) 385 212 (-2487) := join (a:=385) (n:=192) (m:=20) (z:=1787) (w:=(-4274)) s4871x2_3 s4871x3_4
private theorem s4871x0_4 : Sum (candidate 4871) 1 596 (-4212) := join (a:=1) (n:=384) (m:=212) (z:=(-1725)) (w:=(-2487)) s4871x0_2 s4871x2_4
private theorem p4871x0_1 : Sum (page 4871) 0 32 189125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4871x1_2 : Sum (page 4871) 32 32 (-152362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4871x0_2 : Sum (page 4871) 0 64 36763 := join (a:=0) (n:=32) (m:=32) (z:=189125) (w:=(-152362)) p4871x0_1 p4871x1_2
private theorem p4871x2_3 : Sum (page 4871) 64 32 (-194687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4871x3_4 : Sum (page 4871) 96 32 138111 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4871x4_5 : Sum (page 4871) 128 32 20436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4871x3_5 : Sum (page 4871) 96 64 158547 := join (a:=96) (n:=32) (m:=32) (z:=138111) (w:=20436) p4871x3_4 p4871x4_5
private theorem p4871x2_5 : Sum (page 4871) 64 96 (-36140) := join (a:=64) (n:=32) (m:=64) (z:=(-194687)) (w:=158547) p4871x2_3 p4871x3_5
private theorem p4871x0_5 : Sum (page 4871) 0 160 623 := join (a:=0) (n:=64) (m:=96) (z:=36763) (w:=(-36140)) p4871x0_2 p4871x2_5
private theorem p4871x5_6 : Sum (page 4871) 160 32 6701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4871x6_7 : Sum (page 4871) 192 32 (-89917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4871x7_8 : Sum (page 4871) 224 32 99264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4871x6_8 : Sum (page 4871) 192 64 9347 := join (a:=192) (n:=32) (m:=32) (z:=(-89917)) (w:=99264) p4871x6_7 p4871x7_8
private theorem p4871x5_8 : Sum (page 4871) 160 96 16048 := join (a:=160) (n:=32) (m:=64) (z:=6701) (w:=9347) p4871x5_6 p4871x6_8
private theorem p4871x8_9 : Sum (page 4871) 256 32 80525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4871x9_10 : Sum (page 4871) 288 32 (-143035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4871x10_11 : Sum (page 4871) 320 16 (-61400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4871x9_11 : Sum (page 4871) 288 48 (-204435) := join (a:=288) (n:=32) (m:=16) (z:=(-143035)) (w:=(-61400)) p4871x9_10 p4871x10_11
private theorem p4871x8_11 : Sum (page 4871) 256 80 (-123910) := join (a:=256) (n:=32) (m:=48) (z:=80525) (w:=(-204435)) p4871x8_9 p4871x9_11
private theorem p4871x5_11 : Sum (page 4871) 160 176 (-107862) := join (a:=160) (n:=96) (m:=80) (z:=16048) (w:=(-123910)) p4871x5_8 p4871x8_11
private theorem p4871x0_11 : Sum (page 4871) 0 336 (-107239) := join (a:=0) (n:=160) (m:=176) (z:=623) (w:=(-107862)) p4871x0_5 p4871x5_11
private theorem r4871 : Mixed 4871 4872 := rect_one (certify (K:=596) (blocks:=336) (s:=(-4212)) (t:=(-107239)) (by decide +kernel) s4871x0_4 p4871x0_11 (by decide +kernel))
private theorem g4871 : Mixed 4872 4877 := from_sparse (skip_interval (n:=5) (w:=0x4018081608) (by decide +kernel))
private theorem s4877x0_1 : Sum (candidate 4877) 1 192 (-140) := checked (by decide +kernel)
private theorem s4877x1_2 : Sum (candidate 4877) 193 192 (-1499) := checked (by decide +kernel)
private theorem s4877x0_2 : Sum (candidate 4877) 1 384 (-1639) := join (a:=1) (n:=192) (m:=192) (z:=(-140)) (w:=(-1499)) s4877x0_1 s4877x1_2
private theorem s4877x2_3 : Sum (candidate 4877) 385 192 1648 := checked (by decide +kernel)
private theorem s4877x3_4 : Sum (candidate 4877) 577 19 (-4046) := checked (by decide +kernel)
private theorem s4877x2_4 : Sum (candidate 4877) 385 211 (-2398) := join (a:=385) (n:=192) (m:=19) (z:=1648) (w:=(-4046)) s4877x2_3 s4877x3_4
private theorem s4877x0_4 : Sum (candidate 4877) 1 595 (-4037) := join (a:=1) (n:=384) (m:=211) (z:=(-1639)) (w:=(-2398)) s4877x0_2 s4877x2_4
private theorem p4877x0_1 : Sum (page 4877) 0 32 188929 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4877x1_2 : Sum (page 4877) 32 32 (-152212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4877x0_2 : Sum (page 4877) 0 64 36717 := join (a:=0) (n:=32) (m:=32) (z:=188929) (w:=(-152212)) p4877x0_1 p4877x1_2
private theorem p4877x2_3 : Sum (page 4877) 64 32 (-194494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4877x3_4 : Sum (page 4877) 96 32 137883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4877x4_5 : Sum (page 4877) 128 32 20489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4877x3_5 : Sum (page 4877) 96 64 158372 := join (a:=96) (n:=32) (m:=32) (z:=137883) (w:=20489) p4877x3_4 p4877x4_5
private theorem p4877x2_5 : Sum (page 4877) 64 96 (-36122) := join (a:=64) (n:=32) (m:=64) (z:=(-194494)) (w:=158372) p4877x2_3 p4877x3_5
private theorem p4877x0_5 : Sum (page 4877) 0 160 595 := join (a:=0) (n:=64) (m:=96) (z:=36717) (w:=(-36122)) p4877x0_2 p4877x2_5
private theorem p4877x5_6 : Sum (page 4877) 160 32 6570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4877x6_7 : Sum (page 4877) 192 32 (-89820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4877x7_8 : Sum (page 4877) 224 32 99118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4877x6_8 : Sum (page 4877) 192 64 9298 := join (a:=192) (n:=32) (m:=32) (z:=(-89820)) (w:=99118) p4877x6_7 p4877x7_8
private theorem p4877x5_8 : Sum (page 4877) 160 96 15868 := join (a:=160) (n:=32) (m:=64) (z:=6570) (w:=9298) p4877x5_6 p4877x6_8
private theorem p4877x8_9 : Sum (page 4877) 256 32 80418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4877x9_10 : Sum (page 4877) 288 32 (-142819) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4877x10_11 : Sum (page 4877) 320 16 (-61289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4877x9_11 : Sum (page 4877) 288 48 (-204108) := join (a:=288) (n:=32) (m:=16) (z:=(-142819)) (w:=(-61289)) p4877x9_10 p4877x10_11
private theorem p4877x8_11 : Sum (page 4877) 256 80 (-123690) := join (a:=256) (n:=32) (m:=48) (z:=80418) (w:=(-204108)) p4877x8_9 p4877x9_11
private theorem p4877x5_11 : Sum (page 4877) 160 176 (-107822) := join (a:=160) (n:=96) (m:=80) (z:=15868) (w:=(-123690)) p4877x5_8 p4877x8_11
private theorem p4877x0_11 : Sum (page 4877) 0 336 (-107227) := join (a:=0) (n:=160) (m:=176) (z:=595) (w:=(-107822)) p4877x0_5 p4877x5_11
private theorem r4877 : Mixed 4877 4878 := rect_one (certify (K:=595) (blocks:=336) (s:=(-4037)) (t:=(-107227)) (by decide +kernel) s4877x0_4 p4877x0_11 (by decide +kernel))
private theorem g4877 : Mixed 4878 4889 := from_sparse (skip_interval (n:=11) (w:=0x203602028102602018400e02) (by decide +kernel))
private theorem s4889x0_1 : Sum (candidate 4889) 1 192 (-30) := checked (by decide +kernel)
private theorem s4889x1_2 : Sum (candidate 4889) 193 192 (-1832) := checked (by decide +kernel)
private theorem s4889x0_2 : Sum (candidate 4889) 1 384 (-1862) := join (a:=1) (n:=192) (m:=192) (z:=(-30)) (w:=(-1832)) s4889x0_1 s4889x1_2
private theorem s4889x2_3 : Sum (candidate 4889) 385 192 1390 := checked (by decide +kernel)
private theorem s4889x3_4 : Sum (candidate 4889) 577 18 (-3769) := checked (by decide +kernel)
private theorem s4889x2_4 : Sum (candidate 4889) 385 210 (-2379) := join (a:=385) (n:=192) (m:=18) (z:=1390) (w:=(-3769)) s4889x2_3 s4889x3_4
private theorem s4889x0_4 : Sum (candidate 4889) 1 594 (-4241) := join (a:=1) (n:=384) (m:=210) (z:=(-1862)) (w:=(-2379)) s4889x0_2 s4889x2_4
private theorem p4889x0_1 : Sum (page 4889) 0 32 188428 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4889x1_2 : Sum (page 4889) 32 32 (-151863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4889x0_2 : Sum (page 4889) 0 64 36565 := join (a:=0) (n:=32) (m:=32) (z:=188428) (w:=(-151863)) p4889x0_1 p4889x1_2
private theorem p4889x2_3 : Sum (page 4889) 64 32 (-194014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4889x3_4 : Sum (page 4889) 96 32 137570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4889x4_5 : Sum (page 4889) 128 32 20454 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4889x3_5 : Sum (page 4889) 96 64 158024 := join (a:=96) (n:=32) (m:=32) (z:=137570) (w:=20454) p4889x3_4 p4889x4_5
private theorem p4889x2_5 : Sum (page 4889) 64 96 (-35990) := join (a:=64) (n:=32) (m:=64) (z:=(-194014)) (w:=158024) p4889x2_3 p4889x3_5
private theorem p4889x0_5 : Sum (page 4889) 0 160 575 := join (a:=0) (n:=64) (m:=96) (z:=36565) (w:=(-35990)) p4889x0_2 p4889x2_5
private theorem p4889x5_6 : Sum (page 4889) 160 32 6618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4889x6_7 : Sum (page 4889) 192 32 (-89632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4889x7_8 : Sum (page 4889) 224 32 98891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4889x6_8 : Sum (page 4889) 192 64 9259 := join (a:=192) (n:=32) (m:=32) (z:=(-89632)) (w:=98891) p4889x6_7 p4889x7_8
private theorem p4889x5_8 : Sum (page 4889) 160 96 15877 := join (a:=160) (n:=32) (m:=64) (z:=6618) (w:=9259) p4889x5_6 p4889x6_8
private theorem p4889x8_9 : Sum (page 4889) 256 32 80280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4889x9_10 : Sum (page 4889) 288 32 (-142427) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4889x10_11 : Sum (page 4889) 320 16 (-61141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4889x9_11 : Sum (page 4889) 288 48 (-203568) := join (a:=288) (n:=32) (m:=16) (z:=(-142427)) (w:=(-61141)) p4889x9_10 p4889x10_11
private theorem p4889x8_11 : Sum (page 4889) 256 80 (-123288) := join (a:=256) (n:=32) (m:=48) (z:=80280) (w:=(-203568)) p4889x8_9 p4889x9_11
private theorem p4889x5_11 : Sum (page 4889) 160 176 (-107411) := join (a:=160) (n:=96) (m:=80) (z:=15877) (w:=(-123288)) p4889x5_8 p4889x8_11
private theorem p4889x0_11 : Sum (page 4889) 0 336 (-106836) := join (a:=0) (n:=160) (m:=176) (z:=575) (w:=(-107411)) p4889x0_5 p4889x5_11
private theorem r4889 : Mixed 4889 4890 := rect_one (certify (K:=594) (blocks:=336) (s:=(-4241)) (t:=(-106836)) (by decide +kernel) s4889x0_4 p4889x0_11 (by decide +kernel))
private theorem g4889 : Mixed 4890 4903 := from_sparse (skip_interval (n:=13) (w:=0x20e81006021d8800a02018108602) (by decide +kernel))
private theorem s4903x0_1 : Sum (candidate 4903) 1 192 (-129) := checked (by decide +kernel)
private theorem s4903x1_2 : Sum (candidate 4903) 193 192 (-1735) := checked (by decide +kernel)
private theorem s4903x0_2 : Sum (candidate 4903) 1 384 (-1864) := join (a:=1) (n:=192) (m:=192) (z:=(-129)) (w:=(-1735)) s4903x0_1 s4903x1_2
private theorem s4903x2_3 : Sum (candidate 4903) 385 192 1005 := checked (by decide +kernel)
private theorem s4903x3_4 : Sum (candidate 4903) 577 18 (-3728) := checked (by decide +kernel)
private theorem s4903x2_4 : Sum (candidate 4903) 385 210 (-2723) := join (a:=385) (n:=192) (m:=18) (z:=1005) (w:=(-3728)) s4903x2_3 s4903x3_4
private theorem s4903x0_4 : Sum (candidate 4903) 1 594 (-4587) := join (a:=1) (n:=384) (m:=210) (z:=(-1864)) (w:=(-2723)) s4903x0_2 s4903x2_4
private theorem p4903x0_1 : Sum (page 4903) 0 32 187841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4903x1_2 : Sum (page 4903) 32 32 (-151330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4903x0_2 : Sum (page 4903) 0 64 36511 := join (a:=0) (n:=32) (m:=32) (z:=187841) (w:=(-151330)) p4903x0_1 p4903x1_2
private theorem p4903x2_3 : Sum (page 4903) 64 32 (-193440) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4903x3_4 : Sum (page 4903) 96 32 137192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4903x4_5 : Sum (page 4903) 128 32 20371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4903x3_5 : Sum (page 4903) 96 64 157563 := join (a:=96) (n:=32) (m:=32) (z:=137192) (w:=20371) p4903x3_4 p4903x4_5
private theorem p4903x2_5 : Sum (page 4903) 64 96 (-35877) := join (a:=64) (n:=32) (m:=64) (z:=(-193440)) (w:=157563) p4903x2_3 p4903x3_5
private theorem p4903x0_5 : Sum (page 4903) 0 160 634 := join (a:=0) (n:=64) (m:=96) (z:=36511) (w:=(-35877)) p4903x0_2 p4903x2_5
private theorem p4903x5_6 : Sum (page 4903) 160 32 6637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4903x6_7 : Sum (page 4903) 192 32 (-89339) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4903x7_8 : Sum (page 4903) 224 32 98598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4903x6_8 : Sum (page 4903) 192 64 9259 := join (a:=192) (n:=32) (m:=32) (z:=(-89339)) (w:=98598) p4903x6_7 p4903x7_8
private theorem p4903x5_8 : Sum (page 4903) 160 96 15896 := join (a:=160) (n:=32) (m:=64) (z:=6637) (w:=9259) p4903x5_6 p4903x6_8
private theorem p4903x8_9 : Sum (page 4903) 256 32 80006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4903x9_10 : Sum (page 4903) 288 32 (-142042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4903x10_11 : Sum (page 4903) 320 15 (-63360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4903x9_11 : Sum (page 4903) 288 47 (-205402) := join (a:=288) (n:=32) (m:=15) (z:=(-142042)) (w:=(-63360)) p4903x9_10 p4903x10_11
private theorem p4903x8_11 : Sum (page 4903) 256 79 (-125396) := join (a:=256) (n:=32) (m:=47) (z:=80006) (w:=(-205402)) p4903x8_9 p4903x9_11
private theorem p4903x5_11 : Sum (page 4903) 160 175 (-109500) := join (a:=160) (n:=96) (m:=79) (z:=15896) (w:=(-125396)) p4903x5_8 p4903x8_11
private theorem p4903x0_11 : Sum (page 4903) 0 335 (-108866) := join (a:=0) (n:=160) (m:=175) (z:=634) (w:=(-109500)) p4903x0_5 p4903x5_11
private theorem r4903 : Mixed 4903 4904 := rect_one (certify (K:=594) (blocks:=335) (s:=(-4587)) (t:=(-108866)) (by decide +kernel) s4903x0_4 p4903x0_11 (by decide +kernel))
private theorem g4903 : Mixed 4904 4909 := from_sparse (skip_interval (n:=5) (w:=0x4038081208) (by decide +kernel))
private theorem s4909x0_1 : Sum (candidate 4909) 1 192 414 := checked (by decide +kernel)
private theorem s4909x1_2 : Sum (candidate 4909) 193 192 (-2452) := checked (by decide +kernel)
private theorem s4909x0_2 : Sum (candidate 4909) 1 384 (-2038) := join (a:=1) (n:=192) (m:=192) (z:=414) (w:=(-2452)) s4909x0_1 s4909x1_2
private theorem s4909x2_3 : Sum (candidate 4909) 385 192 896 := checked (by decide +kernel)
private theorem s4909x3_4 : Sum (candidate 4909) 577 17 (-3509) := checked (by decide +kernel)
private theorem s4909x2_4 : Sum (candidate 4909) 385 209 (-2613) := join (a:=385) (n:=192) (m:=17) (z:=896) (w:=(-3509)) s4909x2_3 s4909x3_4
private theorem s4909x0_4 : Sum (candidate 4909) 1 593 (-4651) := join (a:=1) (n:=384) (m:=209) (z:=(-2038)) (w:=(-2613)) s4909x0_2 s4909x2_4
private theorem p4909x0_1 : Sum (page 4909) 0 32 187617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4909x1_2 : Sum (page 4909) 32 32 (-151149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4909x0_2 : Sum (page 4909) 0 64 36468 := join (a:=0) (n:=32) (m:=32) (z:=187617) (w:=(-151149)) p4909x0_1 p4909x1_2
private theorem p4909x2_3 : Sum (page 4909) 64 32 (-193214) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4909x3_4 : Sum (page 4909) 96 32 137097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4909x4_5 : Sum (page 4909) 128 32 20418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4909x3_5 : Sum (page 4909) 96 64 157515 := join (a:=96) (n:=32) (m:=32) (z:=137097) (w:=20418) p4909x3_4 p4909x4_5
private theorem p4909x2_5 : Sum (page 4909) 64 96 (-35699) := join (a:=64) (n:=32) (m:=64) (z:=(-193214)) (w:=157515) p4909x2_3 p4909x3_5
private theorem p4909x0_5 : Sum (page 4909) 0 160 769 := join (a:=0) (n:=64) (m:=96) (z:=36468) (w:=(-35699)) p4909x0_2 p4909x2_5
private theorem p4909x5_6 : Sum (page 4909) 160 32 6592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4909x6_7 : Sum (page 4909) 192 32 (-89176) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4909x7_8 : Sum (page 4909) 224 32 98489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4909x6_8 : Sum (page 4909) 192 64 9313 := join (a:=192) (n:=32) (m:=32) (z:=(-89176)) (w:=98489) p4909x6_7 p4909x7_8
private theorem p4909x5_8 : Sum (page 4909) 160 96 15905 := join (a:=160) (n:=32) (m:=64) (z:=6592) (w:=9313) p4909x5_6 p4909x6_8
private theorem p4909x8_9 : Sum (page 4909) 256 32 79891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4909x9_10 : Sum (page 4909) 288 32 (-141905) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4909x10_11 : Sum (page 4909) 320 15 (-63271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4909x9_11 : Sum (page 4909) 288 47 (-205176) := join (a:=288) (n:=32) (m:=15) (z:=(-141905)) (w:=(-63271)) p4909x9_10 p4909x10_11
private theorem p4909x8_11 : Sum (page 4909) 256 79 (-125285) := join (a:=256) (n:=32) (m:=47) (z:=79891) (w:=(-205176)) p4909x8_9 p4909x9_11
private theorem p4909x5_11 : Sum (page 4909) 160 175 (-109380) := join (a:=160) (n:=96) (m:=79) (z:=15905) (w:=(-125285)) p4909x5_8 p4909x8_11
private theorem p4909x0_11 : Sum (page 4909) 0 335 (-108611) := join (a:=0) (n:=160) (m:=175) (z:=769) (w:=(-109380)) p4909x0_5 p4909x5_11
private theorem r4909 : Mixed 4909 4910 := rect_one (certify (K:=593) (blocks:=335) (s:=(-4651)) (t:=(-108611)) (by decide +kernel) s4909x0_4 p4909x0_11 (by decide +kernel))
private theorem g4909 : Mixed 4910 4913 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s4913x0_1 : Sum (candidate 4913) 1 192 7 := checked (by decide +kernel)
private theorem s4913x1_2 : Sum (candidate 4913) 193 192 (-2083) := checked (by decide +kernel)
private theorem s4913x0_2 : Sum (candidate 4913) 1 384 (-2076) := join (a:=1) (n:=192) (m:=192) (z:=7) (w:=(-2083)) s4913x0_1 s4913x1_2
private theorem s4913x2_3 : Sum (candidate 4913) 385 192 986 := checked (by decide +kernel)
private theorem s4913x3_4 : Sum (candidate 4913) 577 17 (-3557) := checked (by decide +kernel)
private theorem s4913x2_4 : Sum (candidate 4913) 385 209 (-2571) := join (a:=385) (n:=192) (m:=17) (z:=986) (w:=(-3557)) s4913x2_3 s4913x3_4
private theorem s4913x0_4 : Sum (candidate 4913) 1 593 (-4647) := join (a:=1) (n:=384) (m:=209) (z:=(-2076)) (w:=(-2571)) s4913x0_2 s4913x2_4
private theorem p4913x0_1 : Sum (page 4913) 0 32 187488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4913x1_2 : Sum (page 4913) 32 32 (-151076) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4913x0_2 : Sum (page 4913) 0 64 36412 := join (a:=0) (n:=32) (m:=32) (z:=187488) (w:=(-151076)) p4913x0_1 p4913x1_2
private theorem p4913x2_3 : Sum (page 4913) 64 32 (-192985) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4913x3_4 : Sum (page 4913) 96 32 136945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4913x4_5 : Sum (page 4913) 128 32 20388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4913x3_5 : Sum (page 4913) 96 64 157333 := join (a:=96) (n:=32) (m:=32) (z:=136945) (w:=20388) p4913x3_4 p4913x4_5
private theorem p4913x2_5 : Sum (page 4913) 64 96 (-35652) := join (a:=64) (n:=32) (m:=64) (z:=(-192985)) (w:=157333) p4913x2_3 p4913x3_5
private theorem p4913x0_5 : Sum (page 4913) 0 160 760 := join (a:=0) (n:=64) (m:=96) (z:=36412) (w:=(-35652)) p4913x0_2 p4913x2_5
private theorem p4913x5_6 : Sum (page 4913) 160 32 6541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4913x6_7 : Sum (page 4913) 192 32 (-89216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4913x7_8 : Sum (page 4913) 224 32 98433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4913x6_8 : Sum (page 4913) 192 64 9217 := join (a:=192) (n:=32) (m:=32) (z:=(-89216)) (w:=98433) p4913x6_7 p4913x7_8
private theorem p4913x5_8 : Sum (page 4913) 160 96 15758 := join (a:=160) (n:=32) (m:=64) (z:=6541) (w:=9217) p4913x5_6 p4913x6_8
private theorem p4913x8_9 : Sum (page 4913) 256 32 79870 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4913x9_10 : Sum (page 4913) 288 32 (-141763) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4913x10_11 : Sum (page 4913) 320 15 (-63240) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4913x9_11 : Sum (page 4913) 288 47 (-205003) := join (a:=288) (n:=32) (m:=15) (z:=(-141763)) (w:=(-63240)) p4913x9_10 p4913x10_11
private theorem p4913x8_11 : Sum (page 4913) 256 79 (-125133) := join (a:=256) (n:=32) (m:=47) (z:=79870) (w:=(-205003)) p4913x8_9 p4913x9_11
private theorem p4913x5_11 : Sum (page 4913) 160 175 (-109375) := join (a:=160) (n:=96) (m:=79) (z:=15758) (w:=(-125133)) p4913x5_8 p4913x8_11
private theorem p4913x0_11 : Sum (page 4913) 0 335 (-108615) := join (a:=0) (n:=160) (m:=175) (z:=760) (w:=(-109375)) p4913x0_5 p4913x5_11
private theorem r4913 : Mixed 4913 4914 := rect_one (certify (K:=593) (blocks:=335) (s:=(-4647)) (t:=(-108615)) (by decide +kernel) s4913x0_4 p4913x0_11 (by decide +kernel))
private theorem g4913 : Mixed 4914 4919 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s4919x0_1 : Sum (candidate 4919) 1 192 453 := checked (by decide +kernel)
private theorem s4919x1_2 : Sum (candidate 4919) 193 192 (-2617) := checked (by decide +kernel)
private theorem s4919x0_2 : Sum (candidate 4919) 1 384 (-2164) := join (a:=1) (n:=192) (m:=192) (z:=453) (w:=(-2617)) s4919x0_1 s4919x1_2
private theorem s4919x2_3 : Sum (candidate 4919) 385 192 822 := checked (by decide +kernel)
private theorem s4919x3_4 : Sum (candidate 4919) 577 16 (-3348) := checked (by decide +kernel)
private theorem s4919x2_4 : Sum (candidate 4919) 385 208 (-2526) := join (a:=385) (n:=192) (m:=16) (z:=822) (w:=(-3348)) s4919x2_3 s4919x3_4
private theorem s4919x0_4 : Sum (candidate 4919) 1 592 (-4690) := join (a:=1) (n:=384) (m:=208) (z:=(-2164)) (w:=(-2526)) s4919x0_2 s4919x2_4
private theorem p4919x0_1 : Sum (page 4919) 0 32 187236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4919x1_2 : Sum (page 4919) 32 32 (-150904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4919x0_2 : Sum (page 4919) 0 64 36332 := join (a:=0) (n:=32) (m:=32) (z:=187236) (w:=(-150904)) p4919x0_1 p4919x1_2
private theorem p4919x2_3 : Sum (page 4919) 64 32 (-192784) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4919x3_4 : Sum (page 4919) 96 32 136779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4919x4_5 : Sum (page 4919) 128 32 20264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4919x3_5 : Sum (page 4919) 96 64 157043 := join (a:=96) (n:=32) (m:=32) (z:=136779) (w:=20264) p4919x3_4 p4919x4_5
private theorem p4919x2_5 : Sum (page 4919) 64 96 (-35741) := join (a:=64) (n:=32) (m:=64) (z:=(-192784)) (w:=157043) p4919x2_3 p4919x3_5
private theorem p4919x0_5 : Sum (page 4919) 0 160 591 := join (a:=0) (n:=64) (m:=96) (z:=36332) (w:=(-35741)) p4919x0_2 p4919x2_5
private theorem p4919x5_6 : Sum (page 4919) 160 32 6591 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4919x6_7 : Sum (page 4919) 192 32 (-88946) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4919x7_8 : Sum (page 4919) 224 32 98315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4919x6_8 : Sum (page 4919) 192 64 9369 := join (a:=192) (n:=32) (m:=32) (z:=(-88946)) (w:=98315) p4919x6_7 p4919x7_8
private theorem p4919x5_8 : Sum (page 4919) 160 96 15960 := join (a:=160) (n:=32) (m:=64) (z:=6591) (w:=9369) p4919x5_6 p4919x6_8
private theorem p4919x8_9 : Sum (page 4919) 256 32 79742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4919x9_10 : Sum (page 4919) 288 32 (-141524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4919x10_11 : Sum (page 4919) 320 15 (-63150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4919x9_11 : Sum (page 4919) 288 47 (-204674) := join (a:=288) (n:=32) (m:=15) (z:=(-141524)) (w:=(-63150)) p4919x9_10 p4919x10_11
private theorem p4919x8_11 : Sum (page 4919) 256 79 (-124932) := join (a:=256) (n:=32) (m:=47) (z:=79742) (w:=(-204674)) p4919x8_9 p4919x9_11
private theorem p4919x5_11 : Sum (page 4919) 160 175 (-108972) := join (a:=160) (n:=96) (m:=79) (z:=15960) (w:=(-124932)) p4919x5_8 p4919x8_11
private theorem p4919x0_11 : Sum (page 4919) 0 335 (-108381) := join (a:=0) (n:=160) (m:=175) (z:=591) (w:=(-108972)) p4919x0_5 p4919x5_11
private theorem r4919 : Mixed 4919 4920 := rect_one (certify (K:=592) (blocks:=335) (s:=(-4690)) (t:=(-108381)) (by decide +kernel) s4919x0_4 p4919x0_11 (by decide +kernel))
private theorem g4919 : Mixed 4920 4931 := from_sparse (skip_interval (n:=11) (w:=0x80640068083204048080e08) (by decide +kernel))
private theorem s4931x0_1 : Sum (candidate 4931) 1 192 510 := checked (by decide +kernel)
private theorem s4931x1_2 : Sum (candidate 4931) 193 192 (-2759) := checked (by decide +kernel)
private theorem s4931x0_2 : Sum (candidate 4931) 1 384 (-2249) := join (a:=1) (n:=192) (m:=192) (z:=510) (w:=(-2759)) s4931x0_1 s4931x1_2
private theorem s4931x2_3 : Sum (candidate 4931) 385 192 824 := checked (by decide +kernel)
private theorem s4931x3_4 : Sum (candidate 4931) 577 16 (-3307) := checked (by decide +kernel)
private theorem s4931x2_4 : Sum (candidate 4931) 385 208 (-2483) := join (a:=385) (n:=192) (m:=16) (z:=824) (w:=(-3307)) s4931x2_3 s4931x3_4
private theorem s4931x0_4 : Sum (candidate 4931) 1 592 (-4732) := join (a:=1) (n:=384) (m:=208) (z:=(-2249)) (w:=(-2483)) s4931x0_2 s4931x2_4
private theorem p4931x0_1 : Sum (page 4931) 0 32 186852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4931x1_2 : Sum (page 4931) 32 32 (-150525) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4931x0_2 : Sum (page 4931) 0 64 36327 := join (a:=0) (n:=32) (m:=32) (z:=186852) (w:=(-150525)) p4931x0_1 p4931x1_2
private theorem p4931x2_3 : Sum (page 4931) 64 32 (-192325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4931x3_4 : Sum (page 4931) 96 32 136395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4931x4_5 : Sum (page 4931) 128 32 20229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4931x3_5 : Sum (page 4931) 96 64 156624 := join (a:=96) (n:=32) (m:=32) (z:=136395) (w:=20229) p4931x3_4 p4931x4_5
private theorem p4931x2_5 : Sum (page 4931) 64 96 (-35701) := join (a:=64) (n:=32) (m:=64) (z:=(-192325)) (w:=156624) p4931x2_3 p4931x3_5
private theorem p4931x0_5 : Sum (page 4931) 0 160 626 := join (a:=0) (n:=64) (m:=96) (z:=36327) (w:=(-35701)) p4931x0_2 p4931x2_5
private theorem p4931x5_6 : Sum (page 4931) 160 32 6507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4931x6_7 : Sum (page 4931) 192 32 (-88869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4931x7_8 : Sum (page 4931) 224 32 98082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4931x6_8 : Sum (page 4931) 192 64 9213 := join (a:=192) (n:=32) (m:=32) (z:=(-88869)) (w:=98082) p4931x6_7 p4931x7_8
private theorem p4931x5_8 : Sum (page 4931) 160 96 15720 := join (a:=160) (n:=32) (m:=64) (z:=6507) (w:=9213) p4931x5_6 p4931x6_8
private theorem p4931x8_9 : Sum (page 4931) 256 32 79560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4931x9_10 : Sum (page 4931) 288 32 (-141234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4931x10_11 : Sum (page 4931) 320 14 (-60643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4931x9_11 : Sum (page 4931) 288 46 (-201877) := join (a:=288) (n:=32) (m:=14) (z:=(-141234)) (w:=(-60643)) p4931x9_10 p4931x10_11
private theorem p4931x8_11 : Sum (page 4931) 256 78 (-122317) := join (a:=256) (n:=32) (m:=46) (z:=79560) (w:=(-201877)) p4931x8_9 p4931x9_11
private theorem p4931x5_11 : Sum (page 4931) 160 174 (-106597) := join (a:=160) (n:=96) (m:=78) (z:=15720) (w:=(-122317)) p4931x5_8 p4931x8_11
private theorem p4931x0_11 : Sum (page 4931) 0 334 (-105971) := join (a:=0) (n:=160) (m:=174) (z:=626) (w:=(-106597)) p4931x0_5 p4931x5_11
private theorem r4931 : Mixed 4931 4932 := rect_one (certify (K:=592) (blocks:=334) (s:=(-4732)) (t:=(-105971)) (by decide +kernel) s4931x0_4 p4931x0_11 (by decide +kernel))
private theorem g4931 : Mixed 4932 4933 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s4933x0_1 : Sum (candidate 4933) 1 192 771 := checked (by decide +kernel)
private theorem s4933x1_2 : Sum (candidate 4933) 193 192 (-3116) := checked (by decide +kernel)
private theorem s4933x0_2 : Sum (candidate 4933) 1 384 (-2345) := join (a:=1) (n:=192) (m:=192) (z:=771) (w:=(-3116)) s4933x0_1 s4933x1_2
private theorem s4933x2_3 : Sum (candidate 4933) 385 192 707 := checked (by decide +kernel)
private theorem s4933x3_4 : Sum (candidate 4933) 577 16 (-3281) := checked (by decide +kernel)
private theorem s4933x2_4 : Sum (candidate 4933) 385 208 (-2574) := join (a:=385) (n:=192) (m:=16) (z:=707) (w:=(-3281)) s4933x2_3 s4933x3_4
private theorem s4933x0_4 : Sum (candidate 4933) 1 592 (-4919) := join (a:=1) (n:=384) (m:=208) (z:=(-2345)) (w:=(-2574)) s4933x0_2 s4933x2_4
private theorem p4933x0_1 : Sum (page 4933) 0 32 186741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4933x1_2 : Sum (page 4933) 32 32 (-150507) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4933x0_2 : Sum (page 4933) 0 64 36234 := join (a:=0) (n:=32) (m:=32) (z:=186741) (w:=(-150507)) p4933x0_1 p4933x1_2
private theorem p4933x2_3 : Sum (page 4933) 64 32 (-192272) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4933x3_4 : Sum (page 4933) 96 32 136392 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4933x4_5 : Sum (page 4933) 128 32 20299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4933x3_5 : Sum (page 4933) 96 64 156691 := join (a:=96) (n:=32) (m:=32) (z:=136392) (w:=20299) p4933x3_4 p4933x4_5
private theorem p4933x2_5 : Sum (page 4933) 64 96 (-35581) := join (a:=64) (n:=32) (m:=64) (z:=(-192272)) (w:=156691) p4933x2_3 p4933x3_5
private theorem p4933x0_5 : Sum (page 4933) 0 160 653 := join (a:=0) (n:=64) (m:=96) (z:=36234) (w:=(-35581)) p4933x0_2 p4933x2_5
private theorem p4933x5_6 : Sum (page 4933) 160 32 6598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4933x6_7 : Sum (page 4933) 192 32 (-88811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4933x7_8 : Sum (page 4933) 224 32 98001 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4933x6_8 : Sum (page 4933) 192 64 9190 := join (a:=192) (n:=32) (m:=32) (z:=(-88811)) (w:=98001) p4933x6_7 p4933x7_8
private theorem p4933x5_8 : Sum (page 4933) 160 96 15788 := join (a:=160) (n:=32) (m:=64) (z:=6598) (w:=9190) p4933x5_6 p4933x6_8
private theorem p4933x8_9 : Sum (page 4933) 256 32 79503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4933x9_10 : Sum (page 4933) 288 32 (-141160) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4933x10_11 : Sum (page 4933) 320 14 (-60568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4933x9_11 : Sum (page 4933) 288 46 (-201728) := join (a:=288) (n:=32) (m:=14) (z:=(-141160)) (w:=(-60568)) p4933x9_10 p4933x10_11
private theorem p4933x8_11 : Sum (page 4933) 256 78 (-122225) := join (a:=256) (n:=32) (m:=46) (z:=79503) (w:=(-201728)) p4933x8_9 p4933x9_11
private theorem p4933x5_11 : Sum (page 4933) 160 174 (-106437) := join (a:=160) (n:=96) (m:=78) (z:=15788) (w:=(-122225)) p4933x5_8 p4933x8_11
private theorem p4933x0_11 : Sum (page 4933) 0 334 (-105784) := join (a:=0) (n:=160) (m:=174) (z:=653) (w:=(-106437)) p4933x0_5 p4933x5_11
private theorem r4933 : Mixed 4933 4934 := rect_one (certify (K:=592) (blocks:=334) (s:=(-4919)) (t:=(-105784)) (by decide +kernel) s4933x0_4 p4933x0_11 (by decide +kernel))
private theorem g4933 : Mixed 4934 4937 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s4937x0_1 : Sum (candidate 4937) 1 192 634 := checked (by decide +kernel)
private theorem s4937x1_2 : Sum (candidate 4937) 193 192 (-2807) := checked (by decide +kernel)
private theorem s4937x0_2 : Sum (candidate 4937) 1 384 (-2173) := join (a:=1) (n:=192) (m:=192) (z:=634) (w:=(-2807)) s4937x0_1 s4937x1_2
private theorem s4937x2_3 : Sum (candidate 4937) 385 192 616 := checked (by decide +kernel)
private theorem s4937x3_4 : Sum (candidate 4937) 577 16 (-3298) := checked (by decide +kernel)
private theorem s4937x2_4 : Sum (candidate 4937) 385 208 (-2682) := join (a:=385) (n:=192) (m:=16) (z:=616) (w:=(-3298)) s4937x2_3 s4937x3_4
private theorem s4937x0_4 : Sum (candidate 4937) 1 592 (-4855) := join (a:=1) (n:=384) (m:=208) (z:=(-2173)) (w:=(-2682)) s4937x0_2 s4937x2_4
private theorem p4937x0_1 : Sum (page 4937) 0 32 186567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4937x1_2 : Sum (page 4937) 32 32 (-150346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4937x0_2 : Sum (page 4937) 0 64 36221 := join (a:=0) (n:=32) (m:=32) (z:=186567) (w:=(-150346)) p4937x0_1 p4937x1_2
private theorem p4937x2_3 : Sum (page 4937) 64 32 (-192149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4937x3_4 : Sum (page 4937) 96 32 136215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4937x4_5 : Sum (page 4937) 128 32 20251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4937x3_5 : Sum (page 4937) 96 64 156466 := join (a:=96) (n:=32) (m:=32) (z:=136215) (w:=20251) p4937x3_4 p4937x4_5
private theorem p4937x2_5 : Sum (page 4937) 64 96 (-35683) := join (a:=64) (n:=32) (m:=64) (z:=(-192149)) (w:=156466) p4937x2_3 p4937x3_5
private theorem p4937x0_5 : Sum (page 4937) 0 160 538 := join (a:=0) (n:=64) (m:=96) (z:=36221) (w:=(-35683)) p4937x0_2 p4937x2_5
private theorem p4937x5_6 : Sum (page 4937) 160 32 6569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4937x6_7 : Sum (page 4937) 192 32 (-88733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4937x7_8 : Sum (page 4937) 224 32 97905 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4937x6_8 : Sum (page 4937) 192 64 9172 := join (a:=192) (n:=32) (m:=32) (z:=(-88733)) (w:=97905) p4937x6_7 p4937x7_8
private theorem p4937x5_8 : Sum (page 4937) 160 96 15741 := join (a:=160) (n:=32) (m:=64) (z:=6569) (w:=9172) p4937x5_6 p4937x6_8
private theorem p4937x8_9 : Sum (page 4937) 256 32 79462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4937x9_10 : Sum (page 4937) 288 32 (-141035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4937x10_11 : Sum (page 4937) 320 14 (-60554) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4937x9_11 : Sum (page 4937) 288 46 (-201589) := join (a:=288) (n:=32) (m:=14) (z:=(-141035)) (w:=(-60554)) p4937x9_10 p4937x10_11
private theorem p4937x8_11 : Sum (page 4937) 256 78 (-122127) := join (a:=256) (n:=32) (m:=46) (z:=79462) (w:=(-201589)) p4937x8_9 p4937x9_11
private theorem p4937x5_11 : Sum (page 4937) 160 174 (-106386) := join (a:=160) (n:=96) (m:=78) (z:=15741) (w:=(-122127)) p4937x5_8 p4937x8_11
private theorem p4937x0_11 : Sum (page 4937) 0 334 (-105848) := join (a:=0) (n:=160) (m:=174) (z:=538) (w:=(-106386)) p4937x0_5 p4937x5_11
private theorem r4937 : Mixed 4937 4938 := rect_one (certify (K:=592) (blocks:=334) (s:=(-4855)) (t:=(-105848)) (by decide +kernel) s4937x0_4 p4937x0_11 (by decide +kernel))
private theorem g4937 : Mixed 4938 4943 := from_sparse (skip_interval (n:=5) (w:=0x21e8101602) (by decide +kernel))
private theorem s4943x0_1 : Sum (candidate 4943) 1 192 719 := checked (by decide +kernel)
private theorem s4943x1_2 : Sum (candidate 4943) 193 192 (-3147) := checked (by decide +kernel)
private theorem s4943x0_2 : Sum (candidate 4943) 1 384 (-2428) := join (a:=1) (n:=192) (m:=192) (z:=719) (w:=(-3147)) s4943x0_1 s4943x1_2
private theorem s4943x2_3 : Sum (candidate 4943) 385 192 575 := checked (by decide +kernel)
private theorem s4943x3_4 : Sum (candidate 4943) 577 15 (-3049) := checked (by decide +kernel)
private theorem s4943x2_4 : Sum (candidate 4943) 385 207 (-2474) := join (a:=385) (n:=192) (m:=15) (z:=575) (w:=(-3049)) s4943x2_3 s4943x3_4
private theorem s4943x0_4 : Sum (candidate 4943) 1 591 (-4902) := join (a:=1) (n:=384) (m:=207) (z:=(-2428)) (w:=(-2474)) s4943x0_2 s4943x2_4
private theorem p4943x0_1 : Sum (page 4943) 0 32 186336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4943x1_2 : Sum (page 4943) 32 32 (-150233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4943x0_2 : Sum (page 4943) 0 64 36103 := join (a:=0) (n:=32) (m:=32) (z:=186336) (w:=(-150233)) p4943x0_1 p4943x1_2
private theorem p4943x2_3 : Sum (page 4943) 64 32 (-191856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4943x3_4 : Sum (page 4943) 96 32 136135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4943x4_5 : Sum (page 4943) 128 32 20237 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4943x3_5 : Sum (page 4943) 96 64 156372 := join (a:=96) (n:=32) (m:=32) (z:=136135) (w:=20237) p4943x3_4 p4943x4_5
private theorem p4943x2_5 : Sum (page 4943) 64 96 (-35484) := join (a:=64) (n:=32) (m:=64) (z:=(-191856)) (w:=156372) p4943x2_3 p4943x3_5
private theorem p4943x0_5 : Sum (page 4943) 0 160 619 := join (a:=0) (n:=64) (m:=96) (z:=36103) (w:=(-35484)) p4943x0_2 p4943x2_5
private theorem p4943x5_6 : Sum (page 4943) 160 32 6565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4943x6_7 : Sum (page 4943) 192 32 (-88621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4943x7_8 : Sum (page 4943) 224 32 97818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4943x6_8 : Sum (page 4943) 192 64 9197 := join (a:=192) (n:=32) (m:=32) (z:=(-88621)) (w:=97818) p4943x6_7 p4943x7_8
private theorem p4943x5_8 : Sum (page 4943) 160 96 15762 := join (a:=160) (n:=32) (m:=64) (z:=6565) (w:=9197) p4943x5_6 p4943x6_8
private theorem p4943x8_9 : Sum (page 4943) 256 32 79360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4943x9_10 : Sum (page 4943) 288 32 (-140911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4943x10_11 : Sum (page 4943) 320 14 (-60444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4943x9_11 : Sum (page 4943) 288 46 (-201355) := join (a:=288) (n:=32) (m:=14) (z:=(-140911)) (w:=(-60444)) p4943x9_10 p4943x10_11
private theorem p4943x8_11 : Sum (page 4943) 256 78 (-121995) := join (a:=256) (n:=32) (m:=46) (z:=79360) (w:=(-201355)) p4943x8_9 p4943x9_11
private theorem p4943x5_11 : Sum (page 4943) 160 174 (-106233) := join (a:=160) (n:=96) (m:=78) (z:=15762) (w:=(-121995)) p4943x5_8 p4943x8_11
private theorem p4943x0_11 : Sum (page 4943) 0 334 (-105614) := join (a:=0) (n:=160) (m:=174) (z:=619) (w:=(-106233)) p4943x0_5 p4943x5_11
private theorem r4943 : Mixed 4943 4944 := rect_one (certify (K:=591) (blocks:=334) (s:=(-4902)) (t:=(-105614)) (by decide +kernel) s4943x0_4 p4943x0_11 (by decide +kernel))
private theorem g4943 : Mixed 4944 4951 := from_sparse (skip_interval (n:=7) (w:=0x86204018080a10) (by decide +kernel))
private theorem s4951x0_1 : Sum (candidate 4951) 1 192 638 := checked (by decide +kernel)
private theorem s4951x1_2 : Sum (candidate 4951) 193 192 (-3375) := checked (by decide +kernel)
private theorem s4951x0_2 : Sum (candidate 4951) 1 384 (-2737) := join (a:=1) (n:=192) (m:=192) (z:=638) (w:=(-3375)) s4951x0_1 s4951x1_2
private theorem s4951x2_3 : Sum (candidate 4951) 385 192 538 := checked (by decide +kernel)
private theorem s4951x3_4 : Sum (candidate 4951) 577 14 (-2810) := checked (by decide +kernel)
private theorem s4951x2_4 : Sum (candidate 4951) 385 206 (-2272) := join (a:=385) (n:=192) (m:=14) (z:=538) (w:=(-2810)) s4951x2_3 s4951x3_4
private theorem s4951x0_4 : Sum (candidate 4951) 1 590 (-5009) := join (a:=1) (n:=384) (m:=206) (z:=(-2737)) (w:=(-2272)) s4951x0_2 s4951x2_4
private theorem p4951x0_1 : Sum (page 4951) 0 32 186089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4951x1_2 : Sum (page 4951) 32 32 (-149925) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4951x0_2 : Sum (page 4951) 0 64 36164 := join (a:=0) (n:=32) (m:=32) (z:=186089) (w:=(-149925)) p4951x0_1 p4951x1_2
private theorem p4951x2_3 : Sum (page 4951) 64 32 (-191547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4951x3_4 : Sum (page 4951) 96 32 135776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4951x4_5 : Sum (page 4951) 128 32 20186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4951x3_5 : Sum (page 4951) 96 64 155962 := join (a:=96) (n:=32) (m:=32) (z:=135776) (w:=20186) p4951x3_4 p4951x4_5
private theorem p4951x2_5 : Sum (page 4951) 64 96 (-35585) := join (a:=64) (n:=32) (m:=64) (z:=(-191547)) (w:=155962) p4951x2_3 p4951x3_5
private theorem p4951x0_5 : Sum (page 4951) 0 160 579 := join (a:=0) (n:=64) (m:=96) (z:=36164) (w:=(-35585)) p4951x0_2 p4951x2_5
private theorem p4951x5_6 : Sum (page 4951) 160 32 6614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4951x6_7 : Sum (page 4951) 192 32 (-88450) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4951x7_8 : Sum (page 4951) 224 32 97678 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4951x6_8 : Sum (page 4951) 192 64 9228 := join (a:=192) (n:=32) (m:=32) (z:=(-88450)) (w:=97678) p4951x6_7 p4951x7_8
private theorem p4951x5_8 : Sum (page 4951) 160 96 15842 := join (a:=160) (n:=32) (m:=64) (z:=6614) (w:=9228) p4951x5_6 p4951x6_8
private theorem p4951x8_9 : Sum (page 4951) 256 32 79285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4951x9_10 : Sum (page 4951) 288 32 (-140669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4951x10_11 : Sum (page 4951) 320 14 (-60357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4951x9_11 : Sum (page 4951) 288 46 (-201026) := join (a:=288) (n:=32) (m:=14) (z:=(-140669)) (w:=(-60357)) p4951x9_10 p4951x10_11
private theorem p4951x8_11 : Sum (page 4951) 256 78 (-121741) := join (a:=256) (n:=32) (m:=46) (z:=79285) (w:=(-201026)) p4951x8_9 p4951x9_11
private theorem p4951x5_11 : Sum (page 4951) 160 174 (-105899) := join (a:=160) (n:=96) (m:=78) (z:=15842) (w:=(-121741)) p4951x5_8 p4951x8_11
private theorem p4951x0_11 : Sum (page 4951) 0 334 (-105320) := join (a:=0) (n:=160) (m:=174) (z:=579) (w:=(-105899)) p4951x0_5 p4951x5_11
private theorem r4951 : Mixed 4951 4952 := rect_one (certify (K:=590) (blocks:=334) (s:=(-5009)) (t:=(-105320)) (by decide +kernel) s4951x0_4 p4951x0_11 (by decide +kernel))
private theorem g4951 : Mixed 4952 4957 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s4957x0_1 : Sum (candidate 4957) 1 192 908 := checked (by decide +kernel)
private theorem s4957x1_2 : Sum (candidate 4957) 193 192 (-3507) := checked (by decide +kernel)
private theorem s4957x0_2 : Sum (candidate 4957) 1 384 (-2599) := join (a:=1) (n:=192) (m:=192) (z:=908) (w:=(-3507)) s4957x0_1 s4957x1_2
private theorem s4957x2_3 : Sum (candidate 4957) 385 192 437 := checked (by decide +kernel)
private theorem s4957x3_4 : Sum (candidate 4957) 577 15 (-2953) := checked (by decide +kernel)
private theorem s4957x2_4 : Sum (candidate 4957) 385 207 (-2516) := join (a:=385) (n:=192) (m:=15) (z:=437) (w:=(-2953)) s4957x2_3 s4957x3_4
private theorem s4957x0_4 : Sum (candidate 4957) 1 591 (-5115) := join (a:=1) (n:=384) (m:=207) (z:=(-2599)) (w:=(-2516)) s4957x0_2 s4957x2_4
private theorem p4957x0_1 : Sum (page 4957) 0 32 185822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4957x1_2 : Sum (page 4957) 32 32 (-149742) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4957x0_2 : Sum (page 4957) 0 64 36080 := join (a:=0) (n:=32) (m:=32) (z:=185822) (w:=(-149742)) p4957x0_1 p4957x1_2
private theorem p4957x2_3 : Sum (page 4957) 64 32 (-191331) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4957x3_4 : Sum (page 4957) 96 32 135768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4957x4_5 : Sum (page 4957) 128 32 20179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4957x3_5 : Sum (page 4957) 96 64 155947 := join (a:=96) (n:=32) (m:=32) (z:=135768) (w:=20179) p4957x3_4 p4957x4_5
private theorem p4957x2_5 : Sum (page 4957) 64 96 (-35384) := join (a:=64) (n:=32) (m:=64) (z:=(-191331)) (w:=155947) p4957x2_3 p4957x3_5
private theorem p4957x0_5 : Sum (page 4957) 0 160 696 := join (a:=0) (n:=64) (m:=96) (z:=36080) (w:=(-35384)) p4957x0_2 p4957x2_5
private theorem p4957x5_6 : Sum (page 4957) 160 32 6468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4957x6_7 : Sum (page 4957) 192 32 (-88446) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4957x7_8 : Sum (page 4957) 224 32 97568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4957x6_8 : Sum (page 4957) 192 64 9122 := join (a:=192) (n:=32) (m:=32) (z:=(-88446)) (w:=97568) p4957x6_7 p4957x7_8
private theorem p4957x5_8 : Sum (page 4957) 160 96 15590 := join (a:=160) (n:=32) (m:=64) (z:=6468) (w:=9122) p4957x5_6 p4957x6_8
private theorem p4957x8_9 : Sum (page 4957) 256 32 79170 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4957x9_10 : Sum (page 4957) 288 32 (-140522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4957x10_11 : Sum (page 4957) 320 13 (-56789) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4957x9_11 : Sum (page 4957) 288 45 (-197311) := join (a:=288) (n:=32) (m:=13) (z:=(-140522)) (w:=(-56789)) p4957x9_10 p4957x10_11
private theorem p4957x8_11 : Sum (page 4957) 256 77 (-118141) := join (a:=256) (n:=32) (m:=45) (z:=79170) (w:=(-197311)) p4957x8_9 p4957x9_11
private theorem p4957x5_11 : Sum (page 4957) 160 173 (-102551) := join (a:=160) (n:=96) (m:=77) (z:=15590) (w:=(-118141)) p4957x5_8 p4957x8_11
private theorem p4957x0_11 : Sum (page 4957) 0 333 (-101855) := join (a:=0) (n:=160) (m:=173) (z:=696) (w:=(-102551)) p4957x0_5 p4957x5_11
private theorem r4957 : Mixed 4957 4958 := rect_one (certify (K:=591) (blocks:=333) (s:=(-5115)) (t:=(-101855)) (by decide +kernel) s4957x0_4 p4957x0_11 (by decide +kernel))
private theorem g4957 : Mixed 4958 4967 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02148801202) (by decide +kernel))
private theorem s4967x0_1 : Sum (candidate 4967) 1 192 831 := checked (by decide +kernel)
private theorem s4967x1_2 : Sum (candidate 4967) 193 192 (-3421) := checked (by decide +kernel)
private theorem s4967x0_2 : Sum (candidate 4967) 1 384 (-2590) := join (a:=1) (n:=192) (m:=192) (z:=831) (w:=(-3421)) s4967x0_1 s4967x1_2
private theorem s4967x2_3 : Sum (candidate 4967) 385 192 255 := checked (by decide +kernel)
private theorem s4967x3_4 : Sum (candidate 4967) 577 14 (-2751) := checked (by decide +kernel)
private theorem s4967x2_4 : Sum (candidate 4967) 385 206 (-2496) := join (a:=385) (n:=192) (m:=14) (z:=255) (w:=(-2751)) s4967x2_3 s4967x3_4
private theorem s4967x0_4 : Sum (candidate 4967) 1 590 (-5086) := join (a:=1) (n:=384) (m:=206) (z:=(-2590)) (w:=(-2496)) s4967x0_2 s4967x2_4
private theorem p4967x0_1 : Sum (page 4967) 0 32 185454 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4967x1_2 : Sum (page 4967) 32 32 (-149411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4967x0_2 : Sum (page 4967) 0 64 36043 := join (a:=0) (n:=32) (m:=32) (z:=185454) (w:=(-149411)) p4967x0_1 p4967x1_2
private theorem p4967x2_3 : Sum (page 4967) 64 32 (-191026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4967x3_4 : Sum (page 4967) 96 32 135435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4967x4_5 : Sum (page 4967) 128 32 20156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4967x3_5 : Sum (page 4967) 96 64 155591 := join (a:=96) (n:=32) (m:=32) (z:=135435) (w:=20156) p4967x3_4 p4967x4_5
private theorem p4967x2_5 : Sum (page 4967) 64 96 (-35435) := join (a:=64) (n:=32) (m:=64) (z:=(-191026)) (w:=155591) p4967x2_3 p4967x3_5
private theorem p4967x0_5 : Sum (page 4967) 0 160 608 := join (a:=0) (n:=64) (m:=96) (z:=36043) (w:=(-35435)) p4967x0_2 p4967x2_5
private theorem p4967x5_6 : Sum (page 4967) 160 32 6547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4967x6_7 : Sum (page 4967) 192 32 (-88223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4967x7_8 : Sum (page 4967) 224 32 97285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4967x6_8 : Sum (page 4967) 192 64 9062 := join (a:=192) (n:=32) (m:=32) (z:=(-88223)) (w:=97285) p4967x6_7 p4967x7_8
private theorem p4967x5_8 : Sum (page 4967) 160 96 15609 := join (a:=160) (n:=32) (m:=64) (z:=6547) (w:=9062) p4967x5_6 p4967x6_8
private theorem p4967x8_9 : Sum (page 4967) 256 32 78939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4967x9_10 : Sum (page 4967) 288 32 (-140199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4967x10_11 : Sum (page 4967) 320 13 (-56660) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4967x9_11 : Sum (page 4967) 288 45 (-196859) := join (a:=288) (n:=32) (m:=13) (z:=(-140199)) (w:=(-56660)) p4967x9_10 p4967x10_11
private theorem p4967x8_11 : Sum (page 4967) 256 77 (-117920) := join (a:=256) (n:=32) (m:=45) (z:=78939) (w:=(-196859)) p4967x8_9 p4967x9_11
private theorem p4967x5_11 : Sum (page 4967) 160 173 (-102311) := join (a:=160) (n:=96) (m:=77) (z:=15609) (w:=(-117920)) p4967x5_8 p4967x8_11
private theorem p4967x0_11 : Sum (page 4967) 0 333 (-101703) := join (a:=0) (n:=160) (m:=173) (z:=608) (w:=(-102311)) p4967x0_5 p4967x5_11
private theorem r4967 : Mixed 4967 4968 := rect_one (certify (K:=590) (blocks:=333) (s:=(-5086)) (t:=(-101703)) (by decide +kernel) s4967x0_4 p4967x0_11 (by decide +kernel))
private theorem g4967 : Mixed 4968 4969 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s4969x0_1 : Sum (candidate 4969) 1 192 1008 := checked (by decide +kernel)
private theorem s4969x1_2 : Sum (candidate 4969) 193 192 (-3729) := checked (by decide +kernel)
private theorem s4969x0_2 : Sum (candidate 4969) 1 384 (-2721) := join (a:=1) (n:=192) (m:=192) (z:=1008) (w:=(-3729)) s4969x0_1 s4969x1_2
private theorem s4969x2_3 : Sum (candidate 4969) 385 192 226 := checked (by decide +kernel)
private theorem s4969x3_4 : Sum (candidate 4969) 577 14 (-2762) := checked (by decide +kernel)
private theorem s4969x2_4 : Sum (candidate 4969) 385 206 (-2536) := join (a:=385) (n:=192) (m:=14) (z:=226) (w:=(-2762)) s4969x2_3 s4969x3_4
private theorem s4969x0_4 : Sum (candidate 4969) 1 590 (-5257) := join (a:=1) (n:=384) (m:=206) (z:=(-2721)) (w:=(-2536)) s4969x0_2 s4969x2_4
private theorem p4969x0_1 : Sum (page 4969) 0 32 185362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4969x1_2 : Sum (page 4969) 32 32 (-149391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4969x0_2 : Sum (page 4969) 0 64 35971 := join (a:=0) (n:=32) (m:=32) (z:=185362) (w:=(-149391)) p4969x0_1 p4969x1_2
private theorem p4969x2_3 : Sum (page 4969) 64 32 (-190960) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4969x3_4 : Sum (page 4969) 96 32 135413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4969x4_5 : Sum (page 4969) 128 32 20128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4969x3_5 : Sum (page 4969) 96 64 155541 := join (a:=96) (n:=32) (m:=32) (z:=135413) (w:=20128) p4969x3_4 p4969x4_5
private theorem p4969x2_5 : Sum (page 4969) 64 96 (-35419) := join (a:=64) (n:=32) (m:=64) (z:=(-190960)) (w:=155541) p4969x2_3 p4969x3_5
private theorem p4969x0_5 : Sum (page 4969) 0 160 552 := join (a:=0) (n:=64) (m:=96) (z:=35971) (w:=(-35419)) p4969x0_2 p4969x2_5
private theorem p4969x5_6 : Sum (page 4969) 160 32 6555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4969x6_7 : Sum (page 4969) 192 32 (-88133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4969x7_8 : Sum (page 4969) 224 32 97292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4969x6_8 : Sum (page 4969) 192 64 9159 := join (a:=192) (n:=32) (m:=32) (z:=(-88133)) (w:=97292) p4969x6_7 p4969x7_8
private theorem p4969x5_8 : Sum (page 4969) 160 96 15714 := join (a:=160) (n:=32) (m:=64) (z:=6555) (w:=9159) p4969x5_6 p4969x6_8
private theorem p4969x8_9 : Sum (page 4969) 256 32 79000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4969x9_10 : Sum (page 4969) 288 32 (-140181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4969x10_11 : Sum (page 4969) 320 13 (-56617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4969x9_11 : Sum (page 4969) 288 45 (-196798) := join (a:=288) (n:=32) (m:=13) (z:=(-140181)) (w:=(-56617)) p4969x9_10 p4969x10_11
private theorem p4969x8_11 : Sum (page 4969) 256 77 (-117798) := join (a:=256) (n:=32) (m:=45) (z:=79000) (w:=(-196798)) p4969x8_9 p4969x9_11
private theorem p4969x5_11 : Sum (page 4969) 160 173 (-102084) := join (a:=160) (n:=96) (m:=77) (z:=15714) (w:=(-117798)) p4969x5_8 p4969x8_11
private theorem p4969x0_11 : Sum (page 4969) 0 333 (-101532) := join (a:=0) (n:=160) (m:=173) (z:=552) (w:=(-102084)) p4969x0_5 p4969x5_11
private theorem r4969 : Mixed 4969 4970 := rect_one (certify (K:=590) (blocks:=333) (s:=(-5257)) (t:=(-101532)) (by decide +kernel) s4969x0_4 p4969x0_11 (by decide +kernel))
private theorem g4969 : Mixed 4970 4973 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s4973x0_1 : Sum (candidate 4973) 1 192 1270 := checked (by decide +kernel)
private theorem s4973x1_2 : Sum (candidate 4973) 193 192 (-3893) := checked (by decide +kernel)
private theorem s4973x0_2 : Sum (candidate 4973) 1 384 (-2623) := join (a:=1) (n:=192) (m:=192) (z:=1270) (w:=(-3893)) s4973x0_1 s4973x1_2
private theorem s4973x2_3 : Sum (candidate 4973) 385 192 178 := checked (by decide +kernel)
private theorem s4973x3_4 : Sum (candidate 4973) 577 13 (-2555) := checked (by decide +kernel)
private theorem s4973x2_4 : Sum (candidate 4973) 385 205 (-2377) := join (a:=385) (n:=192) (m:=13) (z:=178) (w:=(-2555)) s4973x2_3 s4973x3_4
private theorem s4973x0_4 : Sum (candidate 4973) 1 589 (-5000) := join (a:=1) (n:=384) (m:=205) (z:=(-2623)) (w:=(-2377)) s4973x0_2 s4973x2_4
private theorem p4973x0_1 : Sum (page 4973) 0 32 185213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4973x1_2 : Sum (page 4973) 32 32 (-149264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4973x0_2 : Sum (page 4973) 0 64 35949 := join (a:=0) (n:=32) (m:=32) (z:=185213) (w:=(-149264)) p4973x0_1 p4973x1_2
private theorem p4973x2_3 : Sum (page 4973) 64 32 (-190761) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4973x3_4 : Sum (page 4973) 96 32 135223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4973x4_5 : Sum (page 4973) 128 32 20112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4973x3_5 : Sum (page 4973) 96 64 155335 := join (a:=96) (n:=32) (m:=32) (z:=135223) (w:=20112) p4973x3_4 p4973x4_5
private theorem p4973x2_5 : Sum (page 4973) 64 96 (-35426) := join (a:=64) (n:=32) (m:=64) (z:=(-190761)) (w:=155335) p4973x2_3 p4973x3_5
private theorem p4973x0_5 : Sum (page 4973) 0 160 523 := join (a:=0) (n:=64) (m:=96) (z:=35949) (w:=(-35426)) p4973x0_2 p4973x2_5
private theorem p4973x5_6 : Sum (page 4973) 160 32 6542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4973x6_7 : Sum (page 4973) 192 32 (-88099) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4973x7_8 : Sum (page 4973) 224 32 97208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4973x6_8 : Sum (page 4973) 192 64 9109 := join (a:=192) (n:=32) (m:=32) (z:=(-88099)) (w:=97208) p4973x6_7 p4973x7_8
private theorem p4973x5_8 : Sum (page 4973) 160 96 15651 := join (a:=160) (n:=32) (m:=64) (z:=6542) (w:=9109) p4973x5_6 p4973x6_8
private theorem p4973x8_9 : Sum (page 4973) 256 32 78876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4973x9_10 : Sum (page 4973) 288 32 (-140041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4973x10_11 : Sum (page 4973) 320 13 (-56617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4973x9_11 : Sum (page 4973) 288 45 (-196658) := join (a:=288) (n:=32) (m:=13) (z:=(-140041)) (w:=(-56617)) p4973x9_10 p4973x10_11
private theorem p4973x8_11 : Sum (page 4973) 256 77 (-117782) := join (a:=256) (n:=32) (m:=45) (z:=78876) (w:=(-196658)) p4973x8_9 p4973x9_11
private theorem p4973x5_11 : Sum (page 4973) 160 173 (-102131) := join (a:=160) (n:=96) (m:=77) (z:=15651) (w:=(-117782)) p4973x5_8 p4973x8_11
private theorem p4973x0_11 : Sum (page 4973) 0 333 (-101608) := join (a:=0) (n:=160) (m:=173) (z:=523) (w:=(-102131)) p4973x0_5 p4973x5_11
private theorem r4973 : Mixed 4973 4974 := rect_one (certify (K:=589) (blocks:=333) (s:=(-5000)) (t:=(-101608)) (by decide +kernel) s4973x0_4 p4973x0_11 (by decide +kernel))
private theorem g4973 : Mixed 4974 4987 := from_sparse (skip_interval (n:=13) (w:=0x2028200602088101a02048403202) (by decide +kernel))
private theorem s4987x0_1 : Sum (candidate 4987) 1 192 1219 := checked (by decide +kernel)
private theorem s4987x1_2 : Sum (candidate 4987) 193 192 (-3987) := checked (by decide +kernel)
private theorem s4987x0_2 : Sum (candidate 4987) 1 384 (-2768) := join (a:=1) (n:=192) (m:=192) (z:=1219) (w:=(-3987)) s4987x0_1 s4987x1_2
private theorem s4987x2_3 : Sum (candidate 4987) 385 192 (-51) := checked (by decide +kernel)
private theorem s4987x3_4 : Sum (candidate 4987) 577 13 (-2517) := checked (by decide +kernel)
private theorem s4987x2_4 : Sum (candidate 4987) 385 205 (-2568) := join (a:=385) (n:=192) (m:=13) (z:=(-51)) (w:=(-2517)) s4987x2_3 s4987x3_4
private theorem s4987x0_4 : Sum (candidate 4987) 1 589 (-5336) := join (a:=1) (n:=384) (m:=205) (z:=(-2768)) (w:=(-2568)) s4987x0_2 s4987x2_4
private theorem p4987x0_1 : Sum (page 4987) 0 32 184684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4987x1_2 : Sum (page 4987) 32 32 (-148877) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4987x0_2 : Sum (page 4987) 0 64 35807 := join (a:=0) (n:=32) (m:=32) (z:=184684) (w:=(-148877)) p4987x0_1 p4987x1_2
private theorem p4987x2_3 : Sum (page 4987) 64 32 (-190122) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4987x3_4 : Sum (page 4987) 96 32 134889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4987x4_5 : Sum (page 4987) 128 32 20030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4987x3_5 : Sum (page 4987) 96 64 154919 := join (a:=96) (n:=32) (m:=32) (z:=134889) (w:=20030) p4987x3_4 p4987x4_5
private theorem p4987x2_5 : Sum (page 4987) 64 96 (-35203) := join (a:=64) (n:=32) (m:=64) (z:=(-190122)) (w:=154919) p4987x2_3 p4987x3_5
private theorem p4987x0_5 : Sum (page 4987) 0 160 604 := join (a:=0) (n:=64) (m:=96) (z:=35807) (w:=(-35203)) p4987x0_2 p4987x2_5
private theorem p4987x5_6 : Sum (page 4987) 160 32 6521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4987x6_7 : Sum (page 4987) 192 32 (-87849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4987x7_8 : Sum (page 4987) 224 32 96975 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4987x6_8 : Sum (page 4987) 192 64 9126 := join (a:=192) (n:=32) (m:=32) (z:=(-87849)) (w:=96975) p4987x6_7 p4987x7_8
private theorem p4987x5_8 : Sum (page 4987) 160 96 15647 := join (a:=160) (n:=32) (m:=64) (z:=6521) (w:=9126) p4987x5_6 p4987x6_8
private theorem p4987x8_9 : Sum (page 4987) 256 32 78614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4987x9_10 : Sum (page 4987) 288 32 (-139667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4987x10_11 : Sum (page 4987) 320 12 (-41745) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4987x9_11 : Sum (page 4987) 288 44 (-181412) := join (a:=288) (n:=32) (m:=12) (z:=(-139667)) (w:=(-41745)) p4987x9_10 p4987x10_11
private theorem p4987x8_11 : Sum (page 4987) 256 76 (-102798) := join (a:=256) (n:=32) (m:=44) (z:=78614) (w:=(-181412)) p4987x8_9 p4987x9_11
private theorem p4987x5_11 : Sum (page 4987) 160 172 (-87151) := join (a:=160) (n:=96) (m:=76) (z:=15647) (w:=(-102798)) p4987x5_8 p4987x8_11
private theorem p4987x0_11 : Sum (page 4987) 0 332 (-86547) := join (a:=0) (n:=160) (m:=172) (z:=604) (w:=(-87151)) p4987x0_5 p4987x5_11
private theorem r4987 : Mixed 4987 4988 := rect_one (certify (K:=589) (blocks:=332) (s:=(-5336)) (t:=(-86547)) (by decide +kernel) s4987x0_4 p4987x0_11 (by decide +kernel))
private theorem g4987 : Mixed 4988 4993 := from_sparse (skip_interval (n:=5) (w:=0x27038080604) (by decide +kernel))
private theorem s4993x0_1 : Sum (candidate 4993) 1 192 1071 := checked (by decide +kernel)
private theorem s4993x1_2 : Sum (candidate 4993) 193 192 (-4177) := checked (by decide +kernel)
private theorem s4993x0_2 : Sum (candidate 4993) 1 384 (-3106) := join (a:=1) (n:=192) (m:=192) (z:=1071) (w:=(-4177)) s4993x0_1 s4993x1_2
private theorem s4993x2_3 : Sum (candidate 4993) 385 192 (-65) := checked (by decide +kernel)
private theorem s4993x3_4 : Sum (candidate 4993) 577 13 (-2437) := checked (by decide +kernel)
private theorem s4993x2_4 : Sum (candidate 4993) 385 205 (-2502) := join (a:=385) (n:=192) (m:=13) (z:=(-65)) (w:=(-2437)) s4993x2_3 s4993x3_4
private theorem s4993x0_4 : Sum (candidate 4993) 1 589 (-5608) := join (a:=1) (n:=384) (m:=205) (z:=(-3106)) (w:=(-2502)) s4993x0_2 s4993x2_4
private theorem p4993x0_1 : Sum (page 4993) 0 32 184490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4993x1_2 : Sum (page 4993) 32 32 (-148722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4993x0_2 : Sum (page 4993) 0 64 35768 := join (a:=0) (n:=32) (m:=32) (z:=184490) (w:=(-148722)) p4993x0_1 p4993x1_2
private theorem p4993x2_3 : Sum (page 4993) 64 32 (-189884) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4993x3_4 : Sum (page 4993) 96 32 134675 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4993x4_5 : Sum (page 4993) 128 32 20016 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4993x3_5 : Sum (page 4993) 96 64 154691 := join (a:=96) (n:=32) (m:=32) (z:=134675) (w:=20016) p4993x3_4 p4993x4_5
private theorem p4993x2_5 : Sum (page 4993) 64 96 (-35193) := join (a:=64) (n:=32) (m:=64) (z:=(-189884)) (w:=154691) p4993x2_3 p4993x3_5
private theorem p4993x0_5 : Sum (page 4993) 0 160 575 := join (a:=0) (n:=64) (m:=96) (z:=35768) (w:=(-35193)) p4993x0_2 p4993x2_5
private theorem p4993x5_6 : Sum (page 4993) 160 32 6512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4993x6_7 : Sum (page 4993) 192 32 (-87715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4993x7_8 : Sum (page 4993) 224 32 96885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4993x6_8 : Sum (page 4993) 192 64 9170 := join (a:=192) (n:=32) (m:=32) (z:=(-87715)) (w:=96885) p4993x6_7 p4993x7_8
private theorem p4993x5_8 : Sum (page 4993) 160 96 15682 := join (a:=160) (n:=32) (m:=64) (z:=6512) (w:=9170) p4993x5_6 p4993x6_8
private theorem p4993x8_9 : Sum (page 4993) 256 32 78603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4993x9_10 : Sum (page 4993) 288 32 (-139483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4993x10_11 : Sum (page 4993) 320 12 (-41652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4993x9_11 : Sum (page 4993) 288 44 (-181135) := join (a:=288) (n:=32) (m:=12) (z:=(-139483)) (w:=(-41652)) p4993x9_10 p4993x10_11
private theorem p4993x8_11 : Sum (page 4993) 256 76 (-102532) := join (a:=256) (n:=32) (m:=44) (z:=78603) (w:=(-181135)) p4993x8_9 p4993x9_11
private theorem p4993x5_11 : Sum (page 4993) 160 172 (-86850) := join (a:=160) (n:=96) (m:=76) (z:=15682) (w:=(-102532)) p4993x5_8 p4993x8_11
private theorem p4993x0_11 : Sum (page 4993) 0 332 (-86275) := join (a:=0) (n:=160) (m:=172) (z:=575) (w:=(-86850)) p4993x0_5 p4993x5_11
private theorem r4993 : Mixed 4993 4994 := rect_one (certify (K:=589) (blocks:=332) (s:=(-5608)) (t:=(-86275)) (by decide +kernel) s4993x0_4 p4993x0_11 (by decide +kernel))
private theorem g4993 : Mixed 4994 4999 := from_sparse (skip_interval (n:=5) (w:=0x2098103602) (by decide +kernel))
private theorem s4999x0_1 : Sum (candidate 4999) 1 192 1343 := checked (by decide +kernel)
private theorem s4999x1_2 : Sum (candidate 4999) 193 192 (-4214) := checked (by decide +kernel)
private theorem s4999x0_2 : Sum (candidate 4999) 1 384 (-2871) := join (a:=1) (n:=192) (m:=192) (z:=1343) (w:=(-4214)) s4999x0_1 s4999x1_2
private theorem s4999x2_3 : Sum (candidate 4999) 385 192 (-307) := checked (by decide +kernel)
private theorem s4999x3_4 : Sum (candidate 4999) 577 12 (-2241) := checked (by decide +kernel)
private theorem s4999x2_4 : Sum (candidate 4999) 385 204 (-2548) := join (a:=385) (n:=192) (m:=12) (z:=(-307)) (w:=(-2241)) s4999x2_3 s4999x3_4
private theorem s4999x0_4 : Sum (candidate 4999) 1 588 (-5419) := join (a:=1) (n:=384) (m:=204) (z:=(-2871)) (w:=(-2548)) s4999x0_2 s4999x2_4
private theorem p4999x0_1 : Sum (page 4999) 0 32 184270 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4999x1_2 : Sum (page 4999) 32 32 (-148571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4999x0_2 : Sum (page 4999) 0 64 35699 := join (a:=0) (n:=32) (m:=32) (z:=184270) (w:=(-148571)) p4999x0_1 p4999x1_2
private theorem p4999x2_3 : Sum (page 4999) 64 32 (-189721) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4999x3_4 : Sum (page 4999) 96 32 134517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4999x4_5 : Sum (page 4999) 128 32 19942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4999x3_5 : Sum (page 4999) 96 64 154459 := join (a:=96) (n:=32) (m:=32) (z:=134517) (w:=19942) p4999x3_4 p4999x4_5
private theorem p4999x2_5 : Sum (page 4999) 64 96 (-35262) := join (a:=64) (n:=32) (m:=64) (z:=(-189721)) (w:=154459) p4999x2_3 p4999x3_5
private theorem p4999x0_5 : Sum (page 4999) 0 160 437 := join (a:=0) (n:=64) (m:=96) (z:=35699) (w:=(-35262)) p4999x0_2 p4999x2_5
private theorem p4999x5_6 : Sum (page 4999) 160 32 6450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4999x6_7 : Sum (page 4999) 192 32 (-87606) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4999x7_8 : Sum (page 4999) 224 32 96766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4999x6_8 : Sum (page 4999) 192 64 9160 := join (a:=192) (n:=32) (m:=32) (z:=(-87606)) (w:=96766) p4999x6_7 p4999x7_8
private theorem p4999x5_8 : Sum (page 4999) 160 96 15610 := join (a:=160) (n:=32) (m:=64) (z:=6450) (w:=9160) p4999x5_6 p4999x6_8
private theorem p4999x8_9 : Sum (page 4999) 256 32 78607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4999x9_10 : Sum (page 4999) 288 32 (-139329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4999x10_11 : Sum (page 4999) 320 12 (-41633) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p4999x9_11 : Sum (page 4999) 288 44 (-180962) := join (a:=288) (n:=32) (m:=12) (z:=(-139329)) (w:=(-41633)) p4999x9_10 p4999x10_11
private theorem p4999x8_11 : Sum (page 4999) 256 76 (-102355) := join (a:=256) (n:=32) (m:=44) (z:=78607) (w:=(-180962)) p4999x8_9 p4999x9_11
private theorem p4999x5_11 : Sum (page 4999) 160 172 (-86745) := join (a:=160) (n:=96) (m:=76) (z:=15610) (w:=(-102355)) p4999x5_8 p4999x8_11
private theorem p4999x0_11 : Sum (page 4999) 0 332 (-86308) := join (a:=0) (n:=160) (m:=172) (z:=437) (w:=(-86745)) p4999x0_5 p4999x5_11
private theorem r4999 : Mixed 4999 5000 := rect_one (certify (K:=588) (blocks:=332) (s:=(-5419)) (t:=(-86308)) (by decide +kernel) s4999x0_4 p4999x0_11 (by decide +kernel))
private theorem g4999 : Mixed 5000 5003 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s5003x0_1 : Sum (candidate 5003) 1 192 1256 := checked (by decide +kernel)
private theorem s5003x1_2 : Sum (candidate 5003) 193 192 (-4270) := checked (by decide +kernel)
private theorem s5003x0_2 : Sum (candidate 5003) 1 384 (-3014) := join (a:=1) (n:=192) (m:=192) (z:=1256) (w:=(-4270)) s5003x0_1 s5003x1_2
private theorem s5003x2_3 : Sum (candidate 5003) 385 192 (-167) := checked (by decide +kernel)
private theorem s5003x3_4 : Sum (candidate 5003) 577 11 (-2069) := checked (by decide +kernel)
private theorem s5003x2_4 : Sum (candidate 5003) 385 203 (-2236) := join (a:=385) (n:=192) (m:=11) (z:=(-167)) (w:=(-2069)) s5003x2_3 s5003x3_4
private theorem s5003x0_4 : Sum (candidate 5003) 1 587 (-5250) := join (a:=1) (n:=384) (m:=203) (z:=(-3014)) (w:=(-2236)) s5003x0_2 s5003x2_4
private theorem p5003x0_1 : Sum (page 5003) 0 32 184114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5003x1_2 : Sum (page 5003) 32 32 (-148397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5003x0_2 : Sum (page 5003) 0 64 35717 := join (a:=0) (n:=32) (m:=32) (z:=184114) (w:=(-148397)) p5003x0_1 p5003x1_2
private theorem p5003x2_3 : Sum (page 5003) 64 32 (-189634) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5003x3_4 : Sum (page 5003) 96 32 134446 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5003x4_5 : Sum (page 5003) 128 32 20008 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5003x3_5 : Sum (page 5003) 96 64 154454 := join (a:=96) (n:=32) (m:=32) (z:=134446) (w:=20008) p5003x3_4 p5003x4_5
private theorem p5003x2_5 : Sum (page 5003) 64 96 (-35180) := join (a:=64) (n:=32) (m:=64) (z:=(-189634)) (w:=154454) p5003x2_3 p5003x3_5
private theorem p5003x0_5 : Sum (page 5003) 0 160 537 := join (a:=0) (n:=64) (m:=96) (z:=35717) (w:=(-35180)) p5003x0_2 p5003x2_5
private theorem p5003x5_6 : Sum (page 5003) 160 32 6463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5003x6_7 : Sum (page 5003) 192 32 (-87536) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5003x7_8 : Sum (page 5003) 224 32 96654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5003x6_8 : Sum (page 5003) 192 64 9118 := join (a:=192) (n:=32) (m:=32) (z:=(-87536)) (w:=96654) p5003x6_7 p5003x7_8
private theorem p5003x5_8 : Sum (page 5003) 160 96 15581 := join (a:=160) (n:=32) (m:=64) (z:=6463) (w:=9118) p5003x5_6 p5003x6_8
private theorem p5003x8_9 : Sum (page 5003) 256 32 78368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5003x9_10 : Sum (page 5003) 288 32 (-139214) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5003x10_11 : Sum (page 5003) 320 12 (-41593) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5003x9_11 : Sum (page 5003) 288 44 (-180807) := join (a:=288) (n:=32) (m:=12) (z:=(-139214)) (w:=(-41593)) p5003x9_10 p5003x10_11
private theorem p5003x8_11 : Sum (page 5003) 256 76 (-102439) := join (a:=256) (n:=32) (m:=44) (z:=78368) (w:=(-180807)) p5003x8_9 p5003x9_11
private theorem p5003x5_11 : Sum (page 5003) 160 172 (-86858) := join (a:=160) (n:=96) (m:=76) (z:=15581) (w:=(-102439)) p5003x5_8 p5003x8_11
private theorem p5003x0_11 : Sum (page 5003) 0 332 (-86321) := join (a:=0) (n:=160) (m:=172) (z:=537) (w:=(-86858)) p5003x0_5 p5003x5_11
private theorem r5003 : Mixed 5003 5004 := rect_one (certify (K:=587) (blocks:=332) (s:=(-5250)) (t:=(-86321)) (by decide +kernel) s5003x0_4 p5003x0_11 (by decide +kernel))
private theorem g5003 : Mixed 5004 5009 := from_sparse (skip_interval (n:=5) (w:=0x10018080a04) (by decide +kernel))
private theorem s5009x0_1 : Sum (candidate 5009) 1 192 936 := checked (by decide +kernel)
private theorem s5009x1_2 : Sum (candidate 5009) 193 192 (-4079) := checked (by decide +kernel)
private theorem s5009x0_2 : Sum (candidate 5009) 1 384 (-3143) := join (a:=1) (n:=192) (m:=192) (z:=936) (w:=(-4079)) s5009x0_1 s5009x1_2
private theorem s5009x2_3 : Sum (candidate 5009) 385 192 (-382) := checked (by decide +kernel)
private theorem s5009x3_4 : Sum (candidate 5009) 577 11 (-2029) := checked (by decide +kernel)
private theorem s5009x2_4 : Sum (candidate 5009) 385 203 (-2411) := join (a:=385) (n:=192) (m:=11) (z:=(-382)) (w:=(-2029)) s5009x2_3 s5009x3_4
private theorem s5009x0_4 : Sum (candidate 5009) 1 587 (-5554) := join (a:=1) (n:=384) (m:=203) (z:=(-3143)) (w:=(-2411)) s5009x0_2 s5009x2_4
private theorem p5009x0_1 : Sum (page 5009) 0 32 183906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5009x1_2 : Sum (page 5009) 32 32 (-148223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5009x0_2 : Sum (page 5009) 0 64 35683 := join (a:=0) (n:=32) (m:=32) (z:=183906) (w:=(-148223)) p5009x0_1 p5009x1_2
private theorem p5009x2_3 : Sum (page 5009) 64 32 (-189321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5009x3_4 : Sum (page 5009) 96 32 134347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5009x4_5 : Sum (page 5009) 128 32 19925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5009x3_5 : Sum (page 5009) 96 64 154272 := join (a:=96) (n:=32) (m:=32) (z:=134347) (w:=19925) p5009x3_4 p5009x4_5
private theorem p5009x2_5 : Sum (page 5009) 64 96 (-35049) := join (a:=64) (n:=32) (m:=64) (z:=(-189321)) (w:=154272) p5009x2_3 p5009x3_5
private theorem p5009x0_5 : Sum (page 5009) 0 160 634 := join (a:=0) (n:=64) (m:=96) (z:=35683) (w:=(-35049)) p5009x0_2 p5009x2_5
private theorem p5009x5_6 : Sum (page 5009) 160 32 6504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5009x6_7 : Sum (page 5009) 192 32 (-87417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5009x7_8 : Sum (page 5009) 224 32 96512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5009x6_8 : Sum (page 5009) 192 64 9095 := join (a:=192) (n:=32) (m:=32) (z:=(-87417)) (w:=96512) p5009x6_7 p5009x7_8
private theorem p5009x5_8 : Sum (page 5009) 160 96 15599 := join (a:=160) (n:=32) (m:=64) (z:=6504) (w:=9095) p5009x5_6 p5009x6_8
private theorem p5009x8_9 : Sum (page 5009) 256 32 78299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5009x9_10 : Sum (page 5009) 288 32 (-139027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5009x10_11 : Sum (page 5009) 320 12 (-41522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5009x9_11 : Sum (page 5009) 288 44 (-180549) := join (a:=288) (n:=32) (m:=12) (z:=(-139027)) (w:=(-41522)) p5009x9_10 p5009x10_11
private theorem p5009x8_11 : Sum (page 5009) 256 76 (-102250) := join (a:=256) (n:=32) (m:=44) (z:=78299) (w:=(-180549)) p5009x8_9 p5009x9_11
private theorem p5009x5_11 : Sum (page 5009) 160 172 (-86651) := join (a:=160) (n:=96) (m:=76) (z:=15599) (w:=(-102250)) p5009x5_8 p5009x8_11
private theorem p5009x0_11 : Sum (page 5009) 0 332 (-86017) := join (a:=0) (n:=160) (m:=172) (z:=634) (w:=(-86651)) p5009x0_5 p5009x5_11
private theorem r5009 : Mixed 5009 5010 := rect_one (certify (K:=587) (blocks:=332) (s:=(-5554)) (t:=(-86017)) (by decide +kernel) s5009x0_4 p5009x0_11 (by decide +kernel))
private theorem g5009 : Mixed 5010 5011 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s5011x0_1 : Sum (candidate 5011) 1 192 1176 := checked (by decide +kernel)
private theorem s5011x1_2 : Sum (candidate 5011) 193 192 (-4206) := checked (by decide +kernel)
private theorem s5011x0_2 : Sum (candidate 5011) 1 384 (-3030) := join (a:=1) (n:=192) (m:=192) (z:=1176) (w:=(-4206)) s5011x0_1 s5011x1_2
private theorem s5011x2_3 : Sum (candidate 5011) 385 192 (-380) := checked (by decide +kernel)
private theorem s5011x3_4 : Sum (candidate 5011) 577 10 (-1863) := checked (by decide +kernel)
private theorem s5011x2_4 : Sum (candidate 5011) 385 202 (-2243) := join (a:=385) (n:=192) (m:=10) (z:=(-380)) (w:=(-1863)) s5011x2_3 s5011x3_4
private theorem s5011x0_4 : Sum (candidate 5011) 1 586 (-5273) := join (a:=1) (n:=384) (m:=202) (z:=(-3030)) (w:=(-2243)) s5011x0_2 s5011x2_4
private theorem p5011x0_1 : Sum (page 5011) 0 32 183791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5011x1_2 : Sum (page 5011) 32 32 (-148121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5011x0_2 : Sum (page 5011) 0 64 35670 := join (a:=0) (n:=32) (m:=32) (z:=183791) (w:=(-148121)) p5011x0_1 p5011x1_2
private theorem p5011x2_3 : Sum (page 5011) 64 32 (-189245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5011x3_4 : Sum (page 5011) 96 32 134243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5011x4_5 : Sum (page 5011) 128 32 19945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5011x3_5 : Sum (page 5011) 96 64 154188 := join (a:=96) (n:=32) (m:=32) (z:=134243) (w:=19945) p5011x3_4 p5011x4_5
private theorem p5011x2_5 : Sum (page 5011) 64 96 (-35057) := join (a:=64) (n:=32) (m:=64) (z:=(-189245)) (w:=154188) p5011x2_3 p5011x3_5
private theorem p5011x0_5 : Sum (page 5011) 0 160 613 := join (a:=0) (n:=64) (m:=96) (z:=35670) (w:=(-35057)) p5011x0_2 p5011x2_5
private theorem p5011x5_6 : Sum (page 5011) 160 32 6445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5011x6_7 : Sum (page 5011) 192 32 (-87446) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5011x7_8 : Sum (page 5011) 224 32 96495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5011x6_8 : Sum (page 5011) 192 64 9049 := join (a:=192) (n:=32) (m:=32) (z:=(-87446)) (w:=96495) p5011x6_7 p5011x7_8
private theorem p5011x5_8 : Sum (page 5011) 160 96 15494 := join (a:=160) (n:=32) (m:=64) (z:=6445) (w:=9049) p5011x5_6 p5011x6_8
private theorem p5011x8_9 : Sum (page 5011) 256 32 78260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5011x9_10 : Sum (page 5011) 288 32 (-138987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5011x10_11 : Sum (page 5011) 320 12 (-41522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5011x9_11 : Sum (page 5011) 288 44 (-180509) := join (a:=288) (n:=32) (m:=12) (z:=(-138987)) (w:=(-41522)) p5011x9_10 p5011x10_11
private theorem p5011x8_11 : Sum (page 5011) 256 76 (-102249) := join (a:=256) (n:=32) (m:=44) (z:=78260) (w:=(-180509)) p5011x8_9 p5011x9_11
private theorem p5011x5_11 : Sum (page 5011) 160 172 (-86755) := join (a:=160) (n:=96) (m:=76) (z:=15494) (w:=(-102249)) p5011x5_8 p5011x8_11
private theorem p5011x0_11 : Sum (page 5011) 0 332 (-86142) := join (a:=0) (n:=160) (m:=172) (z:=613) (w:=(-86755)) p5011x0_5 p5011x5_11
private theorem r5011 : Mixed 5011 5012 := rect_one (certify (K:=586) (blocks:=332) (s:=(-5273)) (t:=(-86142)) (by decide +kernel) s5011x0_4 p5011x0_11 (by decide +kernel))
private theorem g5011 : Mixed 5012 5021 := from_sparse (skip_interval (n:=9) (w:=0x4018083a08028081204) (by decide +kernel))
private theorem s5021x0_1 : Sum (candidate 5021) 1 192 1431 := checked (by decide +kernel)
private theorem s5021x1_2 : Sum (candidate 5021) 193 192 (-4719) := checked (by decide +kernel)
private theorem s5021x0_2 : Sum (candidate 5021) 1 384 (-3288) := join (a:=1) (n:=192) (m:=192) (z:=1431) (w:=(-4719)) s5021x0_1 s5021x1_2
private theorem s5021x2_3 : Sum (candidate 5021) 385 192 (-460) := checked (by decide +kernel)
private theorem s5021x3_4 : Sum (candidate 5021) 577 11 (-2090) := checked (by decide +kernel)
private theorem s5021x2_4 : Sum (candidate 5021) 385 203 (-2550) := join (a:=385) (n:=192) (m:=11) (z:=(-460)) (w:=(-2090)) s5021x2_3 s5021x3_4
private theorem s5021x0_4 : Sum (candidate 5021) 1 587 (-5838) := join (a:=1) (n:=384) (m:=203) (z:=(-3288)) (w:=(-2550)) s5021x0_2 s5021x2_4
private theorem p5021x0_1 : Sum (page 5021) 0 32 183457 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5021x1_2 : Sum (page 5021) 32 32 (-147935) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5021x0_2 : Sum (page 5021) 0 64 35522 := join (a:=0) (n:=32) (m:=32) (z:=183457) (w:=(-147935)) p5021x0_1 p5021x1_2
private theorem p5021x2_3 : Sum (page 5021) 64 32 (-188848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5021x3_4 : Sum (page 5021) 96 32 134037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5021x4_5 : Sum (page 5021) 128 32 19901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5021x3_5 : Sum (page 5021) 96 64 153938 := join (a:=96) (n:=32) (m:=32) (z:=134037) (w:=19901) p5021x3_4 p5021x4_5
private theorem p5021x2_5 : Sum (page 5021) 64 96 (-34910) := join (a:=64) (n:=32) (m:=64) (z:=(-188848)) (w:=153938) p5021x2_3 p5021x3_5
private theorem p5021x0_5 : Sum (page 5021) 0 160 612 := join (a:=0) (n:=64) (m:=96) (z:=35522) (w:=(-34910)) p5021x0_2 p5021x2_5
private theorem p5021x5_6 : Sum (page 5021) 160 32 6474 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5021x6_7 : Sum (page 5021) 192 32 (-87168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5021x7_8 : Sum (page 5021) 224 32 96285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5021x6_8 : Sum (page 5021) 192 64 9117 := join (a:=192) (n:=32) (m:=32) (z:=(-87168)) (w:=96285) p5021x6_7 p5021x7_8
private theorem p5021x5_8 : Sum (page 5021) 160 96 15591 := join (a:=160) (n:=32) (m:=64) (z:=6474) (w:=9117) p5021x5_6 p5021x6_8
private theorem p5021x8_9 : Sum (page 5021) 256 32 78155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5021x9_10 : Sum (page 5021) 288 32 (-138693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5021x10_11 : Sum (page 5021) 320 11 (-76618) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5021x9_11 : Sum (page 5021) 288 43 (-215311) := join (a:=288) (n:=32) (m:=11) (z:=(-138693)) (w:=(-76618)) p5021x9_10 p5021x10_11
private theorem p5021x8_11 : Sum (page 5021) 256 75 (-137156) := join (a:=256) (n:=32) (m:=43) (z:=78155) (w:=(-215311)) p5021x8_9 p5021x9_11
private theorem p5021x5_11 : Sum (page 5021) 160 171 (-121565) := join (a:=160) (n:=96) (m:=75) (z:=15591) (w:=(-137156)) p5021x5_8 p5021x8_11
private theorem p5021x0_11 : Sum (page 5021) 0 331 (-120953) := join (a:=0) (n:=160) (m:=171) (z:=612) (w:=(-121565)) p5021x0_5 p5021x5_11
private theorem r5021 : Mixed 5021 5022 := rect_one (certify (K:=587) (blocks:=331) (s:=(-5838)) (t:=(-120953)) (by decide +kernel) s5021x0_4 p5021x0_11 (by decide +kernel))
private theorem g5021 : Mixed 5022 5023 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s5023x0_1 : Sum (candidate 5023) 1 192 1143 := checked (by decide +kernel)
private theorem s5023x1_2 : Sum (candidate 5023) 193 192 (-4251) := checked (by decide +kernel)
private theorem s5023x0_2 : Sum (candidate 5023) 1 384 (-3108) := join (a:=1) (n:=192) (m:=192) (z:=1143) (w:=(-4251)) s5023x0_1 s5023x1_2
private theorem s5023x2_3 : Sum (candidate 5023) 385 192 (-492) := checked (by decide +kernel)
private theorem s5023x3_4 : Sum (candidate 5023) 577 11 (-2047) := checked (by decide +kernel)
private theorem s5023x2_4 : Sum (candidate 5023) 385 203 (-2539) := join (a:=385) (n:=192) (m:=11) (z:=(-492)) (w:=(-2047)) s5023x2_3 s5023x3_4
private theorem s5023x0_4 : Sum (candidate 5023) 1 587 (-5647) := join (a:=1) (n:=384) (m:=203) (z:=(-3108)) (w:=(-2539)) s5023x0_2 s5023x2_4
private theorem p5023x0_1 : Sum (page 5023) 0 32 183358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5023x1_2 : Sum (page 5023) 32 32 (-147755) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5023x0_2 : Sum (page 5023) 0 64 35603 := join (a:=0) (n:=32) (m:=32) (z:=183358) (w:=(-147755)) p5023x0_1 p5023x1_2
private theorem p5023x2_3 : Sum (page 5023) 64 32 (-188787) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5023x3_4 : Sum (page 5023) 96 32 133889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5023x4_5 : Sum (page 5023) 128 32 19873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5023x3_5 : Sum (page 5023) 96 64 153762 := join (a:=96) (n:=32) (m:=32) (z:=133889) (w:=19873) p5023x3_4 p5023x4_5
private theorem p5023x2_5 : Sum (page 5023) 64 96 (-35025) := join (a:=64) (n:=32) (m:=64) (z:=(-188787)) (w:=153762) p5023x2_3 p5023x3_5
private theorem p5023x0_5 : Sum (page 5023) 0 160 578 := join (a:=0) (n:=64) (m:=96) (z:=35603) (w:=(-35025)) p5023x0_2 p5023x2_5
private theorem p5023x5_6 : Sum (page 5023) 160 32 6492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5023x6_7 : Sum (page 5023) 192 32 (-87258) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5023x7_8 : Sum (page 5023) 224 32 96255 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5023x6_8 : Sum (page 5023) 192 64 8997 := join (a:=192) (n:=32) (m:=32) (z:=(-87258)) (w:=96255) p5023x6_7 p5023x7_8
private theorem p5023x5_8 : Sum (page 5023) 160 96 15489 := join (a:=160) (n:=32) (m:=64) (z:=6492) (w:=8997) p5023x5_6 p5023x6_8
private theorem p5023x8_9 : Sum (page 5023) 256 32 78054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5023x9_10 : Sum (page 5023) 288 32 (-138639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5023x10_11 : Sum (page 5023) 320 11 (-76626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5023x9_11 : Sum (page 5023) 288 43 (-215265) := join (a:=288) (n:=32) (m:=11) (z:=(-138639)) (w:=(-76626)) p5023x9_10 p5023x10_11
private theorem p5023x8_11 : Sum (page 5023) 256 75 (-137211) := join (a:=256) (n:=32) (m:=43) (z:=78054) (w:=(-215265)) p5023x8_9 p5023x9_11
private theorem p5023x5_11 : Sum (page 5023) 160 171 (-121722) := join (a:=160) (n:=96) (m:=75) (z:=15489) (w:=(-137211)) p5023x5_8 p5023x8_11
private theorem p5023x0_11 : Sum (page 5023) 0 331 (-121144) := join (a:=0) (n:=160) (m:=171) (z:=578) (w:=(-121722)) p5023x0_5 p5023x5_11
private theorem r5023 : Mixed 5023 5024 := rect_one (certify (K:=587) (blocks:=331) (s:=(-5647)) (t:=(-121144)) (by decide +kernel) s5023x0_4 p5023x0_11 (by decide +kernel))
private theorem g5023 : Mixed 5024 5039 := from_sparse (skip_interval (n:=15) (w:=0x80604028080e08048085e04058080620) (by decide +kernel))
private theorem s5039x0_1 : Sum (candidate 5039) 1 192 1481 := checked (by decide +kernel)
private theorem s5039x1_2 : Sum (candidate 5039) 193 192 (-4672) := checked (by decide +kernel)
private theorem s5039x0_2 : Sum (candidate 5039) 1 384 (-3191) := join (a:=1) (n:=192) (m:=192) (z:=1481) (w:=(-4672)) s5039x0_1 s5039x1_2
private theorem s5039x2_3 : Sum (candidate 5039) 385 192 (-756) := checked (by decide +kernel)
private theorem s5039x3_4 : Sum (candidate 5039) 577 9 (-1669) := checked (by decide +kernel)
private theorem s5039x2_4 : Sum (candidate 5039) 385 201 (-2425) := join (a:=385) (n:=192) (m:=9) (z:=(-756)) (w:=(-1669)) s5039x2_3 s5039x3_4
private theorem s5039x0_4 : Sum (candidate 5039) 1 585 (-5616) := join (a:=1) (n:=384) (m:=201) (z:=(-3191)) (w:=(-2425)) s5039x0_2 s5039x2_4
private theorem p5039x0_1 : Sum (page 5039) 0 32 182788 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5039x1_2 : Sum (page 5039) 32 32 (-147336) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5039x0_2 : Sum (page 5039) 0 64 35452 := join (a:=0) (n:=32) (m:=32) (z:=182788) (w:=(-147336)) p5039x0_1 p5039x1_2
private theorem p5039x2_3 : Sum (page 5039) 64 32 (-188174) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5039x3_4 : Sum (page 5039) 96 32 133477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5039x4_5 : Sum (page 5039) 128 32 19810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5039x3_5 : Sum (page 5039) 96 64 153287 := join (a:=96) (n:=32) (m:=32) (z:=133477) (w:=19810) p5039x3_4 p5039x4_5
private theorem p5039x2_5 : Sum (page 5039) 64 96 (-34887) := join (a:=64) (n:=32) (m:=64) (z:=(-188174)) (w:=153287) p5039x2_3 p5039x3_5
private theorem p5039x0_5 : Sum (page 5039) 0 160 565 := join (a:=0) (n:=64) (m:=96) (z:=35452) (w:=(-34887)) p5039x0_2 p5039x2_5
private theorem p5039x5_6 : Sum (page 5039) 160 32 6430 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5039x6_7 : Sum (page 5039) 192 32 (-86976) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5039x7_8 : Sum (page 5039) 224 32 95933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5039x6_8 : Sum (page 5039) 192 64 8957 := join (a:=192) (n:=32) (m:=32) (z:=(-86976)) (w:=95933) p5039x6_7 p5039x7_8
private theorem p5039x5_8 : Sum (page 5039) 160 96 15387 := join (a:=160) (n:=32) (m:=64) (z:=6430) (w:=8957) p5039x5_6 p5039x6_8
private theorem p5039x8_9 : Sum (page 5039) 256 32 77808 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5039x9_10 : Sum (page 5039) 288 32 (-138184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5039x10_11 : Sum (page 5039) 320 11 (-76319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5039x9_11 : Sum (page 5039) 288 43 (-214503) := join (a:=288) (n:=32) (m:=11) (z:=(-138184)) (w:=(-76319)) p5039x9_10 p5039x10_11
private theorem p5039x8_11 : Sum (page 5039) 256 75 (-136695) := join (a:=256) (n:=32) (m:=43) (z:=77808) (w:=(-214503)) p5039x8_9 p5039x9_11
private theorem p5039x5_11 : Sum (page 5039) 160 171 (-121308) := join (a:=160) (n:=96) (m:=75) (z:=15387) (w:=(-136695)) p5039x5_8 p5039x8_11
private theorem p5039x0_11 : Sum (page 5039) 0 331 (-120743) := join (a:=0) (n:=160) (m:=171) (z:=565) (w:=(-121308)) p5039x0_5 p5039x5_11
private theorem r5039 : Mixed 5039 5040 := rect_one (certify (K:=585) (blocks:=331) (s:=(-5616)) (t:=(-120743)) (by decide +kernel) s5039x0_4 p5039x0_11 (by decide +kernel))
private theorem g5039 : Mixed 5040 5041 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s5041x0_1 : Sum (candidate 5041) 1 192 1650 := checked (by decide +kernel)
private theorem s5041x1_2 : Sum (candidate 5041) 193 192 (-5010) := checked (by decide +kernel)
private theorem s5041x0_2 : Sum (candidate 5041) 1 384 (-3360) := join (a:=1) (n:=192) (m:=192) (z:=1650) (w:=(-5010)) s5041x0_1 s5041x1_2
private theorem s5041x2_3 : Sum (candidate 5041) 385 192 (-844) := checked (by decide +kernel)
private theorem s5041x3_4 : Sum (candidate 5041) 577 9 (-1636) := checked (by decide +kernel)
private theorem s5041x2_4 : Sum (candidate 5041) 385 201 (-2480) := join (a:=385) (n:=192) (m:=9) (z:=(-844)) (w:=(-1636)) s5041x2_3 s5041x3_4
private theorem s5041x0_4 : Sum (candidate 5041) 1 585 (-5840) := join (a:=1) (n:=384) (m:=201) (z:=(-3360)) (w:=(-2480)) s5041x0_2 s5041x2_4
private theorem p5041x0_1 : Sum (page 5041) 0 32 182723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5041x1_2 : Sum (page 5041) 32 32 (-147172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5041x0_2 : Sum (page 5041) 0 64 35551 := join (a:=0) (n:=32) (m:=32) (z:=182723) (w:=(-147172)) p5041x0_1 p5041x1_2
private theorem p5041x2_3 : Sum (page 5041) 64 32 (-188187) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5041x3_4 : Sum (page 5041) 96 32 133402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5041x4_5 : Sum (page 5041) 128 32 19821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5041x3_5 : Sum (page 5041) 96 64 153223 := join (a:=96) (n:=32) (m:=32) (z:=133402) (w:=19821) p5041x3_4 p5041x4_5
private theorem p5041x2_5 : Sum (page 5041) 64 96 (-34964) := join (a:=64) (n:=32) (m:=64) (z:=(-188187)) (w:=153223) p5041x2_3 p5041x3_5
private theorem p5041x0_5 : Sum (page 5041) 0 160 587 := join (a:=0) (n:=64) (m:=96) (z:=35551) (w:=(-34964)) p5041x0_2 p5041x2_5
private theorem p5041x5_6 : Sum (page 5041) 160 32 6426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5041x6_7 : Sum (page 5041) 192 32 (-86883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5041x7_8 : Sum (page 5041) 224 32 95918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5041x6_8 : Sum (page 5041) 192 64 9035 := join (a:=192) (n:=32) (m:=32) (z:=(-86883)) (w:=95918) p5041x6_7 p5041x7_8
private theorem p5041x5_8 : Sum (page 5041) 160 96 15461 := join (a:=160) (n:=32) (m:=64) (z:=6426) (w:=9035) p5041x5_6 p5041x6_8
private theorem p5041x8_9 : Sum (page 5041) 256 32 77899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5041x9_10 : Sum (page 5041) 288 32 (-138148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5041x10_11 : Sum (page 5041) 320 11 (-76318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5041x9_11 : Sum (page 5041) 288 43 (-214466) := join (a:=288) (n:=32) (m:=11) (z:=(-138148)) (w:=(-76318)) p5041x9_10 p5041x10_11
private theorem p5041x8_11 : Sum (page 5041) 256 75 (-136567) := join (a:=256) (n:=32) (m:=43) (z:=77899) (w:=(-214466)) p5041x8_9 p5041x9_11
private theorem p5041x5_11 : Sum (page 5041) 160 171 (-121106) := join (a:=160) (n:=96) (m:=75) (z:=15461) (w:=(-136567)) p5041x5_8 p5041x8_11
private theorem p5041x0_11 : Sum (page 5041) 0 331 (-120519) := join (a:=0) (n:=160) (m:=171) (z:=587) (w:=(-121106)) p5041x0_5 p5041x5_11
private theorem r5041 : Mixed 5041 5042 := rect_one (certify (K:=585) (blocks:=331) (s:=(-5840)) (t:=(-120519)) (by decide +kernel) s5041x0_4 p5041x0_11 (by decide +kernel))
private theorem g5041 : Mixed 5042 5051 := from_sparse (skip_interval (n:=9) (w:=0x20d8206202028100602) (by decide +kernel))
private theorem s5051x0_1 : Sum (candidate 5051) 1 192 1096 := checked (by decide +kernel)
private theorem s5051x1_2 : Sum (candidate 5051) 193 192 (-4389) := checked (by decide +kernel)
private theorem s5051x0_2 : Sum (candidate 5051) 1 384 (-3293) := join (a:=1) (n:=192) (m:=192) (z:=1096) (w:=(-4389)) s5051x0_1 s5051x1_2
private theorem s5051x2_3 : Sum (candidate 5051) 385 192 (-989) := checked (by decide +kernel)
private theorem s5051x3_4 : Sum (candidate 5051) 577 9 (-1686) := checked (by decide +kernel)
private theorem s5051x2_4 : Sum (candidate 5051) 385 201 (-2675) := join (a:=385) (n:=192) (m:=9) (z:=(-989)) (w:=(-1686)) s5051x2_3 s5051x3_4
private theorem s5051x0_4 : Sum (candidate 5051) 1 585 (-5968) := join (a:=1) (n:=384) (m:=201) (z:=(-3293)) (w:=(-2675)) s5051x0_2 s5051x2_4
private theorem p5051x0_1 : Sum (page 5051) 0 32 182369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5051x1_2 : Sum (page 5051) 32 32 (-146914) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5051x0_2 : Sum (page 5051) 0 64 35455 := join (a:=0) (n:=32) (m:=32) (z:=182369) (w:=(-146914)) p5051x0_1 p5051x1_2
private theorem p5051x2_3 : Sum (page 5051) 64 32 (-187786) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5051x3_4 : Sum (page 5051) 96 32 133159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5051x4_5 : Sum (page 5051) 128 32 19773 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5051x3_5 : Sum (page 5051) 96 64 152932 := join (a:=96) (n:=32) (m:=32) (z:=133159) (w:=19773) p5051x3_4 p5051x4_5
private theorem p5051x2_5 : Sum (page 5051) 64 96 (-34854) := join (a:=64) (n:=32) (m:=64) (z:=(-187786)) (w:=152932) p5051x2_3 p5051x3_5
private theorem p5051x0_5 : Sum (page 5051) 0 160 601 := join (a:=0) (n:=64) (m:=96) (z:=35455) (w:=(-34854)) p5051x0_2 p5051x2_5
private theorem p5051x5_6 : Sum (page 5051) 160 32 6387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5051x6_7 : Sum (page 5051) 192 32 (-86706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5051x7_8 : Sum (page 5051) 224 32 95782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5051x6_8 : Sum (page 5051) 192 64 9076 := join (a:=192) (n:=32) (m:=32) (z:=(-86706)) (w:=95782) p5051x6_7 p5051x7_8
private theorem p5051x5_8 : Sum (page 5051) 160 96 15463 := join (a:=160) (n:=32) (m:=64) (z:=6387) (w:=9076) p5051x5_6 p5051x6_8
private theorem p5051x8_9 : Sum (page 5051) 256 32 77615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5051x9_10 : Sum (page 5051) 288 32 (-137945) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5051x10_11 : Sum (page 5051) 320 10 (-62670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5051x9_11 : Sum (page 5051) 288 42 (-200615) := join (a:=288) (n:=32) (m:=10) (z:=(-137945)) (w:=(-62670)) p5051x9_10 p5051x10_11
private theorem p5051x8_11 : Sum (page 5051) 256 74 (-123000) := join (a:=256) (n:=32) (m:=42) (z:=77615) (w:=(-200615)) p5051x8_9 p5051x9_11
private theorem p5051x5_11 : Sum (page 5051) 160 170 (-107537) := join (a:=160) (n:=96) (m:=74) (z:=15463) (w:=(-123000)) p5051x5_8 p5051x8_11
private theorem p5051x0_11 : Sum (page 5051) 0 330 (-106936) := join (a:=0) (n:=160) (m:=170) (z:=601) (w:=(-107537)) p5051x0_5 p5051x5_11
private theorem r5051 : Mixed 5051 5052 := rect_one (certify (K:=585) (blocks:=330) (s:=(-5968)) (t:=(-106936)) (by decide +kernel) s5051x0_4 p5051x0_11 (by decide +kernel))
private theorem g5051 : Mixed 5052 5059 := from_sparse (skip_interval (n:=7) (w:=0x81a40018083e04) (by decide +kernel))
private theorem s5059x0_1 : Sum (candidate 5059) 1 192 1677 := checked (by decide +kernel)
private theorem s5059x1_2 : Sum (candidate 5059) 193 192 (-4840) := checked (by decide +kernel)
private theorem s5059x0_2 : Sum (candidate 5059) 1 384 (-3163) := join (a:=1) (n:=192) (m:=192) (z:=1677) (w:=(-4840)) s5059x0_1 s5059x1_2
private theorem s5059x2_3 : Sum (candidate 5059) 385 192 (-1202) := checked (by decide +kernel)
private theorem s5059x3_4 : Sum (candidate 5059) 577 8 (-1492) := checked (by decide +kernel)
private theorem s5059x2_4 : Sum (candidate 5059) 385 200 (-2694) := join (a:=385) (n:=192) (m:=8) (z:=(-1202)) (w:=(-1492)) s5059x2_3 s5059x3_4
private theorem s5059x0_4 : Sum (candidate 5059) 1 584 (-5857) := join (a:=1) (n:=384) (m:=200) (z:=(-3163)) (w:=(-2694)) s5059x0_2 s5059x2_4
private theorem p5059x0_1 : Sum (page 5059) 0 32 182095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5059x1_2 : Sum (page 5059) 32 32 (-146710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5059x0_2 : Sum (page 5059) 0 64 35385 := join (a:=0) (n:=32) (m:=32) (z:=182095) (w:=(-146710)) p5059x0_1 p5059x1_2
private theorem p5059x2_3 : Sum (page 5059) 64 32 (-187407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5059x3_4 : Sum (page 5059) 96 32 132951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5059x4_5 : Sum (page 5059) 128 32 19741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5059x3_5 : Sum (page 5059) 96 64 152692 := join (a:=96) (n:=32) (m:=32) (z:=132951) (w:=19741) p5059x3_4 p5059x4_5
private theorem p5059x2_5 : Sum (page 5059) 64 96 (-34715) := join (a:=64) (n:=32) (m:=64) (z:=(-187407)) (w:=152692) p5059x2_3 p5059x3_5
private theorem p5059x0_5 : Sum (page 5059) 0 160 670 := join (a:=0) (n:=64) (m:=96) (z:=35385) (w:=(-34715)) p5059x0_2 p5059x2_5
private theorem p5059x5_6 : Sum (page 5059) 160 32 6375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5059x6_7 : Sum (page 5059) 192 32 (-86627) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5059x7_8 : Sum (page 5059) 224 32 95510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5059x6_8 : Sum (page 5059) 192 64 8883 := join (a:=192) (n:=32) (m:=32) (z:=(-86627)) (w:=95510) p5059x6_7 p5059x7_8
private theorem p5059x5_8 : Sum (page 5059) 160 96 15258 := join (a:=160) (n:=32) (m:=64) (z:=6375) (w:=8883) p5059x5_6 p5059x6_8
private theorem p5059x8_9 : Sum (page 5059) 256 32 77537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5059x9_10 : Sum (page 5059) 288 32 (-137732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5059x10_11 : Sum (page 5059) 320 10 (-62587) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5059x9_11 : Sum (page 5059) 288 42 (-200319) := join (a:=288) (n:=32) (m:=10) (z:=(-137732)) (w:=(-62587)) p5059x9_10 p5059x10_11
private theorem p5059x8_11 : Sum (page 5059) 256 74 (-122782) := join (a:=256) (n:=32) (m:=42) (z:=77537) (w:=(-200319)) p5059x8_9 p5059x9_11
private theorem p5059x5_11 : Sum (page 5059) 160 170 (-107524) := join (a:=160) (n:=96) (m:=74) (z:=15258) (w:=(-122782)) p5059x5_8 p5059x8_11
private theorem p5059x0_11 : Sum (page 5059) 0 330 (-106854) := join (a:=0) (n:=160) (m:=170) (z:=670) (w:=(-107524)) p5059x0_5 p5059x5_11
private theorem r5059 : Mixed 5059 5060 := rect_one (certify (K:=584) (blocks:=330) (s:=(-5857)) (t:=(-106854)) (by decide +kernel) s5059x0_4 p5059x0_11 (by decide +kernel))
private theorem g5059 : Mixed 5060 5077 := from_sparse (skip_interval (n:=17) (w:=0x40c8080610058084a04048080a081e8080604) (by decide +kernel))
private theorem h0_1 : Mixed 4673 4674 := r4673
private theorem h1_2 : Mixed 4674 4679 := g4673
private theorem h2_3 : Mixed 4679 4680 := r4679
private theorem h1_3 : Mixed 4674 4680 := mixed_join (b:=4679) h1_2 h2_3
private theorem h0_3 : Mixed 4673 4680 := mixed_join (b:=4674) h0_1 h1_3
private theorem h3_4 : Mixed 4680 4691 := g4679
private theorem h4_5 : Mixed 4691 4692 := r4691
private theorem h5_6 : Mixed 4692 4703 := g4691
private theorem h4_6 : Mixed 4691 4703 := mixed_join (b:=4692) h4_5 h5_6
private theorem h3_6 : Mixed 4680 4703 := mixed_join (b:=4691) h3_4 h4_6
private theorem h0_6 : Mixed 4673 4703 := mixed_join (b:=4680) h0_3 h3_6
private theorem h6_7 : Mixed 4703 4704 := r4703
private theorem h7_8 : Mixed 4704 4721 := g4703
private theorem h8_9 : Mixed 4721 4722 := r4721
private theorem h7_9 : Mixed 4704 4722 := mixed_join (b:=4721) h7_8 h8_9
private theorem h6_9 : Mixed 4703 4722 := mixed_join (b:=4704) h6_7 h7_9
private theorem h9_10 : Mixed 4722 4723 := g4721
private theorem h10_11 : Mixed 4723 4724 := r4723
private theorem h11_12 : Mixed 4724 4729 := g4723
private theorem h10_12 : Mixed 4723 4729 := mixed_join (b:=4724) h10_11 h11_12
private theorem h9_12 : Mixed 4722 4729 := mixed_join (b:=4723) h9_10 h10_12
private theorem h6_12 : Mixed 4703 4729 := mixed_join (b:=4722) h6_9 h9_12
private theorem h0_12 : Mixed 4673 4729 := mixed_join (b:=4703) h0_6 h6_12
private theorem h12_13 : Mixed 4729 4730 := r4729
private theorem h13_14 : Mixed 4730 4733 := g4729
private theorem h14_15 : Mixed 4733 4734 := r4733
private theorem h13_15 : Mixed 4730 4734 := mixed_join (b:=4733) h13_14 h14_15
private theorem h12_15 : Mixed 4729 4734 := mixed_join (b:=4730) h12_13 h13_15
private theorem h15_16 : Mixed 4734 4751 := g4733
private theorem h16_17 : Mixed 4751 4752 := r4751
private theorem h17_18 : Mixed 4752 4759 := g4751
private theorem h16_18 : Mixed 4751 4759 := mixed_join (b:=4752) h16_17 h17_18
private theorem h15_18 : Mixed 4734 4759 := mixed_join (b:=4751) h15_16 h16_18
private theorem h12_18 : Mixed 4729 4759 := mixed_join (b:=4734) h12_15 h15_18
private theorem h18_19 : Mixed 4759 4760 := r4759
private theorem h19_20 : Mixed 4760 4783 := g4759
private theorem h20_21 : Mixed 4783 4784 := r4783
private theorem h19_21 : Mixed 4760 4784 := mixed_join (b:=4783) h19_20 h20_21
private theorem h18_21 : Mixed 4759 4784 := mixed_join (b:=4760) h18_19 h19_21
private theorem h21_22 : Mixed 4784 4787 := g4783
private theorem h22_23 : Mixed 4787 4788 := r4787
private theorem h23_24 : Mixed 4788 4789 := g4787
private theorem h22_24 : Mixed 4787 4789 := mixed_join (b:=4788) h22_23 h23_24
private theorem h21_24 : Mixed 4784 4789 := mixed_join (b:=4787) h21_22 h22_24
private theorem h18_24 : Mixed 4759 4789 := mixed_join (b:=4784) h18_21 h21_24
private theorem h12_24 : Mixed 4729 4789 := mixed_join (b:=4759) h12_18 h18_24
private theorem h0_24 : Mixed 4673 4789 := mixed_join (b:=4729) h0_12 h12_24
private theorem h24_25 : Mixed 4789 4790 := r4789
private theorem h25_26 : Mixed 4790 4793 := g4789
private theorem h26_27 : Mixed 4793 4794 := r4793
private theorem h25_27 : Mixed 4790 4794 := mixed_join (b:=4793) h25_26 h26_27
private theorem h24_27 : Mixed 4789 4794 := mixed_join (b:=4790) h24_25 h25_27
private theorem h27_28 : Mixed 4794 4799 := g4793
private theorem h28_29 : Mixed 4799 4800 := r4799
private theorem h29_30 : Mixed 4800 4801 := g4799
private theorem h28_30 : Mixed 4799 4801 := mixed_join (b:=4800) h28_29 h29_30
private theorem h27_30 : Mixed 4794 4801 := mixed_join (b:=4799) h27_28 h28_30
private theorem h24_30 : Mixed 4789 4801 := mixed_join (b:=4794) h24_27 h27_30
private theorem h30_31 : Mixed 4801 4802 := r4801
private theorem h31_32 : Mixed 4802 4813 := g4801
private theorem h32_33 : Mixed 4813 4814 := r4813
private theorem h31_33 : Mixed 4802 4814 := mixed_join (b:=4813) h31_32 h32_33
private theorem h30_33 : Mixed 4801 4814 := mixed_join (b:=4802) h30_31 h31_33
private theorem h33_34 : Mixed 4814 4817 := g4813
private theorem h34_35 : Mixed 4817 4818 := r4817
private theorem h35_36 : Mixed 4818 4831 := g4817
private theorem h34_36 : Mixed 4817 4831 := mixed_join (b:=4818) h34_35 h35_36
private theorem h33_36 : Mixed 4814 4831 := mixed_join (b:=4817) h33_34 h34_36
private theorem h30_36 : Mixed 4801 4831 := mixed_join (b:=4814) h30_33 h33_36
private theorem h24_36 : Mixed 4789 4831 := mixed_join (b:=4801) h24_30 h30_36
private theorem h36_37 : Mixed 4831 4832 := r4831
private theorem h37_38 : Mixed 4832 4861 := g4831
private theorem h38_39 : Mixed 4861 4862 := r4861
private theorem h37_39 : Mixed 4832 4862 := mixed_join (b:=4861) h37_38 h38_39
private theorem h36_39 : Mixed 4831 4862 := mixed_join (b:=4832) h36_37 h37_39
private theorem h39_40 : Mixed 4862 4871 := g4861
private theorem h40_41 : Mixed 4871 4872 := r4871
private theorem h41_42 : Mixed 4872 4877 := g4871
private theorem h40_42 : Mixed 4871 4877 := mixed_join (b:=4872) h40_41 h41_42
private theorem h39_42 : Mixed 4862 4877 := mixed_join (b:=4871) h39_40 h40_42
private theorem h36_42 : Mixed 4831 4877 := mixed_join (b:=4862) h36_39 h39_42
private theorem h42_43 : Mixed 4877 4878 := r4877
private theorem h43_44 : Mixed 4878 4889 := g4877
private theorem h44_45 : Mixed 4889 4890 := r4889
private theorem h43_45 : Mixed 4878 4890 := mixed_join (b:=4889) h43_44 h44_45
private theorem h42_45 : Mixed 4877 4890 := mixed_join (b:=4878) h42_43 h43_45
private theorem h45_46 : Mixed 4890 4903 := g4889
private theorem h46_47 : Mixed 4903 4904 := r4903
private theorem h47_48 : Mixed 4904 4909 := g4903
private theorem h46_48 : Mixed 4903 4909 := mixed_join (b:=4904) h46_47 h47_48
private theorem h45_48 : Mixed 4890 4909 := mixed_join (b:=4903) h45_46 h46_48
private theorem h42_48 : Mixed 4877 4909 := mixed_join (b:=4890) h42_45 h45_48
private theorem h36_48 : Mixed 4831 4909 := mixed_join (b:=4877) h36_42 h42_48
private theorem h24_48 : Mixed 4789 4909 := mixed_join (b:=4831) h24_36 h36_48
private theorem h0_48 : Mixed 4673 4909 := mixed_join (b:=4789) h0_24 h24_48
private theorem h48_49 : Mixed 4909 4910 := r4909
private theorem h49_50 : Mixed 4910 4913 := g4909
private theorem h50_51 : Mixed 4913 4914 := r4913
private theorem h49_51 : Mixed 4910 4914 := mixed_join (b:=4913) h49_50 h50_51
private theorem h48_51 : Mixed 4909 4914 := mixed_join (b:=4910) h48_49 h49_51
private theorem h51_52 : Mixed 4914 4919 := g4913
private theorem h52_53 : Mixed 4919 4920 := r4919
private theorem h53_54 : Mixed 4920 4931 := g4919
private theorem h52_54 : Mixed 4919 4931 := mixed_join (b:=4920) h52_53 h53_54
private theorem h51_54 : Mixed 4914 4931 := mixed_join (b:=4919) h51_52 h52_54
private theorem h48_54 : Mixed 4909 4931 := mixed_join (b:=4914) h48_51 h51_54
private theorem h54_55 : Mixed 4931 4932 := r4931
private theorem h55_56 : Mixed 4932 4933 := g4931
private theorem h56_57 : Mixed 4933 4934 := r4933
private theorem h55_57 : Mixed 4932 4934 := mixed_join (b:=4933) h55_56 h56_57
private theorem h54_57 : Mixed 4931 4934 := mixed_join (b:=4932) h54_55 h55_57
private theorem h57_58 : Mixed 4934 4937 := g4933
private theorem h58_59 : Mixed 4937 4938 := r4937
private theorem h59_60 : Mixed 4938 4943 := g4937
private theorem h58_60 : Mixed 4937 4943 := mixed_join (b:=4938) h58_59 h59_60
private theorem h57_60 : Mixed 4934 4943 := mixed_join (b:=4937) h57_58 h58_60
private theorem h54_60 : Mixed 4931 4943 := mixed_join (b:=4934) h54_57 h57_60
private theorem h48_60 : Mixed 4909 4943 := mixed_join (b:=4931) h48_54 h54_60
private theorem h60_61 : Mixed 4943 4944 := r4943
private theorem h61_62 : Mixed 4944 4951 := g4943
private theorem h62_63 : Mixed 4951 4952 := r4951
private theorem h61_63 : Mixed 4944 4952 := mixed_join (b:=4951) h61_62 h62_63
private theorem h60_63 : Mixed 4943 4952 := mixed_join (b:=4944) h60_61 h61_63
private theorem h63_64 : Mixed 4952 4957 := g4951
private theorem h64_65 : Mixed 4957 4958 := r4957
private theorem h65_66 : Mixed 4958 4967 := g4957
private theorem h64_66 : Mixed 4957 4967 := mixed_join (b:=4958) h64_65 h65_66
private theorem h63_66 : Mixed 4952 4967 := mixed_join (b:=4957) h63_64 h64_66
private theorem h60_66 : Mixed 4943 4967 := mixed_join (b:=4952) h60_63 h63_66
private theorem h66_67 : Mixed 4967 4968 := r4967
private theorem h67_68 : Mixed 4968 4969 := g4967
private theorem h68_69 : Mixed 4969 4970 := r4969
private theorem h67_69 : Mixed 4968 4970 := mixed_join (b:=4969) h67_68 h68_69
private theorem h66_69 : Mixed 4967 4970 := mixed_join (b:=4968) h66_67 h67_69
private theorem h69_70 : Mixed 4970 4973 := g4969
private theorem h70_71 : Mixed 4973 4974 := r4973
private theorem h71_72 : Mixed 4974 4987 := g4973
private theorem h70_72 : Mixed 4973 4987 := mixed_join (b:=4974) h70_71 h71_72
private theorem h69_72 : Mixed 4970 4987 := mixed_join (b:=4973) h69_70 h70_72
private theorem h66_72 : Mixed 4967 4987 := mixed_join (b:=4970) h66_69 h69_72
private theorem h60_72 : Mixed 4943 4987 := mixed_join (b:=4967) h60_66 h66_72
private theorem h48_72 : Mixed 4909 4987 := mixed_join (b:=4943) h48_60 h60_72
private theorem h72_73 : Mixed 4987 4988 := r4987
private theorem h73_74 : Mixed 4988 4993 := g4987
private theorem h74_75 : Mixed 4993 4994 := r4993
private theorem h73_75 : Mixed 4988 4994 := mixed_join (b:=4993) h73_74 h74_75
private theorem h72_75 : Mixed 4987 4994 := mixed_join (b:=4988) h72_73 h73_75
private theorem h75_76 : Mixed 4994 4999 := g4993
private theorem h76_77 : Mixed 4999 5000 := r4999
private theorem h77_78 : Mixed 5000 5003 := g4999
private theorem h76_78 : Mixed 4999 5003 := mixed_join (b:=5000) h76_77 h77_78
private theorem h75_78 : Mixed 4994 5003 := mixed_join (b:=4999) h75_76 h76_78
private theorem h72_78 : Mixed 4987 5003 := mixed_join (b:=4994) h72_75 h75_78
private theorem h78_79 : Mixed 5003 5004 := r5003
private theorem h79_80 : Mixed 5004 5009 := g5003
private theorem h80_81 : Mixed 5009 5010 := r5009
private theorem h79_81 : Mixed 5004 5010 := mixed_join (b:=5009) h79_80 h80_81
private theorem h78_81 : Mixed 5003 5010 := mixed_join (b:=5004) h78_79 h79_81
private theorem h81_82 : Mixed 5010 5011 := g5009
private theorem h82_83 : Mixed 5011 5012 := r5011
private theorem h83_84 : Mixed 5012 5021 := g5011
private theorem h82_84 : Mixed 5011 5021 := mixed_join (b:=5012) h82_83 h83_84
private theorem h81_84 : Mixed 5010 5021 := mixed_join (b:=5011) h81_82 h82_84
private theorem h78_84 : Mixed 5003 5021 := mixed_join (b:=5010) h78_81 h81_84
private theorem h72_84 : Mixed 4987 5021 := mixed_join (b:=5003) h72_78 h78_84
private theorem h84_85 : Mixed 5021 5022 := r5021
private theorem h85_86 : Mixed 5022 5023 := g5021
private theorem h86_87 : Mixed 5023 5024 := r5023
private theorem h85_87 : Mixed 5022 5024 := mixed_join (b:=5023) h85_86 h86_87
private theorem h84_87 : Mixed 5021 5024 := mixed_join (b:=5022) h84_85 h85_87
private theorem h87_88 : Mixed 5024 5039 := g5023
private theorem h88_89 : Mixed 5039 5040 := r5039
private theorem h89_90 : Mixed 5040 5041 := g5039
private theorem h88_90 : Mixed 5039 5041 := mixed_join (b:=5040) h88_89 h89_90
private theorem h87_90 : Mixed 5024 5041 := mixed_join (b:=5039) h87_88 h88_90
private theorem h84_90 : Mixed 5021 5041 := mixed_join (b:=5024) h84_87 h87_90
private theorem h90_91 : Mixed 5041 5042 := r5041
private theorem h91_92 : Mixed 5042 5051 := g5041
private theorem h92_93 : Mixed 5051 5052 := r5051
private theorem h91_93 : Mixed 5042 5052 := mixed_join (b:=5051) h91_92 h92_93
private theorem h90_93 : Mixed 5041 5052 := mixed_join (b:=5042) h90_91 h91_93
private theorem h93_94 : Mixed 5052 5059 := g5051
private theorem h94_95 : Mixed 5059 5060 := r5059
private theorem h95_96 : Mixed 5060 5077 := g5059
private theorem h94_96 : Mixed 5059 5077 := mixed_join (b:=5060) h94_95 h95_96
private theorem h93_96 : Mixed 5052 5077 := mixed_join (b:=5059) h93_94 h94_96
private theorem h90_96 : Mixed 5041 5077 := mixed_join (b:=5052) h90_93 h93_96
private theorem h84_96 : Mixed 5021 5077 := mixed_join (b:=5041) h84_90 h90_96
private theorem h72_96 : Mixed 4987 5077 := mixed_join (b:=5021) h72_84 h84_96
private theorem h48_96 : Mixed 4909 5077 := mixed_join (b:=4987) h48_72 h72_96
private theorem h0_96 : Mixed 4673 5077 := mixed_join (b:=4909) h0_48 h48_96
public theorem rows : Mixed 4673 5077 := h0_96
end ButheNumeric.Rect.RectGroup014
