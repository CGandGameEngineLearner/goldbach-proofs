module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup026
private theorem s9719x0_1 : Sum (candidate 9719) 1 192 (-949) := checked (by decide +kernel)
private theorem s9719x1_2 : Sum (candidate 9719) 193 192 1943 := checked (by decide +kernel)
private theorem s9719x2_3 : Sum (candidate 9719) 385 38 (-497) := checked (by decide +kernel)
private theorem s9719x1_3 : Sum (candidate 9719) 193 230 1446 := join (a:=193) (n:=192) (m:=38) (z:=1943) (w:=(-497)) s9719x1_2 s9719x2_3
private theorem s9719x0_3 : Sum (candidate 9719) 1 422 497 := join (a:=1) (n:=192) (m:=230) (z:=(-949)) (w:=1446) s9719x0_1 s9719x1_3
private theorem p9719x0_1 : Sum (page 9719) 0 32 94736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9719x1_2 : Sum (page 9719) 32 32 (-76305) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9719x0_2 : Sum (page 9719) 0 64 18431 := join (a:=0) (n:=32) (m:=32) (z:=94736) (w:=(-76305)) p9719x0_1 p9719x1_2
private theorem p9719x2_3 : Sum (page 9719) 64 32 (-97575) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9719x3_4 : Sum (page 9719) 96 32 69195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9719x2_4 : Sum (page 9719) 64 64 (-28380) := join (a:=64) (n:=32) (m:=32) (z:=(-97575)) (w:=69195) p9719x2_3 p9719x3_4
private theorem p9719x0_4 : Sum (page 9719) 0 128 (-9949) := join (a:=0) (n:=64) (m:=64) (z:=18431) (w:=(-28380)) p9719x0_2 p9719x2_4
private theorem p9719x4_5 : Sum (page 9719) 128 32 10246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9719x5_6 : Sum (page 9719) 160 32 3345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9719x4_6 : Sum (page 9719) 128 64 13591 := join (a:=128) (n:=32) (m:=32) (z:=10246) (w:=3345) p9719x4_5 p9719x5_6
private theorem p9719x6_7 : Sum (page 9719) 192 32 (-45041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9719x7_8 : Sum (page 9719) 224 14 38371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9719x6_8 : Sum (page 9719) 192 46 (-6670) := join (a:=192) (n:=32) (m:=14) (z:=(-45041)) (w:=38371) p9719x6_7 p9719x7_8
private theorem p9719x4_8 : Sum (page 9719) 128 110 6921 := join (a:=128) (n:=64) (m:=46) (z:=13591) (w:=(-6670)) p9719x4_6 p9719x6_8
private theorem p9719x0_8 : Sum (page 9719) 0 238 (-3028) := join (a:=0) (n:=128) (m:=110) (z:=(-9949)) (w:=6921) p9719x0_4 p9719x4_8
private theorem r9719 : Mixed 9719 9720 := rect_one (certify (K:=422) (blocks:=238) (s:=497) (t:=(-3028)) (by decide +kernel) s9719x0_3 p9719x0_8 (by decide +kernel))
private theorem g9719 : Mixed 9720 9721 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s9721x0_1 : Sum (candidate 9721) 1 192 (-817) := checked (by decide +kernel)
private theorem s9721x1_2 : Sum (candidate 9721) 193 192 1746 := checked (by decide +kernel)
private theorem s9721x2_3 : Sum (candidate 9721) 385 38 (-439) := checked (by decide +kernel)
private theorem s9721x1_3 : Sum (candidate 9721) 193 230 1307 := join (a:=193) (n:=192) (m:=38) (z:=1746) (w:=(-439)) s9721x1_2 s9721x2_3
private theorem s9721x0_3 : Sum (candidate 9721) 1 422 490 := join (a:=1) (n:=192) (m:=230) (z:=(-817)) (w:=1307) s9721x0_1 s9721x1_3
private theorem p9721x0_1 : Sum (page 9721) 0 32 94761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9721x1_2 : Sum (page 9721) 32 32 (-76453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9721x0_2 : Sum (page 9721) 0 64 18308 := join (a:=0) (n:=32) (m:=32) (z:=94761) (w:=(-76453)) p9721x0_1 p9721x1_2
private theorem p9721x2_3 : Sum (page 9721) 64 32 (-97541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9721x3_4 : Sum (page 9721) 96 32 69257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9721x2_4 : Sum (page 9721) 64 64 (-28284) := join (a:=64) (n:=32) (m:=32) (z:=(-97541)) (w:=69257) p9721x2_3 p9721x3_4
private theorem p9721x0_4 : Sum (page 9721) 0 128 (-9976) := join (a:=0) (n:=64) (m:=64) (z:=18308) (w:=(-28284)) p9721x0_2 p9721x2_4
private theorem p9721x4_5 : Sum (page 9721) 128 32 10270 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9721x5_6 : Sum (page 9721) 160 32 3380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9721x4_6 : Sum (page 9721) 128 64 13650 := join (a:=128) (n:=32) (m:=32) (z:=10270) (w:=3380) p9721x4_5 p9721x5_6
private theorem p9721x6_7 : Sum (page 9721) 192 32 (-45007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9721x7_8 : Sum (page 9721) 224 14 38312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9721x6_8 : Sum (page 9721) 192 46 (-6695) := join (a:=192) (n:=32) (m:=14) (z:=(-45007)) (w:=38312) p9721x6_7 p9721x7_8
private theorem p9721x4_8 : Sum (page 9721) 128 110 6955 := join (a:=128) (n:=64) (m:=46) (z:=13650) (w:=(-6695)) p9721x4_6 p9721x6_8
private theorem p9721x0_8 : Sum (page 9721) 0 238 (-3021) := join (a:=0) (n:=128) (m:=110) (z:=(-9976)) (w:=6955) p9721x0_4 p9721x4_8
private theorem r9721 : Mixed 9721 9722 := rect_one (certify (K:=422) (blocks:=238) (s:=490) (t:=(-3021)) (by decide +kernel) s9721x0_3 p9721x0_8 (by decide +kernel))
private theorem g9721 : Mixed 9722 9733 := from_sparse (skip_interval (n:=11) (w:=0x104a020484c8e020c8100602) (by decide +kernel))
private theorem s9733x0_1 : Sum (candidate 9733) 1 192 (-796) := checked (by decide +kernel)
private theorem s9733x1_2 : Sum (candidate 9733) 193 192 1773 := checked (by decide +kernel)
private theorem s9733x2_3 : Sum (candidate 9733) 385 37 (-566) := checked (by decide +kernel)
private theorem s9733x1_3 : Sum (candidate 9733) 193 229 1207 := join (a:=193) (n:=192) (m:=37) (z:=1773) (w:=(-566)) s9733x1_2 s9733x2_3
private theorem s9733x0_3 : Sum (candidate 9733) 1 421 411 := join (a:=1) (n:=192) (m:=229) (z:=(-796)) (w:=1207) s9733x0_1 s9733x1_3
private theorem p9733x0_1 : Sum (page 9733) 0 32 94645 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9733x1_2 : Sum (page 9733) 32 32 (-76283) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9733x0_2 : Sum (page 9733) 0 64 18362 := join (a:=0) (n:=32) (m:=32) (z:=94645) (w:=(-76283)) p9733x0_1 p9733x1_2
private theorem p9733x2_3 : Sum (page 9733) 64 32 (-97429) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9733x3_4 : Sum (page 9733) 96 32 69173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9733x2_4 : Sum (page 9733) 64 64 (-28256) := join (a:=64) (n:=32) (m:=32) (z:=(-97429)) (w:=69173) p9733x2_3 p9733x3_4
private theorem p9733x0_4 : Sum (page 9733) 0 128 (-9894) := join (a:=0) (n:=64) (m:=64) (z:=18362) (w:=(-28256)) p9733x0_2 p9733x2_4
private theorem p9733x4_5 : Sum (page 9733) 128 32 10259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9733x5_6 : Sum (page 9733) 160 32 3412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9733x4_6 : Sum (page 9733) 128 64 13671 := join (a:=128) (n:=32) (m:=32) (z:=10259) (w:=3412) p9733x4_5 p9733x5_6
private theorem p9733x6_7 : Sum (page 9733) 192 32 (-45003) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9733x7_8 : Sum (page 9733) 224 14 38290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9733x6_8 : Sum (page 9733) 192 46 (-6713) := join (a:=192) (n:=32) (m:=14) (z:=(-45003)) (w:=38290) p9733x6_7 p9733x7_8
private theorem p9733x4_8 : Sum (page 9733) 128 110 6958 := join (a:=128) (n:=64) (m:=46) (z:=13671) (w:=(-6713)) p9733x4_6 p9733x6_8
private theorem p9733x0_8 : Sum (page 9733) 0 238 (-2936) := join (a:=0) (n:=128) (m:=110) (z:=(-9894)) (w:=6958) p9733x0_4 p9733x4_8
private theorem r9733 : Mixed 9733 9734 := rect_one (certify (K:=421) (blocks:=238) (s:=411) (t:=(-2936)) (by decide +kernel) s9733x0_3 p9733x0_8 (by decide +kernel))
private theorem g9733 : Mixed 9734 9739 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s9739x0_1 : Sum (candidate 9739) 1 192 (-925) := checked (by decide +kernel)
private theorem s9739x1_2 : Sum (candidate 9739) 193 192 1912 := checked (by decide +kernel)
private theorem s9739x2_3 : Sum (candidate 9739) 385 37 (-480) := checked (by decide +kernel)
private theorem s9739x1_3 : Sum (candidate 9739) 193 229 1432 := join (a:=193) (n:=192) (m:=37) (z:=1912) (w:=(-480)) s9739x1_2 s9739x2_3
private theorem s9739x0_3 : Sum (candidate 9739) 1 421 507 := join (a:=1) (n:=192) (m:=229) (z:=(-925)) (w:=1432) s9739x0_1 s9739x1_3
private theorem p9739x0_1 : Sum (page 9739) 0 32 94560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9739x1_2 : Sum (page 9739) 32 32 (-76231) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9739x0_2 : Sum (page 9739) 0 64 18329 := join (a:=0) (n:=32) (m:=32) (z:=94560) (w:=(-76231)) p9739x0_1 p9739x1_2
private theorem p9739x2_3 : Sum (page 9739) 64 32 (-97381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9739x3_4 : Sum (page 9739) 96 32 69064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9739x2_4 : Sum (page 9739) 64 64 (-28317) := join (a:=64) (n:=32) (m:=32) (z:=(-97381)) (w:=69064) p9739x2_3 p9739x3_4
private theorem p9739x0_4 : Sum (page 9739) 0 128 (-9988) := join (a:=0) (n:=64) (m:=64) (z:=18329) (w:=(-28317)) p9739x0_2 p9739x2_4
private theorem p9739x4_5 : Sum (page 9739) 128 32 10261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9739x5_6 : Sum (page 9739) 160 32 3323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9739x4_6 : Sum (page 9739) 128 64 13584 := join (a:=128) (n:=32) (m:=32) (z:=10261) (w:=3323) p9739x4_5 p9739x5_6
private theorem p9739x6_7 : Sum (page 9739) 192 32 (-44955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9739x7_8 : Sum (page 9739) 224 14 38327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9739x6_8 : Sum (page 9739) 192 46 (-6628) := join (a:=192) (n:=32) (m:=14) (z:=(-44955)) (w:=38327) p9739x6_7 p9739x7_8
private theorem p9739x4_8 : Sum (page 9739) 128 110 6956 := join (a:=128) (n:=64) (m:=46) (z:=13584) (w:=(-6628)) p9739x4_6 p9739x6_8
private theorem p9739x0_8 : Sum (page 9739) 0 238 (-3032) := join (a:=0) (n:=128) (m:=110) (z:=(-9988)) (w:=6956) p9739x0_4 p9739x4_8
private theorem r9739 : Mixed 9739 9740 := rect_one (certify (K:=421) (blocks:=238) (s:=507) (t:=(-3032)) (by decide +kernel) s9739x0_3 p9739x0_8 (by decide +kernel))
private theorem g9739 : Mixed 9740 9743 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s9743x0_1 : Sum (candidate 9743) 1 192 (-1099) := checked (by decide +kernel)
private theorem s9743x1_2 : Sum (candidate 9743) 193 192 1992 := checked (by decide +kernel)
private theorem s9743x2_3 : Sum (candidate 9743) 385 37 (-469) := checked (by decide +kernel)
private theorem s9743x1_3 : Sum (candidate 9743) 193 229 1523 := join (a:=193) (n:=192) (m:=37) (z:=1992) (w:=(-469)) s9743x1_2 s9743x2_3
private theorem s9743x0_3 : Sum (candidate 9743) 1 421 424 := join (a:=1) (n:=192) (m:=229) (z:=(-1099)) (w:=1523) s9743x0_1 s9743x1_3
private theorem p9743x0_1 : Sum (page 9743) 0 32 94602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9743x1_2 : Sum (page 9743) 32 32 (-76235) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9743x0_2 : Sum (page 9743) 0 64 18367 := join (a:=0) (n:=32) (m:=32) (z:=94602) (w:=(-76235)) p9743x0_1 p9743x1_2
private theorem p9743x2_3 : Sum (page 9743) 64 32 (-97340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9743x3_4 : Sum (page 9743) 96 32 69057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9743x2_4 : Sum (page 9743) 64 64 (-28283) := join (a:=64) (n:=32) (m:=32) (z:=(-97340)) (w:=69057) p9743x2_3 p9743x3_4
private theorem p9743x0_4 : Sum (page 9743) 0 128 (-9916) := join (a:=0) (n:=64) (m:=64) (z:=18367) (w:=(-28283)) p9743x0_2 p9743x2_4
private theorem p9743x4_5 : Sum (page 9743) 128 32 10334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9743x5_6 : Sum (page 9743) 160 32 3309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9743x4_6 : Sum (page 9743) 128 64 13643 := join (a:=128) (n:=32) (m:=32) (z:=10334) (w:=3309) p9743x4_5 p9743x5_6
private theorem p9743x6_7 : Sum (page 9743) 192 32 (-44912) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9743x7_8 : Sum (page 9743) 224 14 38236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9743x6_8 : Sum (page 9743) 192 46 (-6676) := join (a:=192) (n:=32) (m:=14) (z:=(-44912)) (w:=38236) p9743x6_7 p9743x7_8
private theorem p9743x4_8 : Sum (page 9743) 128 110 6967 := join (a:=128) (n:=64) (m:=46) (z:=13643) (w:=(-6676)) p9743x4_6 p9743x6_8
private theorem p9743x0_8 : Sum (page 9743) 0 238 (-2949) := join (a:=0) (n:=128) (m:=110) (z:=(-9916)) (w:=6967) p9743x0_4 p9743x4_8
private theorem r9743 : Mixed 9743 9744 := rect_one (certify (K:=421) (blocks:=238) (s:=424) (t:=(-2949)) (by decide +kernel) s9743x0_3 p9743x0_8 (by decide +kernel))
private theorem g9743 : Mixed 9744 9749 := from_sparse (skip_interval (n:=5) (w:=0x40d8080a10) (by decide +kernel))
private theorem s9749x0_1 : Sum (candidate 9749) 1 192 (-1077) := checked (by decide +kernel)
private theorem s9749x1_2 : Sum (candidate 9749) 193 192 2103 := checked (by decide +kernel)
private theorem s9749x2_3 : Sum (candidate 9749) 385 36 (-461) := checked (by decide +kernel)
private theorem s9749x1_3 : Sum (candidate 9749) 193 228 1642 := join (a:=193) (n:=192) (m:=36) (z:=2103) (w:=(-461)) s9749x1_2 s9749x2_3
private theorem s9749x0_3 : Sum (candidate 9749) 1 420 565 := join (a:=1) (n:=192) (m:=228) (z:=(-1077)) (w:=1642) s9749x0_1 s9749x1_3
private theorem p9749x0_1 : Sum (page 9749) 0 32 94470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9749x1_2 : Sum (page 9749) 32 32 (-76098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9749x0_2 : Sum (page 9749) 0 64 18372 := join (a:=0) (n:=32) (m:=32) (z:=94470) (w:=(-76098)) p9749x0_1 p9749x1_2
private theorem p9749x2_3 : Sum (page 9749) 64 32 (-97264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9749x3_4 : Sum (page 9749) 96 32 68989 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9749x2_4 : Sum (page 9749) 64 64 (-28275) := join (a:=64) (n:=32) (m:=32) (z:=(-97264)) (w:=68989) p9749x2_3 p9749x3_4
private theorem p9749x0_4 : Sum (page 9749) 0 128 (-9903) := join (a:=0) (n:=64) (m:=64) (z:=18372) (w:=(-28275)) p9749x0_2 p9749x2_4
private theorem p9749x4_5 : Sum (page 9749) 128 32 10140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9749x5_6 : Sum (page 9749) 160 32 3351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9749x4_6 : Sum (page 9749) 128 64 13491 := join (a:=128) (n:=32) (m:=32) (z:=10140) (w:=3351) p9749x4_5 p9749x5_6
private theorem p9749x6_7 : Sum (page 9749) 192 32 (-44931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9749x7_8 : Sum (page 9749) 224 14 38259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9749x6_8 : Sum (page 9749) 192 46 (-6672) := join (a:=192) (n:=32) (m:=14) (z:=(-44931)) (w:=38259) p9749x6_7 p9749x7_8
private theorem p9749x4_8 : Sum (page 9749) 128 110 6819 := join (a:=128) (n:=64) (m:=46) (z:=13491) (w:=(-6672)) p9749x4_6 p9749x6_8
private theorem p9749x0_8 : Sum (page 9749) 0 238 (-3084) := join (a:=0) (n:=128) (m:=110) (z:=(-9903)) (w:=6819) p9749x0_4 p9749x4_8
private theorem r9749 : Mixed 9749 9750 := rect_one (certify (K:=420) (blocks:=238) (s:=565) (t:=(-3084)) (by decide +kernel) s9749x0_3 p9749x0_8 (by decide +kernel))
private theorem g9749 : Mixed 9750 9767 := from_sparse (skip_interval (n:=17) (w:=0x2048101a02158800602058100a02018206202) (by decide +kernel))
private theorem s9767x0_1 : Sum (candidate 9767) 1 192 (-737) := checked (by decide +kernel)
private theorem s9767x1_2 : Sum (candidate 9767) 193 192 1587 := checked (by decide +kernel)
private theorem s9767x2_3 : Sum (candidate 9767) 385 36 (-456) := checked (by decide +kernel)
private theorem s9767x1_3 : Sum (candidate 9767) 193 228 1131 := join (a:=193) (n:=192) (m:=36) (z:=1587) (w:=(-456)) s9767x1_2 s9767x2_3
private theorem s9767x0_3 : Sum (candidate 9767) 1 420 394 := join (a:=1) (n:=192) (m:=228) (z:=(-737)) (w:=1131) s9767x0_1 s9767x1_3
private theorem p9767x0_1 : Sum (page 9767) 0 32 94284 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9767x1_2 : Sum (page 9767) 32 32 (-75970) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9767x0_2 : Sum (page 9767) 0 64 18314 := join (a:=0) (n:=32) (m:=32) (z:=94284) (w:=(-75970)) p9767x0_1 p9767x1_2
private theorem p9767x2_3 : Sum (page 9767) 64 32 (-97077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9767x3_4 : Sum (page 9767) 96 32 68857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9767x2_4 : Sum (page 9767) 64 64 (-28220) := join (a:=64) (n:=32) (m:=32) (z:=(-97077)) (w:=68857) p9767x2_3 p9767x3_4
private theorem p9767x0_4 : Sum (page 9767) 0 128 (-9906) := join (a:=0) (n:=64) (m:=64) (z:=18314) (w:=(-28220)) p9767x0_2 p9767x2_4
private theorem p9767x4_5 : Sum (page 9767) 128 32 10249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9767x5_6 : Sum (page 9767) 160 32 3406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9767x4_6 : Sum (page 9767) 128 64 13655 := join (a:=128) (n:=32) (m:=32) (z:=10249) (w:=3406) p9767x4_5 p9767x5_6
private theorem p9767x6_7 : Sum (page 9767) 192 32 (-44822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9767x7_8 : Sum (page 9767) 224 14 38160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9767x6_8 : Sum (page 9767) 192 46 (-6662) := join (a:=192) (n:=32) (m:=14) (z:=(-44822)) (w:=38160) p9767x6_7 p9767x7_8
private theorem p9767x4_8 : Sum (page 9767) 128 110 6993 := join (a:=128) (n:=64) (m:=46) (z:=13655) (w:=(-6662)) p9767x4_6 p9767x6_8
private theorem p9767x0_8 : Sum (page 9767) 0 238 (-2913) := join (a:=0) (n:=128) (m:=110) (z:=(-9906)) (w:=6993) p9767x0_4 p9767x4_8
private theorem r9767 : Mixed 9767 9768 := rect_one (certify (K:=420) (blocks:=238) (s:=394) (t:=(-2913)) (by decide +kernel) s9767x0_3 p9767x0_8 (by decide +kernel))
private theorem g9767 : Mixed 9768 9769 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s9769x0_1 : Sum (candidate 9769) 1 192 (-877) := checked (by decide +kernel)
private theorem s9769x1_2 : Sum (candidate 9769) 193 192 1782 := checked (by decide +kernel)
private theorem s9769x2_3 : Sum (candidate 9769) 385 36 (-452) := checked (by decide +kernel)
private theorem s9769x1_3 : Sum (candidate 9769) 193 228 1330 := join (a:=193) (n:=192) (m:=36) (z:=1782) (w:=(-452)) s9769x1_2 s9769x2_3
private theorem s9769x0_3 : Sum (candidate 9769) 1 420 453 := join (a:=1) (n:=192) (m:=228) (z:=(-877)) (w:=1330) s9769x0_1 s9769x1_3
private theorem p9769x0_1 : Sum (page 9769) 0 32 94338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9769x1_2 : Sum (page 9769) 32 32 (-76041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9769x0_2 : Sum (page 9769) 0 64 18297 := join (a:=0) (n:=32) (m:=32) (z:=94338) (w:=(-76041)) p9769x0_1 p9769x1_2
private theorem p9769x2_3 : Sum (page 9769) 64 32 (-97074) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9769x3_4 : Sum (page 9769) 96 32 68868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9769x2_4 : Sum (page 9769) 64 64 (-28206) := join (a:=64) (n:=32) (m:=32) (z:=(-97074)) (w:=68868) p9769x2_3 p9769x3_4
private theorem p9769x0_4 : Sum (page 9769) 0 128 (-9909) := join (a:=0) (n:=64) (m:=64) (z:=18297) (w:=(-28206)) p9769x0_2 p9769x2_4
private theorem p9769x4_5 : Sum (page 9769) 128 32 10241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9769x5_6 : Sum (page 9769) 160 32 3338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9769x4_6 : Sum (page 9769) 128 64 13579 := join (a:=128) (n:=32) (m:=32) (z:=10241) (w:=3338) p9769x4_5 p9769x5_6
private theorem p9769x6_7 : Sum (page 9769) 192 32 (-44812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9769x7_8 : Sum (page 9769) 224 14 38170 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9769x6_8 : Sum (page 9769) 192 46 (-6642) := join (a:=192) (n:=32) (m:=14) (z:=(-44812)) (w:=38170) p9769x6_7 p9769x7_8
private theorem p9769x4_8 : Sum (page 9769) 128 110 6937 := join (a:=128) (n:=64) (m:=46) (z:=13579) (w:=(-6642)) p9769x4_6 p9769x6_8
private theorem p9769x0_8 : Sum (page 9769) 0 238 (-2972) := join (a:=0) (n:=128) (m:=110) (z:=(-9909)) (w:=6937) p9769x0_4 p9769x4_8
private theorem r9769 : Mixed 9769 9770 := rect_one (certify (K:=420) (blocks:=238) (s:=453) (t:=(-2972)) (by decide +kernel) s9769x0_3 p9769x0_8 (by decide +kernel))
private theorem g9769 : Mixed 9770 9781 := from_sparse (skip_interval (n:=11) (w:=0x100e020184032020e8100602) (by decide +kernel))
private theorem s9781x0_1 : Sum (candidate 9781) 1 192 (-1063) := checked (by decide +kernel)
private theorem s9781x1_2 : Sum (candidate 9781) 193 192 2111 := checked (by decide +kernel)
private theorem s9781x2_3 : Sum (candidate 9781) 385 37 (-605) := checked (by decide +kernel)
private theorem s9781x1_3 : Sum (candidate 9781) 193 229 1506 := join (a:=193) (n:=192) (m:=37) (z:=2111) (w:=(-605)) s9781x1_2 s9781x2_3
private theorem s9781x0_3 : Sum (candidate 9781) 1 421 443 := join (a:=1) (n:=192) (m:=229) (z:=(-1063)) (w:=1506) s9781x0_1 s9781x1_3
private theorem p9781x0_1 : Sum (page 9781) 0 32 94164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9781x1_2 : Sum (page 9781) 32 32 (-75946) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9781x0_2 : Sum (page 9781) 0 64 18218 := join (a:=0) (n:=32) (m:=32) (z:=94164) (w:=(-75946)) p9781x0_1 p9781x1_2
private theorem p9781x2_3 : Sum (page 9781) 64 32 (-96937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9781x3_4 : Sum (page 9781) 96 32 68750 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9781x2_4 : Sum (page 9781) 64 64 (-28187) := join (a:=64) (n:=32) (m:=32) (z:=(-96937)) (w:=68750) p9781x2_3 p9781x3_4
private theorem p9781x0_4 : Sum (page 9781) 0 128 (-9969) := join (a:=0) (n:=64) (m:=64) (z:=18218) (w:=(-28187)) p9781x0_2 p9781x2_4
private theorem p9781x4_5 : Sum (page 9781) 128 32 10251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9781x5_6 : Sum (page 9781) 160 32 3299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9781x4_6 : Sum (page 9781) 128 64 13550 := join (a:=128) (n:=32) (m:=32) (z:=10251) (w:=3299) p9781x4_5 p9781x5_6
private theorem p9781x6_7 : Sum (page 9781) 192 32 (-44696) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9781x7_8 : Sum (page 9781) 224 13 21307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9781x6_8 : Sum (page 9781) 192 45 (-23389) := join (a:=192) (n:=32) (m:=13) (z:=(-44696)) (w:=21307) p9781x6_7 p9781x7_8
private theorem p9781x4_8 : Sum (page 9781) 128 109 (-9839) := join (a:=128) (n:=64) (m:=45) (z:=13550) (w:=(-23389)) p9781x4_6 p9781x6_8
private theorem p9781x0_8 : Sum (page 9781) 0 237 (-19808) := join (a:=0) (n:=128) (m:=109) (z:=(-9969)) (w:=(-9839)) p9781x0_4 p9781x4_8
private theorem r9781 : Mixed 9781 9782 := rect_one (certify (K:=421) (blocks:=237) (s:=443) (t:=(-19808)) (by decide +kernel) s9781x0_3 p9781x0_8 (by decide +kernel))
private theorem g9781 : Mixed 9782 9787 := from_sparse (skip_interval (n:=5) (w:=0x2028201202) (by decide +kernel))
private theorem s9787x0_1 : Sum (candidate 9787) 1 192 (-1181) := checked (by decide +kernel)
private theorem s9787x1_2 : Sum (candidate 9787) 193 192 2089 := checked (by decide +kernel)
private theorem s9787x2_3 : Sum (candidate 9787) 385 37 (-517) := checked (by decide +kernel)
private theorem s9787x1_3 : Sum (candidate 9787) 193 229 1572 := join (a:=193) (n:=192) (m:=37) (z:=2089) (w:=(-517)) s9787x1_2 s9787x2_3
private theorem s9787x0_3 : Sum (candidate 9787) 1 421 391 := join (a:=1) (n:=192) (m:=229) (z:=(-1181)) (w:=1572) s9787x0_1 s9787x1_3
private theorem p9787x0_1 : Sum (page 9787) 0 32 94082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9787x1_2 : Sum (page 9787) 32 32 (-75838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9787x0_2 : Sum (page 9787) 0 64 18244 := join (a:=0) (n:=32) (m:=32) (z:=94082) (w:=(-75838)) p9787x0_1 p9787x1_2
private theorem p9787x2_3 : Sum (page 9787) 64 32 (-96818) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9787x3_4 : Sum (page 9787) 96 32 68769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9787x2_4 : Sum (page 9787) 64 64 (-28049) := join (a:=64) (n:=32) (m:=32) (z:=(-96818)) (w:=68769) p9787x2_3 p9787x3_4
private theorem p9787x0_4 : Sum (page 9787) 0 128 (-9805) := join (a:=0) (n:=64) (m:=64) (z:=18244) (w:=(-28049)) p9787x0_2 p9787x2_4
private theorem p9787x4_5 : Sum (page 9787) 128 32 10192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9787x5_6 : Sum (page 9787) 160 32 3298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9787x4_6 : Sum (page 9787) 128 64 13490 := join (a:=128) (n:=32) (m:=32) (z:=10192) (w:=3298) p9787x4_5 p9787x5_6
private theorem p9787x6_7 : Sum (page 9787) 192 32 (-44718) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9787x7_8 : Sum (page 9787) 224 13 21277 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9787x6_8 : Sum (page 9787) 192 45 (-23441) := join (a:=192) (n:=32) (m:=13) (z:=(-44718)) (w:=21277) p9787x6_7 p9787x7_8
private theorem p9787x4_8 : Sum (page 9787) 128 109 (-9951) := join (a:=128) (n:=64) (m:=45) (z:=13490) (w:=(-23441)) p9787x4_6 p9787x6_8
private theorem p9787x0_8 : Sum (page 9787) 0 237 (-19756) := join (a:=0) (n:=128) (m:=109) (z:=(-9805)) (w:=(-9951)) p9787x0_4 p9787x4_8
private theorem r9787 : Mixed 9787 9788 := rect_one (certify (K:=421) (blocks:=237) (s:=391) (t:=(-19756)) (by decide +kernel) s9787x0_3 p9787x0_8 (by decide +kernel))
private theorem g9787 : Mixed 9788 9791 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s9791x0_1 : Sum (candidate 9791) 1 192 (-891) := checked (by decide +kernel)
private theorem s9791x1_2 : Sum (candidate 9791) 193 192 2038 := checked (by decide +kernel)
private theorem s9791x2_3 : Sum (candidate 9791) 385 36 (-464) := checked (by decide +kernel)
private theorem s9791x1_3 : Sum (candidate 9791) 193 228 1574 := join (a:=193) (n:=192) (m:=36) (z:=2038) (w:=(-464)) s9791x1_2 s9791x2_3
private theorem s9791x0_3 : Sum (candidate 9791) 1 420 683 := join (a:=1) (n:=192) (m:=228) (z:=(-891)) (w:=1574) s9791x0_1 s9791x1_3
private theorem p9791x0_1 : Sum (page 9791) 0 32 94059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9791x1_2 : Sum (page 9791) 32 32 (-75924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9791x0_2 : Sum (page 9791) 0 64 18135 := join (a:=0) (n:=32) (m:=32) (z:=94059) (w:=(-75924)) p9791x0_1 p9791x1_2
private theorem p9791x2_3 : Sum (page 9791) 64 32 (-96846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9791x3_4 : Sum (page 9791) 96 32 68633 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9791x2_4 : Sum (page 9791) 64 64 (-28213) := join (a:=64) (n:=32) (m:=32) (z:=(-96846)) (w:=68633) p9791x2_3 p9791x3_4
private theorem p9791x0_4 : Sum (page 9791) 0 128 (-10078) := join (a:=0) (n:=64) (m:=64) (z:=18135) (w:=(-28213)) p9791x0_2 p9791x2_4
private theorem p9791x4_5 : Sum (page 9791) 128 32 10178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9791x5_6 : Sum (page 9791) 160 32 3338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9791x4_6 : Sum (page 9791) 128 64 13516 := join (a:=128) (n:=32) (m:=32) (z:=10178) (w:=3338) p9791x4_5 p9791x5_6
private theorem p9791x6_7 : Sum (page 9791) 192 32 (-44722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9791x7_8 : Sum (page 9791) 224 13 21282 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9791x6_8 : Sum (page 9791) 192 45 (-23440) := join (a:=192) (n:=32) (m:=13) (z:=(-44722)) (w:=21282) p9791x6_7 p9791x7_8
private theorem p9791x4_8 : Sum (page 9791) 128 109 (-9924) := join (a:=128) (n:=64) (m:=45) (z:=13516) (w:=(-23440)) p9791x4_6 p9791x6_8
private theorem p9791x0_8 : Sum (page 9791) 0 237 (-20002) := join (a:=0) (n:=128) (m:=109) (z:=(-10078)) (w:=(-9924)) p9791x0_4 p9791x4_8
private theorem r9791 : Mixed 9791 9792 := rect_one (certify (K:=420) (blocks:=237) (s:=683) (t:=(-20002)) (by decide +kernel) s9791x0_3 p9791x0_8 (by decide +kernel))
private theorem g9791 : Mixed 9792 9803 := from_sparse (skip_interval (n:=11) (w:=0x8a20814808c204018080e40) (by decide +kernel))
private theorem s9803x0_1 : Sum (candidate 9803) 1 192 (-902) := checked (by decide +kernel)
private theorem s9803x1_2 : Sum (candidate 9803) 193 192 1933 := checked (by decide +kernel)
private theorem s9803x2_3 : Sum (candidate 9803) 385 36 (-552) := checked (by decide +kernel)
private theorem s9803x1_3 : Sum (candidate 9803) 193 228 1381 := join (a:=193) (n:=192) (m:=36) (z:=1933) (w:=(-552)) s9803x1_2 s9803x2_3
private theorem s9803x0_3 : Sum (candidate 9803) 1 420 479 := join (a:=1) (n:=192) (m:=228) (z:=(-902)) (w:=1381) s9803x0_1 s9803x1_3
private theorem p9803x0_1 : Sum (page 9803) 0 32 93949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9803x1_2 : Sum (page 9803) 32 32 (-75731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9803x0_2 : Sum (page 9803) 0 64 18218 := join (a:=0) (n:=32) (m:=32) (z:=93949) (w:=(-75731)) p9803x0_1 p9803x1_2
private theorem p9803x2_3 : Sum (page 9803) 64 32 (-96678) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9803x3_4 : Sum (page 9803) 96 32 68584 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9803x2_4 : Sum (page 9803) 64 64 (-28094) := join (a:=64) (n:=32) (m:=32) (z:=(-96678)) (w:=68584) p9803x2_3 p9803x3_4
private theorem p9803x0_4 : Sum (page 9803) 0 128 (-9876) := join (a:=0) (n:=64) (m:=64) (z:=18218) (w:=(-28094)) p9803x0_2 p9803x2_4
private theorem p9803x4_5 : Sum (page 9803) 128 32 10179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9803x5_6 : Sum (page 9803) 160 32 3301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9803x4_6 : Sum (page 9803) 128 64 13480 := join (a:=128) (n:=32) (m:=32) (z:=10179) (w:=3301) p9803x4_5 p9803x5_6
private theorem p9803x6_7 : Sum (page 9803) 192 32 (-44666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9803x7_8 : Sum (page 9803) 224 13 21264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9803x6_8 : Sum (page 9803) 192 45 (-23402) := join (a:=192) (n:=32) (m:=13) (z:=(-44666)) (w:=21264) p9803x6_7 p9803x7_8
private theorem p9803x4_8 : Sum (page 9803) 128 109 (-9922) := join (a:=128) (n:=64) (m:=45) (z:=13480) (w:=(-23402)) p9803x4_6 p9803x6_8
private theorem p9803x0_8 : Sum (page 9803) 0 237 (-19798) := join (a:=0) (n:=128) (m:=109) (z:=(-9876)) (w:=(-9922)) p9803x0_4 p9803x4_8
private theorem r9803 : Mixed 9803 9804 := rect_one (certify (K:=420) (blocks:=237) (s:=479) (t:=(-19798)) (by decide +kernel) s9803x0_3 p9803x0_8 (by decide +kernel))
private theorem g9803 : Mixed 9804 9811 := from_sparse (skip_interval (n:=7) (w:=0x82210018080a04) (by decide +kernel))
private theorem s9811x0_1 : Sum (candidate 9811) 1 192 (-997) := checked (by decide +kernel)
private theorem s9811x1_2 : Sum (candidate 9811) 193 192 2051 := checked (by decide +kernel)
private theorem s9811x2_3 : Sum (candidate 9811) 385 35 (-492) := checked (by decide +kernel)
private theorem s9811x1_3 : Sum (candidate 9811) 193 227 1559 := join (a:=193) (n:=192) (m:=35) (z:=2051) (w:=(-492)) s9811x1_2 s9811x2_3
private theorem s9811x0_3 : Sum (candidate 9811) 1 419 562 := join (a:=1) (n:=192) (m:=227) (z:=(-997)) (w:=1559) s9811x0_1 s9811x1_3
private theorem p9811x0_1 : Sum (page 9811) 0 32 93894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9811x1_2 : Sum (page 9811) 32 32 (-75684) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9811x0_2 : Sum (page 9811) 0 64 18210 := join (a:=0) (n:=32) (m:=32) (z:=93894) (w:=(-75684)) p9811x0_1 p9811x1_2
private theorem p9811x2_3 : Sum (page 9811) 64 32 (-96630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9811x3_4 : Sum (page 9811) 96 32 68527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9811x2_4 : Sum (page 9811) 64 64 (-28103) := join (a:=64) (n:=32) (m:=32) (z:=(-96630)) (w:=68527) p9811x2_3 p9811x3_4
private theorem p9811x0_4 : Sum (page 9811) 0 128 (-9893) := join (a:=0) (n:=64) (m:=64) (z:=18210) (w:=(-28103)) p9811x0_2 p9811x2_4
private theorem p9811x4_5 : Sum (page 9811) 128 32 10232 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9811x5_6 : Sum (page 9811) 160 32 3268 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9811x4_6 : Sum (page 9811) 128 64 13500 := join (a:=128) (n:=32) (m:=32) (z:=10232) (w:=3268) p9811x4_5 p9811x5_6
private theorem p9811x6_7 : Sum (page 9811) 192 32 (-44648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9811x7_8 : Sum (page 9811) 224 13 21206 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9811x6_8 : Sum (page 9811) 192 45 (-23442) := join (a:=192) (n:=32) (m:=13) (z:=(-44648)) (w:=21206) p9811x6_7 p9811x7_8
private theorem p9811x4_8 : Sum (page 9811) 128 109 (-9942) := join (a:=128) (n:=64) (m:=45) (z:=13500) (w:=(-23442)) p9811x4_6 p9811x6_8
private theorem p9811x0_8 : Sum (page 9811) 0 237 (-19835) := join (a:=0) (n:=128) (m:=109) (z:=(-9893)) (w:=(-9942)) p9811x0_4 p9811x4_8
private theorem r9811 : Mixed 9811 9812 := rect_one (certify (K:=419) (blocks:=237) (s:=562) (t:=(-19835)) (by decide +kernel) s9811x0_3 p9811x0_8 (by decide +kernel))
private theorem g9811 : Mixed 9812 9817 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s9817x0_1 : Sum (candidate 9817) 1 192 (-998) := checked (by decide +kernel)
private theorem s9817x1_2 : Sum (candidate 9817) 193 192 1939 := checked (by decide +kernel)
private theorem s9817x2_3 : Sum (candidate 9817) 385 35 (-474) := checked (by decide +kernel)
private theorem s9817x1_3 : Sum (candidate 9817) 193 227 1465 := join (a:=193) (n:=192) (m:=35) (z:=1939) (w:=(-474)) s9817x1_2 s9817x2_3
private theorem s9817x0_3 : Sum (candidate 9817) 1 419 467 := join (a:=1) (n:=192) (m:=227) (z:=(-998)) (w:=1465) s9817x0_1 s9817x1_3
private theorem p9817x0_1 : Sum (page 9817) 0 32 93876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9817x1_2 : Sum (page 9817) 32 32 (-75588) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9817x0_2 : Sum (page 9817) 0 64 18288 := join (a:=0) (n:=32) (m:=32) (z:=93876) (w:=(-75588)) p9817x0_1 p9817x1_2
private theorem p9817x2_3 : Sum (page 9817) 64 32 (-96653) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9817x3_4 : Sum (page 9817) 96 32 68510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9817x2_4 : Sum (page 9817) 64 64 (-28143) := join (a:=64) (n:=32) (m:=32) (z:=(-96653)) (w:=68510) p9817x2_3 p9817x3_4
private theorem p9817x0_4 : Sum (page 9817) 0 128 (-9855) := join (a:=0) (n:=64) (m:=64) (z:=18288) (w:=(-28143)) p9817x0_2 p9817x2_4
private theorem p9817x4_5 : Sum (page 9817) 128 32 10164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9817x5_6 : Sum (page 9817) 160 32 3280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9817x4_6 : Sum (page 9817) 128 64 13444 := join (a:=128) (n:=32) (m:=32) (z:=10164) (w:=3280) p9817x4_5 p9817x5_6
private theorem p9817x6_7 : Sum (page 9817) 192 32 (-44570) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9817x7_8 : Sum (page 9817) 224 13 21241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9817x6_8 : Sum (page 9817) 192 45 (-23329) := join (a:=192) (n:=32) (m:=13) (z:=(-44570)) (w:=21241) p9817x6_7 p9817x7_8
private theorem p9817x4_8 : Sum (page 9817) 128 109 (-9885) := join (a:=128) (n:=64) (m:=45) (z:=13444) (w:=(-23329)) p9817x4_6 p9817x6_8
private theorem p9817x0_8 : Sum (page 9817) 0 237 (-19740) := join (a:=0) (n:=128) (m:=109) (z:=(-9855)) (w:=(-9885)) p9817x0_4 p9817x4_8
private theorem r9817 : Mixed 9817 9818 := rect_one (certify (K:=419) (blocks:=237) (s:=467) (t:=(-19740)) (by decide +kernel) s9817x0_3 p9817x0_8 (by decide +kernel))
private theorem g9817 : Mixed 9818 9829 := from_sparse (skip_interval (n:=11) (w:=0x103e02018801602038101202) (by decide +kernel))
private theorem s9829x0_1 : Sum (candidate 9829) 1 192 (-1122) := checked (by decide +kernel)
private theorem s9829x1_2 : Sum (candidate 9829) 193 192 2181 := checked (by decide +kernel)
private theorem s9829x2_3 : Sum (candidate 9829) 385 35 (-553) := checked (by decide +kernel)
private theorem s9829x1_3 : Sum (candidate 9829) 193 227 1628 := join (a:=193) (n:=192) (m:=35) (z:=2181) (w:=(-553)) s9829x1_2 s9829x2_3
private theorem s9829x0_3 : Sum (candidate 9829) 1 419 506 := join (a:=1) (n:=192) (m:=227) (z:=(-1122)) (w:=1628) s9829x0_1 s9829x1_3
private theorem p9829x0_1 : Sum (page 9829) 0 32 93758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9829x1_2 : Sum (page 9829) 32 32 (-75561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9829x0_2 : Sum (page 9829) 0 64 18197 := join (a:=0) (n:=32) (m:=32) (z:=93758) (w:=(-75561)) p9829x0_1 p9829x1_2
private theorem p9829x2_3 : Sum (page 9829) 64 32 (-96475) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9829x3_4 : Sum (page 9829) 96 32 68403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9829x2_4 : Sum (page 9829) 64 64 (-28072) := join (a:=64) (n:=32) (m:=32) (z:=(-96475)) (w:=68403) p9829x2_3 p9829x3_4
private theorem p9829x0_4 : Sum (page 9829) 0 128 (-9875) := join (a:=0) (n:=64) (m:=64) (z:=18197) (w:=(-28072)) p9829x0_2 p9829x2_4
private theorem p9829x4_5 : Sum (page 9829) 128 32 10109 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9829x5_6 : Sum (page 9829) 160 32 3278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9829x4_6 : Sum (page 9829) 128 64 13387 := join (a:=128) (n:=32) (m:=32) (z:=10109) (w:=3278) p9829x4_5 p9829x5_6
private theorem p9829x6_7 : Sum (page 9829) 192 32 (-44474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9829x7_8 : Sum (page 9829) 224 13 21183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9829x6_8 : Sum (page 9829) 192 45 (-23291) := join (a:=192) (n:=32) (m:=13) (z:=(-44474)) (w:=21183) p9829x6_7 p9829x7_8
private theorem p9829x4_8 : Sum (page 9829) 128 109 (-9904) := join (a:=128) (n:=64) (m:=45) (z:=13387) (w:=(-23291)) p9829x4_6 p9829x6_8
private theorem p9829x0_8 : Sum (page 9829) 0 237 (-19779) := join (a:=0) (n:=128) (m:=109) (z:=(-9875)) (w:=(-9904)) p9829x0_4 p9829x4_8
private theorem r9829 : Mixed 9829 9830 := rect_one (certify (K:=419) (blocks:=237) (s:=506) (t:=(-19779)) (by decide +kernel) s9829x0_3 p9829x0_8 (by decide +kernel))
private theorem g9829 : Mixed 9830 9833 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s9833x0_1 : Sum (candidate 9833) 1 192 (-1222) := checked (by decide +kernel)
private theorem s9833x1_2 : Sum (candidate 9833) 193 192 2278 := checked (by decide +kernel)
private theorem s9833x2_3 : Sum (candidate 9833) 385 35 (-580) := checked (by decide +kernel)
private theorem s9833x1_3 : Sum (candidate 9833) 193 227 1698 := join (a:=193) (n:=192) (m:=35) (z:=2278) (w:=(-580)) s9833x1_2 s9833x2_3
private theorem s9833x0_3 : Sum (candidate 9833) 1 419 476 := join (a:=1) (n:=192) (m:=227) (z:=(-1222)) (w:=1698) s9833x0_1 s9833x1_3
private theorem p9833x0_1 : Sum (page 9833) 0 32 93654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9833x1_2 : Sum (page 9833) 32 32 (-75435) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9833x0_2 : Sum (page 9833) 0 64 18219 := join (a:=0) (n:=32) (m:=32) (z:=93654) (w:=(-75435)) p9833x0_1 p9833x1_2
private theorem p9833x2_3 : Sum (page 9833) 64 32 (-96426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9833x3_4 : Sum (page 9833) 96 32 68385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9833x2_4 : Sum (page 9833) 64 64 (-28041) := join (a:=64) (n:=32) (m:=32) (z:=(-96426)) (w:=68385) p9833x2_3 p9833x3_4
private theorem p9833x0_4 : Sum (page 9833) 0 128 (-9822) := join (a:=0) (n:=64) (m:=64) (z:=18219) (w:=(-28041)) p9833x0_2 p9833x2_4
private theorem p9833x4_5 : Sum (page 9833) 128 32 10210 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9833x5_6 : Sum (page 9833) 160 32 3271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9833x4_6 : Sum (page 9833) 128 64 13481 := join (a:=128) (n:=32) (m:=32) (z:=10210) (w:=3271) p9833x4_5 p9833x5_6
private theorem p9833x6_7 : Sum (page 9833) 192 32 (-44568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9833x7_8 : Sum (page 9833) 224 13 21160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9833x6_8 : Sum (page 9833) 192 45 (-23408) := join (a:=192) (n:=32) (m:=13) (z:=(-44568)) (w:=21160) p9833x6_7 p9833x7_8
private theorem p9833x4_8 : Sum (page 9833) 128 109 (-9927) := join (a:=128) (n:=64) (m:=45) (z:=13481) (w:=(-23408)) p9833x4_6 p9833x6_8
private theorem p9833x0_8 : Sum (page 9833) 0 237 (-19749) := join (a:=0) (n:=128) (m:=109) (z:=(-9822)) (w:=(-9927)) p9833x0_4 p9833x4_8
private theorem r9833 : Mixed 9833 9834 := rect_one (certify (K:=419) (blocks:=237) (s:=476) (t:=(-19749)) (by decide +kernel) s9833x0_3 p9833x0_8 (by decide +kernel))
private theorem g9833 : Mixed 9834 9839 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s9839x0_1 : Sum (candidate 9839) 1 192 (-1165) := checked (by decide +kernel)
private theorem s9839x1_2 : Sum (candidate 9839) 193 192 2017 := checked (by decide +kernel)
private theorem s9839x2_3 : Sum (candidate 9839) 385 34 (-502) := checked (by decide +kernel)
private theorem s9839x1_3 : Sum (candidate 9839) 193 226 1515 := join (a:=193) (n:=192) (m:=34) (z:=2017) (w:=(-502)) s9839x1_2 s9839x2_3
private theorem s9839x0_3 : Sum (candidate 9839) 1 418 350 := join (a:=1) (n:=192) (m:=226) (z:=(-1165)) (w:=1515) s9839x0_1 s9839x1_3
private theorem p9839x0_1 : Sum (page 9839) 0 32 93674 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9839x1_2 : Sum (page 9839) 32 32 (-75408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9839x0_2 : Sum (page 9839) 0 64 18266 := join (a:=0) (n:=32) (m:=32) (z:=93674) (w:=(-75408)) p9839x0_1 p9839x1_2
private theorem p9839x2_3 : Sum (page 9839) 64 32 (-96350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9839x3_4 : Sum (page 9839) 96 32 68334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9839x2_4 : Sum (page 9839) 64 64 (-28016) := join (a:=64) (n:=32) (m:=32) (z:=(-96350)) (w:=68334) p9839x2_3 p9839x3_4
private theorem p9839x0_4 : Sum (page 9839) 0 128 (-9750) := join (a:=0) (n:=64) (m:=64) (z:=18266) (w:=(-28016)) p9839x0_2 p9839x2_4
private theorem p9839x4_5 : Sum (page 9839) 128 32 10120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9839x5_6 : Sum (page 9839) 160 32 3319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9839x4_6 : Sum (page 9839) 128 64 13439 := join (a:=128) (n:=32) (m:=32) (z:=10120) (w:=3319) p9839x4_5 p9839x5_6
private theorem p9839x6_7 : Sum (page 9839) 192 32 (-44464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9839x7_8 : Sum (page 9839) 224 13 21198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9839x6_8 : Sum (page 9839) 192 45 (-23266) := join (a:=192) (n:=32) (m:=13) (z:=(-44464)) (w:=21198) p9839x6_7 p9839x7_8
private theorem p9839x4_8 : Sum (page 9839) 128 109 (-9827) := join (a:=128) (n:=64) (m:=45) (z:=13439) (w:=(-23266)) p9839x4_6 p9839x6_8
private theorem p9839x0_8 : Sum (page 9839) 0 237 (-19577) := join (a:=0) (n:=128) (m:=109) (z:=(-9750)) (w:=(-9827)) p9839x0_4 p9839x4_8
private theorem r9839 : Mixed 9839 9840 := rect_one (certify (K:=418) (blocks:=237) (s:=350) (t:=(-19577)) (by decide +kernel) s9839x0_3 p9839x0_8 (by decide +kernel))
private theorem g9839 : Mixed 9840 9851 := from_sparse (skip_interval (n:=11) (w:=0x80608158080a04018081a10) (by decide +kernel))
private theorem s9851x0_1 : Sum (candidate 9851) 1 192 (-1090) := checked (by decide +kernel)
private theorem s9851x1_2 : Sum (candidate 9851) 193 192 2069 := checked (by decide +kernel)
private theorem s9851x2_3 : Sum (candidate 9851) 385 34 (-533) := checked (by decide +kernel)
private theorem s9851x1_3 : Sum (candidate 9851) 193 226 1536 := join (a:=193) (n:=192) (m:=34) (z:=2069) (w:=(-533)) s9851x1_2 s9851x2_3
private theorem s9851x0_3 : Sum (candidate 9851) 1 418 446 := join (a:=1) (n:=192) (m:=226) (z:=(-1090)) (w:=1536) s9851x0_1 s9851x1_3
private theorem p9851x0_1 : Sum (page 9851) 0 32 93528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9851x1_2 : Sum (page 9851) 32 32 (-75310) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9851x0_2 : Sum (page 9851) 0 64 18218 := join (a:=0) (n:=32) (m:=32) (z:=93528) (w:=(-75310)) p9851x0_1 p9851x1_2
private theorem p9851x2_3 : Sum (page 9851) 64 32 (-96265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9851x3_4 : Sum (page 9851) 96 32 68295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9851x2_4 : Sum (page 9851) 64 64 (-27970) := join (a:=64) (n:=32) (m:=32) (z:=(-96265)) (w:=68295) p9851x2_3 p9851x3_4
private theorem p9851x0_4 : Sum (page 9851) 0 128 (-9752) := join (a:=0) (n:=64) (m:=64) (z:=18218) (w:=(-27970)) p9851x0_2 p9851x2_4
private theorem p9851x4_5 : Sum (page 9851) 128 32 10125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9851x5_6 : Sum (page 9851) 160 32 3251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9851x4_6 : Sum (page 9851) 128 64 13376 := join (a:=128) (n:=32) (m:=32) (z:=10125) (w:=3251) p9851x4_5 p9851x5_6
private theorem p9851x6_7 : Sum (page 9851) 192 32 (-44452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9851x7_8 : Sum (page 9851) 224 13 21155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9851x6_8 : Sum (page 9851) 192 45 (-23297) := join (a:=192) (n:=32) (m:=13) (z:=(-44452)) (w:=21155) p9851x6_7 p9851x7_8
private theorem p9851x4_8 : Sum (page 9851) 128 109 (-9921) := join (a:=128) (n:=64) (m:=45) (z:=13376) (w:=(-23297)) p9851x4_6 p9851x6_8
private theorem p9851x0_8 : Sum (page 9851) 0 237 (-19673) := join (a:=0) (n:=128) (m:=109) (z:=(-9752)) (w:=(-9921)) p9851x0_4 p9851x4_8
private theorem r9851 : Mixed 9851 9852 := rect_one (certify (K:=418) (blocks:=237) (s:=446) (t:=(-19673)) (by decide +kernel) s9851x0_3 p9851x0_8 (by decide +kernel))
private theorem g9851 : Mixed 9852 9857 := from_sparse (skip_interval (n:=5) (w:=0x4d0d8087604) (by decide +kernel))
private theorem s9857x0_1 : Sum (candidate 9857) 1 192 (-965) := checked (by decide +kernel)
private theorem s9857x1_2 : Sum (candidate 9857) 193 192 2063 := checked (by decide +kernel)
private theorem s9857x2_3 : Sum (candidate 9857) 385 34 (-618) := checked (by decide +kernel)
private theorem s9857x1_3 : Sum (candidate 9857) 193 226 1445 := join (a:=193) (n:=192) (m:=34) (z:=2063) (w:=(-618)) s9857x1_2 s9857x2_3
private theorem s9857x0_3 : Sum (candidate 9857) 1 418 480 := join (a:=1) (n:=192) (m:=226) (z:=(-965)) (w:=1445) s9857x0_1 s9857x1_3
private theorem p9857x0_1 : Sum (page 9857) 0 32 93422 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9857x1_2 : Sum (page 9857) 32 32 (-75291) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9857x0_2 : Sum (page 9857) 0 64 18131 := join (a:=0) (n:=32) (m:=32) (z:=93422) (w:=(-75291)) p9857x0_1 p9857x1_2
private theorem p9857x2_3 : Sum (page 9857) 64 32 (-96156) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9857x3_4 : Sum (page 9857) 96 32 68225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9857x2_4 : Sum (page 9857) 64 64 (-27931) := join (a:=64) (n:=32) (m:=32) (z:=(-96156)) (w:=68225) p9857x2_3 p9857x3_4
private theorem p9857x0_4 : Sum (page 9857) 0 128 (-9800) := join (a:=0) (n:=64) (m:=64) (z:=18131) (w:=(-27931)) p9857x0_2 p9857x2_4
private theorem p9857x4_5 : Sum (page 9857) 128 32 10107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9857x5_6 : Sum (page 9857) 160 32 3312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9857x4_6 : Sum (page 9857) 128 64 13419 := join (a:=128) (n:=32) (m:=32) (z:=10107) (w:=3312) p9857x4_5 p9857x5_6
private theorem p9857x6_7 : Sum (page 9857) 192 32 (-44447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9857x7_8 : Sum (page 9857) 224 13 21121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9857x6_8 : Sum (page 9857) 192 45 (-23326) := join (a:=192) (n:=32) (m:=13) (z:=(-44447)) (w:=21121) p9857x6_7 p9857x7_8
private theorem p9857x4_8 : Sum (page 9857) 128 109 (-9907) := join (a:=128) (n:=64) (m:=45) (z:=13419) (w:=(-23326)) p9857x4_6 p9857x6_8
private theorem p9857x0_8 : Sum (page 9857) 0 237 (-19707) := join (a:=0) (n:=128) (m:=109) (z:=(-9800)) (w:=(-9907)) p9857x0_4 p9857x4_8
private theorem r9857 : Mixed 9857 9858 := rect_one (certify (K:=418) (blocks:=237) (s:=480) (t:=(-19707)) (by decide +kernel) s9857x0_3 p9857x0_8 (by decide +kernel))
private theorem g9857 : Mixed 9858 9859 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s9859x0_1 : Sum (candidate 9859) 1 192 (-1220) := checked (by decide +kernel)
private theorem s9859x1_2 : Sum (candidate 9859) 193 192 2239 := checked (by decide +kernel)
private theorem s9859x2_3 : Sum (candidate 9859) 385 33 (-542) := checked (by decide +kernel)
private theorem s9859x1_3 : Sum (candidate 9859) 193 225 1697 := join (a:=193) (n:=192) (m:=33) (z:=2239) (w:=(-542)) s9859x1_2 s9859x2_3
private theorem s9859x0_3 : Sum (candidate 9859) 1 417 477 := join (a:=1) (n:=192) (m:=225) (z:=(-1220)) (w:=1697) s9859x0_1 s9859x1_3
private theorem p9859x0_1 : Sum (page 9859) 0 32 93409 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9859x1_2 : Sum (page 9859) 32 32 (-75290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9859x0_2 : Sum (page 9859) 0 64 18119 := join (a:=0) (n:=32) (m:=32) (z:=93409) (w:=(-75290)) p9859x0_1 p9859x1_2
private theorem p9859x2_3 : Sum (page 9859) 64 32 (-96123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9859x3_4 : Sum (page 9859) 96 32 68118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9859x2_4 : Sum (page 9859) 64 64 (-28005) := join (a:=64) (n:=32) (m:=32) (z:=(-96123)) (w:=68118) p9859x2_3 p9859x3_4
private theorem p9859x0_4 : Sum (page 9859) 0 128 (-9886) := join (a:=0) (n:=64) (m:=64) (z:=18119) (w:=(-28005)) p9859x0_2 p9859x2_4
private theorem p9859x4_5 : Sum (page 9859) 128 32 10148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9859x5_6 : Sum (page 9859) 160 32 3323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9859x4_6 : Sum (page 9859) 128 64 13471 := join (a:=128) (n:=32) (m:=32) (z:=10148) (w:=3323) p9859x4_5 p9859x5_6
private theorem p9859x6_7 : Sum (page 9859) 192 32 (-44360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9859x7_8 : Sum (page 9859) 224 13 21117 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9859x6_8 : Sum (page 9859) 192 45 (-23243) := join (a:=192) (n:=32) (m:=13) (z:=(-44360)) (w:=21117) p9859x6_7 p9859x7_8
private theorem p9859x4_8 : Sum (page 9859) 128 109 (-9772) := join (a:=128) (n:=64) (m:=45) (z:=13471) (w:=(-23243)) p9859x4_6 p9859x6_8
private theorem p9859x0_8 : Sum (page 9859) 0 237 (-19658) := join (a:=0) (n:=128) (m:=109) (z:=(-9886)) (w:=(-9772)) p9859x0_4 p9859x4_8
private theorem r9859 : Mixed 9859 9860 := rect_one (certify (K:=417) (blocks:=237) (s:=477) (t:=(-19658)) (by decide +kernel) s9859x0_3 p9859x0_8 (by decide +kernel))
private theorem g9859 : Mixed 9860 9871 := from_sparse (skip_interval (n:=11) (w:=0x88e04018080a08038080604) (by decide +kernel))
private theorem s9871x0_1 : Sum (candidate 9871) 1 192 (-1135) := checked (by decide +kernel)
private theorem s9871x1_2 : Sum (candidate 9871) 193 192 2166 := checked (by decide +kernel)
private theorem s9871x2_3 : Sum (candidate 9871) 385 35 (-596) := checked (by decide +kernel)
private theorem s9871x1_3 : Sum (candidate 9871) 193 227 1570 := join (a:=193) (n:=192) (m:=35) (z:=2166) (w:=(-596)) s9871x1_2 s9871x2_3
private theorem s9871x0_3 : Sum (candidate 9871) 1 419 435 := join (a:=1) (n:=192) (m:=227) (z:=(-1135)) (w:=1570) s9871x0_1 s9871x1_3
private theorem p9871x0_1 : Sum (page 9871) 0 32 93311 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9871x1_2 : Sum (page 9871) 32 32 (-75211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9871x0_2 : Sum (page 9871) 0 64 18100 := join (a:=0) (n:=32) (m:=32) (z:=93311) (w:=(-75211)) p9871x0_1 p9871x1_2
private theorem p9871x2_3 : Sum (page 9871) 64 32 (-96132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9871x3_4 : Sum (page 9871) 96 32 68120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9871x2_4 : Sum (page 9871) 64 64 (-28012) := join (a:=64) (n:=32) (m:=32) (z:=(-96132)) (w:=68120) p9871x2_3 p9871x3_4
private theorem p9871x0_4 : Sum (page 9871) 0 128 (-9912) := join (a:=0) (n:=64) (m:=64) (z:=18100) (w:=(-28012)) p9871x0_2 p9871x2_4
private theorem p9871x4_5 : Sum (page 9871) 128 32 10136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9871x5_6 : Sum (page 9871) 160 32 3292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9871x4_6 : Sum (page 9871) 128 64 13428 := join (a:=128) (n:=32) (m:=32) (z:=10136) (w:=3292) p9871x4_5 p9871x5_6
private theorem p9871x6_7 : Sum (page 9871) 192 32 (-44345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9871x7_8 : Sum (page 9871) 224 12 18607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9871x6_8 : Sum (page 9871) 192 44 (-25738) := join (a:=192) (n:=32) (m:=12) (z:=(-44345)) (w:=18607) p9871x6_7 p9871x7_8
private theorem p9871x4_8 : Sum (page 9871) 128 108 (-12310) := join (a:=128) (n:=64) (m:=44) (z:=13428) (w:=(-25738)) p9871x4_6 p9871x6_8
private theorem p9871x0_8 : Sum (page 9871) 0 236 (-22222) := join (a:=0) (n:=128) (m:=108) (z:=(-9912)) (w:=(-12310)) p9871x0_4 p9871x4_8
private theorem r9871 : Mixed 9871 9872 := rect_one (certify (K:=419) (blocks:=236) (s:=435) (t:=(-22222)) (by decide +kernel) s9871x0_3 p9871x0_8 (by decide +kernel))
private theorem g9871 : Mixed 9872 9883 := from_sparse (skip_interval (n:=11) (w:=0x85208018080e04278081210) (by decide +kernel))
private theorem s9883x0_1 : Sum (candidate 9883) 1 192 (-1264) := checked (by decide +kernel)
private theorem s9883x1_2 : Sum (candidate 9883) 193 192 2348 := checked (by decide +kernel)
private theorem s9883x2_3 : Sum (candidate 9883) 385 34 (-671) := checked (by decide +kernel)
private theorem s9883x1_3 : Sum (candidate 9883) 193 226 1677 := join (a:=193) (n:=192) (m:=34) (z:=2348) (w:=(-671)) s9883x1_2 s9883x2_3
private theorem s9883x0_3 : Sum (candidate 9883) 1 418 413 := join (a:=1) (n:=192) (m:=226) (z:=(-1264)) (w:=1677) s9883x0_1 s9883x1_3
private theorem p9883x0_1 : Sum (page 9883) 0 32 93178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9883x1_2 : Sum (page 9883) 32 32 (-75102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9883x0_2 : Sum (page 9883) 0 64 18076 := join (a:=0) (n:=32) (m:=32) (z:=93178) (w:=(-75102)) p9883x0_1 p9883x1_2
private theorem p9883x2_3 : Sum (page 9883) 64 32 (-95908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9883x3_4 : Sum (page 9883) 96 32 68073 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9883x2_4 : Sum (page 9883) 64 64 (-27835) := join (a:=64) (n:=32) (m:=32) (z:=(-95908)) (w:=68073) p9883x2_3 p9883x3_4
private theorem p9883x0_4 : Sum (page 9883) 0 128 (-9759) := join (a:=0) (n:=64) (m:=64) (z:=18076) (w:=(-27835)) p9883x0_2 p9883x2_4
private theorem p9883x4_5 : Sum (page 9883) 128 32 10072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9883x5_6 : Sum (page 9883) 160 32 3262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9883x4_6 : Sum (page 9883) 128 64 13334 := join (a:=128) (n:=32) (m:=32) (z:=10072) (w:=3262) p9883x4_5 p9883x5_6
private theorem p9883x6_7 : Sum (page 9883) 192 32 (-44282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9883x7_8 : Sum (page 9883) 224 12 18559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9883x6_8 : Sum (page 9883) 192 44 (-25723) := join (a:=192) (n:=32) (m:=12) (z:=(-44282)) (w:=18559) p9883x6_7 p9883x7_8
private theorem p9883x4_8 : Sum (page 9883) 128 108 (-12389) := join (a:=128) (n:=64) (m:=44) (z:=13334) (w:=(-25723)) p9883x4_6 p9883x6_8
private theorem p9883x0_8 : Sum (page 9883) 0 236 (-22148) := join (a:=0) (n:=128) (m:=108) (z:=(-9759)) (w:=(-12389)) p9883x0_4 p9883x4_8
private theorem r9883 : Mixed 9883 9884 := rect_one (certify (K:=418) (blocks:=236) (s:=413) (t:=(-22148)) (by decide +kernel) s9883x0_3 p9883x0_8 (by decide +kernel))
private theorem g9883 : Mixed 9884 9887 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s9887x0_1 : Sum (candidate 9887) 1 192 (-1376) := checked (by decide +kernel)
private theorem s9887x1_2 : Sum (candidate 9887) 193 192 2319 := checked (by decide +kernel)
private theorem s9887x2_3 : Sum (candidate 9887) 385 34 (-651) := checked (by decide +kernel)
private theorem s9887x1_3 : Sum (candidate 9887) 193 226 1668 := join (a:=193) (n:=192) (m:=34) (z:=2319) (w:=(-651)) s9887x1_2 s9887x2_3
private theorem s9887x0_3 : Sum (candidate 9887) 1 418 292 := join (a:=1) (n:=192) (m:=226) (z:=(-1376)) (w:=1668) s9887x0_1 s9887x1_3
private theorem p9887x0_1 : Sum (page 9887) 0 32 93205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9887x1_2 : Sum (page 9887) 32 32 (-75085) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9887x0_2 : Sum (page 9887) 0 64 18120 := join (a:=0) (n:=32) (m:=32) (z:=93205) (w:=(-75085)) p9887x0_1 p9887x1_2
private theorem p9887x2_3 : Sum (page 9887) 64 32 (-95904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9887x3_4 : Sum (page 9887) 96 32 68049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9887x2_4 : Sum (page 9887) 64 64 (-27855) := join (a:=64) (n:=32) (m:=32) (z:=(-95904)) (w:=68049) p9887x2_3 p9887x3_4
private theorem p9887x0_4 : Sum (page 9887) 0 128 (-9735) := join (a:=0) (n:=64) (m:=64) (z:=18120) (w:=(-27855)) p9887x0_2 p9887x2_4
private theorem p9887x4_5 : Sum (page 9887) 128 32 10162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9887x5_6 : Sum (page 9887) 160 32 3274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9887x4_6 : Sum (page 9887) 128 64 13436 := join (a:=128) (n:=32) (m:=32) (z:=10162) (w:=3274) p9887x4_5 p9887x5_6
private theorem p9887x6_7 : Sum (page 9887) 192 32 (-44270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9887x7_8 : Sum (page 9887) 224 12 18542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9887x6_8 : Sum (page 9887) 192 44 (-25728) := join (a:=192) (n:=32) (m:=12) (z:=(-44270)) (w:=18542) p9887x6_7 p9887x7_8
private theorem p9887x4_8 : Sum (page 9887) 128 108 (-12292) := join (a:=128) (n:=64) (m:=44) (z:=13436) (w:=(-25728)) p9887x4_6 p9887x6_8
private theorem p9887x0_8 : Sum (page 9887) 0 236 (-22027) := join (a:=0) (n:=128) (m:=108) (z:=(-9735)) (w:=(-12292)) p9887x0_4 p9887x4_8
private theorem r9887 : Mixed 9887 9888 := rect_one (certify (K:=418) (blocks:=236) (s:=292) (t:=(-22027)) (by decide +kernel) s9887x0_3 p9887x0_8 (by decide +kernel))
private theorem g9887 : Mixed 9888 9901 := from_sparse (skip_interval (n:=13) (w:=0x4098080608028081a04048081620) (by decide +kernel))
private theorem s9901x0_1 : Sum (candidate 9901) 1 192 (-1284) := checked (by decide +kernel)
private theorem s9901x1_2 : Sum (candidate 9901) 193 192 2344 := checked (by decide +kernel)
private theorem s9901x2_3 : Sum (candidate 9901) 385 33 (-622) := checked (by decide +kernel)
private theorem s9901x1_3 : Sum (candidate 9901) 193 225 1722 := join (a:=193) (n:=192) (m:=33) (z:=2344) (w:=(-622)) s9901x1_2 s9901x2_3
private theorem s9901x0_3 : Sum (candidate 9901) 1 417 438 := join (a:=1) (n:=192) (m:=225) (z:=(-1284)) (w:=1722) s9901x0_1 s9901x1_3
private theorem p9901x0_1 : Sum (page 9901) 0 32 93035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9901x1_2 : Sum (page 9901) 32 32 (-74962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9901x0_2 : Sum (page 9901) 0 64 18073 := join (a:=0) (n:=32) (m:=32) (z:=93035) (w:=(-74962)) p9901x0_1 p9901x1_2
private theorem p9901x2_3 : Sum (page 9901) 64 32 (-95753) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9901x3_4 : Sum (page 9901) 96 32 67894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9901x2_4 : Sum (page 9901) 64 64 (-27859) := join (a:=64) (n:=32) (m:=32) (z:=(-95753)) (w:=67894) p9901x2_3 p9901x3_4
private theorem p9901x0_4 : Sum (page 9901) 0 128 (-9786) := join (a:=0) (n:=64) (m:=64) (z:=18073) (w:=(-27859)) p9901x0_2 p9901x2_4
private theorem p9901x4_5 : Sum (page 9901) 128 32 10119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9901x5_6 : Sum (page 9901) 160 32 3272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9901x4_6 : Sum (page 9901) 128 64 13391 := join (a:=128) (n:=32) (m:=32) (z:=10119) (w:=3272) p9901x4_5 p9901x5_6
private theorem p9901x6_7 : Sum (page 9901) 192 32 (-44241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9901x7_8 : Sum (page 9901) 224 12 18515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9901x6_8 : Sum (page 9901) 192 44 (-25726) := join (a:=192) (n:=32) (m:=12) (z:=(-44241)) (w:=18515) p9901x6_7 p9901x7_8
private theorem p9901x4_8 : Sum (page 9901) 128 108 (-12335) := join (a:=128) (n:=64) (m:=44) (z:=13391) (w:=(-25726)) p9901x4_6 p9901x6_8
private theorem p9901x0_8 : Sum (page 9901) 0 236 (-22121) := join (a:=0) (n:=128) (m:=108) (z:=(-9786)) (w:=(-12335)) p9901x0_4 p9901x4_8
private theorem r9901 : Mixed 9901 9902 := rect_one (certify (K:=417) (blocks:=236) (s:=438) (t:=(-22121)) (by decide +kernel) s9901x0_3 p9901x0_8 (by decide +kernel))
private theorem g9901 : Mixed 9902 9907 := from_sparse (skip_interval (n:=5) (w:=0x2028400602) (by decide +kernel))
private theorem s9907x0_1 : Sum (candidate 9907) 1 192 (-1154) := checked (by decide +kernel)
private theorem s9907x1_2 : Sum (candidate 9907) 193 192 2212 := checked (by decide +kernel)
private theorem s9907x2_3 : Sum (candidate 9907) 385 33 (-686) := checked (by decide +kernel)
private theorem s9907x1_3 : Sum (candidate 9907) 193 225 1526 := join (a:=193) (n:=192) (m:=33) (z:=2212) (w:=(-686)) s9907x1_2 s9907x2_3
private theorem s9907x0_3 : Sum (candidate 9907) 1 417 372 := join (a:=1) (n:=192) (m:=225) (z:=(-1154)) (w:=1526) s9907x0_1 s9907x1_3
private theorem p9907x0_1 : Sum (page 9907) 0 32 92986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9907x1_2 : Sum (page 9907) 32 32 (-74981) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9907x0_2 : Sum (page 9907) 0 64 18005 := join (a:=0) (n:=32) (m:=32) (z:=92986) (w:=(-74981)) p9907x0_1 p9907x1_2
private theorem p9907x2_3 : Sum (page 9907) 64 32 (-95720) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9907x3_4 : Sum (page 9907) 96 32 67852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9907x2_4 : Sum (page 9907) 64 64 (-27868) := join (a:=64) (n:=32) (m:=32) (z:=(-95720)) (w:=67852) p9907x2_3 p9907x3_4
private theorem p9907x0_4 : Sum (page 9907) 0 128 (-9863) := join (a:=0) (n:=64) (m:=64) (z:=18005) (w:=(-27868)) p9907x0_2 p9907x2_4
private theorem p9907x4_5 : Sum (page 9907) 128 32 10083 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9907x5_6 : Sum (page 9907) 160 32 3338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9907x4_6 : Sum (page 9907) 128 64 13421 := join (a:=128) (n:=32) (m:=32) (z:=10083) (w:=3338) p9907x4_5 p9907x5_6
private theorem p9907x6_7 : Sum (page 9907) 192 32 (-44143) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9907x7_8 : Sum (page 9907) 224 12 18530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9907x6_8 : Sum (page 9907) 192 44 (-25613) := join (a:=192) (n:=32) (m:=12) (z:=(-44143)) (w:=18530) p9907x6_7 p9907x7_8
private theorem p9907x4_8 : Sum (page 9907) 128 108 (-12192) := join (a:=128) (n:=64) (m:=44) (z:=13421) (w:=(-25613)) p9907x4_6 p9907x6_8
private theorem p9907x0_8 : Sum (page 9907) 0 236 (-22055) := join (a:=0) (n:=128) (m:=108) (z:=(-9863)) (w:=(-12192)) p9907x0_4 p9907x4_8
private theorem r9907 : Mixed 9907 9908 := rect_one (certify (K:=417) (blocks:=236) (s:=372) (t:=(-22055)) (by decide +kernel) s9907x0_3 p9907x0_8 (by decide +kernel))
private theorem g9907 : Mixed 9908 9923 := from_sparse (skip_interval (n:=15) (w:=0x80640038085e04018082e08058083604) (by decide +kernel))
private theorem s9923x0_1 : Sum (candidate 9923) 1 192 (-1298) := checked (by decide +kernel)
private theorem s9923x1_2 : Sum (candidate 9923) 193 192 2387 := checked (by decide +kernel)
private theorem s9923x2_3 : Sum (candidate 9923) 385 33 (-728) := checked (by decide +kernel)
private theorem s9923x1_3 : Sum (candidate 9923) 193 225 1659 := join (a:=193) (n:=192) (m:=33) (z:=2387) (w:=(-728)) s9923x1_2 s9923x2_3
private theorem s9923x0_3 : Sum (candidate 9923) 1 417 361 := join (a:=1) (n:=192) (m:=225) (z:=(-1298)) (w:=1659) s9923x0_1 s9923x1_3
private theorem p9923x0_1 : Sum (page 9923) 0 32 92800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9923x1_2 : Sum (page 9923) 32 32 (-74816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9923x0_2 : Sum (page 9923) 0 64 17984 := join (a:=0) (n:=32) (m:=32) (z:=92800) (w:=(-74816)) p9923x0_1 p9923x1_2
private theorem p9923x2_3 : Sum (page 9923) 64 32 (-95493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9923x3_4 : Sum (page 9923) 96 32 67793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9923x2_4 : Sum (page 9923) 64 64 (-27700) := join (a:=64) (n:=32) (m:=32) (z:=(-95493)) (w:=67793) p9923x2_3 p9923x3_4
private theorem p9923x0_4 : Sum (page 9923) 0 128 (-9716) := join (a:=0) (n:=64) (m:=64) (z:=17984) (w:=(-27700)) p9923x0_2 p9923x2_4
private theorem p9923x4_5 : Sum (page 9923) 128 32 10058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9923x5_6 : Sum (page 9923) 160 32 3276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9923x4_6 : Sum (page 9923) 128 64 13334 := join (a:=128) (n:=32) (m:=32) (z:=10058) (w:=3276) p9923x4_5 p9923x5_6
private theorem p9923x6_7 : Sum (page 9923) 192 32 (-44123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9923x7_8 : Sum (page 9923) 224 12 18461 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9923x6_8 : Sum (page 9923) 192 44 (-25662) := join (a:=192) (n:=32) (m:=12) (z:=(-44123)) (w:=18461) p9923x6_7 p9923x7_8
private theorem p9923x4_8 : Sum (page 9923) 128 108 (-12328) := join (a:=128) (n:=64) (m:=44) (z:=13334) (w:=(-25662)) p9923x4_6 p9923x6_8
private theorem p9923x0_8 : Sum (page 9923) 0 236 (-22044) := join (a:=0) (n:=128) (m:=108) (z:=(-9716)) (w:=(-12328)) p9923x0_4 p9923x4_8
private theorem r9923 : Mixed 9923 9924 := rect_one (certify (K:=417) (blocks:=236) (s:=361) (t:=(-22044)) (by decide +kernel) s9923x0_3 p9923x0_8 (by decide +kernel))
private theorem g9923 : Mixed 9924 9929 := from_sparse (skip_interval (n:=5) (w:=0x8048083204) (by decide +kernel))
private theorem s9929x0_1 : Sum (candidate 9929) 1 192 (-1351) := checked (by decide +kernel)
private theorem s9929x1_2 : Sum (candidate 9929) 193 192 2456 := checked (by decide +kernel)
private theorem s9929x2_3 : Sum (candidate 9929) 385 32 (-701) := checked (by decide +kernel)
private theorem s9929x1_3 : Sum (candidate 9929) 193 224 1755 := join (a:=193) (n:=192) (m:=32) (z:=2456) (w:=(-701)) s9929x1_2 s9929x2_3
private theorem s9929x0_3 : Sum (candidate 9929) 1 416 404 := join (a:=1) (n:=192) (m:=224) (z:=(-1351)) (w:=1755) s9929x0_1 s9929x1_3
private theorem p9929x0_1 : Sum (page 9929) 0 32 92752 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9929x1_2 : Sum (page 9929) 32 32 (-74714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9929x0_2 : Sum (page 9929) 0 64 18038 := join (a:=0) (n:=32) (m:=32) (z:=92752) (w:=(-74714)) p9929x0_1 p9929x1_2
private theorem p9929x2_3 : Sum (page 9929) 64 32 (-95553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9929x3_4 : Sum (page 9929) 96 32 67704 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9929x2_4 : Sum (page 9929) 64 64 (-27849) := join (a:=64) (n:=32) (m:=32) (z:=(-95553)) (w:=67704) p9929x2_3 p9929x3_4
private theorem p9929x0_4 : Sum (page 9929) 0 128 (-9811) := join (a:=0) (n:=64) (m:=64) (z:=18038) (w:=(-27849)) p9929x0_2 p9929x2_4
private theorem p9929x4_5 : Sum (page 9929) 128 32 10059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9929x5_6 : Sum (page 9929) 160 32 3294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9929x4_6 : Sum (page 9929) 128 64 13353 := join (a:=128) (n:=32) (m:=32) (z:=10059) (w:=3294) p9929x4_5 p9929x5_6
private theorem p9929x6_7 : Sum (page 9929) 192 32 (-44045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9929x7_8 : Sum (page 9929) 224 12 18468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9929x6_8 : Sum (page 9929) 192 44 (-25577) := join (a:=192) (n:=32) (m:=12) (z:=(-44045)) (w:=18468) p9929x6_7 p9929x7_8
private theorem p9929x4_8 : Sum (page 9929) 128 108 (-12224) := join (a:=128) (n:=64) (m:=44) (z:=13353) (w:=(-25577)) p9929x4_6 p9929x6_8
private theorem p9929x0_8 : Sum (page 9929) 0 236 (-22035) := join (a:=0) (n:=128) (m:=108) (z:=(-9811)) (w:=(-12224)) p9929x0_4 p9929x4_8
private theorem r9929 : Mixed 9929 9930 := rect_one (certify (K:=416) (blocks:=236) (s:=404) (t:=(-22035)) (by decide +kernel) s9929x0_3 p9929x0_8 (by decide +kernel))
private theorem g9929 : Mixed 9930 9931 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s9931x0_1 : Sum (candidate 9931) 1 192 (-1408) := checked (by decide +kernel)
private theorem s9931x1_2 : Sum (candidate 9931) 193 192 2490 := checked (by decide +kernel)
private theorem s9931x2_3 : Sum (candidate 9931) 385 32 (-705) := checked (by decide +kernel)
private theorem s9931x1_3 : Sum (candidate 9931) 193 224 1785 := join (a:=193) (n:=192) (m:=32) (z:=2490) (w:=(-705)) s9931x1_2 s9931x2_3
private theorem s9931x0_3 : Sum (candidate 9931) 1 416 377 := join (a:=1) (n:=192) (m:=224) (z:=(-1408)) (w:=1785) s9931x0_1 s9931x1_3
private theorem p9931x0_1 : Sum (page 9931) 0 32 92724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9931x1_2 : Sum (page 9931) 32 32 (-74714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9931x0_2 : Sum (page 9931) 0 64 18010 := join (a:=0) (n:=32) (m:=32) (z:=92724) (w:=(-74714)) p9931x0_1 p9931x1_2
private theorem p9931x2_3 : Sum (page 9931) 64 32 (-95405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9931x3_4 : Sum (page 9931) 96 32 67690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9931x2_4 : Sum (page 9931) 64 64 (-27715) := join (a:=64) (n:=32) (m:=32) (z:=(-95405)) (w:=67690) p9931x2_3 p9931x3_4
private theorem p9931x0_4 : Sum (page 9931) 0 128 (-9705) := join (a:=0) (n:=64) (m:=64) (z:=18010) (w:=(-27715)) p9931x0_2 p9931x2_4
private theorem p9931x4_5 : Sum (page 9931) 128 32 10051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9931x5_6 : Sum (page 9931) 160 32 3214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9931x4_6 : Sum (page 9931) 128 64 13265 := join (a:=128) (n:=32) (m:=32) (z:=10051) (w:=3214) p9931x4_5 p9931x5_6
private theorem p9931x6_7 : Sum (page 9931) 192 32 (-44029) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9931x7_8 : Sum (page 9931) 224 12 18461 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9931x6_8 : Sum (page 9931) 192 44 (-25568) := join (a:=192) (n:=32) (m:=12) (z:=(-44029)) (w:=18461) p9931x6_7 p9931x7_8
private theorem p9931x4_8 : Sum (page 9931) 128 108 (-12303) := join (a:=128) (n:=64) (m:=44) (z:=13265) (w:=(-25568)) p9931x4_6 p9931x6_8
private theorem p9931x0_8 : Sum (page 9931) 0 236 (-22008) := join (a:=0) (n:=128) (m:=108) (z:=(-9705)) (w:=(-12303)) p9931x0_4 p9931x4_8
private theorem r9931 : Mixed 9931 9932 := rect_one (certify (K:=416) (blocks:=236) (s:=377) (t:=(-22008)) (by decide +kernel) s9931x0_3 p9931x0_8 (by decide +kernel))
private theorem g9931 : Mixed 9932 9941 := from_sparse (skip_interval (n:=9) (w:=0x4018082610028080604) (by decide +kernel))
private theorem s9941x0_1 : Sum (candidate 9941) 1 192 (-1556) := checked (by decide +kernel)
private theorem s9941x1_2 : Sum (candidate 9941) 193 192 2503 := checked (by decide +kernel)
private theorem s9941x2_3 : Sum (candidate 9941) 385 32 (-656) := checked (by decide +kernel)
private theorem s9941x1_3 : Sum (candidate 9941) 193 224 1847 := join (a:=193) (n:=192) (m:=32) (z:=2503) (w:=(-656)) s9941x1_2 s9941x2_3
private theorem s9941x0_3 : Sum (candidate 9941) 1 416 291 := join (a:=1) (n:=192) (m:=224) (z:=(-1556)) (w:=1847) s9941x0_1 s9941x1_3
private theorem p9941x0_1 : Sum (page 9941) 0 32 92712 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9941x1_2 : Sum (page 9941) 32 32 (-74683) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9941x0_2 : Sum (page 9941) 0 64 18029 := join (a:=0) (n:=32) (m:=32) (z:=92712) (w:=(-74683)) p9941x0_1 p9941x1_2
private theorem p9941x2_3 : Sum (page 9941) 64 32 (-95365) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9941x3_4 : Sum (page 9941) 96 32 67638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9941x2_4 : Sum (page 9941) 64 64 (-27727) := join (a:=64) (n:=32) (m:=32) (z:=(-95365)) (w:=67638) p9941x2_3 p9941x3_4
private theorem p9941x0_4 : Sum (page 9941) 0 128 (-9698) := join (a:=0) (n:=64) (m:=64) (z:=18029) (w:=(-27727)) p9941x0_2 p9941x2_4
private theorem p9941x4_5 : Sum (page 9941) 128 32 10075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9941x5_6 : Sum (page 9941) 160 32 3290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9941x4_6 : Sum (page 9941) 128 64 13365 := join (a:=128) (n:=32) (m:=32) (z:=10075) (w:=3290) p9941x4_5 p9941x5_6
private theorem p9941x6_7 : Sum (page 9941) 192 32 (-44056) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9941x7_8 : Sum (page 9941) 224 12 18467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9941x6_8 : Sum (page 9941) 192 44 (-25589) := join (a:=192) (n:=32) (m:=12) (z:=(-44056)) (w:=18467) p9941x6_7 p9941x7_8
private theorem p9941x4_8 : Sum (page 9941) 128 108 (-12224) := join (a:=128) (n:=64) (m:=44) (z:=13365) (w:=(-25589)) p9941x4_6 p9941x6_8
private theorem p9941x0_8 : Sum (page 9941) 0 236 (-21922) := join (a:=0) (n:=128) (m:=108) (z:=(-9698)) (w:=(-12224)) p9941x0_4 p9941x4_8
private theorem r9941 : Mixed 9941 9942 := rect_one (certify (K:=416) (blocks:=236) (s:=291) (t:=(-21922)) (by decide +kernel) s9941x0_3 p9941x0_8 (by decide +kernel))
private theorem g9941 : Mixed 9942 9949 := from_sparse (skip_interval (n:=7) (w:=0x103a02048207a02) (by decide +kernel))
private theorem s9949x0_1 : Sum (candidate 9949) 1 192 (-1372) := checked (by decide +kernel)
private theorem s9949x1_2 : Sum (candidate 9949) 193 192 2570 := checked (by decide +kernel)
private theorem s9949x2_3 : Sum (candidate 9949) 385 33 (-804) := checked (by decide +kernel)
private theorem s9949x1_3 : Sum (candidate 9949) 193 225 1766 := join (a:=193) (n:=192) (m:=33) (z:=2570) (w:=(-804)) s9949x1_2 s9949x2_3
private theorem s9949x0_3 : Sum (candidate 9949) 1 417 394 := join (a:=1) (n:=192) (m:=225) (z:=(-1372)) (w:=1766) s9949x0_1 s9949x1_3
private theorem p9949x0_1 : Sum (page 9949) 0 32 92519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9949x1_2 : Sum (page 9949) 32 32 (-74582) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9949x0_2 : Sum (page 9949) 0 64 17937 := join (a:=0) (n:=32) (m:=32) (z:=92519) (w:=(-74582)) p9949x0_1 p9949x1_2
private theorem p9949x2_3 : Sum (page 9949) 64 32 (-95235) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9949x3_4 : Sum (page 9949) 96 32 67561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9949x2_4 : Sum (page 9949) 64 64 (-27674) := join (a:=64) (n:=32) (m:=32) (z:=(-95235)) (w:=67561) p9949x2_3 p9949x3_4
private theorem p9949x0_4 : Sum (page 9949) 0 128 (-9737) := join (a:=0) (n:=64) (m:=64) (z:=17937) (w:=(-27674)) p9949x0_2 p9949x2_4
private theorem p9949x4_5 : Sum (page 9949) 128 32 10015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9949x5_6 : Sum (page 9949) 160 32 3201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9949x4_6 : Sum (page 9949) 128 64 13216 := join (a:=128) (n:=32) (m:=32) (z:=10015) (w:=3201) p9949x4_5 p9949x5_6
private theorem p9949x6_7 : Sum (page 9949) 192 32 (-43981) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9949x7_8 : Sum (page 9949) 224 11 33437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9949x6_8 : Sum (page 9949) 192 43 (-10544) := join (a:=192) (n:=32) (m:=11) (z:=(-43981)) (w:=33437) p9949x6_7 p9949x7_8
private theorem p9949x4_8 : Sum (page 9949) 128 107 2672 := join (a:=128) (n:=64) (m:=43) (z:=13216) (w:=(-10544)) p9949x4_6 p9949x6_8
private theorem p9949x0_8 : Sum (page 9949) 0 235 (-7065) := join (a:=0) (n:=128) (m:=107) (z:=(-9737)) (w:=2672) p9949x0_4 p9949x4_8
private theorem r9949 : Mixed 9949 9950 := rect_one (certify (K:=417) (blocks:=235) (s:=394) (t:=(-7065)) (by decide +kernel) s9949x0_3 p9949x0_8 (by decide +kernel))
private theorem g9949 : Mixed 9950 9967 := from_sparse (skip_interval (n:=17) (w:=0x2028105202038202e02018100a02128800602) (by decide +kernel))
private theorem s9967x0_1 : Sum (candidate 9967) 1 192 (-1543) := checked (by decide +kernel)
private theorem s9967x1_2 : Sum (candidate 9967) 193 192 2637 := checked (by decide +kernel)
private theorem s9967x2_3 : Sum (candidate 9967) 385 32 (-713) := checked (by decide +kernel)
private theorem s9967x1_3 : Sum (candidate 9967) 193 224 1924 := join (a:=193) (n:=192) (m:=32) (z:=2637) (w:=(-713)) s9967x1_2 s9967x2_3
private theorem s9967x0_3 : Sum (candidate 9967) 1 416 381 := join (a:=1) (n:=192) (m:=224) (z:=(-1543)) (w:=1924) s9967x0_1 s9967x1_3
private theorem p9967x0_1 : Sum (page 9967) 0 32 92416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9967x1_2 : Sum (page 9967) 32 32 (-74520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9967x0_2 : Sum (page 9967) 0 64 17896 := join (a:=0) (n:=32) (m:=32) (z:=92416) (w:=(-74520)) p9967x0_1 p9967x1_2
private theorem p9967x2_3 : Sum (page 9967) 64 32 (-95118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9967x3_4 : Sum (page 9967) 96 32 67478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9967x2_4 : Sum (page 9967) 64 64 (-27640) := join (a:=64) (n:=32) (m:=32) (z:=(-95118)) (w:=67478) p9967x2_3 p9967x3_4
private theorem p9967x0_4 : Sum (page 9967) 0 128 (-9744) := join (a:=0) (n:=64) (m:=64) (z:=17896) (w:=(-27640)) p9967x0_2 p9967x2_4
private theorem p9967x4_5 : Sum (page 9967) 128 32 10025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9967x5_6 : Sum (page 9967) 160 32 3248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9967x4_6 : Sum (page 9967) 128 64 13273 := join (a:=128) (n:=32) (m:=32) (z:=10025) (w:=3248) p9967x4_5 p9967x5_6
private theorem p9967x6_7 : Sum (page 9967) 192 32 (-43931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9967x7_8 : Sum (page 9967) 224 11 33366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9967x6_8 : Sum (page 9967) 192 43 (-10565) := join (a:=192) (n:=32) (m:=11) (z:=(-43931)) (w:=33366) p9967x6_7 p9967x7_8
private theorem p9967x4_8 : Sum (page 9967) 128 107 2708 := join (a:=128) (n:=64) (m:=43) (z:=13273) (w:=(-10565)) p9967x4_6 p9967x6_8
private theorem p9967x0_8 : Sum (page 9967) 0 235 (-7036) := join (a:=0) (n:=128) (m:=107) (z:=(-9744)) (w:=2708) p9967x0_4 p9967x4_8
private theorem r9967 : Mixed 9967 9968 := rect_one (certify (K:=416) (blocks:=235) (s:=381) (t:=(-7036)) (by decide +kernel) s9967x0_3 p9967x0_8 (by decide +kernel))
private theorem g9967 : Mixed 9968 9973 := from_sparse (skip_interval (n:=5) (w:=0x41d8080610) (by decide +kernel))
private theorem s9973x0_1 : Sum (candidate 9973) 1 192 (-1510) := checked (by decide +kernel)
private theorem s9973x1_2 : Sum (candidate 9973) 193 192 2639 := checked (by decide +kernel)
private theorem s9973x2_3 : Sum (candidate 9973) 385 32 (-775) := checked (by decide +kernel)
private theorem s9973x1_3 : Sum (candidate 9973) 193 224 1864 := join (a:=193) (n:=192) (m:=32) (z:=2639) (w:=(-775)) s9973x1_2 s9973x2_3
private theorem s9973x0_3 : Sum (candidate 9973) 1 416 354 := join (a:=1) (n:=192) (m:=224) (z:=(-1510)) (w:=1864) s9973x0_1 s9973x1_3
private theorem p9973x0_1 : Sum (page 9973) 0 32 92330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9973x1_2 : Sum (page 9973) 32 32 (-74426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9973x0_2 : Sum (page 9973) 0 64 17904 := join (a:=0) (n:=32) (m:=32) (z:=92330) (w:=(-74426)) p9973x0_1 p9973x1_2
private theorem p9973x2_3 : Sum (page 9973) 64 32 (-95115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9973x3_4 : Sum (page 9973) 96 32 67438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9973x2_4 : Sum (page 9973) 64 64 (-27677) := join (a:=64) (n:=32) (m:=32) (z:=(-95115)) (w:=67438) p9973x2_3 p9973x3_4
private theorem p9973x0_4 : Sum (page 9973) 0 128 (-9773) := join (a:=0) (n:=64) (m:=64) (z:=17904) (w:=(-27677)) p9973x0_2 p9973x2_4
private theorem p9973x4_5 : Sum (page 9973) 128 32 10053 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9973x5_6 : Sum (page 9973) 160 32 3249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9973x4_6 : Sum (page 9973) 128 64 13302 := join (a:=128) (n:=32) (m:=32) (z:=10053) (w:=3249) p9973x4_5 p9973x5_6
private theorem p9973x6_7 : Sum (page 9973) 192 32 (-43879) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9973x7_8 : Sum (page 9973) 224 11 33341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9973x6_8 : Sum (page 9973) 192 43 (-10538) := join (a:=192) (n:=32) (m:=11) (z:=(-43879)) (w:=33341) p9973x6_7 p9973x7_8
private theorem p9973x4_8 : Sum (page 9973) 128 107 2764 := join (a:=128) (n:=64) (m:=43) (z:=13302) (w:=(-10538)) p9973x4_6 p9973x6_8
private theorem p9973x0_8 : Sum (page 9973) 0 235 (-7009) := join (a:=0) (n:=128) (m:=107) (z:=(-9773)) (w:=2764) p9973x0_4 p9973x4_8
private theorem r9973 : Mixed 9973 9974 := rect_one (certify (K:=416) (blocks:=235) (s:=354) (t:=(-7009)) (by decide +kernel) s9973x0_3 p9973x0_8 (by decide +kernel))
private theorem g9973 : Mixed 9974 10007 := from_sparse (skip_interval (n:=33) (w:=0x2018100e02248401202068100a0201820c2020381006020289c8602048102202058200602) (by decide +kernel))
private theorem s10007x0_1 : Sum (candidate 10007) 1 192 (-1607) := checked (by decide +kernel)
private theorem s10007x1_2 : Sum (candidate 10007) 193 192 2690 := checked (by decide +kernel)
private theorem s10007x2_3 : Sum (candidate 10007) 385 31 (-779) := checked (by decide +kernel)
private theorem s10007x1_3 : Sum (candidate 10007) 193 223 1911 := join (a:=193) (n:=192) (m:=31) (z:=2690) (w:=(-779)) s10007x1_2 s10007x2_3
private theorem s10007x0_3 : Sum (candidate 10007) 1 415 304 := join (a:=1) (n:=192) (m:=223) (z:=(-1607)) (w:=1911) s10007x0_1 s10007x1_3
private theorem p10007x0_1 : Sum (page 10007) 0 32 92028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10007x1_2 : Sum (page 10007) 32 32 (-74174) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10007x0_2 : Sum (page 10007) 0 64 17854 := join (a:=0) (n:=32) (m:=32) (z:=92028) (w:=(-74174)) p10007x0_1 p10007x1_2
private theorem p10007x2_3 : Sum (page 10007) 64 32 (-94763) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10007x3_4 : Sum (page 10007) 96 32 67160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10007x2_4 : Sum (page 10007) 64 64 (-27603) := join (a:=64) (n:=32) (m:=32) (z:=(-94763)) (w:=67160) p10007x2_3 p10007x3_4
private theorem p10007x0_4 : Sum (page 10007) 0 128 (-9749) := join (a:=0) (n:=64) (m:=64) (z:=17854) (w:=(-27603)) p10007x0_2 p10007x2_4
private theorem p10007x4_5 : Sum (page 10007) 128 32 10050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10007x5_6 : Sum (page 10007) 160 32 3238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10007x4_6 : Sum (page 10007) 128 64 13288 := join (a:=128) (n:=32) (m:=32) (z:=10050) (w:=3238) p10007x4_5 p10007x5_6
private theorem p10007x6_7 : Sum (page 10007) 192 32 (-43713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10007x7_8 : Sum (page 10007) 224 11 33231 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10007x6_8 : Sum (page 10007) 192 43 (-10482) := join (a:=192) (n:=32) (m:=11) (z:=(-43713)) (w:=33231) p10007x6_7 p10007x7_8
private theorem p10007x4_8 : Sum (page 10007) 128 107 2806 := join (a:=128) (n:=64) (m:=43) (z:=13288) (w:=(-10482)) p10007x4_6 p10007x6_8
private theorem p10007x0_8 : Sum (page 10007) 0 235 (-6943) := join (a:=0) (n:=128) (m:=107) (z:=(-9749)) (w:=2806) p10007x0_4 p10007x4_8
private theorem r10007 : Mixed 10007 10008 := rect_one (certify (K:=415) (blocks:=235) (s:=304) (t:=(-6943)) (by decide +kernel) s10007x0_3 p10007x0_8 (by decide +kernel))
private theorem g10007 : Mixed 10008 10009 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s10009x0_1 : Sum (candidate 10009) 1 192 (-1626) := checked (by decide +kernel)
private theorem s10009x1_2 : Sum (candidate 10009) 193 192 2750 := checked (by decide +kernel)
private theorem s10009x2_3 : Sum (candidate 10009) 385 31 (-788) := checked (by decide +kernel)
private theorem s10009x1_3 : Sum (candidate 10009) 193 223 1962 := join (a:=193) (n:=192) (m:=31) (z:=2750) (w:=(-788)) s10009x1_2 s10009x2_3
private theorem s10009x0_3 : Sum (candidate 10009) 1 415 336 := join (a:=1) (n:=192) (m:=223) (z:=(-1626)) (w:=1962) s10009x0_1 s10009x1_3
private theorem p10009x0_1 : Sum (page 10009) 0 32 92065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10009x1_2 : Sum (page 10009) 32 32 (-74140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10009x0_2 : Sum (page 10009) 0 64 17925 := join (a:=0) (n:=32) (m:=32) (z:=92065) (w:=(-74140)) p10009x0_1 p10009x1_2
private theorem p10009x2_3 : Sum (page 10009) 64 32 (-94793) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10009x3_4 : Sum (page 10009) 96 32 67189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10009x2_4 : Sum (page 10009) 64 64 (-27604) := join (a:=64) (n:=32) (m:=32) (z:=(-94793)) (w:=67189) p10009x2_3 p10009x3_4
private theorem p10009x0_4 : Sum (page 10009) 0 128 (-9679) := join (a:=0) (n:=64) (m:=64) (z:=17925) (w:=(-27604)) p10009x0_2 p10009x2_4
private theorem p10009x4_5 : Sum (page 10009) 128 32 9967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10009x5_6 : Sum (page 10009) 160 32 3231 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10009x4_6 : Sum (page 10009) 128 64 13198 := join (a:=128) (n:=32) (m:=32) (z:=9967) (w:=3231) p10009x4_5 p10009x5_6
private theorem p10009x6_7 : Sum (page 10009) 192 32 (-43766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10009x7_8 : Sum (page 10009) 224 11 33272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10009x6_8 : Sum (page 10009) 192 43 (-10494) := join (a:=192) (n:=32) (m:=11) (z:=(-43766)) (w:=33272) p10009x6_7 p10009x7_8
private theorem p10009x4_8 : Sum (page 10009) 128 107 2704 := join (a:=128) (n:=64) (m:=43) (z:=13198) (w:=(-10494)) p10009x4_6 p10009x6_8
private theorem p10009x0_8 : Sum (page 10009) 0 235 (-6975) := join (a:=0) (n:=128) (m:=107) (z:=(-9679)) (w:=2704) p10009x0_4 p10009x4_8
private theorem r10009 : Mixed 10009 10010 := rect_one (certify (K:=415) (blocks:=235) (s:=336) (t:=(-6975)) (by decide +kernel) s10009x0_3 p10009x0_8 (by decide +kernel))
private theorem g10009 : Mixed 10010 10037 := from_sparse (skip_interval (n:=27) (w:=0x101202278400e02018104a020c82006020581056020d8800a02088100602) (by decide +kernel))
private theorem s10037x0_1 : Sum (candidate 10037) 1 192 (-1887) := checked (by decide +kernel)
private theorem s10037x1_2 : Sum (candidate 10037) 193 192 2809 := checked (by decide +kernel)
private theorem s10037x2_3 : Sum (candidate 10037) 385 31 (-773) := checked (by decide +kernel)
private theorem s10037x1_3 : Sum (candidate 10037) 193 223 2036 := join (a:=193) (n:=192) (m:=31) (z:=2809) (w:=(-773)) s10037x1_2 s10037x2_3
private theorem s10037x0_3 : Sum (candidate 10037) 1 415 149 := join (a:=1) (n:=192) (m:=223) (z:=(-1887)) (w:=2036) s10037x0_1 s10037x1_3
private theorem p10037x0_1 : Sum (page 10037) 0 32 91740 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10037x1_2 : Sum (page 10037) 32 32 (-73985) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10037x0_2 : Sum (page 10037) 0 64 17755 := join (a:=0) (n:=32) (m:=32) (z:=91740) (w:=(-73985)) p10037x0_1 p10037x1_2
private theorem p10037x2_3 : Sum (page 10037) 64 32 (-94444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10037x3_4 : Sum (page 10037) 96 32 67059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10037x2_4 : Sum (page 10037) 64 64 (-27385) := join (a:=64) (n:=32) (m:=32) (z:=(-94444)) (w:=67059) p10037x2_3 p10037x3_4
private theorem p10037x0_4 : Sum (page 10037) 0 128 (-9630) := join (a:=0) (n:=64) (m:=64) (z:=17755) (w:=(-27385)) p10037x0_2 p10037x2_4
private theorem p10037x4_5 : Sum (page 10037) 128 32 10034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10037x5_6 : Sum (page 10037) 160 32 3255 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10037x4_6 : Sum (page 10037) 128 64 13289 := join (a:=128) (n:=32) (m:=32) (z:=10034) (w:=3255) p10037x4_5 p10037x5_6
private theorem p10037x6_7 : Sum (page 10037) 192 32 (-43595) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10037x7_8 : Sum (page 10037) 224 10 24433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10037x6_8 : Sum (page 10037) 192 42 (-19162) := join (a:=192) (n:=32) (m:=10) (z:=(-43595)) (w:=24433) p10037x6_7 p10037x7_8
private theorem p10037x4_8 : Sum (page 10037) 128 106 (-5873) := join (a:=128) (n:=64) (m:=42) (z:=13289) (w:=(-19162)) p10037x4_6 p10037x6_8
private theorem p10037x0_8 : Sum (page 10037) 0 234 (-15503) := join (a:=0) (n:=128) (m:=106) (z:=(-9630)) (w:=(-5873)) p10037x0_4 p10037x4_8
private theorem r10037 : Mixed 10037 10038 := rect_one (certify (K:=415) (blocks:=234) (s:=149) (t:=(-15503)) (by decide +kernel) s10037x0_3 p10037x0_8 (by decide +kernel))
private theorem g10037 : Mixed 10038 10039 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s10039x0_1 : Sum (candidate 10039) 1 192 (-1815) := checked (by decide +kernel)
private theorem s10039x1_2 : Sum (candidate 10039) 193 192 2843 := checked (by decide +kernel)
private theorem s10039x2_3 : Sum (candidate 10039) 385 31 (-739) := checked (by decide +kernel)
private theorem s10039x1_3 : Sum (candidate 10039) 193 223 2104 := join (a:=193) (n:=192) (m:=31) (z:=2843) (w:=(-739)) s10039x1_2 s10039x2_3
private theorem s10039x0_3 : Sum (candidate 10039) 1 415 289 := join (a:=1) (n:=192) (m:=223) (z:=(-1815)) (w:=2104) s10039x0_1 s10039x1_3
private theorem p10039x0_1 : Sum (page 10039) 0 32 91744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10039x1_2 : Sum (page 10039) 32 32 (-73877) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10039x0_2 : Sum (page 10039) 0 64 17867 := join (a:=0) (n:=32) (m:=32) (z:=91744) (w:=(-73877)) p10039x0_1 p10039x1_2
private theorem p10039x2_3 : Sum (page 10039) 64 32 (-94477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10039x3_4 : Sum (page 10039) 96 32 66988 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10039x2_4 : Sum (page 10039) 64 64 (-27489) := join (a:=64) (n:=32) (m:=32) (z:=(-94477)) (w:=66988) p10039x2_3 p10039x3_4
private theorem p10039x0_4 : Sum (page 10039) 0 128 (-9622) := join (a:=0) (n:=64) (m:=64) (z:=17867) (w:=(-27489)) p10039x0_2 p10039x2_4
private theorem p10039x4_5 : Sum (page 10039) 128 32 9908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10039x5_6 : Sum (page 10039) 160 32 3226 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10039x4_6 : Sum (page 10039) 128 64 13134 := join (a:=128) (n:=32) (m:=32) (z:=9908) (w:=3226) p10039x4_5 p10039x5_6
private theorem p10039x6_7 : Sum (page 10039) 192 32 (-43565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10039x7_8 : Sum (page 10039) 224 10 24410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10039x6_8 : Sum (page 10039) 192 42 (-19155) := join (a:=192) (n:=32) (m:=10) (z:=(-43565)) (w:=24410) p10039x6_7 p10039x7_8
private theorem p10039x4_8 : Sum (page 10039) 128 106 (-6021) := join (a:=128) (n:=64) (m:=42) (z:=13134) (w:=(-19155)) p10039x4_6 p10039x6_8
private theorem p10039x0_8 : Sum (page 10039) 0 234 (-15643) := join (a:=0) (n:=128) (m:=106) (z:=(-9622)) (w:=(-6021)) p10039x0_4 p10039x4_8
private theorem r10039 : Mixed 10039 10040 := rect_one (certify (K:=415) (blocks:=234) (s:=289) (t:=(-15643)) (by decide +kernel) s10039x0_3 p10039x0_8 (by decide +kernel))
private theorem g10039 : Mixed 10040 10061 := from_sparse (skip_interval (n:=21) (w:=0x401808b208028081204098081a40018080a04298080608) (by decide +kernel))
private theorem s10061x0_1 : Sum (candidate 10061) 1 192 (-1722) := checked (by decide +kernel)
private theorem s10061x1_2 : Sum (candidate 10061) 193 192 2652 := checked (by decide +kernel)
private theorem s10061x2_3 : Sum (candidate 10061) 385 30 (-740) := checked (by decide +kernel)
private theorem s10061x1_3 : Sum (candidate 10061) 193 222 1912 := join (a:=193) (n:=192) (m:=30) (z:=2652) (w:=(-740)) s10061x1_2 s10061x2_3
private theorem s10061x0_3 : Sum (candidate 10061) 1 414 190 := join (a:=1) (n:=192) (m:=222) (z:=(-1722)) (w:=1912) s10061x0_1 s10061x1_3
private theorem p10061x0_1 : Sum (page 10061) 0 32 91559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10061x1_2 : Sum (page 10061) 32 32 (-73764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10061x0_2 : Sum (page 10061) 0 64 17795 := join (a:=0) (n:=32) (m:=32) (z:=91559) (w:=(-73764)) p10061x0_1 p10061x1_2
private theorem p10061x2_3 : Sum (page 10061) 64 32 (-94289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10061x3_4 : Sum (page 10061) 96 32 66895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10061x2_4 : Sum (page 10061) 64 64 (-27394) := join (a:=64) (n:=32) (m:=32) (z:=(-94289)) (w:=66895) p10061x2_3 p10061x3_4
private theorem p10061x0_4 : Sum (page 10061) 0 128 (-9599) := join (a:=0) (n:=64) (m:=64) (z:=17795) (w:=(-27394)) p10061x0_2 p10061x2_4
private theorem p10061x4_5 : Sum (page 10061) 128 32 9954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10061x5_6 : Sum (page 10061) 160 32 3251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10061x4_6 : Sum (page 10061) 128 64 13205 := join (a:=128) (n:=32) (m:=32) (z:=9954) (w:=3251) p10061x4_5 p10061x5_6
private theorem p10061x6_7 : Sum (page 10061) 192 32 (-43484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10061x7_8 : Sum (page 10061) 224 10 24371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10061x6_8 : Sum (page 10061) 192 42 (-19113) := join (a:=192) (n:=32) (m:=10) (z:=(-43484)) (w:=24371) p10061x6_7 p10061x7_8
private theorem p10061x4_8 : Sum (page 10061) 128 106 (-5908) := join (a:=128) (n:=64) (m:=42) (z:=13205) (w:=(-19113)) p10061x4_6 p10061x6_8
private theorem p10061x0_8 : Sum (page 10061) 0 234 (-15507) := join (a:=0) (n:=128) (m:=106) (z:=(-9599)) (w:=(-5908)) p10061x0_4 p10061x4_8
private theorem r10061 : Mixed 10061 10062 := rect_one (certify (K:=414) (blocks:=234) (s:=190) (t:=(-15507)) (by decide +kernel) s10061x0_3 p10061x0_8 (by decide +kernel))
private theorem g10061 : Mixed 10062 10067 := from_sparse (skip_interval (n:=5) (w:=0x2018403a02) (by decide +kernel))
private theorem s10067x0_1 : Sum (candidate 10067) 1 192 (-1550) := checked (by decide +kernel)
private theorem s10067x1_2 : Sum (candidate 10067) 193 192 2684 := checked (by decide +kernel)
private theorem s10067x2_3 : Sum (candidate 10067) 385 30 (-782) := checked (by decide +kernel)
private theorem s10067x1_3 : Sum (candidate 10067) 193 222 1902 := join (a:=193) (n:=192) (m:=30) (z:=2684) (w:=(-782)) s10067x1_2 s10067x2_3
private theorem s10067x0_3 : Sum (candidate 10067) 1 414 352 := join (a:=1) (n:=192) (m:=222) (z:=(-1550)) (w:=1902) s10067x0_1 s10067x1_3
private theorem p10067x0_1 : Sum (page 10067) 0 32 91528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10067x1_2 : Sum (page 10067) 32 32 (-73734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10067x0_2 : Sum (page 10067) 0 64 17794 := join (a:=0) (n:=32) (m:=32) (z:=91528) (w:=(-73734)) p10067x0_1 p10067x1_2
private theorem p10067x2_3 : Sum (page 10067) 64 32 (-94185) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10067x3_4 : Sum (page 10067) 96 32 66741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10067x2_4 : Sum (page 10067) 64 64 (-27444) := join (a:=64) (n:=32) (m:=32) (z:=(-94185)) (w:=66741) p10067x2_3 p10067x3_4
private theorem p10067x0_4 : Sum (page 10067) 0 128 (-9650) := join (a:=0) (n:=64) (m:=64) (z:=17794) (w:=(-27444)) p10067x0_2 p10067x2_4
private theorem p10067x4_5 : Sum (page 10067) 128 32 9925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10067x5_6 : Sum (page 10067) 160 32 3174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10067x4_6 : Sum (page 10067) 128 64 13099 := join (a:=128) (n:=32) (m:=32) (z:=9925) (w:=3174) p10067x4_5 p10067x5_6
private theorem p10067x6_7 : Sum (page 10067) 192 32 (-43497) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10067x7_8 : Sum (page 10067) 224 10 24379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10067x6_8 : Sum (page 10067) 192 42 (-19118) := join (a:=192) (n:=32) (m:=10) (z:=(-43497)) (w:=24379) p10067x6_7 p10067x7_8
private theorem p10067x4_8 : Sum (page 10067) 128 106 (-6019) := join (a:=128) (n:=64) (m:=42) (z:=13099) (w:=(-19118)) p10067x4_6 p10067x6_8
private theorem p10067x0_8 : Sum (page 10067) 0 234 (-15669) := join (a:=0) (n:=128) (m:=106) (z:=(-9650)) (w:=(-6019)) p10067x0_4 p10067x4_8
private theorem r10067 : Mixed 10067 10068 := rect_one (certify (K:=414) (blocks:=234) (s:=352) (t:=(-15669)) (by decide +kernel) s10067x0_3 p10067x0_8 (by decide +kernel))
private theorem g10067 : Mixed 10068 10069 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s10069x0_1 : Sum (candidate 10069) 1 192 (-1479) := checked (by decide +kernel)
private theorem s10069x1_2 : Sum (candidate 10069) 193 192 2655 := checked (by decide +kernel)
private theorem s10069x2_3 : Sum (candidate 10069) 385 30 (-781) := checked (by decide +kernel)
private theorem s10069x1_3 : Sum (candidate 10069) 193 222 1874 := join (a:=193) (n:=192) (m:=30) (z:=2655) (w:=(-781)) s10069x1_2 s10069x2_3
private theorem s10069x0_3 : Sum (candidate 10069) 1 414 395 := join (a:=1) (n:=192) (m:=222) (z:=(-1479)) (w:=1874) s10069x0_1 s10069x1_3
private theorem p10069x0_1 : Sum (page 10069) 0 32 91478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10069x1_2 : Sum (page 10069) 32 32 (-73723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10069x0_2 : Sum (page 10069) 0 64 17755 := join (a:=0) (n:=32) (m:=32) (z:=91478) (w:=(-73723)) p10069x0_1 p10069x1_2
private theorem p10069x2_3 : Sum (page 10069) 64 32 (-94165) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10069x3_4 : Sum (page 10069) 96 32 66743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10069x2_4 : Sum (page 10069) 64 64 (-27422) := join (a:=64) (n:=32) (m:=32) (z:=(-94165)) (w:=66743) p10069x2_3 p10069x3_4
private theorem p10069x0_4 : Sum (page 10069) 0 128 (-9667) := join (a:=0) (n:=64) (m:=64) (z:=17755) (w:=(-27422)) p10069x0_2 p10069x2_4
private theorem p10069x4_5 : Sum (page 10069) 128 32 9882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10069x5_6 : Sum (page 10069) 160 32 3153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10069x4_6 : Sum (page 10069) 128 64 13035 := join (a:=128) (n:=32) (m:=32) (z:=9882) (w:=3153) p10069x4_5 p10069x5_6
private theorem p10069x6_7 : Sum (page 10069) 192 32 (-43451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10069x7_8 : Sum (page 10069) 224 10 24371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10069x6_8 : Sum (page 10069) 192 42 (-19080) := join (a:=192) (n:=32) (m:=10) (z:=(-43451)) (w:=24371) p10069x6_7 p10069x7_8
private theorem p10069x4_8 : Sum (page 10069) 128 106 (-6045) := join (a:=128) (n:=64) (m:=42) (z:=13035) (w:=(-19080)) p10069x4_6 p10069x6_8
private theorem p10069x0_8 : Sum (page 10069) 0 234 (-15712) := join (a:=0) (n:=128) (m:=106) (z:=(-9667)) (w:=(-6045)) p10069x0_4 p10069x4_8
private theorem r10069 : Mixed 10069 10070 := rect_one (certify (K:=414) (blocks:=234) (s:=395) (t:=(-15712)) (by decide +kernel) s10069x0_3 p10069x0_8 (by decide +kernel))
private theorem g10069 : Mixed 10070 10079 := from_sparse (skip_interval (n:=9) (w:=0x2018103202038203602) (by decide +kernel))
private theorem s10079x0_1 : Sum (candidate 10079) 1 192 (-1680) := checked (by decide +kernel)
private theorem s10079x1_2 : Sum (candidate 10079) 193 192 2703 := checked (by decide +kernel)
private theorem s10079x2_3 : Sum (candidate 10079) 385 30 (-774) := checked (by decide +kernel)
private theorem s10079x1_3 : Sum (candidate 10079) 193 222 1929 := join (a:=193) (n:=192) (m:=30) (z:=2703) (w:=(-774)) s10079x1_2 s10079x2_3
private theorem s10079x0_3 : Sum (candidate 10079) 1 414 249 := join (a:=1) (n:=192) (m:=222) (z:=(-1680)) (w:=1929) s10079x0_1 s10079x1_3
private theorem p10079x0_1 : Sum (page 10079) 0 32 91391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10079x1_2 : Sum (page 10079) 32 32 (-73634) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10079x0_2 : Sum (page 10079) 0 64 17757 := join (a:=0) (n:=32) (m:=32) (z:=91391) (w:=(-73634)) p10079x0_1 p10079x1_2
private theorem p10079x2_3 : Sum (page 10079) 64 32 (-94073) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10079x3_4 : Sum (page 10079) 96 32 66629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10079x2_4 : Sum (page 10079) 64 64 (-27444) := join (a:=64) (n:=32) (m:=32) (z:=(-94073)) (w:=66629) p10079x2_3 p10079x3_4
private theorem p10079x0_4 : Sum (page 10079) 0 128 (-9687) := join (a:=0) (n:=64) (m:=64) (z:=17757) (w:=(-27444)) p10079x0_2 p10079x2_4
private theorem p10079x4_5 : Sum (page 10079) 128 32 9922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10079x5_6 : Sum (page 10079) 160 32 3249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10079x4_6 : Sum (page 10079) 128 64 13171 := join (a:=128) (n:=32) (m:=32) (z:=9922) (w:=3249) p10079x4_5 p10079x5_6
private theorem p10079x6_7 : Sum (page 10079) 192 32 (-43414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10079x7_8 : Sum (page 10079) 224 10 24364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10079x6_8 : Sum (page 10079) 192 42 (-19050) := join (a:=192) (n:=32) (m:=10) (z:=(-43414)) (w:=24364) p10079x6_7 p10079x7_8
private theorem p10079x4_8 : Sum (page 10079) 128 106 (-5879) := join (a:=128) (n:=64) (m:=42) (z:=13171) (w:=(-19050)) p10079x4_6 p10079x6_8
private theorem p10079x0_8 : Sum (page 10079) 0 234 (-15566) := join (a:=0) (n:=128) (m:=106) (z:=(-9687)) (w:=(-5879)) p10079x0_4 p10079x4_8
private theorem r10079 : Mixed 10079 10080 := rect_one (certify (K:=414) (blocks:=234) (s:=249) (t:=(-15566)) (by decide +kernel) s10079x0_3 p10079x0_8 (by decide +kernel))
private theorem g10079 : Mixed 10080 10091 := from_sparse (skip_interval (n:=11) (w:=0x81208038080a04018082220) (by decide +kernel))
private theorem s10091x0_1 : Sum (candidate 10091) 1 192 (-1690) := checked (by decide +kernel)
private theorem s10091x1_2 : Sum (candidate 10091) 193 192 2688 := checked (by decide +kernel)
private theorem s10091x2_3 : Sum (candidate 10091) 385 29 (-709) := checked (by decide +kernel)
private theorem s10091x1_3 : Sum (candidate 10091) 193 221 1979 := join (a:=193) (n:=192) (m:=29) (z:=2688) (w:=(-709)) s10091x1_2 s10091x2_3
private theorem s10091x0_3 : Sum (candidate 10091) 1 413 289 := join (a:=1) (n:=192) (m:=221) (z:=(-1690)) (w:=1979) s10091x0_1 s10091x1_3
private theorem p10091x0_1 : Sum (page 10091) 0 32 91262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10091x1_2 : Sum (page 10091) 32 32 (-73567) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10091x0_2 : Sum (page 10091) 0 64 17695 := join (a:=0) (n:=32) (m:=32) (z:=91262) (w:=(-73567)) p10091x0_1 p10091x1_2
private theorem p10091x2_3 : Sum (page 10091) 64 32 (-93919) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10091x3_4 : Sum (page 10091) 96 32 66673 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10091x2_4 : Sum (page 10091) 64 64 (-27246) := join (a:=64) (n:=32) (m:=32) (z:=(-93919)) (w:=66673) p10091x2_3 p10091x3_4
private theorem p10091x0_4 : Sum (page 10091) 0 128 (-9551) := join (a:=0) (n:=64) (m:=64) (z:=17695) (w:=(-27246)) p10091x0_2 p10091x2_4
private theorem p10091x4_5 : Sum (page 10091) 128 32 9855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10091x5_6 : Sum (page 10091) 160 32 3192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10091x4_6 : Sum (page 10091) 128 64 13047 := join (a:=128) (n:=32) (m:=32) (z:=9855) (w:=3192) p10091x4_5 p10091x5_6
private theorem p10091x6_7 : Sum (page 10091) 192 32 (-43378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10091x7_8 : Sum (page 10091) 224 10 24313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10091x6_8 : Sum (page 10091) 192 42 (-19065) := join (a:=192) (n:=32) (m:=10) (z:=(-43378)) (w:=24313) p10091x6_7 p10091x7_8
private theorem p10091x4_8 : Sum (page 10091) 128 106 (-6018) := join (a:=128) (n:=64) (m:=42) (z:=13047) (w:=(-19065)) p10091x4_6 p10091x6_8
private theorem p10091x0_8 : Sum (page 10091) 0 234 (-15569) := join (a:=0) (n:=128) (m:=106) (z:=(-9551)) (w:=(-6018)) p10091x0_4 p10091x4_8
private theorem r10091 : Mixed 10091 10092 := rect_one (certify (K:=413) (blocks:=234) (s:=289) (t:=(-15569)) (by decide +kernel) s10091x0_3 p10091x0_8 (by decide +kernel))
private theorem g10091 : Mixed 10092 10093 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s10093x0_1 : Sum (candidate 10093) 1 192 (-1743) := checked (by decide +kernel)
private theorem s10093x1_2 : Sum (candidate 10093) 193 192 2672 := checked (by decide +kernel)
private theorem s10093x2_3 : Sum (candidate 10093) 385 29 (-745) := checked (by decide +kernel)
private theorem s10093x1_3 : Sum (candidate 10093) 193 221 1927 := join (a:=193) (n:=192) (m:=29) (z:=2672) (w:=(-745)) s10093x1_2 s10093x2_3
private theorem s10093x0_3 : Sum (candidate 10093) 1 413 184 := join (a:=1) (n:=192) (m:=221) (z:=(-1743)) (w:=1927) s10093x0_1 s10093x1_3
private theorem p10093x0_1 : Sum (page 10093) 0 32 91214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10093x1_2 : Sum (page 10093) 32 32 (-73560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10093x0_2 : Sum (page 10093) 0 64 17654 := join (a:=0) (n:=32) (m:=32) (z:=91214) (w:=(-73560)) p10093x0_1 p10093x1_2
private theorem p10093x2_3 : Sum (page 10093) 64 32 (-93921) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10093x3_4 : Sum (page 10093) 96 32 66727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10093x2_4 : Sum (page 10093) 64 64 (-27194) := join (a:=64) (n:=32) (m:=32) (z:=(-93921)) (w:=66727) p10093x2_3 p10093x3_4
private theorem p10093x0_4 : Sum (page 10093) 0 128 (-9540) := join (a:=0) (n:=64) (m:=64) (z:=17654) (w:=(-27194)) p10093x0_2 p10093x2_4
private theorem p10093x4_5 : Sum (page 10093) 128 32 9893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10093x5_6 : Sum (page 10093) 160 32 3242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10093x4_6 : Sum (page 10093) 128 64 13135 := join (a:=128) (n:=32) (m:=32) (z:=9893) (w:=3242) p10093x4_5 p10093x5_6
private theorem p10093x6_7 : Sum (page 10093) 192 32 (-43356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10093x7_8 : Sum (page 10093) 224 10 24297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10093x6_8 : Sum (page 10093) 192 42 (-19059) := join (a:=192) (n:=32) (m:=10) (z:=(-43356)) (w:=24297) p10093x6_7 p10093x7_8
private theorem p10093x4_8 : Sum (page 10093) 128 106 (-5924) := join (a:=128) (n:=64) (m:=42) (z:=13135) (w:=(-19059)) p10093x4_6 p10093x6_8
private theorem p10093x0_8 : Sum (page 10093) 0 234 (-15464) := join (a:=0) (n:=128) (m:=106) (z:=(-9540)) (w:=(-5924)) p10093x0_4 p10093x4_8
private theorem r10093 : Mixed 10093 10094 := rect_one (certify (K:=413) (blocks:=234) (s:=184) (t:=(-15464)) (by decide +kernel) s10093x0_3 p10093x0_8 (by decide +kernel))
private theorem g10093 : Mixed 10094 10099 := from_sparse (skip_interval (n:=5) (w:=0x20b8400602) (by decide +kernel))
private theorem s10099x0_1 : Sum (candidate 10099) 1 192 (-1636) := checked (by decide +kernel)
private theorem s10099x1_2 : Sum (candidate 10099) 193 192 2633 := checked (by decide +kernel)
private theorem s10099x2_3 : Sum (candidate 10099) 385 29 (-721) := checked (by decide +kernel)
private theorem s10099x1_3 : Sum (candidate 10099) 193 221 1912 := join (a:=193) (n:=192) (m:=29) (z:=2633) (w:=(-721)) s10099x1_2 s10099x2_3
private theorem s10099x0_3 : Sum (candidate 10099) 1 413 276 := join (a:=1) (n:=192) (m:=221) (z:=(-1636)) (w:=1912) s10099x0_1 s10099x1_3
private theorem p10099x0_1 : Sum (page 10099) 0 32 91246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10099x1_2 : Sum (page 10099) 32 32 (-73483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10099x0_2 : Sum (page 10099) 0 64 17763 := join (a:=0) (n:=32) (m:=32) (z:=91246) (w:=(-73483)) p10099x0_1 p10099x1_2
private theorem p10099x2_3 : Sum (page 10099) 64 32 (-93882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10099x3_4 : Sum (page 10099) 96 32 66503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10099x2_4 : Sum (page 10099) 64 64 (-27379) := join (a:=64) (n:=32) (m:=32) (z:=(-93882)) (w:=66503) p10099x2_3 p10099x3_4
private theorem p10099x0_4 : Sum (page 10099) 0 128 (-9616) := join (a:=0) (n:=64) (m:=64) (z:=17763) (w:=(-27379)) p10099x0_2 p10099x2_4
private theorem p10099x4_5 : Sum (page 10099) 128 32 9901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10099x5_6 : Sum (page 10099) 160 32 3205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10099x4_6 : Sum (page 10099) 128 64 13106 := join (a:=128) (n:=32) (m:=32) (z:=9901) (w:=3205) p10099x4_5 p10099x5_6
private theorem p10099x6_7 : Sum (page 10099) 192 32 (-43318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10099x7_8 : Sum (page 10099) 224 10 24272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10099x6_8 : Sum (page 10099) 192 42 (-19046) := join (a:=192) (n:=32) (m:=10) (z:=(-43318)) (w:=24272) p10099x6_7 p10099x7_8
private theorem p10099x4_8 : Sum (page 10099) 128 106 (-5940) := join (a:=128) (n:=64) (m:=42) (z:=13106) (w:=(-19046)) p10099x4_6 p10099x6_8
private theorem p10099x0_8 : Sum (page 10099) 0 234 (-15556) := join (a:=0) (n:=128) (m:=106) (z:=(-9616)) (w:=(-5940)) p10099x0_4 p10099x4_8
private theorem r10099 : Mixed 10099 10100 := rect_one (certify (K:=413) (blocks:=234) (s:=276) (t:=(-15556)) (by decide +kernel) s10099x0_3 p10099x0_8 (by decide +kernel))
private theorem g10099 : Mixed 10100 10103 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s10103x0_1 : Sum (candidate 10103) 1 192 (-1603) := checked (by decide +kernel)
private theorem s10103x1_2 : Sum (candidate 10103) 193 192 2546 := checked (by decide +kernel)
private theorem s10103x2_3 : Sum (candidate 10103) 385 29 (-712) := checked (by decide +kernel)
private theorem s10103x1_3 : Sum (candidate 10103) 193 221 1834 := join (a:=193) (n:=192) (m:=29) (z:=2546) (w:=(-712)) s10103x1_2 s10103x2_3
private theorem s10103x0_3 : Sum (candidate 10103) 1 413 231 := join (a:=1) (n:=192) (m:=221) (z:=(-1603)) (w:=1834) s10103x0_1 s10103x1_3
private theorem p10103x0_1 : Sum (page 10103) 0 32 91191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10103x1_2 : Sum (page 10103) 32 32 (-73471) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10103x0_2 : Sum (page 10103) 0 64 17720 := join (a:=0) (n:=32) (m:=32) (z:=91191) (w:=(-73471)) p10103x0_1 p10103x1_2
private theorem p10103x2_3 : Sum (page 10103) 64 32 (-93886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10103x3_4 : Sum (page 10103) 96 32 66649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10103x2_4 : Sum (page 10103) 64 64 (-27237) := join (a:=64) (n:=32) (m:=32) (z:=(-93886)) (w:=66649) p10103x2_3 p10103x3_4
private theorem p10103x0_4 : Sum (page 10103) 0 128 (-9517) := join (a:=0) (n:=64) (m:=64) (z:=17720) (w:=(-27237)) p10103x0_2 p10103x2_4
private theorem p10103x4_5 : Sum (page 10103) 128 32 9886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10103x5_6 : Sum (page 10103) 160 32 3181 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10103x4_6 : Sum (page 10103) 128 64 13067 := join (a:=128) (n:=32) (m:=32) (z:=9886) (w:=3181) p10103x4_5 p10103x5_6
private theorem p10103x6_7 : Sum (page 10103) 192 32 (-43360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10103x7_8 : Sum (page 10103) 224 10 24299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10103x6_8 : Sum (page 10103) 192 42 (-19061) := join (a:=192) (n:=32) (m:=10) (z:=(-43360)) (w:=24299) p10103x6_7 p10103x7_8
private theorem p10103x4_8 : Sum (page 10103) 128 106 (-5994) := join (a:=128) (n:=64) (m:=42) (z:=13067) (w:=(-19061)) p10103x4_6 p10103x6_8
private theorem p10103x0_8 : Sum (page 10103) 0 234 (-15511) := join (a:=0) (n:=128) (m:=106) (z:=(-9517)) (w:=(-5994)) p10103x0_4 p10103x4_8
private theorem r10103 : Mixed 10103 10104 := rect_one (certify (K:=413) (blocks:=234) (s:=231) (t:=(-15511)) (by decide +kernel) s10103x0_3 p10103x0_8 (by decide +kernel))
private theorem g10103 : Mixed 10104 10111 := from_sparse (skip_interval (n:=7) (w:=0x81604048080a08) (by decide +kernel))
private theorem s10111x0_1 : Sum (candidate 10111) 1 192 (-1577) := checked (by decide +kernel)
private theorem s10111x1_2 : Sum (candidate 10111) 193 192 2572 := checked (by decide +kernel)
private theorem s10111x2_3 : Sum (candidate 10111) 385 28 (-645) := checked (by decide +kernel)
private theorem s10111x1_3 : Sum (candidate 10111) 193 220 1927 := join (a:=193) (n:=192) (m:=28) (z:=2572) (w:=(-645)) s10111x1_2 s10111x2_3
private theorem s10111x0_3 : Sum (candidate 10111) 1 412 350 := join (a:=1) (n:=192) (m:=220) (z:=(-1577)) (w:=1927) s10111x0_1 s10111x1_3
private theorem p10111x0_1 : Sum (page 10111) 0 32 91086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10111x1_2 : Sum (page 10111) 32 32 (-73381) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10111x0_2 : Sum (page 10111) 0 64 17705 := join (a:=0) (n:=32) (m:=32) (z:=91086) (w:=(-73381)) p10111x0_1 p10111x1_2
private theorem p10111x2_3 : Sum (page 10111) 64 32 (-93780) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10111x3_4 : Sum (page 10111) 96 32 66445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10111x2_4 : Sum (page 10111) 64 64 (-27335) := join (a:=64) (n:=32) (m:=32) (z:=(-93780)) (w:=66445) p10111x2_3 p10111x3_4
private theorem p10111x0_4 : Sum (page 10111) 0 128 (-9630) := join (a:=0) (n:=64) (m:=64) (z:=17705) (w:=(-27335)) p10111x0_2 p10111x2_4
private theorem p10111x4_5 : Sum (page 10111) 128 32 9878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10111x5_6 : Sum (page 10111) 160 32 3214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10111x4_6 : Sum (page 10111) 128 64 13092 := join (a:=128) (n:=32) (m:=32) (z:=9878) (w:=3214) p10111x4_5 p10111x5_6
private theorem p10111x6_7 : Sum (page 10111) 192 32 (-43293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10111x7_8 : Sum (page 10111) 224 10 24238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10111x6_8 : Sum (page 10111) 192 42 (-19055) := join (a:=192) (n:=32) (m:=10) (z:=(-43293)) (w:=24238) p10111x6_7 p10111x7_8
private theorem p10111x4_8 : Sum (page 10111) 128 106 (-5963) := join (a:=128) (n:=64) (m:=42) (z:=13092) (w:=(-19055)) p10111x4_6 p10111x6_8
private theorem p10111x0_8 : Sum (page 10111) 0 234 (-15593) := join (a:=0) (n:=128) (m:=106) (z:=(-9630)) (w:=(-5963)) p10111x0_4 p10111x4_8
private theorem r10111 : Mixed 10111 10112 := rect_one (certify (K:=412) (blocks:=234) (s:=350) (t:=(-15593)) (by decide +kernel) s10111x0_3 p10111x0_8 (by decide +kernel))
private theorem g10111 : Mixed 10112 10133 := from_sparse (skip_interval (n:=21) (w:=0x4018080e1006808a2041a8083a0801808860402808064f) (by decide +kernel))
private theorem s10133x0_1 : Sum (candidate 10133) 1 192 (-1815) := checked (by decide +kernel)
private theorem s10133x1_2 : Sum (candidate 10133) 193 192 2700 := checked (by decide +kernel)
private theorem s10133x2_3 : Sum (candidate 10133) 385 29 (-655) := checked (by decide +kernel)
private theorem s10133x1_3 : Sum (candidate 10133) 193 221 2045 := join (a:=193) (n:=192) (m:=29) (z:=2700) (w:=(-655)) s10133x1_2 s10133x2_3
private theorem s10133x0_3 : Sum (candidate 10133) 1 413 230 := join (a:=1) (n:=192) (m:=221) (z:=(-1815)) (w:=2045) s10133x0_1 s10133x1_3
private theorem p10133x0_1 : Sum (page 10133) 0 32 90893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10133x1_2 : Sum (page 10133) 32 32 (-73264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10133x0_2 : Sum (page 10133) 0 64 17629 := join (a:=0) (n:=32) (m:=32) (z:=90893) (w:=(-73264)) p10133x0_1 p10133x1_2
private theorem p10133x2_3 : Sum (page 10133) 64 32 (-93571) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10133x3_4 : Sum (page 10133) 96 32 66377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10133x2_4 : Sum (page 10133) 64 64 (-27194) := join (a:=64) (n:=32) (m:=32) (z:=(-93571)) (w:=66377) p10133x2_3 p10133x3_4
private theorem p10133x0_4 : Sum (page 10133) 0 128 (-9565) := join (a:=0) (n:=64) (m:=64) (z:=17629) (w:=(-27194)) p10133x0_2 p10133x2_4
private theorem p10133x4_5 : Sum (page 10133) 128 32 9833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10133x5_6 : Sum (page 10133) 160 32 3245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10133x4_6 : Sum (page 10133) 128 64 13078 := join (a:=128) (n:=32) (m:=32) (z:=9833) (w:=3245) p10133x4_5 p10133x5_6
private theorem p10133x6_7 : Sum (page 10133) 192 32 (-43193) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10133x7_8 : Sum (page 10133) 224 9 24996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10133x6_8 : Sum (page 10133) 192 41 (-18197) := join (a:=192) (n:=32) (m:=9) (z:=(-43193)) (w:=24996) p10133x6_7 p10133x7_8
private theorem p10133x4_8 : Sum (page 10133) 128 105 (-5119) := join (a:=128) (n:=64) (m:=41) (z:=13078) (w:=(-18197)) p10133x4_6 p10133x6_8
private theorem p10133x0_8 : Sum (page 10133) 0 233 (-14684) := join (a:=0) (n:=128) (m:=105) (z:=(-9565)) (w:=(-5119)) p10133x0_4 p10133x4_8
private theorem r10133 : Mixed 10133 10134 := rect_one (certify (K:=413) (blocks:=233) (s:=230) (t:=(-14684)) (by decide +kernel) s10133x0_3 p10133x0_8 (by decide +kernel))
private theorem g10133 : Mixed 10134 10139 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s10139x0_1 : Sum (candidate 10139) 1 192 (-1780) := checked (by decide +kernel)
private theorem s10139x1_2 : Sum (candidate 10139) 193 192 2677 := checked (by decide +kernel)
private theorem s10139x2_3 : Sum (candidate 10139) 385 29 (-631) := checked (by decide +kernel)
private theorem s10139x1_3 : Sum (candidate 10139) 193 221 2046 := join (a:=193) (n:=192) (m:=29) (z:=2677) (w:=(-631)) s10139x1_2 s10139x2_3
private theorem s10139x0_3 : Sum (candidate 10139) 1 413 266 := join (a:=1) (n:=192) (m:=221) (z:=(-1780)) (w:=2046) s10139x0_1 s10139x1_3
private theorem p10139x0_1 : Sum (page 10139) 0 32 90868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10139x1_2 : Sum (page 10139) 32 32 (-73182) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10139x0_2 : Sum (page 10139) 0 64 17686 := join (a:=0) (n:=32) (m:=32) (z:=90868) (w:=(-73182)) p10139x0_1 p10139x1_2
private theorem p10139x2_3 : Sum (page 10139) 64 32 (-93527) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10139x3_4 : Sum (page 10139) 96 32 66331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10139x2_4 : Sum (page 10139) 64 64 (-27196) := join (a:=64) (n:=32) (m:=32) (z:=(-93527)) (w:=66331) p10139x2_3 p10139x3_4
private theorem p10139x0_4 : Sum (page 10139) 0 128 (-9510) := join (a:=0) (n:=64) (m:=64) (z:=17686) (w:=(-27196)) p10139x0_2 p10139x2_4
private theorem p10139x4_5 : Sum (page 10139) 128 32 9790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10139x5_6 : Sum (page 10139) 160 32 3153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10139x4_6 : Sum (page 10139) 128 64 12943 := join (a:=128) (n:=32) (m:=32) (z:=9790) (w:=3153) p10139x4_5 p10139x5_6
private theorem p10139x6_7 : Sum (page 10139) 192 32 (-43156) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10139x7_8 : Sum (page 10139) 224 9 25003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10139x6_8 : Sum (page 10139) 192 41 (-18153) := join (a:=192) (n:=32) (m:=9) (z:=(-43156)) (w:=25003) p10139x6_7 p10139x7_8
private theorem p10139x4_8 : Sum (page 10139) 128 105 (-5210) := join (a:=128) (n:=64) (m:=41) (z:=12943) (w:=(-18153)) p10139x4_6 p10139x6_8
private theorem p10139x0_8 : Sum (page 10139) 0 233 (-14720) := join (a:=0) (n:=128) (m:=105) (z:=(-9510)) (w:=(-5210)) p10139x0_4 p10139x4_8
private theorem r10139 : Mixed 10139 10140 := rect_one (certify (K:=413) (blocks:=233) (s:=266) (t:=(-14720)) (by decide +kernel) s10139x0_3 p10139x0_8 (by decide +kernel))
private theorem g10139 : Mixed 10140 10141 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s10141x0_1 : Sum (candidate 10141) 1 192 (-1534) := checked (by decide +kernel)
private theorem s10141x1_2 : Sum (candidate 10141) 193 192 2498 := checked (by decide +kernel)
private theorem s10141x2_3 : Sum (candidate 10141) 385 29 (-622) := checked (by decide +kernel)
private theorem s10141x1_3 : Sum (candidate 10141) 193 221 1876 := join (a:=193) (n:=192) (m:=29) (z:=2498) (w:=(-622)) s10141x1_2 s10141x2_3
private theorem s10141x0_3 : Sum (candidate 10141) 1 413 342 := join (a:=1) (n:=192) (m:=221) (z:=(-1534)) (w:=1876) s10141x0_1 s10141x1_3
private theorem p10141x0_1 : Sum (page 10141) 0 32 90841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10141x1_2 : Sum (page 10141) 32 32 (-73234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10141x0_2 : Sum (page 10141) 0 64 17607 := join (a:=0) (n:=32) (m:=32) (z:=90841) (w:=(-73234)) p10141x0_1 p10141x1_2
private theorem p10141x2_3 : Sum (page 10141) 64 32 (-93538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10141x3_4 : Sum (page 10141) 96 32 66303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10141x2_4 : Sum (page 10141) 64 64 (-27235) := join (a:=64) (n:=32) (m:=32) (z:=(-93538)) (w:=66303) p10141x2_3 p10141x3_4
private theorem p10141x0_4 : Sum (page 10141) 0 128 (-9628) := join (a:=0) (n:=64) (m:=64) (z:=17607) (w:=(-27235)) p10141x0_2 p10141x2_4
private theorem p10141x4_5 : Sum (page 10141) 128 32 9841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10141x5_6 : Sum (page 10141) 160 32 3136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10141x4_6 : Sum (page 10141) 128 64 12977 := join (a:=128) (n:=32) (m:=32) (z:=9841) (w:=3136) p10141x4_5 p10141x5_6
private theorem p10141x6_7 : Sum (page 10141) 192 32 (-43133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10141x7_8 : Sum (page 10141) 224 9 24988 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p10141x6_8 : Sum (page 10141) 192 41 (-18145) := join (a:=192) (n:=32) (m:=9) (z:=(-43133)) (w:=24988) p10141x6_7 p10141x7_8
private theorem p10141x4_8 : Sum (page 10141) 128 105 (-5168) := join (a:=128) (n:=64) (m:=41) (z:=12977) (w:=(-18145)) p10141x4_6 p10141x6_8
private theorem p10141x0_8 : Sum (page 10141) 0 233 (-14796) := join (a:=0) (n:=128) (m:=105) (z:=(-9628)) (w:=(-5168)) p10141x0_4 p10141x4_8
private theorem r10141 : Mixed 10141 10142 := rect_one (certify (K:=413) (blocks:=233) (s:=342) (t:=(-14796)) (by decide +kernel) s10141x0_3 p10141x0_8 (by decide +kernel))
private theorem g10141 : Mixed 10142 10151 := from_sparse (skip_interval (n:=9) (w:=0x2018109202028801202) (by decide +kernel))
private theorem h0_1 : Mixed 9719 9720 := r9719
private theorem h1_2 : Mixed 9720 9721 := g9719
private theorem h2_3 : Mixed 9721 9722 := r9721
private theorem h1_3 : Mixed 9720 9722 := mixed_join (b:=9721) h1_2 h2_3
private theorem h0_3 : Mixed 9719 9722 := mixed_join (b:=9720) h0_1 h1_3
private theorem h3_4 : Mixed 9722 9733 := g9721
private theorem h4_5 : Mixed 9733 9734 := r9733
private theorem h5_6 : Mixed 9734 9739 := g9733
private theorem h4_6 : Mixed 9733 9739 := mixed_join (b:=9734) h4_5 h5_6
private theorem h3_6 : Mixed 9722 9739 := mixed_join (b:=9733) h3_4 h4_6
private theorem h0_6 : Mixed 9719 9739 := mixed_join (b:=9722) h0_3 h3_6
private theorem h6_7 : Mixed 9739 9740 := r9739
private theorem h7_8 : Mixed 9740 9743 := g9739
private theorem h8_9 : Mixed 9743 9744 := r9743
private theorem h7_9 : Mixed 9740 9744 := mixed_join (b:=9743) h7_8 h8_9
private theorem h6_9 : Mixed 9739 9744 := mixed_join (b:=9740) h6_7 h7_9
private theorem h9_10 : Mixed 9744 9749 := g9743
private theorem h10_11 : Mixed 9749 9750 := r9749
private theorem h11_12 : Mixed 9750 9767 := g9749
private theorem h10_12 : Mixed 9749 9767 := mixed_join (b:=9750) h10_11 h11_12
private theorem h9_12 : Mixed 9744 9767 := mixed_join (b:=9749) h9_10 h10_12
private theorem h6_12 : Mixed 9739 9767 := mixed_join (b:=9744) h6_9 h9_12
private theorem h0_12 : Mixed 9719 9767 := mixed_join (b:=9739) h0_6 h6_12
private theorem h12_13 : Mixed 9767 9768 := r9767
private theorem h13_14 : Mixed 9768 9769 := g9767
private theorem h14_15 : Mixed 9769 9770 := r9769
private theorem h13_15 : Mixed 9768 9770 := mixed_join (b:=9769) h13_14 h14_15
private theorem h12_15 : Mixed 9767 9770 := mixed_join (b:=9768) h12_13 h13_15
private theorem h15_16 : Mixed 9770 9781 := g9769
private theorem h16_17 : Mixed 9781 9782 := r9781
private theorem h17_18 : Mixed 9782 9787 := g9781
private theorem h16_18 : Mixed 9781 9787 := mixed_join (b:=9782) h16_17 h17_18
private theorem h15_18 : Mixed 9770 9787 := mixed_join (b:=9781) h15_16 h16_18
private theorem h12_18 : Mixed 9767 9787 := mixed_join (b:=9770) h12_15 h15_18
private theorem h18_19 : Mixed 9787 9788 := r9787
private theorem h19_20 : Mixed 9788 9791 := g9787
private theorem h20_21 : Mixed 9791 9792 := r9791
private theorem h19_21 : Mixed 9788 9792 := mixed_join (b:=9791) h19_20 h20_21
private theorem h18_21 : Mixed 9787 9792 := mixed_join (b:=9788) h18_19 h19_21
private theorem h21_22 : Mixed 9792 9803 := g9791
private theorem h22_23 : Mixed 9803 9804 := r9803
private theorem h23_24 : Mixed 9804 9811 := g9803
private theorem h22_24 : Mixed 9803 9811 := mixed_join (b:=9804) h22_23 h23_24
private theorem h21_24 : Mixed 9792 9811 := mixed_join (b:=9803) h21_22 h22_24
private theorem h18_24 : Mixed 9787 9811 := mixed_join (b:=9792) h18_21 h21_24
private theorem h12_24 : Mixed 9767 9811 := mixed_join (b:=9787) h12_18 h18_24
private theorem h0_24 : Mixed 9719 9811 := mixed_join (b:=9767) h0_12 h12_24
private theorem h24_25 : Mixed 9811 9812 := r9811
private theorem h25_26 : Mixed 9812 9817 := g9811
private theorem h26_27 : Mixed 9817 9818 := r9817
private theorem h25_27 : Mixed 9812 9818 := mixed_join (b:=9817) h25_26 h26_27
private theorem h24_27 : Mixed 9811 9818 := mixed_join (b:=9812) h24_25 h25_27
private theorem h27_28 : Mixed 9818 9829 := g9817
private theorem h28_29 : Mixed 9829 9830 := r9829
private theorem h29_30 : Mixed 9830 9833 := g9829
private theorem h28_30 : Mixed 9829 9833 := mixed_join (b:=9830) h28_29 h29_30
private theorem h27_30 : Mixed 9818 9833 := mixed_join (b:=9829) h27_28 h28_30
private theorem h24_30 : Mixed 9811 9833 := mixed_join (b:=9818) h24_27 h27_30
private theorem h30_31 : Mixed 9833 9834 := r9833
private theorem h31_32 : Mixed 9834 9839 := g9833
private theorem h32_33 : Mixed 9839 9840 := r9839
private theorem h31_33 : Mixed 9834 9840 := mixed_join (b:=9839) h31_32 h32_33
private theorem h30_33 : Mixed 9833 9840 := mixed_join (b:=9834) h30_31 h31_33
private theorem h33_34 : Mixed 9840 9851 := g9839
private theorem h34_35 : Mixed 9851 9852 := r9851
private theorem h35_36 : Mixed 9852 9857 := g9851
private theorem h34_36 : Mixed 9851 9857 := mixed_join (b:=9852) h34_35 h35_36
private theorem h33_36 : Mixed 9840 9857 := mixed_join (b:=9851) h33_34 h34_36
private theorem h30_36 : Mixed 9833 9857 := mixed_join (b:=9840) h30_33 h33_36
private theorem h24_36 : Mixed 9811 9857 := mixed_join (b:=9833) h24_30 h30_36
private theorem h36_37 : Mixed 9857 9858 := r9857
private theorem h37_38 : Mixed 9858 9859 := g9857
private theorem h38_39 : Mixed 9859 9860 := r9859
private theorem h37_39 : Mixed 9858 9860 := mixed_join (b:=9859) h37_38 h38_39
private theorem h36_39 : Mixed 9857 9860 := mixed_join (b:=9858) h36_37 h37_39
private theorem h39_40 : Mixed 9860 9871 := g9859
private theorem h40_41 : Mixed 9871 9872 := r9871
private theorem h41_42 : Mixed 9872 9883 := g9871
private theorem h40_42 : Mixed 9871 9883 := mixed_join (b:=9872) h40_41 h41_42
private theorem h39_42 : Mixed 9860 9883 := mixed_join (b:=9871) h39_40 h40_42
private theorem h36_42 : Mixed 9857 9883 := mixed_join (b:=9860) h36_39 h39_42
private theorem h42_43 : Mixed 9883 9884 := r9883
private theorem h43_44 : Mixed 9884 9887 := g9883
private theorem h44_45 : Mixed 9887 9888 := r9887
private theorem h43_45 : Mixed 9884 9888 := mixed_join (b:=9887) h43_44 h44_45
private theorem h42_45 : Mixed 9883 9888 := mixed_join (b:=9884) h42_43 h43_45
private theorem h45_46 : Mixed 9888 9901 := g9887
private theorem h46_47 : Mixed 9901 9902 := r9901
private theorem h47_48 : Mixed 9902 9907 := g9901
private theorem h46_48 : Mixed 9901 9907 := mixed_join (b:=9902) h46_47 h47_48
private theorem h45_48 : Mixed 9888 9907 := mixed_join (b:=9901) h45_46 h46_48
private theorem h42_48 : Mixed 9883 9907 := mixed_join (b:=9888) h42_45 h45_48
private theorem h36_48 : Mixed 9857 9907 := mixed_join (b:=9883) h36_42 h42_48
private theorem h24_48 : Mixed 9811 9907 := mixed_join (b:=9857) h24_36 h36_48
private theorem h0_48 : Mixed 9719 9907 := mixed_join (b:=9811) h0_24 h24_48
private theorem h48_49 : Mixed 9907 9908 := r9907
private theorem h49_50 : Mixed 9908 9923 := g9907
private theorem h50_51 : Mixed 9923 9924 := r9923
private theorem h49_51 : Mixed 9908 9924 := mixed_join (b:=9923) h49_50 h50_51
private theorem h48_51 : Mixed 9907 9924 := mixed_join (b:=9908) h48_49 h49_51
private theorem h51_52 : Mixed 9924 9929 := g9923
private theorem h52_53 : Mixed 9929 9930 := r9929
private theorem h53_54 : Mixed 9930 9931 := g9929
private theorem h52_54 : Mixed 9929 9931 := mixed_join (b:=9930) h52_53 h53_54
private theorem h51_54 : Mixed 9924 9931 := mixed_join (b:=9929) h51_52 h52_54
private theorem h48_54 : Mixed 9907 9931 := mixed_join (b:=9924) h48_51 h51_54
private theorem h54_55 : Mixed 9931 9932 := r9931
private theorem h55_56 : Mixed 9932 9941 := g9931
private theorem h56_57 : Mixed 9941 9942 := r9941
private theorem h55_57 : Mixed 9932 9942 := mixed_join (b:=9941) h55_56 h56_57
private theorem h54_57 : Mixed 9931 9942 := mixed_join (b:=9932) h54_55 h55_57
private theorem h57_58 : Mixed 9942 9949 := g9941
private theorem h58_59 : Mixed 9949 9950 := r9949
private theorem h59_60 : Mixed 9950 9967 := g9949
private theorem h58_60 : Mixed 9949 9967 := mixed_join (b:=9950) h58_59 h59_60
private theorem h57_60 : Mixed 9942 9967 := mixed_join (b:=9949) h57_58 h58_60
private theorem h54_60 : Mixed 9931 9967 := mixed_join (b:=9942) h54_57 h57_60
private theorem h48_60 : Mixed 9907 9967 := mixed_join (b:=9931) h48_54 h54_60
private theorem h60_61 : Mixed 9967 9968 := r9967
private theorem h61_62 : Mixed 9968 9973 := g9967
private theorem h62_63 : Mixed 9973 9974 := r9973
private theorem h61_63 : Mixed 9968 9974 := mixed_join (b:=9973) h61_62 h62_63
private theorem h60_63 : Mixed 9967 9974 := mixed_join (b:=9968) h60_61 h61_63
private theorem h63_64 : Mixed 9974 10007 := g9973
private theorem h64_65 : Mixed 10007 10008 := r10007
private theorem h65_66 : Mixed 10008 10009 := g10007
private theorem h64_66 : Mixed 10007 10009 := mixed_join (b:=10008) h64_65 h65_66
private theorem h63_66 : Mixed 9974 10009 := mixed_join (b:=10007) h63_64 h64_66
private theorem h60_66 : Mixed 9967 10009 := mixed_join (b:=9974) h60_63 h63_66
private theorem h66_67 : Mixed 10009 10010 := r10009
private theorem h67_68 : Mixed 10010 10037 := g10009
private theorem h68_69 : Mixed 10037 10038 := r10037
private theorem h67_69 : Mixed 10010 10038 := mixed_join (b:=10037) h67_68 h68_69
private theorem h66_69 : Mixed 10009 10038 := mixed_join (b:=10010) h66_67 h67_69
private theorem h69_70 : Mixed 10038 10039 := g10037
private theorem h70_71 : Mixed 10039 10040 := r10039
private theorem h71_72 : Mixed 10040 10061 := g10039
private theorem h70_72 : Mixed 10039 10061 := mixed_join (b:=10040) h70_71 h71_72
private theorem h69_72 : Mixed 10038 10061 := mixed_join (b:=10039) h69_70 h70_72
private theorem h66_72 : Mixed 10009 10061 := mixed_join (b:=10038) h66_69 h69_72
private theorem h60_72 : Mixed 9967 10061 := mixed_join (b:=10009) h60_66 h66_72
private theorem h48_72 : Mixed 9907 10061 := mixed_join (b:=9967) h48_60 h60_72
private theorem h72_73 : Mixed 10061 10062 := r10061
private theorem h73_74 : Mixed 10062 10067 := g10061
private theorem h74_75 : Mixed 10067 10068 := r10067
private theorem h73_75 : Mixed 10062 10068 := mixed_join (b:=10067) h73_74 h74_75
private theorem h72_75 : Mixed 10061 10068 := mixed_join (b:=10062) h72_73 h73_75
private theorem h75_76 : Mixed 10068 10069 := g10067
private theorem h76_77 : Mixed 10069 10070 := r10069
private theorem h77_78 : Mixed 10070 10079 := g10069
private theorem h76_78 : Mixed 10069 10079 := mixed_join (b:=10070) h76_77 h77_78
private theorem h75_78 : Mixed 10068 10079 := mixed_join (b:=10069) h75_76 h76_78
private theorem h72_78 : Mixed 10061 10079 := mixed_join (b:=10068) h72_75 h75_78
private theorem h78_79 : Mixed 10079 10080 := r10079
private theorem h79_80 : Mixed 10080 10091 := g10079
private theorem h80_81 : Mixed 10091 10092 := r10091
private theorem h79_81 : Mixed 10080 10092 := mixed_join (b:=10091) h79_80 h80_81
private theorem h78_81 : Mixed 10079 10092 := mixed_join (b:=10080) h78_79 h79_81
private theorem h81_82 : Mixed 10092 10093 := g10091
private theorem h82_83 : Mixed 10093 10094 := r10093
private theorem h83_84 : Mixed 10094 10099 := g10093
private theorem h82_84 : Mixed 10093 10099 := mixed_join (b:=10094) h82_83 h83_84
private theorem h81_84 : Mixed 10092 10099 := mixed_join (b:=10093) h81_82 h82_84
private theorem h78_84 : Mixed 10079 10099 := mixed_join (b:=10092) h78_81 h81_84
private theorem h72_84 : Mixed 10061 10099 := mixed_join (b:=10079) h72_78 h78_84
private theorem h84_85 : Mixed 10099 10100 := r10099
private theorem h85_86 : Mixed 10100 10103 := g10099
private theorem h86_87 : Mixed 10103 10104 := r10103
private theorem h85_87 : Mixed 10100 10104 := mixed_join (b:=10103) h85_86 h86_87
private theorem h84_87 : Mixed 10099 10104 := mixed_join (b:=10100) h84_85 h85_87
private theorem h87_88 : Mixed 10104 10111 := g10103
private theorem h88_89 : Mixed 10111 10112 := r10111
private theorem h89_90 : Mixed 10112 10133 := g10111
private theorem h88_90 : Mixed 10111 10133 := mixed_join (b:=10112) h88_89 h89_90
private theorem h87_90 : Mixed 10104 10133 := mixed_join (b:=10111) h87_88 h88_90
private theorem h84_90 : Mixed 10099 10133 := mixed_join (b:=10104) h84_87 h87_90
private theorem h90_91 : Mixed 10133 10134 := r10133
private theorem h91_92 : Mixed 10134 10139 := g10133
private theorem h92_93 : Mixed 10139 10140 := r10139
private theorem h91_93 : Mixed 10134 10140 := mixed_join (b:=10139) h91_92 h92_93
private theorem h90_93 : Mixed 10133 10140 := mixed_join (b:=10134) h90_91 h91_93
private theorem h93_94 : Mixed 10140 10141 := g10139
private theorem h94_95 : Mixed 10141 10142 := r10141
private theorem h95_96 : Mixed 10142 10151 := g10141
private theorem h94_96 : Mixed 10141 10151 := mixed_join (b:=10142) h94_95 h95_96
private theorem h93_96 : Mixed 10140 10151 := mixed_join (b:=10141) h93_94 h94_96
private theorem h90_96 : Mixed 10133 10151 := mixed_join (b:=10140) h90_93 h93_96
private theorem h84_96 : Mixed 10099 10151 := mixed_join (b:=10133) h84_90 h90_96
private theorem h72_96 : Mixed 10061 10151 := mixed_join (b:=10099) h72_84 h84_96
private theorem h48_96 : Mixed 9907 10151 := mixed_join (b:=10061) h48_72 h72_96
private theorem h0_96 : Mixed 9719 10151 := mixed_join (b:=9907) h0_48 h48_96
public theorem rows : Mixed 9719 10151 := h0_96
end ButheNumeric.Rect.RectGroup026
