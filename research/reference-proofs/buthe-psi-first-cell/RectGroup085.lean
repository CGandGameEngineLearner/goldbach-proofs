module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup085
private theorem s37831x0_1 : Sum (candidate 37831) 1 192 (-1466) := checked (by decide +kernel)
private theorem s37831x1_2 : Sum (candidate 37831) 193 21 191 := checked (by decide +kernel)
private theorem s37831x0_2 : Sum (candidate 37831) 1 213 (-1275) := join (a:=1) (n:=192) (m:=21) (z:=(-1466)) (w:=191) s37831x0_1 s37831x1_2
private theorem p37831x0_1 : Sum (page 37831) 0 32 24305 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37831x1_2 : Sum (page 37831) 32 32 (-19562) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37831x0_2 : Sum (page 37831) 0 64 4743 := join (a:=0) (n:=32) (m:=32) (z:=24305) (w:=(-19562)) p37831x0_1 p37831x1_2
private theorem p37831x2_3 : Sum (page 37831) 64 32 (-24993) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37831x3_4 : Sum (page 37831) 96 25 27703 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37831x2_4 : Sum (page 37831) 64 57 2710 := join (a:=64) (n:=32) (m:=25) (z:=(-24993)) (w:=27703) p37831x2_3 p37831x3_4
private theorem p37831x0_4 : Sum (page 37831) 0 121 7453 := join (a:=0) (n:=64) (m:=57) (z:=4743) (w:=2710) p37831x0_2 p37831x2_4
private theorem r37831 : Mixed 37831 37832 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1275)) (t:=7453) (by decide +kernel) s37831x0_2 p37831x0_4 (by decide +kernel))
private theorem g37831 : Mixed 37832 37847 := from_sparse (skip_interval (n:=15) (w:=0x81204068089e10018093a04028080608) (by decide +kernel))
private theorem s37847x0_1 : Sum (candidate 37847) 1 192 (-1387) := checked (by decide +kernel)
private theorem s37847x1_2 : Sum (candidate 37847) 193 21 140 := checked (by decide +kernel)
private theorem s37847x0_2 : Sum (candidate 37847) 1 213 (-1247) := join (a:=1) (n:=192) (m:=21) (z:=(-1387)) (w:=140) s37847x0_1 s37847x1_2
private theorem p37847x0_1 : Sum (page 37847) 0 32 24344 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37847x1_2 : Sum (page 37847) 32 32 (-19586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37847x0_2 : Sum (page 37847) 0 64 4758 := join (a:=0) (n:=32) (m:=32) (z:=24344) (w:=(-19586)) p37847x0_1 p37847x1_2
private theorem p37847x2_3 : Sum (page 37847) 64 32 (-24993) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37847x3_4 : Sum (page 37847) 96 25 27660 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37847x2_4 : Sum (page 37847) 64 57 2667 := join (a:=64) (n:=32) (m:=25) (z:=(-24993)) (w:=27660) p37847x2_3 p37847x3_4
private theorem p37847x0_4 : Sum (page 37847) 0 121 7425 := join (a:=0) (n:=64) (m:=57) (z:=4758) (w:=2667) p37847x0_2 p37847x2_4
private theorem r37847 : Mixed 37847 37848 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1247)) (t:=7425) (by decide +kernel) s37847x0_2 p37847x0_4 (by decide +kernel))
private theorem g37847 : Mixed 37848 37853 := from_sparse (skip_interval (n:=5) (w:=0x4018080e08) (by decide +kernel))
private theorem s37853x0_1 : Sum (candidate 37853) 1 192 (-1341) := checked (by decide +kernel)
private theorem s37853x1_2 : Sum (candidate 37853) 193 21 141 := checked (by decide +kernel)
private theorem s37853x0_2 : Sum (candidate 37853) 1 213 (-1200) := join (a:=1) (n:=192) (m:=21) (z:=(-1341)) (w:=141) s37853x0_1 s37853x1_2
private theorem p37853x0_1 : Sum (page 37853) 0 32 24355 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37853x1_2 : Sum (page 37853) 32 32 (-19627) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37853x0_2 : Sum (page 37853) 0 64 4728 := join (a:=0) (n:=32) (m:=32) (z:=24355) (w:=(-19627)) p37853x0_1 p37853x1_2
private theorem p37853x2_3 : Sum (page 37853) 64 32 (-25000) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37853x3_4 : Sum (page 37853) 96 25 27650 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37853x2_4 : Sum (page 37853) 64 57 2650 := join (a:=64) (n:=32) (m:=25) (z:=(-25000)) (w:=27650) p37853x2_3 p37853x3_4
private theorem p37853x0_4 : Sum (page 37853) 0 121 7378 := join (a:=0) (n:=64) (m:=57) (z:=4728) (w:=2650) p37853x0_2 p37853x2_4
private theorem r37853 : Mixed 37853 37854 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1200)) (t:=7378) (by decide +kernel) s37853x0_2 p37853x0_4 (by decide +kernel))
private theorem g37853 : Mixed 37854 37861 := from_sparse (skip_interval (n:=7) (w:=0x110602018800a02) (by decide +kernel))
private theorem s37861x0_1 : Sum (candidate 37861) 1 192 (-1284) := checked (by decide +kernel)
private theorem s37861x1_2 : Sum (candidate 37861) 193 21 131 := checked (by decide +kernel)
private theorem s37861x0_2 : Sum (candidate 37861) 1 213 (-1153) := join (a:=1) (n:=192) (m:=21) (z:=(-1284)) (w:=131) s37861x0_1 s37861x1_2
private theorem p37861x0_1 : Sum (page 37861) 0 32 24282 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37861x1_2 : Sum (page 37861) 32 32 (-19587) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37861x0_2 : Sum (page 37861) 0 64 4695 := join (a:=0) (n:=32) (m:=32) (z:=24282) (w:=(-19587)) p37861x0_1 p37861x1_2
private theorem p37861x2_3 : Sum (page 37861) 64 32 (-25017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37861x3_4 : Sum (page 37861) 96 25 27653 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37861x2_4 : Sum (page 37861) 64 57 2636 := join (a:=64) (n:=32) (m:=25) (z:=(-25017)) (w:=27653) p37861x2_3 p37861x3_4
private theorem p37861x0_4 : Sum (page 37861) 0 121 7331 := join (a:=0) (n:=64) (m:=57) (z:=4695) (w:=2636) p37861x0_2 p37861x2_4
private theorem r37861 : Mixed 37861 37862 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1153)) (t:=7331) (by decide +kernel) s37861x0_2 p37861x0_4 (by decide +kernel))
private theorem g37861 : Mixed 37862 37871 := from_sparse (skip_interval (n:=9) (w:=0x2018102602028201202) (by decide +kernel))
private theorem s37871x0_1 : Sum (candidate 37871) 1 192 (-1351) := checked (by decide +kernel)
private theorem s37871x1_2 : Sum (candidate 37871) 193 21 153 := checked (by decide +kernel)
private theorem s37871x0_2 : Sum (candidate 37871) 1 213 (-1198) := join (a:=1) (n:=192) (m:=21) (z:=(-1351)) (w:=153) s37871x0_1 s37871x1_2
private theorem p37871x0_1 : Sum (page 37871) 0 32 24347 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37871x1_2 : Sum (page 37871) 32 32 (-19665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37871x0_2 : Sum (page 37871) 0 64 4682 := join (a:=0) (n:=32) (m:=32) (z:=24347) (w:=(-19665)) p37871x0_1 p37871x1_2
private theorem p37871x2_3 : Sum (page 37871) 64 32 (-24982) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37871x3_4 : Sum (page 37871) 96 25 27676 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37871x2_4 : Sum (page 37871) 64 57 2694 := join (a:=64) (n:=32) (m:=25) (z:=(-24982)) (w:=27676) p37871x2_3 p37871x3_4
private theorem p37871x0_4 : Sum (page 37871) 0 121 7376 := join (a:=0) (n:=64) (m:=57) (z:=4682) (w:=2694) p37871x0_2 p37871x2_4
private theorem r37871 : Mixed 37871 37872 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1198)) (t:=7376) (by decide +kernel) s37871x0_2 p37871x0_4 (by decide +kernel))
private theorem g37871 : Mixed 37872 37879 := from_sparse (skip_interval (n:=7) (w:=0x8620401808f210) (by decide +kernel))
private theorem s37879x0_1 : Sum (candidate 37879) 1 192 (-1283) := checked (by decide +kernel)
private theorem s37879x1_2 : Sum (candidate 37879) 193 21 146 := checked (by decide +kernel)
private theorem s37879x0_2 : Sum (candidate 37879) 1 213 (-1137) := join (a:=1) (n:=192) (m:=21) (z:=(-1283)) (w:=146) s37879x0_1 s37879x1_2
private theorem p37879x0_1 : Sum (page 37879) 0 32 24312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37879x1_2 : Sum (page 37879) 32 32 (-19651) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37879x0_2 : Sum (page 37879) 0 64 4661 := join (a:=0) (n:=32) (m:=32) (z:=24312) (w:=(-19651)) p37879x0_1 p37879x1_2
private theorem p37879x2_3 : Sum (page 37879) 64 32 (-24957) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37879x3_4 : Sum (page 37879) 96 25 27611 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37879x2_4 : Sum (page 37879) 64 57 2654 := join (a:=64) (n:=32) (m:=25) (z:=(-24957)) (w:=27611) p37879x2_3 p37879x3_4
private theorem p37879x0_4 : Sum (page 37879) 0 121 7315 := join (a:=0) (n:=64) (m:=57) (z:=4661) (w:=2654) p37879x0_2 p37879x2_4
private theorem r37879 : Mixed 37879 37880 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1137)) (t:=7315) (by decide +kernel) s37879x0_2 p37879x0_4 (by decide +kernel))
private theorem g37879 : Mixed 37880 37889 := from_sparse (skip_interval (n:=9) (w:=0x25018080a04158083608) (by decide +kernel))
private theorem s37889x0_1 : Sum (candidate 37889) 1 192 (-1295) := checked (by decide +kernel)
private theorem s37889x1_2 : Sum (candidate 37889) 193 21 154 := checked (by decide +kernel)
private theorem s37889x0_2 : Sum (candidate 37889) 1 213 (-1141) := join (a:=1) (n:=192) (m:=21) (z:=(-1295)) (w:=154) s37889x0_1 s37889x1_2
private theorem p37889x0_1 : Sum (page 37889) 0 32 24295 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37889x1_2 : Sum (page 37889) 32 32 (-19605) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37889x0_2 : Sum (page 37889) 0 64 4690 := join (a:=0) (n:=32) (m:=32) (z:=24295) (w:=(-19605)) p37889x0_1 p37889x1_2
private theorem p37889x2_3 : Sum (page 37889) 64 32 (-25008) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37889x3_4 : Sum (page 37889) 96 25 27637 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37889x2_4 : Sum (page 37889) 64 57 2629 := join (a:=64) (n:=32) (m:=25) (z:=(-25008)) (w:=27637) p37889x2_3 p37889x3_4
private theorem p37889x0_4 : Sum (page 37889) 0 121 7319 := join (a:=0) (n:=64) (m:=57) (z:=4690) (w:=2629) p37889x0_2 p37889x2_4
private theorem r37889 : Mixed 37889 37890 := rect_one (certify (K:=213) (blocks:=121) (s:=(-1141)) (t:=7319) (by decide +kernel) s37889x0_2 p37889x0_4 (by decide +kernel))
private theorem g37889 : Mixed 37890 37897 := from_sparse (skip_interval (n:=7) (w:=0x200a02018100e02) (by decide +kernel))
private theorem s37897x0_1 : Sum (candidate 37897) 1 192 (-1283) := checked (by decide +kernel)
private theorem s37897x1_2 : Sum (candidate 37897) 193 20 151 := checked (by decide +kernel)
private theorem s37897x0_2 : Sum (candidate 37897) 1 212 (-1132) := join (a:=1) (n:=192) (m:=20) (z:=(-1283)) (w:=151) s37897x0_1 s37897x1_2
private theorem p37897x0_1 : Sum (page 37897) 0 32 24259 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37897x1_2 : Sum (page 37897) 32 32 (-19600) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37897x0_2 : Sum (page 37897) 0 64 4659 := join (a:=0) (n:=32) (m:=32) (z:=24259) (w:=(-19600)) p37897x0_1 p37897x1_2
private theorem p37897x2_3 : Sum (page 37897) 64 32 (-24995) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37897x3_4 : Sum (page 37897) 96 25 27617 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37897x2_4 : Sum (page 37897) 64 57 2622 := join (a:=64) (n:=32) (m:=25) (z:=(-24995)) (w:=27617) p37897x2_3 p37897x3_4
private theorem p37897x0_4 : Sum (page 37897) 0 121 7281 := join (a:=0) (n:=64) (m:=57) (z:=4659) (w:=2622) p37897x0_2 p37897x2_4
private theorem r37897 : Mixed 37897 37898 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1132)) (t:=7281) (by decide +kernel) s37897x0_2 p37897x0_4 (by decide +kernel))
private theorem g37897 : Mixed 37898 37907 := from_sparse (skip_interval (n:=9) (w:=0x2018403a024b8101202) (by decide +kernel))
private theorem s37907x0_1 : Sum (candidate 37907) 1 192 (-1335) := checked (by decide +kernel)
private theorem s37907x1_2 : Sum (candidate 37907) 193 20 120 := checked (by decide +kernel)
private theorem s37907x0_2 : Sum (candidate 37907) 1 212 (-1215) := join (a:=1) (n:=192) (m:=20) (z:=(-1335)) (w:=120) s37907x0_1 s37907x1_2
private theorem p37907x0_1 : Sum (page 37907) 0 32 24325 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37907x1_2 : Sum (page 37907) 32 32 (-19586) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37907x0_2 : Sum (page 37907) 0 64 4739 := join (a:=0) (n:=32) (m:=32) (z:=24325) (w:=(-19586)) p37907x0_1 p37907x1_2
private theorem p37907x2_3 : Sum (page 37907) 64 32 (-24955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37907x3_4 : Sum (page 37907) 96 25 27580 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37907x2_4 : Sum (page 37907) 64 57 2625 := join (a:=64) (n:=32) (m:=25) (z:=(-24955)) (w:=27580) p37907x2_3 p37907x3_4
private theorem p37907x0_4 : Sum (page 37907) 0 121 7364 := join (a:=0) (n:=64) (m:=57) (z:=4739) (w:=2625) p37907x0_2 p37907x2_4
private theorem r37907 : Mixed 37907 37908 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1215)) (t:=7364) (by decide +kernel) s37907x0_2 p37907x0_4 (by decide +kernel))
private theorem g37907 : Mixed 37908 37951 := from_sparse (skip_interval (n:=43) (w:=0x91204018080a080980806040580876100d8080e04298080608088083204018081a20038081204028083e08018094e04) (by decide +kernel))
private theorem s37951x0_1 : Sum (candidate 37951) 1 192 (-1232) := checked (by decide +kernel)
private theorem s37951x1_2 : Sum (candidate 37951) 193 20 141 := checked (by decide +kernel)
private theorem s37951x0_2 : Sum (candidate 37951) 1 212 (-1091) := join (a:=1) (n:=192) (m:=20) (z:=(-1232)) (w:=141) s37951x0_1 s37951x1_2
private theorem p37951x0_1 : Sum (page 37951) 0 32 24281 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37951x1_2 : Sum (page 37951) 32 32 (-19617) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37951x0_2 : Sum (page 37951) 0 64 4664 := join (a:=0) (n:=32) (m:=32) (z:=24281) (w:=(-19617)) p37951x0_1 p37951x1_2
private theorem p37951x2_3 : Sum (page 37951) 64 32 (-24996) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37951x3_4 : Sum (page 37951) 96 25 27572 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37951x2_4 : Sum (page 37951) 64 57 2576 := join (a:=64) (n:=32) (m:=25) (z:=(-24996)) (w:=27572) p37951x2_3 p37951x3_4
private theorem p37951x0_4 : Sum (page 37951) 0 121 7240 := join (a:=0) (n:=64) (m:=57) (z:=4664) (w:=2576) p37951x0_2 p37951x2_4
private theorem r37951 : Mixed 37951 37952 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1091)) (t:=7240) (by decide +kernel) s37951x0_2 p37951x0_4 (by decide +kernel))
private theorem g37951 : Mixed 37952 37957 := from_sparse (skip_interval (n:=5) (w:=0x4028081240) (by decide +kernel))
private theorem s37957x0_1 : Sum (candidate 37957) 1 192 (-1228) := checked (by decide +kernel)
private theorem s37957x1_2 : Sum (candidate 37957) 193 20 107 := checked (by decide +kernel)
private theorem s37957x0_2 : Sum (candidate 37957) 1 212 (-1121) := join (a:=1) (n:=192) (m:=20) (z:=(-1228)) (w:=107) s37957x0_1 s37957x1_2
private theorem p37957x0_1 : Sum (page 37957) 0 32 24248 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37957x1_2 : Sum (page 37957) 32 32 (-19541) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37957x0_2 : Sum (page 37957) 0 64 4707 := join (a:=0) (n:=32) (m:=32) (z:=24248) (w:=(-19541)) p37957x0_1 p37957x1_2
private theorem p37957x2_3 : Sum (page 37957) 64 32 (-25006) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37957x3_4 : Sum (page 37957) 96 25 27569 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37957x2_4 : Sum (page 37957) 64 57 2563 := join (a:=64) (n:=32) (m:=25) (z:=(-25006)) (w:=27569) p37957x2_3 p37957x3_4
private theorem p37957x0_4 : Sum (page 37957) 0 121 7270 := join (a:=0) (n:=64) (m:=57) (z:=4707) (w:=2563) p37957x0_2 p37957x2_4
private theorem r37957 : Mixed 37957 37958 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1121)) (t:=7270) (by decide +kernel) s37957x0_2 p37957x0_4 (by decide +kernel))
private theorem g37957 : Mixed 37958 37963 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s37963x0_1 : Sum (candidate 37963) 1 192 (-1274) := checked (by decide +kernel)
private theorem s37963x1_2 : Sum (candidate 37963) 193 20 132 := checked (by decide +kernel)
private theorem s37963x0_2 : Sum (candidate 37963) 1 212 (-1142) := join (a:=1) (n:=192) (m:=20) (z:=(-1274)) (w:=132) s37963x0_1 s37963x1_2
private theorem p37963x0_1 : Sum (page 37963) 0 32 24233 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37963x1_2 : Sum (page 37963) 32 32 (-19542) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37963x0_2 : Sum (page 37963) 0 64 4691 := join (a:=0) (n:=32) (m:=32) (z:=24233) (w:=(-19542)) p37963x0_1 p37963x1_2
private theorem p37963x2_3 : Sum (page 37963) 64 32 (-24966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37963x3_4 : Sum (page 37963) 96 25 27566 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37963x2_4 : Sum (page 37963) 64 57 2600 := join (a:=64) (n:=32) (m:=25) (z:=(-24966)) (w:=27566) p37963x2_3 p37963x3_4
private theorem p37963x0_4 : Sum (page 37963) 0 121 7291 := join (a:=0) (n:=64) (m:=57) (z:=4691) (w:=2600) p37963x0_2 p37963x2_4
private theorem r37963 : Mixed 37963 37964 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1142)) (t:=7291) (by decide +kernel) s37963x0_2 p37963x0_4 (by decide +kernel))
private theorem g37963 : Mixed 37964 37967 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s37967x0_1 : Sum (candidate 37967) 1 192 (-1359) := checked (by decide +kernel)
private theorem s37967x1_2 : Sum (candidate 37967) 193 20 121 := checked (by decide +kernel)
private theorem s37967x0_2 : Sum (candidate 37967) 1 212 (-1238) := join (a:=1) (n:=192) (m:=20) (z:=(-1359)) (w:=121) s37967x0_1 s37967x1_2
private theorem p37967x0_1 : Sum (page 37967) 0 32 24247 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37967x1_2 : Sum (page 37967) 32 32 (-19518) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37967x0_2 : Sum (page 37967) 0 64 4729 := join (a:=0) (n:=32) (m:=32) (z:=24247) (w:=(-19518)) p37967x0_1 p37967x1_2
private theorem p37967x2_3 : Sum (page 37967) 64 32 (-24918) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37967x3_4 : Sum (page 37967) 96 25 27576 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37967x2_4 : Sum (page 37967) 64 57 2658 := join (a:=64) (n:=32) (m:=25) (z:=(-24918)) (w:=27576) p37967x2_3 p37967x3_4
private theorem p37967x0_4 : Sum (page 37967) 0 121 7387 := join (a:=0) (n:=64) (m:=57) (z:=4729) (w:=2658) p37967x0_2 p37967x2_4
private theorem r37967 : Mixed 37967 37968 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1238)) (t:=7387) (by decide +kernel) s37967x0_2 p37967x0_4 (by decide +kernel))
private theorem g37967 : Mixed 37968 37987 := from_sparse (skip_interval (n:=19) (w:=0x80a200180826045180806080c8081a04048085610) (by decide +kernel))
private theorem s37987x0_1 : Sum (candidate 37987) 1 192 (-1388) := checked (by decide +kernel)
private theorem s37987x1_2 : Sum (candidate 37987) 193 20 158 := checked (by decide +kernel)
private theorem s37987x0_2 : Sum (candidate 37987) 1 212 (-1230) := join (a:=1) (n:=192) (m:=20) (z:=(-1388)) (w:=158) s37987x0_1 s37987x1_2
private theorem p37987x0_1 : Sum (page 37987) 0 32 24237 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37987x1_2 : Sum (page 37987) 32 32 (-19545) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37987x0_2 : Sum (page 37987) 0 64 4692 := join (a:=0) (n:=32) (m:=32) (z:=24237) (w:=(-19545)) p37987x0_1 p37987x1_2
private theorem p37987x2_3 : Sum (page 37987) 64 32 (-24900) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37987x3_4 : Sum (page 37987) 96 25 27587 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37987x2_4 : Sum (page 37987) 64 57 2687 := join (a:=64) (n:=32) (m:=25) (z:=(-24900)) (w:=27587) p37987x2_3 p37987x3_4
private theorem p37987x0_4 : Sum (page 37987) 0 121 7379 := join (a:=0) (n:=64) (m:=57) (z:=4692) (w:=2687) p37987x0_2 p37987x2_4
private theorem r37987 : Mixed 37987 37988 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1230)) (t:=7379) (by decide +kernel) s37987x0_2 p37987x0_4 (by decide +kernel))
private theorem g37987 : Mixed 37988 37991 := from_sparse (skip_interval (n:=3) (w:=0x8a204) (by decide +kernel))
private theorem s37991x0_1 : Sum (candidate 37991) 1 192 (-1356) := checked (by decide +kernel)
private theorem s37991x1_2 : Sum (candidate 37991) 193 20 156 := checked (by decide +kernel)
private theorem s37991x0_2 : Sum (candidate 37991) 1 212 (-1200) := join (a:=1) (n:=192) (m:=20) (z:=(-1356)) (w:=156) s37991x0_1 s37991x1_2
private theorem p37991x0_1 : Sum (page 37991) 0 32 24210 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37991x1_2 : Sum (page 37991) 32 32 (-19541) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37991x0_2 : Sum (page 37991) 0 64 4669 := join (a:=0) (n:=32) (m:=32) (z:=24210) (w:=(-19541)) p37991x0_1 p37991x1_2
private theorem p37991x2_3 : Sum (page 37991) 64 32 (-24894) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37991x3_4 : Sum (page 37991) 96 25 27574 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37991x2_4 : Sum (page 37991) 64 57 2680 := join (a:=64) (n:=32) (m:=25) (z:=(-24894)) (w:=27574) p37991x2_3 p37991x3_4
private theorem p37991x0_4 : Sum (page 37991) 0 121 7349 := join (a:=0) (n:=64) (m:=57) (z:=4669) (w:=2680) p37991x0_2 p37991x2_4
private theorem r37991 : Mixed 37991 37992 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1200)) (t:=7349) (by decide +kernel) s37991x0_2 p37991x0_4 (by decide +kernel))
private theorem g37991 : Mixed 37992 37993 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s37993x0_1 : Sum (candidate 37993) 1 192 (-1368) := checked (by decide +kernel)
private theorem s37993x1_2 : Sum (candidate 37993) 193 20 164 := checked (by decide +kernel)
private theorem s37993x0_2 : Sum (candidate 37993) 1 212 (-1204) := join (a:=1) (n:=192) (m:=20) (z:=(-1368)) (w:=164) s37993x0_1 s37993x1_2
private theorem p37993x0_1 : Sum (page 37993) 0 32 24237 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37993x1_2 : Sum (page 37993) 32 32 (-19559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37993x0_2 : Sum (page 37993) 0 64 4678 := join (a:=0) (n:=32) (m:=32) (z:=24237) (w:=(-19559)) p37993x0_1 p37993x1_2
private theorem p37993x2_3 : Sum (page 37993) 64 32 (-24879) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37993x3_4 : Sum (page 37993) 96 25 27554 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37993x2_4 : Sum (page 37993) 64 57 2675 := join (a:=64) (n:=32) (m:=25) (z:=(-24879)) (w:=27554) p37993x2_3 p37993x3_4
private theorem p37993x0_4 : Sum (page 37993) 0 121 7353 := join (a:=0) (n:=64) (m:=57) (z:=4678) (w:=2675) p37993x0_2 p37993x2_4
private theorem r37993 : Mixed 37993 37994 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1204)) (t:=7353) (by decide +kernel) s37993x0_2 p37993x0_4 (by decide +kernel))
private theorem g37993 : Mixed 37994 37997 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s37997x0_1 : Sum (candidate 37997) 1 192 (-1370) := checked (by decide +kernel)
private theorem s37997x1_2 : Sum (candidate 37997) 193 20 184 := checked (by decide +kernel)
private theorem s37997x0_2 : Sum (candidate 37997) 1 212 (-1186) := join (a:=1) (n:=192) (m:=20) (z:=(-1370)) (w:=184) s37997x0_1 s37997x1_2
private theorem p37997x0_1 : Sum (page 37997) 0 32 24257 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37997x1_2 : Sum (page 37997) 32 32 (-19581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37997x0_2 : Sum (page 37997) 0 64 4676 := join (a:=0) (n:=32) (m:=32) (z:=24257) (w:=(-19581)) p37997x0_1 p37997x1_2
private theorem p37997x2_3 : Sum (page 37997) 64 32 (-24901) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37997x3_4 : Sum (page 37997) 96 25 27560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p37997x2_4 : Sum (page 37997) 64 57 2659 := join (a:=64) (n:=32) (m:=25) (z:=(-24901)) (w:=27560) p37997x2_3 p37997x3_4
private theorem p37997x0_4 : Sum (page 37997) 0 121 7335 := join (a:=0) (n:=64) (m:=57) (z:=4676) (w:=2659) p37997x0_2 p37997x2_4
private theorem r37997 : Mixed 37997 37998 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1186)) (t:=7335) (by decide +kernel) s37997x0_2 p37997x0_4 (by decide +kernel))
private theorem g37997 : Mixed 37998 38011 := from_sparse (skip_interval (n:=13) (w:=0x25f8201202028100e02018401a02) (by decide +kernel))
private theorem s38011x0_1 : Sum (candidate 38011) 1 192 (-1422) := checked (by decide +kernel)
private theorem s38011x1_2 : Sum (candidate 38011) 193 20 234 := checked (by decide +kernel)
private theorem s38011x0_2 : Sum (candidate 38011) 1 212 (-1188) := join (a:=1) (n:=192) (m:=20) (z:=(-1422)) (w:=234) s38011x0_1 s38011x1_2
private theorem p38011x0_1 : Sum (page 38011) 0 32 24228 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38011x1_2 : Sum (page 38011) 32 32 (-19546) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38011x0_2 : Sum (page 38011) 0 64 4682 := join (a:=0) (n:=32) (m:=32) (z:=24228) (w:=(-19546)) p38011x0_1 p38011x1_2
private theorem p38011x2_3 : Sum (page 38011) 64 32 (-24888) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38011x3_4 : Sum (page 38011) 96 25 27543 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38011x2_4 : Sum (page 38011) 64 57 2655 := join (a:=64) (n:=32) (m:=25) (z:=(-24888)) (w:=27543) p38011x2_3 p38011x3_4
private theorem p38011x0_4 : Sum (page 38011) 0 121 7337 := join (a:=0) (n:=64) (m:=57) (z:=4682) (w:=2655) p38011x0_2 p38011x2_4
private theorem r38011 : Mixed 38011 38012 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1188)) (t:=7337) (by decide +kernel) s38011x0_2 p38011x0_4 (by decide +kernel))
private theorem g38011 : Mixed 38012 38039 := from_sparse (skip_interval (n:=27) (w:=0x80604028089210018082204058081208178098204018080e80028080604) (by decide +kernel))
private theorem s38039x0_1 : Sum (candidate 38039) 1 192 (-1427) := checked (by decide +kernel)
private theorem s38039x1_2 : Sum (candidate 38039) 193 20 185 := checked (by decide +kernel)
private theorem s38039x0_2 : Sum (candidate 38039) 1 212 (-1242) := join (a:=1) (n:=192) (m:=20) (z:=(-1427)) (w:=185) s38039x0_1 s38039x1_2
private theorem p38039x0_1 : Sum (page 38039) 0 32 24236 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38039x1_2 : Sum (page 38039) 32 32 (-19523) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38039x0_2 : Sum (page 38039) 0 64 4713 := join (a:=0) (n:=32) (m:=32) (z:=24236) (w:=(-19523)) p38039x0_1 p38039x1_2
private theorem p38039x2_3 : Sum (page 38039) 64 32 (-24860) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38039x3_4 : Sum (page 38039) 96 25 27538 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38039x2_4 : Sum (page 38039) 64 57 2678 := join (a:=64) (n:=32) (m:=25) (z:=(-24860)) (w:=27538) p38039x2_3 p38039x3_4
private theorem p38039x0_4 : Sum (page 38039) 0 121 7391 := join (a:=0) (n:=64) (m:=57) (z:=4713) (w:=2678) p38039x0_2 p38039x2_4
private theorem r38039 : Mixed 38039 38040 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1242)) (t:=7391) (by decide +kernel) s38039x0_2 p38039x0_4 (by decide +kernel))
private theorem g38039 : Mixed 38040 38047 := from_sparse (skip_interval (n:=7) (w:=0x80a040d808da08) (by decide +kernel))
private theorem s38047x0_1 : Sum (candidate 38047) 1 192 (-1335) := checked (by decide +kernel)
private theorem s38047x1_2 : Sum (candidate 38047) 193 20 180 := checked (by decide +kernel)
private theorem s38047x0_2 : Sum (candidate 38047) 1 212 (-1155) := join (a:=1) (n:=192) (m:=20) (z:=(-1335)) (w:=180) s38047x0_1 s38047x1_2
private theorem p38047x0_1 : Sum (page 38047) 0 32 24195 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38047x1_2 : Sum (page 38047) 32 32 (-19489) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38047x0_2 : Sum (page 38047) 0 64 4706 := join (a:=0) (n:=32) (m:=32) (z:=24195) (w:=(-19489)) p38047x0_1 p38047x1_2
private theorem p38047x2_3 : Sum (page 38047) 64 32 (-24921) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38047x3_4 : Sum (page 38047) 96 25 27519 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38047x2_4 : Sum (page 38047) 64 57 2598 := join (a:=64) (n:=32) (m:=25) (z:=(-24921)) (w:=27519) p38047x2_3 p38047x3_4
private theorem p38047x0_4 : Sum (page 38047) 0 121 7304 := join (a:=0) (n:=64) (m:=57) (z:=4706) (w:=2598) p38047x0_2 p38047x2_4
private theorem r38047 : Mixed 38047 38048 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1155)) (t:=7304) (by decide +kernel) s38047x0_2 p38047x0_4 (by decide +kernel))
private theorem g38047 : Mixed 38048 38053 := from_sparse (skip_interval (n:=5) (w:=0x4068080620) (by decide +kernel))
private theorem s38053x0_1 : Sum (candidate 38053) 1 192 (-1331) := checked (by decide +kernel)
private theorem s38053x1_2 : Sum (candidate 38053) 193 20 186 := checked (by decide +kernel)
private theorem s38053x0_2 : Sum (candidate 38053) 1 212 (-1145) := join (a:=1) (n:=192) (m:=20) (z:=(-1331)) (w:=186) s38053x0_1 s38053x1_2
private theorem p38053x0_1 : Sum (page 38053) 0 32 24229 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38053x1_2 : Sum (page 38053) 32 32 (-19517) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38053x0_2 : Sum (page 38053) 0 64 4712 := join (a:=0) (n:=32) (m:=32) (z:=24229) (w:=(-19517)) p38053x0_1 p38053x1_2
private theorem p38053x2_3 : Sum (page 38053) 64 32 (-24926) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38053x3_4 : Sum (page 38053) 96 25 27508 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38053x2_4 : Sum (page 38053) 64 57 2582 := join (a:=64) (n:=32) (m:=25) (z:=(-24926)) (w:=27508) p38053x2_3 p38053x3_4
private theorem p38053x0_4 : Sum (page 38053) 0 121 7294 := join (a:=0) (n:=64) (m:=57) (z:=4712) (w:=2582) p38053x0_2 p38053x2_4
private theorem r38053 : Mixed 38053 38054 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1145)) (t:=7294) (by decide +kernel) s38053x0_2 p38053x0_4 (by decide +kernel))
private theorem g38053 : Mixed 38054 38069 := from_sparse (skip_interval (n:=15) (w:=0x100602028402202048100e02098200602) (by decide +kernel))
private theorem s38069x0_1 : Sum (candidate 38069) 1 192 (-1317) := checked (by decide +kernel)
private theorem s38069x1_2 : Sum (candidate 38069) 193 20 203 := checked (by decide +kernel)
private theorem s38069x0_2 : Sum (candidate 38069) 1 212 (-1114) := join (a:=1) (n:=192) (m:=20) (z:=(-1317)) (w:=203) s38069x0_1 s38069x1_2
private theorem p38069x0_1 : Sum (page 38069) 0 32 24185 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38069x1_2 : Sum (page 38069) 32 32 (-19543) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38069x0_2 : Sum (page 38069) 0 64 4642 := join (a:=0) (n:=32) (m:=32) (z:=24185) (w:=(-19543)) p38069x0_1 p38069x1_2
private theorem p38069x2_3 : Sum (page 38069) 64 32 (-24872) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38069x3_4 : Sum (page 38069) 96 25 27493 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38069x2_4 : Sum (page 38069) 64 57 2621 := join (a:=64) (n:=32) (m:=25) (z:=(-24872)) (w:=27493) p38069x2_3 p38069x3_4
private theorem p38069x0_4 : Sum (page 38069) 0 121 7263 := join (a:=0) (n:=64) (m:=57) (z:=4642) (w:=2621) p38069x0_2 p38069x2_4
private theorem r38069 : Mixed 38069 38070 := rect_one (certify (K:=212) (blocks:=121) (s:=(-1114)) (t:=7263) (by decide +kernel) s38069x0_2 p38069x0_4 (by decide +kernel))
private theorem g38069 : Mixed 38070 38083 := from_sparse (skip_interval (n:=13) (w:=0x2389001202068103202018201602) (by decide +kernel))
private theorem s38083x0_1 : Sum (candidate 38083) 1 192 (-1278) := checked (by decide +kernel)
private theorem s38083x1_2 : Sum (candidate 38083) 193 19 175 := checked (by decide +kernel)
private theorem s38083x0_2 : Sum (candidate 38083) 1 211 (-1103) := join (a:=1) (n:=192) (m:=19) (z:=(-1278)) (w:=175) s38083x0_1 s38083x1_2
private theorem p38083x0_1 : Sum (page 38083) 0 32 24200 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38083x1_2 : Sum (page 38083) 32 32 (-19478) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38083x0_2 : Sum (page 38083) 0 64 4722 := join (a:=0) (n:=32) (m:=32) (z:=24200) (w:=(-19478)) p38083x0_1 p38083x1_2
private theorem p38083x2_3 : Sum (page 38083) 64 32 (-24918) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38083x3_4 : Sum (page 38083) 96 25 27419 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38083x2_4 : Sum (page 38083) 64 57 2501 := join (a:=64) (n:=32) (m:=25) (z:=(-24918)) (w:=27419) p38083x2_3 p38083x3_4
private theorem p38083x0_4 : Sum (page 38083) 0 121 7223 := join (a:=0) (n:=64) (m:=57) (z:=4722) (w:=2501) p38083x0_2 p38083x2_4
private theorem r38083 : Mixed 38083 38084 := rect_one (certify (K:=211) (blocks:=121) (s:=(-1103)) (t:=7223) (by decide +kernel) s38083x0_2 p38083x0_4 (by decide +kernel))
private theorem g38083 : Mixed 38084 38113 := from_sparse (skip_interval (n:=29) (w:=0x200b80806041a8080a08018080e040f8083610028081604018085208038080604) (by decide +kernel))
private theorem s38113x0_1 : Sum (candidate 38113) 1 192 (-1438) := checked (by decide +kernel)
private theorem s38113x1_2 : Sum (candidate 38113) 193 19 121 := checked (by decide +kernel)
private theorem s38113x0_2 : Sum (candidate 38113) 1 211 (-1317) := join (a:=1) (n:=192) (m:=19) (z:=(-1438)) (w:=121) s38113x0_1 s38113x1_2
private theorem p38113x0_1 : Sum (page 38113) 0 32 24149 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38113x1_2 : Sum (page 38113) 32 32 (-19412) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38113x0_2 : Sum (page 38113) 0 64 4737 := join (a:=0) (n:=32) (m:=32) (z:=24149) (w:=(-19412)) p38113x0_1 p38113x1_2
private theorem p38113x2_3 : Sum (page 38113) 64 32 (-24778) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38113x3_4 : Sum (page 38113) 96 25 27478 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38113x2_4 : Sum (page 38113) 64 57 2700 := join (a:=64) (n:=32) (m:=25) (z:=(-24778)) (w:=27478) p38113x2_3 p38113x3_4
private theorem p38113x0_4 : Sum (page 38113) 0 121 7437 := join (a:=0) (n:=64) (m:=57) (z:=4737) (w:=2700) p38113x0_2 p38113x2_4
private theorem r38113 : Mixed 38113 38114 := rect_one (certify (K:=211) (blocks:=121) (s:=(-1317)) (t:=7437) (by decide +kernel) s38113x0_2 p38113x0_4 (by decide +kernel))
private theorem g38113 : Mixed 38114 38119 := from_sparse (skip_interval (n:=5) (w:=0x2178101202) (by decide +kernel))
private theorem s38119x0_1 : Sum (candidate 38119) 1 192 (-1408) := checked (by decide +kernel)
private theorem s38119x1_2 : Sum (candidate 38119) 193 19 141 := checked (by decide +kernel)
private theorem s38119x0_2 : Sum (candidate 38119) 1 211 (-1267) := join (a:=1) (n:=192) (m:=19) (z:=(-1408)) (w:=141) s38119x0_1 s38119x1_2
private theorem p38119x0_1 : Sum (page 38119) 0 32 24177 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38119x1_2 : Sum (page 38119) 32 32 (-19446) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38119x0_2 : Sum (page 38119) 0 64 4731 := join (a:=0) (n:=32) (m:=32) (z:=24177) (w:=(-19446)) p38119x0_1 p38119x1_2
private theorem p38119x2_3 : Sum (page 38119) 64 32 (-24810) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38119x3_4 : Sum (page 38119) 96 25 27466 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38119x2_4 : Sum (page 38119) 64 57 2656 := join (a:=64) (n:=32) (m:=25) (z:=(-24810)) (w:=27466) p38119x2_3 p38119x3_4
private theorem p38119x0_4 : Sum (page 38119) 0 121 7387 := join (a:=0) (n:=64) (m:=57) (z:=4731) (w:=2656) p38119x0_2 p38119x2_4
private theorem r38119 : Mixed 38119 38120 := rect_one (certify (K:=211) (blocks:=121) (s:=(-1267)) (t:=7387) (by decide +kernel) s38119x0_2 p38119x0_4 (by decide +kernel))
private theorem g38119 : Mixed 38120 38149 := from_sparse (skip_interval (n:=29) (w:=0x4128080695038085604018081608028081204088080e10018087a04218080608) (by decide +kernel))
private theorem s38149x0_1 : Sum (candidate 38149) 1 192 (-1308) := checked (by decide +kernel)
private theorem s38149x1_2 : Sum (candidate 38149) 193 21 198 := checked (by decide +kernel)
private theorem s38149x0_2 : Sum (candidate 38149) 1 213 (-1110) := join (a:=1) (n:=192) (m:=21) (z:=(-1308)) (w:=198) s38149x0_1 s38149x1_2
private theorem p38149x0_1 : Sum (page 38149) 0 32 24170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38149x1_2 : Sum (page 38149) 32 32 (-19514) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38149x0_2 : Sum (page 38149) 0 64 4656 := join (a:=0) (n:=32) (m:=32) (z:=24170) (w:=(-19514)) p38149x0_1 p38149x1_2
private theorem p38149x2_3 : Sum (page 38149) 64 32 (-24811) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38149x3_4 : Sum (page 38149) 96 24 29573 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38149x2_4 : Sum (page 38149) 64 56 4762 := join (a:=64) (n:=32) (m:=24) (z:=(-24811)) (w:=29573) p38149x2_3 p38149x3_4
private theorem p38149x0_4 : Sum (page 38149) 0 120 9418 := join (a:=0) (n:=64) (m:=56) (z:=4656) (w:=4762) p38149x0_2 p38149x2_4
private theorem r38149 : Mixed 38149 38150 := rect_one (certify (K:=213) (blocks:=120) (s:=(-1110)) (t:=9418) (by decide +kernel) s38149x0_2 p38149x0_4 (by decide +kernel))
private theorem g38149 : Mixed 38150 38153 := from_sparse (skip_interval (n:=3) (w:=0x213a02) (by decide +kernel))
private theorem s38153x0_1 : Sum (candidate 38153) 1 192 (-1337) := checked (by decide +kernel)
private theorem s38153x1_2 : Sum (candidate 38153) 193 21 226 := checked (by decide +kernel)
private theorem s38153x0_2 : Sum (candidate 38153) 1 213 (-1111) := join (a:=1) (n:=192) (m:=21) (z:=(-1337)) (w:=226) s38153x0_1 s38153x1_2
private theorem p38153x0_1 : Sum (page 38153) 0 32 24150 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38153x1_2 : Sum (page 38153) 32 32 (-19509) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38153x0_2 : Sum (page 38153) 0 64 4641 := join (a:=0) (n:=32) (m:=32) (z:=24150) (w:=(-19509)) p38153x0_1 p38153x1_2
private theorem p38153x2_3 : Sum (page 38153) 64 32 (-24795) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38153x3_4 : Sum (page 38153) 96 24 29573 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38153x2_4 : Sum (page 38153) 64 56 4778 := join (a:=64) (n:=32) (m:=24) (z:=(-24795)) (w:=29573) p38153x2_3 p38153x3_4
private theorem p38153x0_4 : Sum (page 38153) 0 120 9419 := join (a:=0) (n:=64) (m:=56) (z:=4641) (w:=4778) p38153x0_2 p38153x2_4
private theorem r38153 : Mixed 38153 38154 := rect_one (certify (K:=213) (blocks:=120) (s:=(-1111)) (t:=9419) (by decide +kernel) s38153x0_2 p38153x0_4 (by decide +kernel))
private theorem g38153 : Mixed 38154 38167 := from_sparse (skip_interval (n:=13) (w:=0x20281006020f8401602018100a02) (by decide +kernel))
private theorem s38167x0_1 : Sum (candidate 38167) 1 192 (-1279) := checked (by decide +kernel)
private theorem s38167x1_2 : Sum (candidate 38167) 193 21 237 := checked (by decide +kernel)
private theorem s38167x0_2 : Sum (candidate 38167) 1 213 (-1042) := join (a:=1) (n:=192) (m:=21) (z:=(-1279)) (w:=237) s38167x0_1 s38167x1_2
private theorem p38167x0_1 : Sum (page 38167) 0 32 24117 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38167x1_2 : Sum (page 38167) 32 32 (-19467) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38167x0_2 : Sum (page 38167) 0 64 4650 := join (a:=0) (n:=32) (m:=32) (z:=24117) (w:=(-19467)) p38167x0_1 p38167x1_2
private theorem p38167x2_3 : Sum (page 38167) 64 32 (-24855) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38167x3_4 : Sum (page 38167) 96 24 29555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38167x2_4 : Sum (page 38167) 64 56 4700 := join (a:=64) (n:=32) (m:=24) (z:=(-24855)) (w:=29555) p38167x2_3 p38167x3_4
private theorem p38167x0_4 : Sum (page 38167) 0 120 9350 := join (a:=0) (n:=64) (m:=56) (z:=4650) (w:=4700) p38167x0_2 p38167x2_4
private theorem r38167 : Mixed 38167 38168 := rect_one (certify (K:=213) (blocks:=120) (s:=(-1042)) (t:=9350) (by decide +kernel) s38167x0_2 p38167x0_4 (by decide +kernel))
private theorem g38167 : Mixed 38168 38177 := from_sparse (skip_interval (n:=9) (w:=0x20018087604188081208) (by decide +kernel))
private theorem s38177x0_1 : Sum (candidate 38177) 1 192 (-1362) := checked (by decide +kernel)
private theorem s38177x1_2 : Sum (candidate 38177) 193 21 258 := checked (by decide +kernel)
private theorem s38177x0_2 : Sum (candidate 38177) 1 213 (-1104) := join (a:=1) (n:=192) (m:=21) (z:=(-1362)) (w:=258) s38177x0_1 s38177x1_2
private theorem p38177x0_1 : Sum (page 38177) 0 32 24111 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38177x1_2 : Sum (page 38177) 32 32 (-19416) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38177x0_2 : Sum (page 38177) 0 64 4695 := join (a:=0) (n:=32) (m:=32) (z:=24111) (w:=(-19416)) p38177x0_1 p38177x1_2
private theorem p38177x2_3 : Sum (page 38177) 64 32 (-24826) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38177x3_4 : Sum (page 38177) 96 24 29543 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38177x2_4 : Sum (page 38177) 64 56 4717 := join (a:=64) (n:=32) (m:=24) (z:=(-24826)) (w:=29543) p38177x2_3 p38177x3_4
private theorem p38177x0_4 : Sum (page 38177) 0 120 9412 := join (a:=0) (n:=64) (m:=56) (z:=4695) (w:=4717) p38177x0_2 p38177x2_4
private theorem r38177 : Mixed 38177 38178 := rect_one (certify (K:=213) (blocks:=120) (s:=(-1104)) (t:=9412) (by decide +kernel) s38177x0_2 p38177x0_4 (by decide +kernel))
private theorem g38177 : Mixed 38178 38183 := from_sparse (skip_interval (n:=5) (w:=0x2018109202) (by decide +kernel))
private theorem s38183x0_1 : Sum (candidate 38183) 1 192 (-1326) := checked (by decide +kernel)
private theorem s38183x1_2 : Sum (candidate 38183) 193 21 283 := checked (by decide +kernel)
private theorem s38183x0_2 : Sum (candidate 38183) 1 213 (-1043) := join (a:=1) (n:=192) (m:=21) (z:=(-1326)) (w:=283) s38183x0_1 s38183x1_2
private theorem p38183x0_1 : Sum (page 38183) 0 32 24112 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38183x1_2 : Sum (page 38183) 32 32 (-19448) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38183x0_2 : Sum (page 38183) 0 64 4664 := join (a:=0) (n:=32) (m:=32) (z:=24112) (w:=(-19448)) p38183x0_1 p38183x1_2
private theorem p38183x2_3 : Sum (page 38183) 64 32 (-24852) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38183x3_4 : Sum (page 38183) 96 24 29539 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38183x2_4 : Sum (page 38183) 64 56 4687 := join (a:=64) (n:=32) (m:=24) (z:=(-24852)) (w:=29539) p38183x2_3 p38183x3_4
private theorem p38183x0_4 : Sum (page 38183) 0 120 9351 := join (a:=0) (n:=64) (m:=56) (z:=4664) (w:=4687) p38183x0_2 p38183x2_4
private theorem r38183 : Mixed 38183 38184 := rect_one (certify (K:=213) (blocks:=120) (s:=(-1043)) (t:=9351) (by decide +kernel) s38183x0_2 p38183x0_4 (by decide +kernel))
private theorem g38183 : Mixed 38184 38189 := from_sparse (skip_interval (n:=5) (w:=0x4048080a08) (by decide +kernel))
private theorem s38189x0_1 : Sum (candidate 38189) 1 192 (-1381) := checked (by decide +kernel)
private theorem s38189x1_2 : Sum (candidate 38189) 193 21 297 := checked (by decide +kernel)
private theorem s38189x0_2 : Sum (candidate 38189) 1 213 (-1084) := join (a:=1) (n:=192) (m:=21) (z:=(-1381)) (w:=297) s38189x0_1 s38189x1_2
private theorem p38189x0_1 : Sum (page 38189) 0 32 24109 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38189x1_2 : Sum (page 38189) 32 32 (-19423) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38189x0_2 : Sum (page 38189) 0 64 4686 := join (a:=0) (n:=32) (m:=32) (z:=24109) (w:=(-19423)) p38189x0_1 p38189x1_2
private theorem p38189x2_3 : Sum (page 38189) 64 32 (-24818) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38189x3_4 : Sum (page 38189) 96 24 29524 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38189x2_4 : Sum (page 38189) 64 56 4706 := join (a:=64) (n:=32) (m:=24) (z:=(-24818)) (w:=29524) p38189x2_3 p38189x3_4
private theorem p38189x0_4 : Sum (page 38189) 0 120 9392 := join (a:=0) (n:=64) (m:=56) (z:=4686) (w:=4706) p38189x0_2 p38189x2_4
private theorem r38189 : Mixed 38189 38190 := rect_one (certify (K:=213) (blocks:=120) (s:=(-1084)) (t:=9392) (by decide +kernel) s38189x0_2 p38189x0_4 (by decide +kernel))
private theorem g38189 : Mixed 38190 38197 := from_sparse (skip_interval (n:=7) (w:=0x100a02018416a02) (by decide +kernel))
private theorem s38197x0_1 : Sum (candidate 38197) 1 192 (-1395) := checked (by decide +kernel)
private theorem s38197x1_2 : Sum (candidate 38197) 193 21 325 := checked (by decide +kernel)
private theorem s38197x0_2 : Sum (candidate 38197) 1 213 (-1070) := join (a:=1) (n:=192) (m:=21) (z:=(-1395)) (w:=325) s38197x0_1 s38197x1_2
private theorem p38197x0_1 : Sum (page 38197) 0 32 24132 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38197x1_2 : Sum (page 38197) 32 32 (-19464) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38197x0_2 : Sum (page 38197) 0 64 4668 := join (a:=0) (n:=32) (m:=32) (z:=24132) (w:=(-19464)) p38197x0_1 p38197x1_2
private theorem p38197x2_3 : Sum (page 38197) 64 32 (-24804) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38197x3_4 : Sum (page 38197) 96 24 29514 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38197x2_4 : Sum (page 38197) 64 56 4710 := join (a:=64) (n:=32) (m:=24) (z:=(-24804)) (w:=29514) p38197x2_3 p38197x3_4
private theorem p38197x0_4 : Sum (page 38197) 0 120 9378 := join (a:=0) (n:=64) (m:=56) (z:=4668) (w:=4710) p38197x0_2 p38197x2_4
private theorem r38197 : Mixed 38197 38198 := rect_one (certify (K:=213) (blocks:=120) (s:=(-1070)) (t:=9378) (by decide +kernel) s38197x0_2 p38197x0_4 (by decide +kernel))
private theorem g38197 : Mixed 38198 38201 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s38201x0_1 : Sum (candidate 38201) 1 192 (-1386) := checked (by decide +kernel)
private theorem s38201x1_2 : Sum (candidate 38201) 193 21 319 := checked (by decide +kernel)
private theorem s38201x0_2 : Sum (candidate 38201) 1 213 (-1067) := join (a:=1) (n:=192) (m:=21) (z:=(-1386)) (w:=319) s38201x0_1 s38201x1_2
private theorem p38201x0_1 : Sum (page 38201) 0 32 24081 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38201x1_2 : Sum (page 38201) 32 32 (-19441) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38201x0_2 : Sum (page 38201) 0 64 4640 := join (a:=0) (n:=32) (m:=32) (z:=24081) (w:=(-19441)) p38201x0_1 p38201x1_2
private theorem p38201x2_3 : Sum (page 38201) 64 32 (-24782) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38201x3_4 : Sum (page 38201) 96 24 29517 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38201x2_4 : Sum (page 38201) 64 56 4735 := join (a:=64) (n:=32) (m:=24) (z:=(-24782)) (w:=29517) p38201x2_3 p38201x3_4
private theorem p38201x0_4 : Sum (page 38201) 0 120 9375 := join (a:=0) (n:=64) (m:=56) (z:=4640) (w:=4735) p38201x0_2 p38201x2_4
private theorem r38201 : Mixed 38201 38202 := rect_one (certify (K:=213) (blocks:=120) (s:=(-1067)) (t:=9375) (by decide +kernel) s38201x0_2 p38201x0_4 (by decide +kernel))
private theorem g38201 : Mixed 38202 38219 := from_sparse (skip_interval (n:=17) (w:=0x2018200a02038100602099001a020d8101602) (by decide +kernel))
private theorem s38219x0_1 : Sum (candidate 38219) 1 192 (-1442) := checked (by decide +kernel)
private theorem s38219x1_2 : Sum (candidate 38219) 193 20 258 := checked (by decide +kernel)
private theorem s38219x0_2 : Sum (candidate 38219) 1 212 (-1184) := join (a:=1) (n:=192) (m:=20) (z:=(-1442)) (w:=258) s38219x0_1 s38219x1_2
private theorem p38219x0_1 : Sum (page 38219) 0 32 24102 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38219x1_2 : Sum (page 38219) 32 32 (-19377) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38219x0_2 : Sum (page 38219) 0 64 4725 := join (a:=0) (n:=32) (m:=32) (z:=24102) (w:=(-19377)) p38219x0_1 p38219x1_2
private theorem p38219x2_3 : Sum (page 38219) 64 32 (-24775) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38219x3_4 : Sum (page 38219) 96 24 29503 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38219x2_4 : Sum (page 38219) 64 56 4728 := join (a:=64) (n:=32) (m:=24) (z:=(-24775)) (w:=29503) p38219x2_3 p38219x3_4
private theorem p38219x0_4 : Sum (page 38219) 0 120 9453 := join (a:=0) (n:=64) (m:=56) (z:=4725) (w:=4728) p38219x0_2 p38219x2_4
private theorem r38219 : Mixed 38219 38220 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1184)) (t:=9453) (by decide +kernel) s38219x0_2 p38219x0_4 (by decide +kernel))
private theorem g38219 : Mixed 38220 38231 := from_sparse (skip_interval (n:=11) (w:=0x80604038083210048084a04) (by decide +kernel))
private theorem s38231x0_1 : Sum (candidate 38231) 1 192 (-1424) := checked (by decide +kernel)
private theorem s38231x1_2 : Sum (candidate 38231) 193 20 250 := checked (by decide +kernel)
private theorem s38231x0_2 : Sum (candidate 38231) 1 212 (-1174) := join (a:=1) (n:=192) (m:=20) (z:=(-1424)) (w:=250) s38231x0_1 s38231x1_2
private theorem p38231x0_1 : Sum (page 38231) 0 32 24081 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38231x1_2 : Sum (page 38231) 32 32 (-19376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38231x0_2 : Sum (page 38231) 0 64 4705 := join (a:=0) (n:=32) (m:=32) (z:=24081) (w:=(-19376)) p38231x0_1 p38231x1_2
private theorem p38231x2_3 : Sum (page 38231) 64 32 (-24756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38231x3_4 : Sum (page 38231) 96 24 29494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38231x2_4 : Sum (page 38231) 64 56 4738 := join (a:=64) (n:=32) (m:=24) (z:=(-24756)) (w:=29494) p38231x2_3 p38231x3_4
private theorem p38231x0_4 : Sum (page 38231) 0 120 9443 := join (a:=0) (n:=64) (m:=56) (z:=4705) (w:=4738) p38231x0_2 p38231x2_4
private theorem r38231 : Mixed 38231 38232 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1174)) (t:=9443) (by decide +kernel) s38231x0_2 p38231x0_4 (by decide +kernel))
private theorem g38231 : Mixed 38232 38237 := from_sparse (skip_interval (n:=5) (w:=0x4018081a08) (by decide +kernel))
private theorem s38237x0_1 : Sum (candidate 38237) 1 192 (-1406) := checked (by decide +kernel)
private theorem s38237x1_2 : Sum (candidate 38237) 193 20 261 := checked (by decide +kernel)
private theorem s38237x0_2 : Sum (candidate 38237) 1 212 (-1145) := join (a:=1) (n:=192) (m:=20) (z:=(-1406)) (w:=261) s38237x0_1 s38237x1_2
private theorem p38237x0_1 : Sum (page 38237) 0 32 24068 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38237x1_2 : Sum (page 38237) 32 32 (-19377) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38237x0_2 : Sum (page 38237) 0 64 4691 := join (a:=0) (n:=32) (m:=32) (z:=24068) (w:=(-19377)) p38237x0_1 p38237x1_2
private theorem p38237x2_3 : Sum (page 38237) 64 32 (-24752) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38237x3_4 : Sum (page 38237) 96 24 29475 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38237x2_4 : Sum (page 38237) 64 56 4723 := join (a:=64) (n:=32) (m:=24) (z:=(-24752)) (w:=29475) p38237x2_3 p38237x3_4
private theorem p38237x0_4 : Sum (page 38237) 0 120 9414 := join (a:=0) (n:=64) (m:=56) (z:=4691) (w:=4723) p38237x0_2 p38237x2_4
private theorem r38237 : Mixed 38237 38238 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1145)) (t:=9414) (by decide +kernel) s38237x0_2 p38237x0_4 (by decide +kernel))
private theorem g38237 : Mixed 38238 38239 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s38239x0_1 : Sum (candidate 38239) 1 192 (-1392) := checked (by decide +kernel)
private theorem s38239x1_2 : Sum (candidate 38239) 193 20 263 := checked (by decide +kernel)
private theorem s38239x0_2 : Sum (candidate 38239) 1 212 (-1129) := join (a:=1) (n:=192) (m:=20) (z:=(-1392)) (w:=263) s38239x0_1 s38239x1_2
private theorem p38239x0_1 : Sum (page 38239) 0 32 24087 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38239x1_2 : Sum (page 38239) 32 32 (-19424) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38239x0_2 : Sum (page 38239) 0 64 4663 := join (a:=0) (n:=32) (m:=32) (z:=24087) (w:=(-19424)) p38239x0_1 p38239x1_2
private theorem p38239x2_3 : Sum (page 38239) 64 32 (-24727) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38239x3_4 : Sum (page 38239) 96 24 29462 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38239x2_4 : Sum (page 38239) 64 56 4735 := join (a:=64) (n:=32) (m:=24) (z:=(-24727)) (w:=29462) p38239x2_3 p38239x3_4
private theorem p38239x0_4 : Sum (page 38239) 0 120 9398 := join (a:=0) (n:=64) (m:=56) (z:=4663) (w:=4735) p38239x0_2 p38239x2_4
private theorem r38239 : Mixed 38239 38240 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1129)) (t:=9398) (by decide +kernel) s38239x0_2 p38239x0_4 (by decide +kernel))
private theorem g38239 : Mixed 38240 38261 := from_sparse (skip_interval (n:=21) (w:=0x40d80886100280806040e8082e08018080a04538081220) (by decide +kernel))
private theorem s38261x0_1 : Sum (candidate 38261) 1 192 (-1336) := checked (by decide +kernel)
private theorem s38261x1_2 : Sum (candidate 38261) 193 20 251 := checked (by decide +kernel)
private theorem s38261x0_2 : Sum (candidate 38261) 1 212 (-1085) := join (a:=1) (n:=192) (m:=20) (z:=(-1336)) (w:=251) s38261x0_1 s38261x1_2
private theorem p38261x0_1 : Sum (page 38261) 0 32 24005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38261x1_2 : Sum (page 38261) 32 32 (-19411) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38261x0_2 : Sum (page 38261) 0 64 4594 := join (a:=0) (n:=32) (m:=32) (z:=24005) (w:=(-19411)) p38261x0_1 p38261x1_2
private theorem p38261x2_3 : Sum (page 38261) 64 32 (-24692) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38261x3_4 : Sum (page 38261) 96 24 29452 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38261x2_4 : Sum (page 38261) 64 56 4760 := join (a:=64) (n:=32) (m:=24) (z:=(-24692)) (w:=29452) p38261x2_3 p38261x3_4
private theorem p38261x0_4 : Sum (page 38261) 0 120 9354 := join (a:=0) (n:=64) (m:=56) (z:=4594) (w:=4760) p38261x0_2 p38261x2_4
private theorem r38261 : Mixed 38261 38262 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1085)) (t:=9354) (by decide +kernel) s38261x0_2 p38261x0_4 (by decide +kernel))
private theorem g38261 : Mixed 38262 38273 := from_sparse (skip_interval (n:=11) (w:=0x200060218810220201820a602) (by decide +kernel))
private theorem s38273x0_1 : Sum (candidate 38273) 1 192 (-1325) := checked (by decide +kernel)
private theorem s38273x1_2 : Sum (candidate 38273) 193 20 249 := checked (by decide +kernel)
private theorem s38273x0_2 : Sum (candidate 38273) 1 212 (-1076) := join (a:=1) (n:=192) (m:=20) (z:=(-1325)) (w:=249) s38273x0_1 s38273x1_2
private theorem p38273x0_1 : Sum (page 38273) 0 32 24092 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38273x1_2 : Sum (page 38273) 32 32 (-19431) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38273x0_2 : Sum (page 38273) 0 64 4661 := join (a:=0) (n:=32) (m:=32) (z:=24092) (w:=(-19431)) p38273x0_1 p38273x1_2
private theorem p38273x2_3 : Sum (page 38273) 64 32 (-24790) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38273x3_4 : Sum (page 38273) 96 24 29474 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38273x2_4 : Sum (page 38273) 64 56 4684 := join (a:=64) (n:=32) (m:=24) (z:=(-24790)) (w:=29474) p38273x2_3 p38273x3_4
private theorem p38273x0_4 : Sum (page 38273) 0 120 9345 := join (a:=0) (n:=64) (m:=56) (z:=4661) (w:=4684) p38273x0_2 p38273x2_4
private theorem r38273 : Mixed 38273 38274 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1076)) (t:=9345) (by decide +kernel) s38273x0_2 p38273x0_4 (by decide +kernel))
private theorem g38273 : Mixed 38274 38281 := from_sparse (skip_interval (n:=7) (w:=0x20ca02048103202) (by decide +kernel))
private theorem s38281x0_1 : Sum (candidate 38281) 1 192 (-1311) := checked (by decide +kernel)
private theorem s38281x1_2 : Sum (candidate 38281) 193 20 261 := checked (by decide +kernel)
private theorem s38281x0_2 : Sum (candidate 38281) 1 212 (-1050) := join (a:=1) (n:=192) (m:=20) (z:=(-1311)) (w:=261) s38281x0_1 s38281x1_2
private theorem p38281x0_1 : Sum (page 38281) 0 32 24085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38281x1_2 : Sum (page 38281) 32 32 (-19395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38281x0_2 : Sum (page 38281) 0 64 4690 := join (a:=0) (n:=32) (m:=32) (z:=24085) (w:=(-19395)) p38281x0_1 p38281x1_2
private theorem p38281x2_3 : Sum (page 38281) 64 32 (-24813) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38281x3_4 : Sum (page 38281) 96 24 29442 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38281x2_4 : Sum (page 38281) 64 56 4629 := join (a:=64) (n:=32) (m:=24) (z:=(-24813)) (w:=29442) p38281x2_3 p38281x3_4
private theorem p38281x0_4 : Sum (page 38281) 0 120 9319 := join (a:=0) (n:=64) (m:=56) (z:=4690) (w:=4629) p38281x0_2 p38281x2_4
private theorem r38281 : Mixed 38281 38282 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1050)) (t:=9319) (by decide +kernel) s38281x0_2 p38281x0_4 (by decide +kernel))
private theorem g38281 : Mixed 38282 38287 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s38287x0_1 : Sum (candidate 38287) 1 192 (-1293) := checked (by decide +kernel)
private theorem s38287x1_2 : Sum (candidate 38287) 193 20 256 := checked (by decide +kernel)
private theorem s38287x0_2 : Sum (candidate 38287) 1 212 (-1037) := join (a:=1) (n:=192) (m:=20) (z:=(-1293)) (w:=256) s38287x0_1 s38287x1_2
private theorem p38287x0_1 : Sum (page 38287) 0 32 24052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38287x1_2 : Sum (page 38287) 32 32 (-19353) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38287x0_2 : Sum (page 38287) 0 64 4699 := join (a:=0) (n:=32) (m:=32) (z:=24052) (w:=(-19353)) p38287x0_1 p38287x1_2
private theorem p38287x2_3 : Sum (page 38287) 64 32 (-24823) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38287x3_4 : Sum (page 38287) 96 24 29430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38287x2_4 : Sum (page 38287) 64 56 4607 := join (a:=64) (n:=32) (m:=24) (z:=(-24823)) (w:=29430) p38287x2_3 p38287x3_4
private theorem p38287x0_4 : Sum (page 38287) 0 120 9306 := join (a:=0) (n:=64) (m:=56) (z:=4699) (w:=4607) p38287x0_2 p38287x2_4
private theorem r38287 : Mixed 38287 38288 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1037)) (t:=9306) (by decide +kernel) s38287x0_2 p38287x0_4 (by decide +kernel))
private theorem g38287 : Mixed 38288 38299 := from_sparse (skip_interval (n:=11) (w:=0x80e08048092a04058080610) (by decide +kernel))
private theorem s38299x0_1 : Sum (candidate 38299) 1 192 (-1367) := checked (by decide +kernel)
private theorem s38299x1_2 : Sum (candidate 38299) 193 20 212 := checked (by decide +kernel)
private theorem s38299x0_2 : Sum (candidate 38299) 1 212 (-1155) := join (a:=1) (n:=192) (m:=20) (z:=(-1367)) (w:=212) s38299x0_1 s38299x1_2
private theorem p38299x0_1 : Sum (page 38299) 0 32 24030 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38299x1_2 : Sum (page 38299) 32 32 (-19337) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38299x0_2 : Sum (page 38299) 0 64 4693 := join (a:=0) (n:=32) (m:=32) (z:=24030) (w:=(-19337)) p38299x0_1 p38299x1_2
private theorem p38299x2_3 : Sum (page 38299) 64 32 (-24739) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38299x3_4 : Sum (page 38299) 96 24 29470 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38299x2_4 : Sum (page 38299) 64 56 4731 := join (a:=64) (n:=32) (m:=24) (z:=(-24739)) (w:=29470) p38299x2_3 p38299x3_4
private theorem p38299x0_4 : Sum (page 38299) 0 120 9424 := join (a:=0) (n:=64) (m:=56) (z:=4693) (w:=4731) p38299x0_2 p38299x2_4
private theorem r38299 : Mixed 38299 38300 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1155)) (t:=9424) (by decide +kernel) s38299x0_2 p38299x0_4 (by decide +kernel))
private theorem g38299 : Mixed 38300 38303 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s38303x0_1 : Sum (candidate 38303) 1 192 (-1384) := checked (by decide +kernel)
private theorem s38303x1_2 : Sum (candidate 38303) 193 20 222 := checked (by decide +kernel)
private theorem s38303x0_2 : Sum (candidate 38303) 1 212 (-1162) := join (a:=1) (n:=192) (m:=20) (z:=(-1384)) (w:=222) s38303x0_1 s38303x1_2
private theorem p38303x0_1 : Sum (page 38303) 0 32 24025 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38303x1_2 : Sum (page 38303) 32 32 (-19358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38303x0_2 : Sum (page 38303) 0 64 4667 := join (a:=0) (n:=32) (m:=32) (z:=24025) (w:=(-19358)) p38303x0_1 p38303x1_2
private theorem p38303x2_3 : Sum (page 38303) 64 32 (-24708) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38303x3_4 : Sum (page 38303) 96 24 29472 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38303x2_4 : Sum (page 38303) 64 56 4764 := join (a:=64) (n:=32) (m:=24) (z:=(-24708)) (w:=29472) p38303x2_3 p38303x3_4
private theorem p38303x0_4 : Sum (page 38303) 0 120 9431 := join (a:=0) (n:=64) (m:=56) (z:=4667) (w:=4764) p38303x0_2 p38303x2_4
private theorem r38303 : Mixed 38303 38304 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1162)) (t:=9431) (by decide +kernel) s38303x0_2 p38303x0_4 (by decide +kernel))
private theorem g38303 : Mixed 38304 38317 := from_sparse (skip_interval (n:=13) (w:=0x402808a208038083a04018080a20) (by decide +kernel))
private theorem s38317x0_1 : Sum (candidate 38317) 1 192 (-1382) := checked (by decide +kernel)
private theorem s38317x1_2 : Sum (candidate 38317) 193 20 213 := checked (by decide +kernel)
private theorem s38317x0_2 : Sum (candidate 38317) 1 212 (-1169) := join (a:=1) (n:=192) (m:=20) (z:=(-1382)) (w:=213) s38317x0_1 s38317x1_2
private theorem p38317x0_1 : Sum (page 38317) 0 32 24074 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38317x1_2 : Sum (page 38317) 32 32 (-19384) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38317x0_2 : Sum (page 38317) 0 64 4690 := join (a:=0) (n:=32) (m:=32) (z:=24074) (w:=(-19384)) p38317x0_1 p38317x1_2
private theorem p38317x2_3 : Sum (page 38317) 64 32 (-24688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38317x3_4 : Sum (page 38317) 96 24 29436 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38317x2_4 : Sum (page 38317) 64 56 4748 := join (a:=64) (n:=32) (m:=24) (z:=(-24688)) (w:=29436) p38317x2_3 p38317x3_4
private theorem p38317x0_4 : Sum (page 38317) 0 120 9438 := join (a:=0) (n:=64) (m:=56) (z:=4690) (w:=4748) p38317x0_2 p38317x2_4
private theorem r38317 : Mixed 38317 38318 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1169)) (t:=9438) (by decide +kernel) s38317x0_2 p38317x0_4 (by decide +kernel))
private theorem g38317 : Mixed 38318 38321 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s38321x0_1 : Sum (candidate 38321) 1 192 (-1409) := checked (by decide +kernel)
private theorem s38321x1_2 : Sum (candidate 38321) 193 20 216 := checked (by decide +kernel)
private theorem s38321x0_2 : Sum (candidate 38321) 1 212 (-1193) := join (a:=1) (n:=192) (m:=20) (z:=(-1409)) (w:=216) s38321x0_1 s38321x1_2
private theorem p38321x0_1 : Sum (page 38321) 0 32 24044 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38321x1_2 : Sum (page 38321) 32 32 (-19358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38321x0_2 : Sum (page 38321) 0 64 4686 := join (a:=0) (n:=32) (m:=32) (z:=24044) (w:=(-19358)) p38321x0_1 p38321x1_2
private theorem p38321x2_3 : Sum (page 38321) 64 32 (-24663) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38321x3_4 : Sum (page 38321) 96 24 29439 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38321x2_4 : Sum (page 38321) 64 56 4776 := join (a:=64) (n:=32) (m:=24) (z:=(-24663)) (w:=29439) p38321x2_3 p38321x3_4
private theorem p38321x0_4 : Sum (page 38321) 0 120 9462 := join (a:=0) (n:=64) (m:=56) (z:=4686) (w:=4776) p38321x0_2 p38321x2_4
private theorem r38321 : Mixed 38321 38322 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1193)) (t:=9462) (by decide +kernel) s38321x0_2 p38321x0_4 (by decide +kernel))
private theorem g38321 : Mixed 38322 38327 := from_sparse (skip_interval (n:=5) (w:=0x2018102602) (by decide +kernel))
private theorem s38327x0_1 : Sum (candidate 38327) 1 192 (-1377) := checked (by decide +kernel)
private theorem s38327x1_2 : Sum (candidate 38327) 193 20 220 := checked (by decide +kernel)
private theorem s38327x0_2 : Sum (candidate 38327) 1 212 (-1157) := join (a:=1) (n:=192) (m:=20) (z:=(-1377)) (w:=220) s38327x0_1 s38327x1_2
private theorem p38327x0_1 : Sum (page 38327) 0 32 24014 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38327x1_2 : Sum (page 38327) 32 32 (-19397) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38327x0_2 : Sum (page 38327) 0 64 4617 := join (a:=0) (n:=32) (m:=32) (z:=24014) (w:=(-19397)) p38327x0_1 p38327x1_2
private theorem p38327x2_3 : Sum (page 38327) 64 32 (-24659) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38327x3_4 : Sum (page 38327) 96 24 29468 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38327x2_4 : Sum (page 38327) 64 56 4809 := join (a:=64) (n:=32) (m:=24) (z:=(-24659)) (w:=29468) p38327x2_3 p38327x3_4
private theorem p38327x0_4 : Sum (page 38327) 0 120 9426 := join (a:=0) (n:=64) (m:=56) (z:=4617) (w:=4809) p38327x0_2 p38327x2_4
private theorem r38327 : Mixed 38327 38328 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1157)) (t:=9426) (by decide +kernel) s38327x0_2 p38327x0_4 (by decide +kernel))
private theorem g38327 : Mixed 38328 38329 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s38329x0_1 : Sum (candidate 38329) 1 192 (-1363) := checked (by decide +kernel)
private theorem s38329x1_2 : Sum (candidate 38329) 193 20 217 := checked (by decide +kernel)
private theorem s38329x0_2 : Sum (candidate 38329) 1 212 (-1146) := join (a:=1) (n:=192) (m:=20) (z:=(-1363)) (w:=217) s38329x0_1 s38329x1_2
private theorem p38329x0_1 : Sum (page 38329) 0 32 24067 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38329x1_2 : Sum (page 38329) 32 32 (-19416) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38329x0_2 : Sum (page 38329) 0 64 4651 := join (a:=0) (n:=32) (m:=32) (z:=24067) (w:=(-19416)) p38329x0_1 p38329x1_2
private theorem p38329x2_3 : Sum (page 38329) 64 32 (-24683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38329x3_4 : Sum (page 38329) 96 24 29447 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38329x2_4 : Sum (page 38329) 64 56 4764 := join (a:=64) (n:=32) (m:=24) (z:=(-24683)) (w:=29447) p38329x2_3 p38329x3_4
private theorem p38329x0_4 : Sum (page 38329) 0 120 9415 := join (a:=0) (n:=64) (m:=56) (z:=4651) (w:=4764) p38329x0_2 p38329x2_4
private theorem r38329 : Mixed 38329 38330 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1146)) (t:=9415) (by decide +kernel) s38329x0_2 p38329x0_4 (by decide +kernel))
private theorem g38329 : Mixed 38330 38333 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s38333x0_1 : Sum (candidate 38333) 1 192 (-1324) := checked (by decide +kernel)
private theorem s38333x1_2 : Sum (candidate 38333) 193 20 229 := checked (by decide +kernel)
private theorem s38333x0_2 : Sum (candidate 38333) 1 212 (-1095) := join (a:=1) (n:=192) (m:=20) (z:=(-1324)) (w:=229) s38333x0_1 s38333x1_2
private theorem p38333x0_1 : Sum (page 38333) 0 32 24038 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38333x1_2 : Sum (page 38333) 32 32 (-19410) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38333x0_2 : Sum (page 38333) 0 64 4628 := join (a:=0) (n:=32) (m:=32) (z:=24038) (w:=(-19410)) p38333x0_1 p38333x1_2
private theorem p38333x2_3 : Sum (page 38333) 64 32 (-24700) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38333x3_4 : Sum (page 38333) 96 24 29436 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38333x2_4 : Sum (page 38333) 64 56 4736 := join (a:=64) (n:=32) (m:=24) (z:=(-24700)) (w:=29436) p38333x2_3 p38333x3_4
private theorem p38333x0_4 : Sum (page 38333) 0 120 9364 := join (a:=0) (n:=64) (m:=56) (z:=4628) (w:=4736) p38333x0_2 p38333x2_4
private theorem r38333 : Mixed 38333 38334 := rect_one (certify (K:=212) (blocks:=120) (s:=(-1095)) (t:=9364) (by decide +kernel) s38333x0_2 p38333x0_4 (by decide +kernel))
private theorem g38333 : Mixed 38334 38351 := from_sparse (skip_interval (n:=17) (w:=0x2048103e020282006020b8100e02019000a02) (by decide +kernel))
private theorem h0_1 : Mixed 37831 37832 := r37831
private theorem h1_2 : Mixed 37832 37847 := g37831
private theorem h2_3 : Mixed 37847 37848 := r37847
private theorem h1_3 : Mixed 37832 37848 := mixed_join (b:=37847) h1_2 h2_3
private theorem h0_3 : Mixed 37831 37848 := mixed_join (b:=37832) h0_1 h1_3
private theorem h3_4 : Mixed 37848 37853 := g37847
private theorem h4_5 : Mixed 37853 37854 := r37853
private theorem h5_6 : Mixed 37854 37861 := g37853
private theorem h4_6 : Mixed 37853 37861 := mixed_join (b:=37854) h4_5 h5_6
private theorem h3_6 : Mixed 37848 37861 := mixed_join (b:=37853) h3_4 h4_6
private theorem h0_6 : Mixed 37831 37861 := mixed_join (b:=37848) h0_3 h3_6
private theorem h6_7 : Mixed 37861 37862 := r37861
private theorem h7_8 : Mixed 37862 37871 := g37861
private theorem h8_9 : Mixed 37871 37872 := r37871
private theorem h7_9 : Mixed 37862 37872 := mixed_join (b:=37871) h7_8 h8_9
private theorem h6_9 : Mixed 37861 37872 := mixed_join (b:=37862) h6_7 h7_9
private theorem h9_10 : Mixed 37872 37879 := g37871
private theorem h10_11 : Mixed 37879 37880 := r37879
private theorem h11_12 : Mixed 37880 37889 := g37879
private theorem h10_12 : Mixed 37879 37889 := mixed_join (b:=37880) h10_11 h11_12
private theorem h9_12 : Mixed 37872 37889 := mixed_join (b:=37879) h9_10 h10_12
private theorem h6_12 : Mixed 37861 37889 := mixed_join (b:=37872) h6_9 h9_12
private theorem h0_12 : Mixed 37831 37889 := mixed_join (b:=37861) h0_6 h6_12
private theorem h12_13 : Mixed 37889 37890 := r37889
private theorem h13_14 : Mixed 37890 37897 := g37889
private theorem h14_15 : Mixed 37897 37898 := r37897
private theorem h13_15 : Mixed 37890 37898 := mixed_join (b:=37897) h13_14 h14_15
private theorem h12_15 : Mixed 37889 37898 := mixed_join (b:=37890) h12_13 h13_15
private theorem h15_16 : Mixed 37898 37907 := g37897
private theorem h16_17 : Mixed 37907 37908 := r37907
private theorem h17_18 : Mixed 37908 37951 := g37907
private theorem h16_18 : Mixed 37907 37951 := mixed_join (b:=37908) h16_17 h17_18
private theorem h15_18 : Mixed 37898 37951 := mixed_join (b:=37907) h15_16 h16_18
private theorem h12_18 : Mixed 37889 37951 := mixed_join (b:=37898) h12_15 h15_18
private theorem h18_19 : Mixed 37951 37952 := r37951
private theorem h19_20 : Mixed 37952 37957 := g37951
private theorem h20_21 : Mixed 37957 37958 := r37957
private theorem h19_21 : Mixed 37952 37958 := mixed_join (b:=37957) h19_20 h20_21
private theorem h18_21 : Mixed 37951 37958 := mixed_join (b:=37952) h18_19 h19_21
private theorem h21_22 : Mixed 37958 37963 := g37957
private theorem h22_23 : Mixed 37963 37964 := r37963
private theorem h23_24 : Mixed 37964 37967 := g37963
private theorem h22_24 : Mixed 37963 37967 := mixed_join (b:=37964) h22_23 h23_24
private theorem h21_24 : Mixed 37958 37967 := mixed_join (b:=37963) h21_22 h22_24
private theorem h18_24 : Mixed 37951 37967 := mixed_join (b:=37958) h18_21 h21_24
private theorem h12_24 : Mixed 37889 37967 := mixed_join (b:=37951) h12_18 h18_24
private theorem h0_24 : Mixed 37831 37967 := mixed_join (b:=37889) h0_12 h12_24
private theorem h24_25 : Mixed 37967 37968 := r37967
private theorem h25_26 : Mixed 37968 37987 := g37967
private theorem h26_27 : Mixed 37987 37988 := r37987
private theorem h25_27 : Mixed 37968 37988 := mixed_join (b:=37987) h25_26 h26_27
private theorem h24_27 : Mixed 37967 37988 := mixed_join (b:=37968) h24_25 h25_27
private theorem h27_28 : Mixed 37988 37991 := g37987
private theorem h28_29 : Mixed 37991 37992 := r37991
private theorem h29_30 : Mixed 37992 37993 := g37991
private theorem h28_30 : Mixed 37991 37993 := mixed_join (b:=37992) h28_29 h29_30
private theorem h27_30 : Mixed 37988 37993 := mixed_join (b:=37991) h27_28 h28_30
private theorem h24_30 : Mixed 37967 37993 := mixed_join (b:=37988) h24_27 h27_30
private theorem h30_31 : Mixed 37993 37994 := r37993
private theorem h31_32 : Mixed 37994 37997 := g37993
private theorem h32_33 : Mixed 37997 37998 := r37997
private theorem h31_33 : Mixed 37994 37998 := mixed_join (b:=37997) h31_32 h32_33
private theorem h30_33 : Mixed 37993 37998 := mixed_join (b:=37994) h30_31 h31_33
private theorem h33_34 : Mixed 37998 38011 := g37997
private theorem h34_35 : Mixed 38011 38012 := r38011
private theorem h35_36 : Mixed 38012 38039 := g38011
private theorem h34_36 : Mixed 38011 38039 := mixed_join (b:=38012) h34_35 h35_36
private theorem h33_36 : Mixed 37998 38039 := mixed_join (b:=38011) h33_34 h34_36
private theorem h30_36 : Mixed 37993 38039 := mixed_join (b:=37998) h30_33 h33_36
private theorem h24_36 : Mixed 37967 38039 := mixed_join (b:=37993) h24_30 h30_36
private theorem h36_37 : Mixed 38039 38040 := r38039
private theorem h37_38 : Mixed 38040 38047 := g38039
private theorem h38_39 : Mixed 38047 38048 := r38047
private theorem h37_39 : Mixed 38040 38048 := mixed_join (b:=38047) h37_38 h38_39
private theorem h36_39 : Mixed 38039 38048 := mixed_join (b:=38040) h36_37 h37_39
private theorem h39_40 : Mixed 38048 38053 := g38047
private theorem h40_41 : Mixed 38053 38054 := r38053
private theorem h41_42 : Mixed 38054 38069 := g38053
private theorem h40_42 : Mixed 38053 38069 := mixed_join (b:=38054) h40_41 h41_42
private theorem h39_42 : Mixed 38048 38069 := mixed_join (b:=38053) h39_40 h40_42
private theorem h36_42 : Mixed 38039 38069 := mixed_join (b:=38048) h36_39 h39_42
private theorem h42_43 : Mixed 38069 38070 := r38069
private theorem h43_44 : Mixed 38070 38083 := g38069
private theorem h44_45 : Mixed 38083 38084 := r38083
private theorem h43_45 : Mixed 38070 38084 := mixed_join (b:=38083) h43_44 h44_45
private theorem h42_45 : Mixed 38069 38084 := mixed_join (b:=38070) h42_43 h43_45
private theorem h45_46 : Mixed 38084 38113 := g38083
private theorem h46_47 : Mixed 38113 38114 := r38113
private theorem h47_48 : Mixed 38114 38119 := g38113
private theorem h46_48 : Mixed 38113 38119 := mixed_join (b:=38114) h46_47 h47_48
private theorem h45_48 : Mixed 38084 38119 := mixed_join (b:=38113) h45_46 h46_48
private theorem h42_48 : Mixed 38069 38119 := mixed_join (b:=38084) h42_45 h45_48
private theorem h36_48 : Mixed 38039 38119 := mixed_join (b:=38069) h36_42 h42_48
private theorem h24_48 : Mixed 37967 38119 := mixed_join (b:=38039) h24_36 h36_48
private theorem h0_48 : Mixed 37831 38119 := mixed_join (b:=37967) h0_24 h24_48
private theorem h48_49 : Mixed 38119 38120 := r38119
private theorem h49_50 : Mixed 38120 38149 := g38119
private theorem h50_51 : Mixed 38149 38150 := r38149
private theorem h49_51 : Mixed 38120 38150 := mixed_join (b:=38149) h49_50 h50_51
private theorem h48_51 : Mixed 38119 38150 := mixed_join (b:=38120) h48_49 h49_51
private theorem h51_52 : Mixed 38150 38153 := g38149
private theorem h52_53 : Mixed 38153 38154 := r38153
private theorem h53_54 : Mixed 38154 38167 := g38153
private theorem h52_54 : Mixed 38153 38167 := mixed_join (b:=38154) h52_53 h53_54
private theorem h51_54 : Mixed 38150 38167 := mixed_join (b:=38153) h51_52 h52_54
private theorem h48_54 : Mixed 38119 38167 := mixed_join (b:=38150) h48_51 h51_54
private theorem h54_55 : Mixed 38167 38168 := r38167
private theorem h55_56 : Mixed 38168 38177 := g38167
private theorem h56_57 : Mixed 38177 38178 := r38177
private theorem h55_57 : Mixed 38168 38178 := mixed_join (b:=38177) h55_56 h56_57
private theorem h54_57 : Mixed 38167 38178 := mixed_join (b:=38168) h54_55 h55_57
private theorem h57_58 : Mixed 38178 38183 := g38177
private theorem h58_59 : Mixed 38183 38184 := r38183
private theorem h59_60 : Mixed 38184 38189 := g38183
private theorem h58_60 : Mixed 38183 38189 := mixed_join (b:=38184) h58_59 h59_60
private theorem h57_60 : Mixed 38178 38189 := mixed_join (b:=38183) h57_58 h58_60
private theorem h54_60 : Mixed 38167 38189 := mixed_join (b:=38178) h54_57 h57_60
private theorem h48_60 : Mixed 38119 38189 := mixed_join (b:=38167) h48_54 h54_60
private theorem h60_61 : Mixed 38189 38190 := r38189
private theorem h61_62 : Mixed 38190 38197 := g38189
private theorem h62_63 : Mixed 38197 38198 := r38197
private theorem h61_63 : Mixed 38190 38198 := mixed_join (b:=38197) h61_62 h62_63
private theorem h60_63 : Mixed 38189 38198 := mixed_join (b:=38190) h60_61 h61_63
private theorem h63_64 : Mixed 38198 38201 := g38197
private theorem h64_65 : Mixed 38201 38202 := r38201
private theorem h65_66 : Mixed 38202 38219 := g38201
private theorem h64_66 : Mixed 38201 38219 := mixed_join (b:=38202) h64_65 h65_66
private theorem h63_66 : Mixed 38198 38219 := mixed_join (b:=38201) h63_64 h64_66
private theorem h60_66 : Mixed 38189 38219 := mixed_join (b:=38198) h60_63 h63_66
private theorem h66_67 : Mixed 38219 38220 := r38219
private theorem h67_68 : Mixed 38220 38231 := g38219
private theorem h68_69 : Mixed 38231 38232 := r38231
private theorem h67_69 : Mixed 38220 38232 := mixed_join (b:=38231) h67_68 h68_69
private theorem h66_69 : Mixed 38219 38232 := mixed_join (b:=38220) h66_67 h67_69
private theorem h69_70 : Mixed 38232 38237 := g38231
private theorem h70_71 : Mixed 38237 38238 := r38237
private theorem h71_72 : Mixed 38238 38239 := g38237
private theorem h70_72 : Mixed 38237 38239 := mixed_join (b:=38238) h70_71 h71_72
private theorem h69_72 : Mixed 38232 38239 := mixed_join (b:=38237) h69_70 h70_72
private theorem h66_72 : Mixed 38219 38239 := mixed_join (b:=38232) h66_69 h69_72
private theorem h60_72 : Mixed 38189 38239 := mixed_join (b:=38219) h60_66 h66_72
private theorem h48_72 : Mixed 38119 38239 := mixed_join (b:=38189) h48_60 h60_72
private theorem h72_73 : Mixed 38239 38240 := r38239
private theorem h73_74 : Mixed 38240 38261 := g38239
private theorem h74_75 : Mixed 38261 38262 := r38261
private theorem h73_75 : Mixed 38240 38262 := mixed_join (b:=38261) h73_74 h74_75
private theorem h72_75 : Mixed 38239 38262 := mixed_join (b:=38240) h72_73 h73_75
private theorem h75_76 : Mixed 38262 38273 := g38261
private theorem h76_77 : Mixed 38273 38274 := r38273
private theorem h77_78 : Mixed 38274 38281 := g38273
private theorem h76_78 : Mixed 38273 38281 := mixed_join (b:=38274) h76_77 h77_78
private theorem h75_78 : Mixed 38262 38281 := mixed_join (b:=38273) h75_76 h76_78
private theorem h72_78 : Mixed 38239 38281 := mixed_join (b:=38262) h72_75 h75_78
private theorem h78_79 : Mixed 38281 38282 := r38281
private theorem h79_80 : Mixed 38282 38287 := g38281
private theorem h80_81 : Mixed 38287 38288 := r38287
private theorem h79_81 : Mixed 38282 38288 := mixed_join (b:=38287) h79_80 h80_81
private theorem h78_81 : Mixed 38281 38288 := mixed_join (b:=38282) h78_79 h79_81
private theorem h81_82 : Mixed 38288 38299 := g38287
private theorem h82_83 : Mixed 38299 38300 := r38299
private theorem h83_84 : Mixed 38300 38303 := g38299
private theorem h82_84 : Mixed 38299 38303 := mixed_join (b:=38300) h82_83 h83_84
private theorem h81_84 : Mixed 38288 38303 := mixed_join (b:=38299) h81_82 h82_84
private theorem h78_84 : Mixed 38281 38303 := mixed_join (b:=38288) h78_81 h81_84
private theorem h72_84 : Mixed 38239 38303 := mixed_join (b:=38281) h72_78 h78_84
private theorem h84_85 : Mixed 38303 38304 := r38303
private theorem h85_86 : Mixed 38304 38317 := g38303
private theorem h86_87 : Mixed 38317 38318 := r38317
private theorem h85_87 : Mixed 38304 38318 := mixed_join (b:=38317) h85_86 h86_87
private theorem h84_87 : Mixed 38303 38318 := mixed_join (b:=38304) h84_85 h85_87
private theorem h87_88 : Mixed 38318 38321 := g38317
private theorem h88_89 : Mixed 38321 38322 := r38321
private theorem h89_90 : Mixed 38322 38327 := g38321
private theorem h88_90 : Mixed 38321 38327 := mixed_join (b:=38322) h88_89 h89_90
private theorem h87_90 : Mixed 38318 38327 := mixed_join (b:=38321) h87_88 h88_90
private theorem h84_90 : Mixed 38303 38327 := mixed_join (b:=38318) h84_87 h87_90
private theorem h90_91 : Mixed 38327 38328 := r38327
private theorem h91_92 : Mixed 38328 38329 := g38327
private theorem h92_93 : Mixed 38329 38330 := r38329
private theorem h91_93 : Mixed 38328 38330 := mixed_join (b:=38329) h91_92 h92_93
private theorem h90_93 : Mixed 38327 38330 := mixed_join (b:=38328) h90_91 h91_93
private theorem h93_94 : Mixed 38330 38333 := g38329
private theorem h94_95 : Mixed 38333 38334 := r38333
private theorem h95_96 : Mixed 38334 38351 := g38333
private theorem h94_96 : Mixed 38333 38351 := mixed_join (b:=38334) h94_95 h95_96
private theorem h93_96 : Mixed 38330 38351 := mixed_join (b:=38333) h93_94 h94_96
private theorem h90_96 : Mixed 38327 38351 := mixed_join (b:=38330) h90_93 h93_96
private theorem h84_96 : Mixed 38303 38351 := mixed_join (b:=38327) h84_90 h90_96
private theorem h72_96 : Mixed 38239 38351 := mixed_join (b:=38303) h72_84 h84_96
private theorem h48_96 : Mixed 38119 38351 := mixed_join (b:=38239) h48_72 h72_96
private theorem h0_96 : Mixed 37831 38351 := mixed_join (b:=38119) h0_48 h48_96
public theorem rows : Mixed 37831 38351 := h0_96
end ButheNumeric.Rect.RectGroup085
