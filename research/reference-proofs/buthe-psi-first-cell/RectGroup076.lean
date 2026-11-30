module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup076
private theorem s33347x0_1 : Sum (candidate 33347) 1 192 362 := checked (by decide +kernel)
private theorem s33347x1_2 : Sum (candidate 33347) 193 35 (-2050) := checked (by decide +kernel)
private theorem s33347x0_2 : Sum (candidate 33347) 1 227 (-1688) := join (a:=1) (n:=192) (m:=35) (z:=362) (w:=(-2050)) s33347x0_1 s33347x1_2
private theorem p33347x0_1 : Sum (page 33347) 0 32 27610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33347x1_2 : Sum (page 33347) 32 32 (-22286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33347x0_2 : Sum (page 33347) 0 64 5324 := join (a:=0) (n:=32) (m:=32) (z:=27610) (w:=(-22286)) p33347x0_1 p33347x1_2
private theorem p33347x2_3 : Sum (page 33347) 64 32 (-28358) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33347x3_4 : Sum (page 33347) 96 32 20161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33347x4_5 : Sum (page 33347) 128 1 6378 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33347x3_5 : Sum (page 33347) 96 33 26539 := join (a:=96) (n:=32) (m:=1) (z:=20161) (w:=6378) p33347x3_4 p33347x4_5
private theorem p33347x2_5 : Sum (page 33347) 64 65 (-1819) := join (a:=64) (n:=32) (m:=33) (z:=(-28358)) (w:=26539) p33347x2_3 p33347x3_5
private theorem p33347x0_5 : Sum (page 33347) 0 129 3505 := join (a:=0) (n:=64) (m:=65) (z:=5324) (w:=(-1819)) p33347x0_2 p33347x2_5
private theorem r33347 : Mixed 33347 33348 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1688)) (t:=3505) (by decide +kernel) s33347x0_2 p33347x0_5 (by decide +kernel))
private theorem g33347 : Mixed 33348 33349 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s33349x0_1 : Sum (candidate 33349) 1 192 399 := checked (by decide +kernel)
private theorem s33349x1_2 : Sum (candidate 33349) 193 35 (-2032) := checked (by decide +kernel)
private theorem s33349x0_2 : Sum (candidate 33349) 1 227 (-1633) := join (a:=1) (n:=192) (m:=35) (z:=399) (w:=(-2032)) s33349x0_1 s33349x1_2
private theorem p33349x0_1 : Sum (page 33349) 0 32 27567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33349x1_2 : Sum (page 33349) 32 32 (-22284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33349x0_2 : Sum (page 33349) 0 64 5283 := join (a:=0) (n:=32) (m:=32) (z:=27567) (w:=(-22284)) p33349x0_1 p33349x1_2
private theorem p33349x2_3 : Sum (page 33349) 64 32 (-28383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33349x3_4 : Sum (page 33349) 96 32 20169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33349x4_5 : Sum (page 33349) 128 1 6381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33349x3_5 : Sum (page 33349) 96 33 26550 := join (a:=96) (n:=32) (m:=1) (z:=20169) (w:=6381) p33349x3_4 p33349x4_5
private theorem p33349x2_5 : Sum (page 33349) 64 65 (-1833) := join (a:=64) (n:=32) (m:=33) (z:=(-28383)) (w:=26550) p33349x2_3 p33349x3_5
private theorem p33349x0_5 : Sum (page 33349) 0 129 3450 := join (a:=0) (n:=64) (m:=65) (z:=5283) (w:=(-1833)) p33349x0_2 p33349x2_5
private theorem r33349 : Mixed 33349 33350 := rect_one (certify (K:=227) (blocks:=129) (s:=(-1633)) (t:=3450) (by decide +kernel) s33349x0_2 p33349x0_5 (by decide +kernel))
private theorem g33349 : Mixed 33350 33353 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s33353x0_1 : Sum (candidate 33353) 1 192 424 := checked (by decide +kernel)
private theorem s33353x1_2 : Sum (candidate 33353) 193 34 (-2072) := checked (by decide +kernel)
private theorem s33353x0_2 : Sum (candidate 33353) 1 226 (-1648) := join (a:=1) (n:=192) (m:=34) (z:=424) (w:=(-2072)) s33353x0_1 s33353x1_2
private theorem p33353x0_1 : Sum (page 33353) 0 32 27527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33353x1_2 : Sum (page 33353) 32 32 (-22191) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33353x0_2 : Sum (page 33353) 0 64 5336 := join (a:=0) (n:=32) (m:=32) (z:=27527) (w:=(-22191)) p33353x0_1 p33353x1_2
private theorem p33353x2_3 : Sum (page 33353) 64 32 (-28375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33353x3_4 : Sum (page 33353) 96 32 20121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33353x4_5 : Sum (page 33353) 128 1 6375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33353x3_5 : Sum (page 33353) 96 33 26496 := join (a:=96) (n:=32) (m:=1) (z:=20121) (w:=6375) p33353x3_4 p33353x4_5
private theorem p33353x2_5 : Sum (page 33353) 64 65 (-1879) := join (a:=64) (n:=32) (m:=33) (z:=(-28375)) (w:=26496) p33353x2_3 p33353x3_5
private theorem p33353x0_5 : Sum (page 33353) 0 129 3457 := join (a:=0) (n:=64) (m:=65) (z:=5336) (w:=(-1879)) p33353x0_2 p33353x2_5
private theorem r33353 : Mixed 33353 33354 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1648)) (t:=3457) (by decide +kernel) s33353x0_2 p33353x0_5 (by decide +kernel))
private theorem g33353 : Mixed 33354 33359 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s33359x0_1 : Sum (candidate 33359) 1 192 359 := checked (by decide +kernel)
private theorem s33359x1_2 : Sum (candidate 33359) 193 34 (-2046) := checked (by decide +kernel)
private theorem s33359x0_2 : Sum (candidate 33359) 1 226 (-1687) := join (a:=1) (n:=192) (m:=34) (z:=359) (w:=(-2046)) s33359x0_1 s33359x1_2
private theorem p33359x0_1 : Sum (page 33359) 0 32 27601 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33359x1_2 : Sum (page 33359) 32 32 (-22230) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33359x0_2 : Sum (page 33359) 0 64 5371 := join (a:=0) (n:=32) (m:=32) (z:=27601) (w:=(-22230)) p33359x0_1 p33359x1_2
private theorem p33359x2_3 : Sum (page 33359) 64 32 (-28409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33359x3_4 : Sum (page 33359) 96 32 20160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33359x4_5 : Sum (page 33359) 128 1 6374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33359x3_5 : Sum (page 33359) 96 33 26534 := join (a:=96) (n:=32) (m:=1) (z:=20160) (w:=6374) p33359x3_4 p33359x4_5
private theorem p33359x2_5 : Sum (page 33359) 64 65 (-1875) := join (a:=64) (n:=32) (m:=33) (z:=(-28409)) (w:=26534) p33359x2_3 p33359x3_5
private theorem p33359x0_5 : Sum (page 33359) 0 129 3496 := join (a:=0) (n:=64) (m:=65) (z:=5371) (w:=(-1875)) p33359x0_2 p33359x2_5
private theorem r33359 : Mixed 33359 33360 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1687)) (t:=3496) (by decide +kernel) s33359x0_2 p33359x0_5 (by decide +kernel))
private theorem g33359 : Mixed 33360 33377 := from_sparse (skip_interval (n:=17) (w:=0x20018082e040680806081e8080a04048089210) (by decide +kernel))
private theorem s33377x0_1 : Sum (candidate 33377) 1 192 437 := checked (by decide +kernel)
private theorem s33377x1_2 : Sum (candidate 33377) 193 34 (-2076) := checked (by decide +kernel)
private theorem s33377x0_2 : Sum (candidate 33377) 1 226 (-1639) := join (a:=1) (n:=192) (m:=34) (z:=437) (w:=(-2076)) s33377x0_1 s33377x1_2
private theorem p33377x0_1 : Sum (page 33377) 0 32 27572 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33377x1_2 : Sum (page 33377) 32 32 (-22184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33377x0_2 : Sum (page 33377) 0 64 5388 := join (a:=0) (n:=32) (m:=32) (z:=27572) (w:=(-22184)) p33377x0_1 p33377x1_2
private theorem p33377x2_3 : Sum (page 33377) 64 32 (-28412) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33377x3_4 : Sum (page 33377) 96 32 20095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33377x4_5 : Sum (page 33377) 128 1 6377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33377x3_5 : Sum (page 33377) 96 33 26472 := join (a:=96) (n:=32) (m:=1) (z:=20095) (w:=6377) p33377x3_4 p33377x4_5
private theorem p33377x2_5 : Sum (page 33377) 64 65 (-1940) := join (a:=64) (n:=32) (m:=33) (z:=(-28412)) (w:=26472) p33377x2_3 p33377x3_5
private theorem p33377x0_5 : Sum (page 33377) 0 129 3448 := join (a:=0) (n:=64) (m:=65) (z:=5388) (w:=(-1940)) p33377x0_2 p33377x2_5
private theorem r33377 : Mixed 33377 33378 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1639)) (t:=3448) (by decide +kernel) s33377x0_2 p33377x0_5 (by decide +kernel))
private theorem g33377 : Mixed 33378 33391 := from_sparse (skip_interval (n:=13) (w:=0x2568100602028200e02048103a02) (by decide +kernel))
private theorem s33391x0_1 : Sum (candidate 33391) 1 192 381 := checked (by decide +kernel)
private theorem s33391x1_2 : Sum (candidate 33391) 193 34 (-2049) := checked (by decide +kernel)
private theorem s33391x0_2 : Sum (candidate 33391) 1 226 (-1668) := join (a:=1) (n:=192) (m:=34) (z:=381) (w:=(-2049)) s33391x0_1 s33391x1_2
private theorem p33391x0_1 : Sum (page 33391) 0 32 27559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33391x1_2 : Sum (page 33391) 32 32 (-22219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33391x0_2 : Sum (page 33391) 0 64 5340 := join (a:=0) (n:=32) (m:=32) (z:=27559) (w:=(-22219)) p33391x0_1 p33391x1_2
private theorem p33391x2_3 : Sum (page 33391) 64 32 (-28322) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33391x3_4 : Sum (page 33391) 96 32 20092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33391x4_5 : Sum (page 33391) 128 1 6367 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33391x3_5 : Sum (page 33391) 96 33 26459 := join (a:=96) (n:=32) (m:=1) (z:=20092) (w:=6367) p33391x3_4 p33391x4_5
private theorem p33391x2_5 : Sum (page 33391) 64 65 (-1863) := join (a:=64) (n:=32) (m:=33) (z:=(-28322)) (w:=26459) p33391x2_3 p33391x3_5
private theorem p33391x0_5 : Sum (page 33391) 0 129 3477 := join (a:=0) (n:=64) (m:=65) (z:=5340) (w:=(-1863)) p33391x0_2 p33391x2_5
private theorem r33391 : Mixed 33391 33392 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1668)) (t:=3477) (by decide +kernel) s33391x0_2 p33391x0_5 (by decide +kernel))
private theorem g33391 : Mixed 33392 33403 := from_sparse (skip_interval (n:=11) (w:=0x8fe080d8080e04028080610) (by decide +kernel))
private theorem s33403x0_1 : Sum (candidate 33403) 1 192 398 := checked (by decide +kernel)
private theorem s33403x1_2 : Sum (candidate 33403) 193 34 (-2036) := checked (by decide +kernel)
private theorem s33403x0_2 : Sum (candidate 33403) 1 226 (-1638) := join (a:=1) (n:=192) (m:=34) (z:=398) (w:=(-2036)) s33403x0_1 s33403x1_2
private theorem p33403x0_1 : Sum (page 33403) 0 32 27573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33403x1_2 : Sum (page 33403) 32 32 (-22308) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33403x0_2 : Sum (page 33403) 0 64 5265 := join (a:=0) (n:=32) (m:=32) (z:=27573) (w:=(-22308)) p33403x0_1 p33403x1_2
private theorem p33403x2_3 : Sum (page 33403) 64 32 (-28345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33403x3_4 : Sum (page 33403) 96 32 20165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33403x4_5 : Sum (page 33403) 128 1 6362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33403x3_5 : Sum (page 33403) 96 33 26527 := join (a:=96) (n:=32) (m:=1) (z:=20165) (w:=6362) p33403x3_4 p33403x4_5
private theorem p33403x2_5 : Sum (page 33403) 64 65 (-1818) := join (a:=64) (n:=32) (m:=33) (z:=(-28345)) (w:=26527) p33403x2_3 p33403x3_5
private theorem p33403x0_5 : Sum (page 33403) 0 129 3447 := join (a:=0) (n:=64) (m:=65) (z:=5265) (w:=(-1818)) p33403x0_2 p33403x2_5
private theorem r33403 : Mixed 33403 33404 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1638)) (t:=3447) (by decide +kernel) s33403x0_2 p33403x0_5 (by decide +kernel))
private theorem g33403 : Mixed 33404 33409 := from_sparse (skip_interval (n:=5) (w:=0x80058080604) (by decide +kernel))
private theorem s33409x0_1 : Sum (candidate 33409) 1 192 366 := checked (by decide +kernel)
private theorem s33409x1_2 : Sum (candidate 33409) 193 34 (-1995) := checked (by decide +kernel)
private theorem s33409x0_2 : Sum (candidate 33409) 1 226 (-1629) := join (a:=1) (n:=192) (m:=34) (z:=366) (w:=(-1995)) s33409x0_1 s33409x1_2
private theorem p33409x0_1 : Sum (page 33409) 0 32 27568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33409x1_2 : Sum (page 33409) 32 32 (-22276) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33409x0_2 : Sum (page 33409) 0 64 5292 := join (a:=0) (n:=32) (m:=32) (z:=27568) (w:=(-22276)) p33409x0_1 p33409x1_2
private theorem p33409x2_3 : Sum (page 33409) 64 32 (-28357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33409x3_4 : Sum (page 33409) 96 32 20143 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33409x4_5 : Sum (page 33409) 128 1 6360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33409x3_5 : Sum (page 33409) 96 33 26503 := join (a:=96) (n:=32) (m:=1) (z:=20143) (w:=6360) p33409x3_4 p33409x4_5
private theorem p33409x2_5 : Sum (page 33409) 64 65 (-1854) := join (a:=64) (n:=32) (m:=33) (z:=(-28357)) (w:=26503) p33409x2_3 p33409x3_5
private theorem p33409x0_5 : Sum (page 33409) 0 129 3438 := join (a:=0) (n:=64) (m:=65) (z:=5292) (w:=(-1854)) p33409x0_2 p33409x2_5
private theorem r33409 : Mixed 33409 33410 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1629)) (t:=3438) (by decide +kernel) s33409x0_2 p33409x0_5 (by decide +kernel))
private theorem g33409 : Mixed 33410 33413 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s33413x0_1 : Sum (candidate 33413) 1 192 381 := checked (by decide +kernel)
private theorem s33413x1_2 : Sum (candidate 33413) 193 34 (-1988) := checked (by decide +kernel)
private theorem s33413x0_2 : Sum (candidate 33413) 1 226 (-1607) := join (a:=1) (n:=192) (m:=34) (z:=381) (w:=(-1988)) s33413x0_1 s33413x1_2
private theorem p33413x0_1 : Sum (page 33413) 0 32 27538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33413x1_2 : Sum (page 33413) 32 32 (-22244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33413x0_2 : Sum (page 33413) 0 64 5294 := join (a:=0) (n:=32) (m:=32) (z:=27538) (w:=(-22244)) p33413x0_1 p33413x1_2
private theorem p33413x2_3 : Sum (page 33413) 64 32 (-28348) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33413x3_4 : Sum (page 33413) 96 32 20115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33413x4_5 : Sum (page 33413) 128 1 6355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33413x3_5 : Sum (page 33413) 96 33 26470 := join (a:=96) (n:=32) (m:=1) (z:=20115) (w:=6355) p33413x3_4 p33413x4_5
private theorem p33413x2_5 : Sum (page 33413) 64 65 (-1878) := join (a:=64) (n:=32) (m:=33) (z:=(-28348)) (w:=26470) p33413x2_3 p33413x3_5
private theorem p33413x0_5 : Sum (page 33413) 0 129 3416 := join (a:=0) (n:=64) (m:=65) (z:=5294) (w:=(-1878)) p33413x0_2 p33413x2_5
private theorem r33413 : Mixed 33413 33414 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1607)) (t:=3416) (by decide +kernel) s33413x0_2 p33413x0_5 (by decide +kernel))
private theorem g33413 : Mixed 33414 33427 := from_sparse (skip_interval (n:=13) (w:=0x20c8400602098102e02048200a02) (by decide +kernel))
private theorem s33427x0_1 : Sum (candidate 33427) 1 192 384 := checked (by decide +kernel)
private theorem s33427x1_2 : Sum (candidate 33427) 193 34 (-2005) := checked (by decide +kernel)
private theorem s33427x0_2 : Sum (candidate 33427) 1 226 (-1621) := join (a:=1) (n:=192) (m:=34) (z:=384) (w:=(-2005)) s33427x0_1 s33427x1_2
private theorem p33427x0_1 : Sum (page 33427) 0 32 27542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33427x1_2 : Sum (page 33427) 32 32 (-22237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33427x0_2 : Sum (page 33427) 0 64 5305 := join (a:=0) (n:=32) (m:=32) (z:=27542) (w:=(-22237)) p33427x0_1 p33427x1_2
private theorem p33427x2_3 : Sum (page 33427) 64 32 (-28340) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33427x3_4 : Sum (page 33427) 96 32 20113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33427x4_5 : Sum (page 33427) 128 1 6352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33427x3_5 : Sum (page 33427) 96 33 26465 := join (a:=96) (n:=32) (m:=1) (z:=20113) (w:=6352) p33427x3_4 p33427x4_5
private theorem p33427x2_5 : Sum (page 33427) 64 65 (-1875) := join (a:=64) (n:=32) (m:=33) (z:=(-28340)) (w:=26465) p33427x2_3 p33427x3_5
private theorem p33427x0_5 : Sum (page 33427) 0 129 3430 := join (a:=0) (n:=64) (m:=65) (z:=5305) (w:=(-1875)) p33427x0_2 p33427x2_5
private theorem r33427 : Mixed 33427 33428 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1621)) (t:=3430) (by decide +kernel) s33427x0_2 p33427x0_5 (by decide +kernel))
private theorem g33427 : Mixed 33428 33457 := from_sparse (skip_interval (n:=29) (w:=0x1002808a204058081a08018080a041a8080620038083a04048088608328080604) (by decide +kernel))
private theorem s33457x0_1 : Sum (candidate 33457) 1 192 282 := checked (by decide +kernel)
private theorem s33457x1_2 : Sum (candidate 33457) 193 34 (-1965) := checked (by decide +kernel)
private theorem s33457x0_2 : Sum (candidate 33457) 1 226 (-1683) := join (a:=1) (n:=192) (m:=34) (z:=282) (w:=(-1965)) s33457x0_1 s33457x1_2
private theorem p33457x0_1 : Sum (page 33457) 0 32 27472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33457x1_2 : Sum (page 33457) 32 32 (-22128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33457x0_2 : Sum (page 33457) 0 64 5344 := join (a:=0) (n:=32) (m:=32) (z:=27472) (w:=(-22128)) p33457x0_1 p33457x1_2
private theorem p33457x2_3 : Sum (page 33457) 64 32 (-28256) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33457x3_4 : Sum (page 33457) 96 32 20056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33457x4_5 : Sum (page 33457) 128 1 6348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33457x3_5 : Sum (page 33457) 96 33 26404 := join (a:=96) (n:=32) (m:=1) (z:=20056) (w:=6348) p33457x3_4 p33457x4_5
private theorem p33457x2_5 : Sum (page 33457) 64 65 (-1852) := join (a:=64) (n:=32) (m:=33) (z:=(-28256)) (w:=26404) p33457x2_3 p33457x3_5
private theorem p33457x0_5 : Sum (page 33457) 0 129 3492 := join (a:=0) (n:=64) (m:=65) (z:=5344) (w:=(-1852)) p33457x0_2 p33457x2_5
private theorem r33457 : Mixed 33457 33458 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1683)) (t:=3492) (by decide +kernel) s33457x0_2 p33457x0_5 (by decide +kernel))
private theorem g33457 : Mixed 33458 33461 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s33461x0_1 : Sum (candidate 33461) 1 192 306 := checked (by decide +kernel)
private theorem s33461x1_2 : Sum (candidate 33461) 193 34 (-1941) := checked (by decide +kernel)
private theorem s33461x0_2 : Sum (candidate 33461) 1 226 (-1635) := join (a:=1) (n:=192) (m:=34) (z:=306) (w:=(-1941)) s33461x0_1 s33461x1_2
private theorem p33461x0_1 : Sum (page 33461) 0 32 27514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33461x1_2 : Sum (page 33461) 32 32 (-22161) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33461x0_2 : Sum (page 33461) 0 64 5353 := join (a:=0) (n:=32) (m:=32) (z:=27514) (w:=(-22161)) p33461x0_1 p33461x1_2
private theorem p33461x2_3 : Sum (page 33461) 64 32 (-28325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33461x3_4 : Sum (page 33461) 96 32 20069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33461x4_5 : Sum (page 33461) 128 1 6347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33461x3_5 : Sum (page 33461) 96 33 26416 := join (a:=96) (n:=32) (m:=1) (z:=20069) (w:=6347) p33461x3_4 p33461x4_5
private theorem p33461x2_5 : Sum (page 33461) 64 65 (-1909) := join (a:=64) (n:=32) (m:=33) (z:=(-28325)) (w:=26416) p33461x2_3 p33461x3_5
private theorem p33461x0_5 : Sum (page 33461) 0 129 3444 := join (a:=0) (n:=64) (m:=65) (z:=5353) (w:=(-1909)) p33461x0_2 p33461x2_5
private theorem r33461 : Mixed 33461 33462 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1635)) (t:=3444) (by decide +kernel) s33461x0_2 p33461x0_5 (by decide +kernel))
private theorem g33461 : Mixed 33462 33469 := from_sparse (skip_interval (n:=7) (w:=0x10620201820da02) (by decide +kernel))
private theorem s33469x0_1 : Sum (candidate 33469) 1 192 330 := checked (by decide +kernel)
private theorem s33469x1_2 : Sum (candidate 33469) 193 34 (-1940) := checked (by decide +kernel)
private theorem s33469x0_2 : Sum (candidate 33469) 1 226 (-1610) := join (a:=1) (n:=192) (m:=34) (z:=330) (w:=(-1940)) s33469x0_1 s33469x1_2
private theorem p33469x0_1 : Sum (page 33469) 0 32 27466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33469x1_2 : Sum (page 33469) 32 32 (-22227) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33469x0_2 : Sum (page 33469) 0 64 5239 := join (a:=0) (n:=32) (m:=32) (z:=27466) (w:=(-22227)) p33469x0_1 p33469x1_2
private theorem p33469x2_3 : Sum (page 33469) 64 32 (-28267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33469x3_4 : Sum (page 33469) 96 32 20101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33469x4_5 : Sum (page 33469) 128 1 6346 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33469x3_5 : Sum (page 33469) 96 33 26447 := join (a:=96) (n:=32) (m:=1) (z:=20101) (w:=6346) p33469x3_4 p33469x4_5
private theorem p33469x2_5 : Sum (page 33469) 64 65 (-1820) := join (a:=64) (n:=32) (m:=33) (z:=(-28267)) (w:=26447) p33469x2_3 p33469x3_5
private theorem p33469x0_5 : Sum (page 33469) 0 129 3419 := join (a:=0) (n:=64) (m:=65) (z:=5239) (w:=(-1820)) p33469x0_2 p33469x2_5
private theorem r33469 : Mixed 33469 33470 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1610)) (t:=3419) (by decide +kernel) s33469x0_2 p33469x0_5 (by decide +kernel))
private theorem g33469 : Mixed 33470 33479 := from_sparse (skip_interval (n:=9) (w:=0x2018103202059001202) (by decide +kernel))
private theorem s33479x0_1 : Sum (candidate 33479) 1 192 278 := checked (by decide +kernel)
private theorem s33479x1_2 : Sum (candidate 33479) 193 34 (-1958) := checked (by decide +kernel)
private theorem s33479x0_2 : Sum (candidate 33479) 1 226 (-1680) := join (a:=1) (n:=192) (m:=34) (z:=278) (w:=(-1958)) s33479x0_1 s33479x1_2
private theorem p33479x0_1 : Sum (page 33479) 0 32 27513 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33479x1_2 : Sum (page 33479) 32 32 (-22159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33479x0_2 : Sum (page 33479) 0 64 5354 := join (a:=0) (n:=32) (m:=32) (z:=27513) (w:=(-22159)) p33479x0_1 p33479x1_2
private theorem p33479x2_3 : Sum (page 33479) 64 32 (-28292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33479x3_4 : Sum (page 33479) 96 32 20076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33479x4_5 : Sum (page 33479) 128 1 6351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33479x3_5 : Sum (page 33479) 96 33 26427 := join (a:=96) (n:=32) (m:=1) (z:=20076) (w:=6351) p33479x3_4 p33479x4_5
private theorem p33479x2_5 : Sum (page 33479) 64 65 (-1865) := join (a:=64) (n:=32) (m:=33) (z:=(-28292)) (w:=26427) p33479x2_3 p33479x3_5
private theorem p33479x0_5 : Sum (page 33479) 0 129 3489 := join (a:=0) (n:=64) (m:=65) (z:=5354) (w:=(-1865)) p33479x0_2 p33479x2_5
private theorem r33479 : Mixed 33479 33480 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1680)) (t:=3489) (by decide +kernel) s33479x0_2 p33479x0_5 (by decide +kernel))
private theorem g33479 : Mixed 33480 33487 := from_sparse (skip_interval (n:=7) (w:=0x80a04018080e08) (by decide +kernel))
private theorem s33487x0_1 : Sum (candidate 33487) 1 192 361 := checked (by decide +kernel)
private theorem s33487x1_2 : Sum (candidate 33487) 193 34 (-1968) := checked (by decide +kernel)
private theorem s33487x0_2 : Sum (candidate 33487) 1 226 (-1607) := join (a:=1) (n:=192) (m:=34) (z:=361) (w:=(-1968)) s33487x0_1 s33487x1_2
private theorem p33487x0_1 : Sum (page 33487) 0 32 27487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33487x1_2 : Sum (page 33487) 32 32 (-22198) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33487x0_2 : Sum (page 33487) 0 64 5289 := join (a:=0) (n:=32) (m:=32) (z:=27487) (w:=(-22198)) p33487x0_1 p33487x1_2
private theorem p33487x2_3 : Sum (page 33487) 64 32 (-28317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33487x3_4 : Sum (page 33487) 96 32 20090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33487x4_5 : Sum (page 33487) 128 1 6354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33487x3_5 : Sum (page 33487) 96 33 26444 := join (a:=96) (n:=32) (m:=1) (z:=20090) (w:=6354) p33487x3_4 p33487x4_5
private theorem p33487x2_5 : Sum (page 33487) 64 65 (-1873) := join (a:=64) (n:=32) (m:=33) (z:=(-28317)) (w:=26444) p33487x2_3 p33487x3_5
private theorem p33487x0_5 : Sum (page 33487) 0 129 3416 := join (a:=0) (n:=64) (m:=65) (z:=5289) (w:=(-1873)) p33487x0_2 p33487x2_5
private theorem r33487 : Mixed 33487 33488 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1607)) (t:=3416) (by decide +kernel) s33487x0_2 p33487x0_5 (by decide +kernel))
private theorem g33487 : Mixed 33488 33493 := from_sparse (skip_interval (n:=5) (w:=0x4358081210) (by decide +kernel))
private theorem s33493x0_1 : Sum (candidate 33493) 1 192 304 := checked (by decide +kernel)
private theorem s33493x1_2 : Sum (candidate 33493) 193 34 (-1991) := checked (by decide +kernel)
private theorem s33493x0_2 : Sum (candidate 33493) 1 226 (-1687) := join (a:=1) (n:=192) (m:=34) (z:=304) (w:=(-1991)) s33493x0_1 s33493x1_2
private theorem p33493x0_1 : Sum (page 33493) 0 32 27481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33493x1_2 : Sum (page 33493) 32 32 (-22147) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33493x0_2 : Sum (page 33493) 0 64 5334 := join (a:=0) (n:=32) (m:=32) (z:=27481) (w:=(-22147)) p33493x0_1 p33493x1_2
private theorem p33493x2_3 : Sum (page 33493) 64 32 (-28245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33493x3_4 : Sum (page 33493) 96 32 20057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33493x4_5 : Sum (page 33493) 128 1 6350 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33493x3_5 : Sum (page 33493) 96 33 26407 := join (a:=96) (n:=32) (m:=1) (z:=20057) (w:=6350) p33493x3_4 p33493x4_5
private theorem p33493x2_5 : Sum (page 33493) 64 65 (-1838) := join (a:=64) (n:=32) (m:=33) (z:=(-28245)) (w:=26407) p33493x2_3 p33493x3_5
private theorem p33493x0_5 : Sum (page 33493) 0 129 3496 := join (a:=0) (n:=64) (m:=65) (z:=5334) (w:=(-1838)) p33493x0_2 p33493x2_5
private theorem r33493 : Mixed 33493 33494 := rect_one (certify (K:=226) (blocks:=129) (s:=(-1687)) (t:=3496) (by decide +kernel) s33493x0_2 p33493x0_5 (by decide +kernel))
private theorem g33493 : Mixed 33494 33503 := from_sparse (skip_interval (n:=9) (w:=0x2018111602098200602) (by decide +kernel))
private theorem s33503x0_1 : Sum (candidate 33503) 1 192 312 := checked (by decide +kernel)
private theorem s33503x1_2 : Sum (candidate 33503) 193 33 (-1999) := checked (by decide +kernel)
private theorem s33503x0_2 : Sum (candidate 33503) 1 225 (-1687) := join (a:=1) (n:=192) (m:=33) (z:=312) (w:=(-1999)) s33503x0_1 s33503x1_2
private theorem p33503x0_1 : Sum (page 33503) 0 32 27507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33503x1_2 : Sum (page 33503) 32 32 (-22152) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33503x0_2 : Sum (page 33503) 0 64 5355 := join (a:=0) (n:=32) (m:=32) (z:=27507) (w:=(-22152)) p33503x0_1 p33503x1_2
private theorem p33503x2_3 : Sum (page 33503) 64 32 (-28273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33503x3_4 : Sum (page 33503) 96 32 20059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33503x4_5 : Sum (page 33503) 128 1 6347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33503x3_5 : Sum (page 33503) 96 33 26406 := join (a:=96) (n:=32) (m:=1) (z:=20059) (w:=6347) p33503x3_4 p33503x4_5
private theorem p33503x2_5 : Sum (page 33503) 64 65 (-1867) := join (a:=64) (n:=32) (m:=33) (z:=(-28273)) (w:=26406) p33503x2_3 p33503x3_5
private theorem p33503x0_5 : Sum (page 33503) 0 129 3488 := join (a:=0) (n:=64) (m:=65) (z:=5355) (w:=(-1867)) p33503x0_2 p33503x2_5
private theorem r33503 : Mixed 33503 33504 := rect_one (certify (K:=225) (blocks:=129) (s:=(-1687)) (t:=3488) (by decide +kernel) s33503x0_2 p33503x0_5 (by decide +kernel))
private theorem g33503 : Mixed 33504 33521 := from_sparse (skip_interval (n:=17) (w:=0x1001808f2040280806080b8080e040d8080a20) (by decide +kernel))
private theorem s33521x0_1 : Sum (candidate 33521) 1 192 287 := checked (by decide +kernel)
private theorem s33521x1_2 : Sum (candidate 33521) 193 35 (-1960) := checked (by decide +kernel)
private theorem s33521x0_2 : Sum (candidate 33521) 1 227 (-1673) := join (a:=1) (n:=192) (m:=35) (z:=287) (w:=(-1960)) s33521x0_1 s33521x1_2
private theorem p33521x0_1 : Sum (page 33521) 0 32 27402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33521x1_2 : Sum (page 33521) 32 32 (-22062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33521x0_2 : Sum (page 33521) 0 64 5340 := join (a:=0) (n:=32) (m:=32) (z:=27402) (w:=(-22062)) p33521x0_1 p33521x1_2
private theorem p33521x2_3 : Sum (page 33521) 64 32 (-28283) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33521x3_4 : Sum (page 33521) 96 32 20077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33521x2_4 : Sum (page 33521) 64 64 (-8206) := join (a:=64) (n:=32) (m:=32) (z:=(-28283)) (w:=20077) p33521x2_3 p33521x3_4
private theorem p33521x0_4 : Sum (page 33521) 0 128 (-2866) := join (a:=0) (n:=64) (m:=64) (z:=5340) (w:=(-8206)) p33521x0_2 p33521x2_4
private theorem r33521 : Mixed 33521 33522 := rect_one (certify (K:=227) (blocks:=128) (s:=(-1673)) (t:=(-2866)) (by decide +kernel) s33521x0_2 p33521x0_4 (by decide +kernel))
private theorem g33521 : Mixed 33522 33529 := from_sparse (skip_interval (n:=7) (w:=0x201a02048100e02) (by decide +kernel))
private theorem s33529x0_1 : Sum (candidate 33529) 1 192 324 := checked (by decide +kernel)
private theorem s33529x1_2 : Sum (candidate 33529) 193 35 (-1979) := checked (by decide +kernel)
private theorem s33529x0_2 : Sum (candidate 33529) 1 227 (-1655) := join (a:=1) (n:=192) (m:=35) (z:=324) (w:=(-1979)) s33529x0_1 s33529x1_2
private theorem p33529x0_1 : Sum (page 33529) 0 32 27490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33529x1_2 : Sum (page 33529) 32 32 (-22191) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33529x0_2 : Sum (page 33529) 0 64 5299 := join (a:=0) (n:=32) (m:=32) (z:=27490) (w:=(-22191)) p33529x0_1 p33529x1_2
private theorem p33529x2_3 : Sum (page 33529) 64 32 (-28255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33529x3_4 : Sum (page 33529) 96 32 20072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33529x2_4 : Sum (page 33529) 64 64 (-8183) := join (a:=64) (n:=32) (m:=32) (z:=(-28255)) (w:=20072) p33529x2_3 p33529x3_4
private theorem p33529x0_4 : Sum (page 33529) 0 128 (-2884) := join (a:=0) (n:=64) (m:=64) (z:=5299) (w:=(-8183)) p33529x0_2 p33529x2_4
private theorem r33529 : Mixed 33529 33530 := rect_one (certify (K:=227) (blocks:=128) (s:=(-1655)) (t:=(-2884)) (by decide +kernel) s33529x0_2 p33529x0_4 (by decide +kernel))
private theorem g33529 : Mixed 33530 33533 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s33533x0_1 : Sum (candidate 33533) 1 192 306 := checked (by decide +kernel)
private theorem s33533x1_2 : Sum (candidate 33533) 193 35 (-1983) := checked (by decide +kernel)
private theorem s33533x0_2 : Sum (candidate 33533) 1 227 (-1677) := join (a:=1) (n:=192) (m:=35) (z:=306) (w:=(-1983)) s33533x0_1 s33533x1_2
private theorem p33533x0_1 : Sum (page 33533) 0 32 27502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33533x1_2 : Sum (page 33533) 32 32 (-22187) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33533x0_2 : Sum (page 33533) 0 64 5315 := join (a:=0) (n:=32) (m:=32) (z:=27502) (w:=(-22187)) p33533x0_1 p33533x1_2
private theorem p33533x2_3 : Sum (page 33533) 64 32 (-28244) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33533x3_4 : Sum (page 33533) 96 32 20067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33533x2_4 : Sum (page 33533) 64 64 (-8177) := join (a:=64) (n:=32) (m:=32) (z:=(-28244)) (w:=20067) p33533x2_3 p33533x3_4
private theorem p33533x0_4 : Sum (page 33533) 0 128 (-2862) := join (a:=0) (n:=64) (m:=64) (z:=5315) (w:=(-8177)) p33533x0_2 p33533x2_4
private theorem r33533 : Mixed 33533 33534 := rect_one (certify (K:=227) (blocks:=128) (s:=(-1677)) (t:=(-2862)) (by decide +kernel) s33533x0_2 p33533x0_4 (by decide +kernel))
private theorem g33533 : Mixed 33534 33547 := from_sparse (skip_interval (n:=13) (w:=0x202820120208810160201a0c0a02) (by decide +kernel))
private theorem s33547x0_1 : Sum (candidate 33547) 1 192 342 := checked (by decide +kernel)
private theorem s33547x1_2 : Sum (candidate 33547) 193 35 (-1989) := checked (by decide +kernel)
private theorem s33547x0_2 : Sum (candidate 33547) 1 227 (-1647) := join (a:=1) (n:=192) (m:=35) (z:=342) (w:=(-1989)) s33547x0_1 s33547x1_2
private theorem p33547x0_1 : Sum (page 33547) 0 32 27429 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33547x1_2 : Sum (page 33547) 32 32 (-22108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33547x0_2 : Sum (page 33547) 0 64 5321 := join (a:=0) (n:=32) (m:=32) (z:=27429) (w:=(-22108)) p33547x0_1 p33547x1_2
private theorem p33547x2_3 : Sum (page 33547) 64 32 (-28190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33547x3_4 : Sum (page 33547) 96 32 19977 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33547x2_4 : Sum (page 33547) 64 64 (-8213) := join (a:=64) (n:=32) (m:=32) (z:=(-28190)) (w:=19977) p33547x2_3 p33547x3_4
private theorem p33547x0_4 : Sum (page 33547) 0 128 (-2892) := join (a:=0) (n:=64) (m:=64) (z:=5321) (w:=(-8213)) p33547x0_2 p33547x2_4
private theorem r33547 : Mixed 33547 33548 := rect_one (certify (K:=227) (blocks:=128) (s:=(-1647)) (t:=(-2892)) (by decide +kernel) s33547x0_2 p33547x0_4 (by decide +kernel))
private theorem g33547 : Mixed 33548 33563 := from_sparse (skip_interval (n:=15) (w:=0x83608128082e04018081a10038080604) (by decide +kernel))
private theorem s33563x0_1 : Sum (candidate 33563) 1 192 264 := checked (by decide +kernel)
private theorem s33563x1_2 : Sum (candidate 33563) 193 35 (-1917) := checked (by decide +kernel)
private theorem s33563x0_2 : Sum (candidate 33563) 1 227 (-1653) := join (a:=1) (n:=192) (m:=35) (z:=264) (w:=(-1917)) s33563x0_1 s33563x1_2
private theorem p33563x0_1 : Sum (page 33563) 0 32 27426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33563x1_2 : Sum (page 33563) 32 32 (-22091) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33563x0_2 : Sum (page 33563) 0 64 5335 := join (a:=0) (n:=32) (m:=32) (z:=27426) (w:=(-22091)) p33563x0_1 p33563x1_2
private theorem p33563x2_3 : Sum (page 33563) 64 32 (-28199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33563x3_4 : Sum (page 33563) 96 32 19978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33563x2_4 : Sum (page 33563) 64 64 (-8221) := join (a:=64) (n:=32) (m:=32) (z:=(-28199)) (w:=19978) p33563x2_3 p33563x3_4
private theorem p33563x0_4 : Sum (page 33563) 0 128 (-2886) := join (a:=0) (n:=64) (m:=64) (z:=5335) (w:=(-8221)) p33563x0_2 p33563x2_4
private theorem r33563 : Mixed 33563 33564 := rect_one (certify (K:=227) (blocks:=128) (s:=(-1653)) (t:=(-2886)) (by decide +kernel) s33563x0_2 p33563x0_4 (by decide +kernel))
private theorem g33563 : Mixed 33564 33569 := from_sparse (skip_interval (n:=5) (w:=0x20018080a04) (by decide +kernel))
private theorem s33569x0_1 : Sum (candidate 33569) 1 192 294 := checked (by decide +kernel)
private theorem s33569x1_2 : Sum (candidate 33569) 193 35 (-1900) := checked (by decide +kernel)
private theorem s33569x0_2 : Sum (candidate 33569) 1 227 (-1606) := join (a:=1) (n:=192) (m:=35) (z:=294) (w:=(-1900)) s33569x0_1 s33569x1_2
private theorem p33569x0_1 : Sum (page 33569) 0 32 27419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33569x1_2 : Sum (page 33569) 32 32 (-22110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33569x0_2 : Sum (page 33569) 0 64 5309 := join (a:=0) (n:=32) (m:=32) (z:=27419) (w:=(-22110)) p33569x0_1 p33569x1_2
private theorem p33569x2_3 : Sum (page 33569) 64 32 (-28212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33569x3_4 : Sum (page 33569) 96 32 19970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33569x2_4 : Sum (page 33569) 64 64 (-8242) := join (a:=64) (n:=32) (m:=32) (z:=(-28212)) (w:=19970) p33569x2_3 p33569x3_4
private theorem p33569x0_4 : Sum (page 33569) 0 128 (-2933) := join (a:=0) (n:=64) (m:=64) (z:=5309) (w:=(-8242)) p33569x0_2 p33569x2_4
private theorem r33569 : Mixed 33569 33570 := rect_one (certify (K:=227) (blocks:=128) (s:=(-1606)) (t:=(-2933)) (by decide +kernel) s33569x0_2 p33569x0_4 (by decide +kernel))
private theorem g33569 : Mixed 33570 33577 := from_sparse (skip_interval (n:=7) (w:=0x203202018107602) (by decide +kernel))
private theorem s33577x0_1 : Sum (candidate 33577) 1 192 263 := checked (by decide +kernel)
private theorem s33577x1_2 : Sum (candidate 33577) 193 35 (-1933) := checked (by decide +kernel)
private theorem s33577x0_2 : Sum (candidate 33577) 1 227 (-1670) := join (a:=1) (n:=192) (m:=35) (z:=263) (w:=(-1933)) s33577x0_1 s33577x1_2
private theorem p33577x0_1 : Sum (page 33577) 0 32 27373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33577x1_2 : Sum (page 33577) 32 32 (-22040) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33577x0_2 : Sum (page 33577) 0 64 5333 := join (a:=0) (n:=32) (m:=32) (z:=27373) (w:=(-22040)) p33577x0_1 p33577x1_2
private theorem p33577x2_3 : Sum (page 33577) 64 32 (-28165) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33577x3_4 : Sum (page 33577) 96 32 19963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33577x2_4 : Sum (page 33577) 64 64 (-8202) := join (a:=64) (n:=32) (m:=32) (z:=(-28165)) (w:=19963) p33577x2_3 p33577x3_4
private theorem p33577x0_4 : Sum (page 33577) 0 128 (-2869) := join (a:=0) (n:=64) (m:=64) (z:=5333) (w:=(-8202)) p33577x0_2 p33577x2_4
private theorem r33577 : Mixed 33577 33578 := rect_one (certify (K:=227) (blocks:=128) (s:=(-1670)) (t:=(-2869)) (by decide +kernel) s33577x0_2 p33577x0_4 (by decide +kernel))
private theorem g33577 : Mixed 33578 33581 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s33581x0_1 : Sum (candidate 33581) 1 192 262 := checked (by decide +kernel)
private theorem s33581x1_2 : Sum (candidate 33581) 193 35 (-1923) := checked (by decide +kernel)
private theorem s33581x0_2 : Sum (candidate 33581) 1 227 (-1661) := join (a:=1) (n:=192) (m:=35) (z:=262) (w:=(-1923)) s33581x0_1 s33581x1_2
private theorem p33581x0_1 : Sum (page 33581) 0 32 27397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33581x1_2 : Sum (page 33581) 32 32 (-22049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33581x0_2 : Sum (page 33581) 0 64 5348 := join (a:=0) (n:=32) (m:=32) (z:=27397) (w:=(-22049)) p33581x0_1 p33581x1_2
private theorem p33581x2_3 : Sum (page 33581) 64 32 (-28211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33581x3_4 : Sum (page 33581) 96 32 19985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33581x2_4 : Sum (page 33581) 64 64 (-8226) := join (a:=64) (n:=32) (m:=32) (z:=(-28211)) (w:=19985) p33581x2_3 p33581x3_4
private theorem p33581x0_4 : Sum (page 33581) 0 128 (-2878) := join (a:=0) (n:=64) (m:=64) (z:=5348) (w:=(-8226)) p33581x0_2 p33581x2_4
private theorem r33581 : Mixed 33581 33582 := rect_one (certify (K:=227) (blocks:=128) (s:=(-1661)) (t:=(-2878)) (by decide +kernel) s33581x0_2 p33581x0_4 (by decide +kernel))
private theorem g33581 : Mixed 33582 33587 := from_sparse (skip_interval (n:=5) (w:=0x2018401602) (by decide +kernel))
private theorem s33587x0_1 : Sum (candidate 33587) 1 192 265 := checked (by decide +kernel)
private theorem s33587x1_2 : Sum (candidate 33587) 193 35 (-1925) := checked (by decide +kernel)
private theorem s33587x0_2 : Sum (candidate 33587) 1 227 (-1660) := join (a:=1) (n:=192) (m:=35) (z:=265) (w:=(-1925)) s33587x0_1 s33587x1_2
private theorem p33587x0_1 : Sum (page 33587) 0 32 27440 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33587x1_2 : Sum (page 33587) 32 32 (-22089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33587x0_2 : Sum (page 33587) 0 64 5351 := join (a:=0) (n:=32) (m:=32) (z:=27440) (w:=(-22089)) p33587x0_1 p33587x1_2
private theorem p33587x2_3 : Sum (page 33587) 64 32 (-28220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33587x3_4 : Sum (page 33587) 96 32 19990 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33587x2_4 : Sum (page 33587) 64 64 (-8230) := join (a:=64) (n:=32) (m:=32) (z:=(-28220)) (w:=19990) p33587x2_3 p33587x3_4
private theorem p33587x0_4 : Sum (page 33587) 0 128 (-2879) := join (a:=0) (n:=64) (m:=64) (z:=5351) (w:=(-8230)) p33587x0_2 p33587x2_4
private theorem r33587 : Mixed 33587 33588 := rect_one (certify (K:=227) (blocks:=128) (s:=(-1660)) (t:=(-2879)) (by decide +kernel) s33587x0_2 p33587x0_4 (by decide +kernel))
private theorem g33587 : Mixed 33588 33589 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s33589x0_1 : Sum (candidate 33589) 1 192 322 := checked (by decide +kernel)
private theorem s33589x1_2 : Sum (candidate 33589) 193 35 (-1920) := checked (by decide +kernel)
private theorem s33589x0_2 : Sum (candidate 33589) 1 227 (-1598) := join (a:=1) (n:=192) (m:=35) (z:=322) (w:=(-1920)) s33589x0_1 s33589x1_2
private theorem p33589x0_1 : Sum (page 33589) 0 32 27435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33589x1_2 : Sum (page 33589) 32 32 (-22092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33589x0_2 : Sum (page 33589) 0 64 5343 := join (a:=0) (n:=32) (m:=32) (z:=27435) (w:=(-22092)) p33589x0_1 p33589x1_2
private theorem p33589x2_3 : Sum (page 33589) 64 32 (-28266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33589x3_4 : Sum (page 33589) 96 32 19982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33589x2_4 : Sum (page 33589) 64 64 (-8284) := join (a:=64) (n:=32) (m:=32) (z:=(-28266)) (w:=19982) p33589x2_3 p33589x3_4
private theorem p33589x0_4 : Sum (page 33589) 0 128 (-2941) := join (a:=0) (n:=64) (m:=64) (z:=5343) (w:=(-8284)) p33589x0_2 p33589x2_4
private theorem r33589 : Mixed 33589 33590 := rect_one (certify (K:=227) (blocks:=128) (s:=(-1598)) (t:=(-2941)) (by decide +kernel) s33589x0_2 p33589x0_4 (by decide +kernel))
private theorem g33589 : Mixed 33590 33599 := from_sparse (skip_interval (n:=9) (w:=0x2048100a02038200602) (by decide +kernel))
private theorem s33599x0_1 : Sum (candidate 33599) 1 192 261 := checked (by decide +kernel)
private theorem s33599x1_2 : Sum (candidate 33599) 193 35 (-1901) := checked (by decide +kernel)
private theorem s33599x0_2 : Sum (candidate 33599) 1 227 (-1640) := join (a:=1) (n:=192) (m:=35) (z:=261) (w:=(-1901)) s33599x0_1 s33599x1_2
private theorem p33599x0_1 : Sum (page 33599) 0 32 27470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33599x1_2 : Sum (page 33599) 32 32 (-22179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33599x0_2 : Sum (page 33599) 0 64 5291 := join (a:=0) (n:=32) (m:=32) (z:=27470) (w:=(-22179)) p33599x0_1 p33599x1_2
private theorem p33599x2_3 : Sum (page 33599) 64 32 (-28219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33599x3_4 : Sum (page 33599) 96 32 20029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33599x2_4 : Sum (page 33599) 64 64 (-8190) := join (a:=64) (n:=32) (m:=32) (z:=(-28219)) (w:=20029) p33599x2_3 p33599x3_4
private theorem p33599x0_4 : Sum (page 33599) 0 128 (-2899) := join (a:=0) (n:=64) (m:=64) (z:=5291) (w:=(-8190)) p33599x0_2 p33599x2_4
private theorem r33599 : Mixed 33599 33600 := rect_one (certify (K:=227) (blocks:=128) (s:=(-1640)) (t:=(-2899)) (by decide +kernel) s33599x0_2 p33599x0_4 (by decide +kernel))
private theorem g33599 : Mixed 33600 33601 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s33601x0_1 : Sum (candidate 33601) 1 192 297 := checked (by decide +kernel)
private theorem s33601x1_2 : Sum (candidate 33601) 193 35 (-1905) := checked (by decide +kernel)
private theorem s33601x0_2 : Sum (candidate 33601) 1 227 (-1608) := join (a:=1) (n:=192) (m:=35) (z:=297) (w:=(-1905)) s33601x0_1 s33601x1_2
private theorem p33601x0_1 : Sum (page 33601) 0 32 27441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33601x1_2 : Sum (page 33601) 32 32 (-22156) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33601x0_2 : Sum (page 33601) 0 64 5285 := join (a:=0) (n:=32) (m:=32) (z:=27441) (w:=(-22156)) p33601x0_1 p33601x1_2
private theorem p33601x2_3 : Sum (page 33601) 64 32 (-28229) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33601x3_4 : Sum (page 33601) 96 32 20013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33601x2_4 : Sum (page 33601) 64 64 (-8216) := join (a:=64) (n:=32) (m:=32) (z:=(-28229)) (w:=20013) p33601x2_3 p33601x3_4
private theorem p33601x0_4 : Sum (page 33601) 0 128 (-2931) := join (a:=0) (n:=64) (m:=64) (z:=5285) (w:=(-8216)) p33601x0_2 p33601x2_4
private theorem r33601 : Mixed 33601 33602 := rect_one (certify (K:=227) (blocks:=128) (s:=(-1608)) (t:=(-2931)) (by decide +kernel) s33601x0_2 p33601x0_4 (by decide +kernel))
private theorem g33601 : Mixed 33602 33613 := from_sparse (skip_interval (n:=11) (w:=0x102602018200e02028100602) (by decide +kernel))
private theorem s33613x0_1 : Sum (candidate 33613) 1 192 241 := checked (by decide +kernel)
private theorem s33613x1_2 : Sum (candidate 33613) 193 34 (-1892) := checked (by decide +kernel)
private theorem s33613x0_2 : Sum (candidate 33613) 1 226 (-1651) := join (a:=1) (n:=192) (m:=34) (z:=241) (w:=(-1892)) s33613x0_1 s33613x1_2
private theorem p33613x0_1 : Sum (page 33613) 0 32 27382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33613x1_2 : Sum (page 33613) 32 32 (-22093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33613x0_2 : Sum (page 33613) 0 64 5289 := join (a:=0) (n:=32) (m:=32) (z:=27382) (w:=(-22093)) p33613x0_1 p33613x1_2
private theorem p33613x2_3 : Sum (page 33613) 64 32 (-28179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33613x3_4 : Sum (page 33613) 96 32 20022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33613x2_4 : Sum (page 33613) 64 64 (-8157) := join (a:=64) (n:=32) (m:=32) (z:=(-28179)) (w:=20022) p33613x2_3 p33613x3_4
private theorem p33613x0_4 : Sum (page 33613) 0 128 (-2868) := join (a:=0) (n:=64) (m:=64) (z:=5289) (w:=(-8157)) p33613x0_2 p33613x2_4
private theorem r33613 : Mixed 33613 33614 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1651)) (t:=(-2868)) (by decide +kernel) s33613x0_2 p33613x0_4 (by decide +kernel))
private theorem g33613 : Mixed 33614 33617 := from_sparse (skip_interval (n:=3) (w:=0x40a202) (by decide +kernel))
private theorem s33617x0_1 : Sum (candidate 33617) 1 192 227 := checked (by decide +kernel)
private theorem s33617x1_2 : Sum (candidate 33617) 193 34 (-1875) := checked (by decide +kernel)
private theorem s33617x0_2 : Sum (candidate 33617) 1 226 (-1648) := join (a:=1) (n:=192) (m:=34) (z:=227) (w:=(-1875)) s33617x0_1 s33617x1_2
private theorem p33617x0_1 : Sum (page 33617) 0 32 27386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33617x1_2 : Sum (page 33617) 32 32 (-22131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33617x0_2 : Sum (page 33617) 0 64 5255 := join (a:=0) (n:=32) (m:=32) (z:=27386) (w:=(-22131)) p33617x0_1 p33617x1_2
private theorem p33617x2_3 : Sum (page 33617) 64 32 (-28156) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33617x3_4 : Sum (page 33617) 96 32 20030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33617x2_4 : Sum (page 33617) 64 64 (-8126) := join (a:=64) (n:=32) (m:=32) (z:=(-28156)) (w:=20030) p33617x2_3 p33617x3_4
private theorem p33617x0_4 : Sum (page 33617) 0 128 (-2871) := join (a:=0) (n:=64) (m:=64) (z:=5255) (w:=(-8126)) p33617x0_2 p33617x2_4
private theorem r33617 : Mixed 33617 33618 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1648)) (t:=(-2871)) (by decide +kernel) s33617x0_2 p33617x0_4 (by decide +kernel))
private theorem g33617 : Mixed 33618 33619 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s33619x0_1 : Sum (candidate 33619) 1 192 177 := checked (by decide +kernel)
private theorem s33619x1_2 : Sum (candidate 33619) 193 34 (-1878) := checked (by decide +kernel)
private theorem s33619x0_2 : Sum (candidate 33619) 1 226 (-1701) := join (a:=1) (n:=192) (m:=34) (z:=177) (w:=(-1878)) s33619x0_1 s33619x1_2
private theorem p33619x0_1 : Sum (page 33619) 0 32 27377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33619x1_2 : Sum (page 33619) 32 32 (-22061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33619x0_2 : Sum (page 33619) 0 64 5316 := join (a:=0) (n:=32) (m:=32) (z:=27377) (w:=(-22061)) p33619x0_1 p33619x1_2
private theorem p33619x2_3 : Sum (page 33619) 64 32 (-28156) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33619x3_4 : Sum (page 33619) 96 32 20022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33619x2_4 : Sum (page 33619) 64 64 (-8134) := join (a:=64) (n:=32) (m:=32) (z:=(-28156)) (w:=20022) p33619x2_3 p33619x3_4
private theorem p33619x0_4 : Sum (page 33619) 0 128 (-2818) := join (a:=0) (n:=64) (m:=64) (z:=5316) (w:=(-8134)) p33619x0_2 p33619x2_4
private theorem r33619 : Mixed 33619 33620 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1701)) (t:=(-2818)) (by decide +kernel) s33619x0_2 p33619x0_4 (by decide +kernel))
private theorem g33619 : Mixed 33620 33623 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s33623x0_1 : Sum (candidate 33623) 1 192 160 := checked (by decide +kernel)
private theorem s33623x1_2 : Sum (candidate 33623) 193 34 (-1874) := checked (by decide +kernel)
private theorem s33623x0_2 : Sum (candidate 33623) 1 226 (-1714) := join (a:=1) (n:=192) (m:=34) (z:=160) (w:=(-1874)) s33623x0_1 s33623x1_2
private theorem p33623x0_1 : Sum (page 33623) 0 32 27440 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33623x1_2 : Sum (page 33623) 32 32 (-22098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33623x0_2 : Sum (page 33623) 0 64 5342 := join (a:=0) (n:=32) (m:=32) (z:=27440) (w:=(-22098)) p33623x0_1 p33623x1_2
private theorem p33623x2_3 : Sum (page 33623) 64 32 (-28154) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33623x3_4 : Sum (page 33623) 96 32 20007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33623x2_4 : Sum (page 33623) 64 64 (-8147) := join (a:=64) (n:=32) (m:=32) (z:=(-28154)) (w:=20007) p33623x2_3 p33623x3_4
private theorem p33623x0_4 : Sum (page 33623) 0 128 (-2805) := join (a:=0) (n:=64) (m:=64) (z:=5342) (w:=(-8147)) p33623x0_2 p33623x2_4
private theorem r33623 : Mixed 33623 33624 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1714)) (t:=(-2805)) (by decide +kernel) s33623x0_2 p33623x0_4 (by decide +kernel))
private theorem g33623 : Mixed 33624 33629 := from_sparse (skip_interval (n:=5) (w:=0x401808fa08) (by decide +kernel))
private theorem s33629x0_1 : Sum (candidate 33629) 1 192 96 := checked (by decide +kernel)
private theorem s33629x1_2 : Sum (candidate 33629) 193 34 (-1858) := checked (by decide +kernel)
private theorem s33629x0_2 : Sum (candidate 33629) 1 226 (-1762) := join (a:=1) (n:=192) (m:=34) (z:=96) (w:=(-1858)) s33629x0_1 s33629x1_2
private theorem p33629x0_1 : Sum (page 33629) 0 32 27375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33629x1_2 : Sum (page 33629) 32 32 (-22031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33629x0_2 : Sum (page 33629) 0 64 5344 := join (a:=0) (n:=32) (m:=32) (z:=27375) (w:=(-22031)) p33629x0_1 p33629x1_2
private theorem p33629x2_3 : Sum (page 33629) 64 32 (-28127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33629x3_4 : Sum (page 33629) 96 32 20026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33629x2_4 : Sum (page 33629) 64 64 (-8101) := join (a:=64) (n:=32) (m:=32) (z:=(-28127)) (w:=20026) p33629x2_3 p33629x3_4
private theorem p33629x0_4 : Sum (page 33629) 0 128 (-2757) := join (a:=0) (n:=64) (m:=64) (z:=5344) (w:=(-8101)) p33629x0_2 p33629x2_4
private theorem r33629 : Mixed 33629 33630 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1762)) (t:=(-2757)) (by decide +kernel) s33629x0_2 p33629x0_4 (by decide +kernel))
private theorem g33629 : Mixed 33630 33637 := from_sparse (skip_interval (n:=7) (w:=0x100a02048815202) (by decide +kernel))
private theorem s33637x0_1 : Sum (candidate 33637) 1 192 84 := checked (by decide +kernel)
private theorem s33637x1_2 : Sum (candidate 33637) 193 34 (-1889) := checked (by decide +kernel)
private theorem s33637x0_2 : Sum (candidate 33637) 1 226 (-1805) := join (a:=1) (n:=192) (m:=34) (z:=84) (w:=(-1889)) s33637x0_1 s33637x1_2
private theorem p33637x0_1 : Sum (page 33637) 0 32 27366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33637x1_2 : Sum (page 33637) 32 32 (-22057) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33637x0_2 : Sum (page 33637) 0 64 5309 := join (a:=0) (n:=32) (m:=32) (z:=27366) (w:=(-22057)) p33637x0_1 p33637x1_2
private theorem p33637x2_3 : Sum (page 33637) 64 32 (-28079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33637x3_4 : Sum (page 33637) 96 32 20056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33637x2_4 : Sum (page 33637) 64 64 (-8023) := join (a:=64) (n:=32) (m:=32) (z:=(-28079)) (w:=20056) p33637x2_3 p33637x3_4
private theorem p33637x0_4 : Sum (page 33637) 0 128 (-2714) := join (a:=0) (n:=64) (m:=64) (z:=5309) (w:=(-8023)) p33637x0_2 p33637x2_4
private theorem r33637 : Mixed 33637 33638 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1805)) (t:=(-2714)) (by decide +kernel) s33637x0_2 p33637x0_4 (by decide +kernel))
private theorem g33637 : Mixed 33638 33641 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s33641x0_1 : Sum (candidate 33641) 1 192 136 := checked (by decide +kernel)
private theorem s33641x1_2 : Sum (candidate 33641) 193 34 (-1875) := checked (by decide +kernel)
private theorem s33641x0_2 : Sum (candidate 33641) 1 226 (-1739) := join (a:=1) (n:=192) (m:=34) (z:=136) (w:=(-1875)) s33641x0_1 s33641x1_2
private theorem p33641x0_1 : Sum (page 33641) 0 32 27386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33641x1_2 : Sum (page 33641) 32 32 (-22077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33641x0_2 : Sum (page 33641) 0 64 5309 := join (a:=0) (n:=32) (m:=32) (z:=27386) (w:=(-22077)) p33641x0_1 p33641x1_2
private theorem p33641x2_3 : Sum (page 33641) 64 32 (-28110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33641x3_4 : Sum (page 33641) 96 32 20021 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33641x2_4 : Sum (page 33641) 64 64 (-8089) := join (a:=64) (n:=32) (m:=32) (z:=(-28110)) (w:=20021) p33641x2_3 p33641x3_4
private theorem p33641x0_4 : Sum (page 33641) 0 128 (-2780) := join (a:=0) (n:=64) (m:=64) (z:=5309) (w:=(-8089)) p33641x0_2 p33641x2_4
private theorem r33641 : Mixed 33641 33642 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1739)) (t:=(-2780)) (by decide +kernel) s33641x0_2 p33641x0_4 (by decide +kernel))
private theorem g33641 : Mixed 33642 33647 := from_sparse (skip_interval (n:=5) (w:=0x2018102202) (by decide +kernel))
private theorem s33647x0_1 : Sum (candidate 33647) 1 192 146 := checked (by decide +kernel)
private theorem s33647x1_2 : Sum (candidate 33647) 193 34 (-1887) := checked (by decide +kernel)
private theorem s33647x0_2 : Sum (candidate 33647) 1 226 (-1741) := join (a:=1) (n:=192) (m:=34) (z:=146) (w:=(-1887)) s33647x0_1 s33647x1_2
private theorem p33647x0_1 : Sum (page 33647) 0 32 27323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33647x1_2 : Sum (page 33647) 32 32 (-21997) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33647x0_2 : Sum (page 33647) 0 64 5326 := join (a:=0) (n:=32) (m:=32) (z:=27323) (w:=(-21997)) p33647x0_1 p33647x1_2
private theorem p33647x2_3 : Sum (page 33647) 64 32 (-28130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33647x3_4 : Sum (page 33647) 96 32 20026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33647x2_4 : Sum (page 33647) 64 64 (-8104) := join (a:=64) (n:=32) (m:=32) (z:=(-28130)) (w:=20026) p33647x2_3 p33647x3_4
private theorem p33647x0_4 : Sum (page 33647) 0 128 (-2778) := join (a:=0) (n:=64) (m:=64) (z:=5326) (w:=(-8104)) p33647x0_2 p33647x2_4
private theorem r33647 : Mixed 33647 33648 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1741)) (t:=(-2778)) (by decide +kernel) s33647x0_2 p33647x0_4 (by decide +kernel))
private theorem g33647 : Mixed 33648 33679 := from_sparse (skip_interval (n:=31) (w:=0x80e04018092e08058083604418080a80018085204308080608028089204048080e10) (by decide +kernel))
private theorem s33679x0_1 : Sum (candidate 33679) 1 192 305 := checked (by decide +kernel)
private theorem s33679x1_2 : Sum (candidate 33679) 193 34 (-1894) := checked (by decide +kernel)
private theorem s33679x0_2 : Sum (candidate 33679) 1 226 (-1589) := join (a:=1) (n:=192) (m:=34) (z:=305) (w:=(-1894)) s33679x0_1 s33679x1_2
private theorem p33679x0_1 : Sum (page 33679) 0 32 27318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33679x1_2 : Sum (page 33679) 32 32 (-22014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33679x0_2 : Sum (page 33679) 0 64 5304 := join (a:=0) (n:=32) (m:=32) (z:=27318) (w:=(-22014)) p33679x0_1 p33679x1_2
private theorem p33679x2_3 : Sum (page 33679) 64 32 (-28133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33679x3_4 : Sum (page 33679) 96 32 19899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33679x2_4 : Sum (page 33679) 64 64 (-8234) := join (a:=64) (n:=32) (m:=32) (z:=(-28133)) (w:=19899) p33679x2_3 p33679x3_4
private theorem p33679x0_4 : Sum (page 33679) 0 128 (-2930) := join (a:=0) (n:=64) (m:=64) (z:=5304) (w:=(-8234)) p33679x0_2 p33679x2_4
private theorem r33679 : Mixed 33679 33680 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1589)) (t:=(-2930)) (by decide +kernel) s33679x0_2 p33679x0_4 (by decide +kernel))
private theorem g33679 : Mixed 33680 33703 := from_sparse (skip_interval (n:=23) (w:=0x88604018083e20028080604038087608048080a04068080610) (by decide +kernel))
private theorem s33703x0_1 : Sum (candidate 33703) 1 192 238 := checked (by decide +kernel)
private theorem s33703x1_2 : Sum (candidate 33703) 193 34 (-1893) := checked (by decide +kernel)
private theorem s33703x0_2 : Sum (candidate 33703) 1 226 (-1655) := join (a:=1) (n:=192) (m:=34) (z:=238) (w:=(-1893)) s33703x0_1 s33703x1_2
private theorem p33703x0_1 : Sum (page 33703) 0 32 27333 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33703x1_2 : Sum (page 33703) 32 32 (-22030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33703x0_2 : Sum (page 33703) 0 64 5303 := join (a:=0) (n:=32) (m:=32) (z:=27333) (w:=(-22030)) p33703x0_1 p33703x1_2
private theorem p33703x2_3 : Sum (page 33703) 64 32 (-28049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33703x3_4 : Sum (page 33703) 96 32 19882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33703x2_4 : Sum (page 33703) 64 64 (-8167) := join (a:=64) (n:=32) (m:=32) (z:=(-28049)) (w:=19882) p33703x2_3 p33703x3_4
private theorem p33703x0_4 : Sum (page 33703) 0 128 (-2864) := join (a:=0) (n:=64) (m:=64) (z:=5303) (w:=(-8167)) p33703x0_2 p33703x2_4
private theorem r33703 : Mixed 33703 33704 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1655)) (t:=(-2864)) (by decide +kernel) s33703x0_2 p33703x0_4 (by decide +kernel))
private theorem g33703 : Mixed 33704 33713 := from_sparse (skip_interval (n:=9) (w:=0x10018081a04128081208) (by decide +kernel))
private theorem s33713x0_1 : Sum (candidate 33713) 1 192 210 := checked (by decide +kernel)
private theorem s33713x1_2 : Sum (candidate 33713) 193 34 (-1852) := checked (by decide +kernel)
private theorem s33713x0_2 : Sum (candidate 33713) 1 226 (-1642) := join (a:=1) (n:=192) (m:=34) (z:=210) (w:=(-1852)) s33713x0_1 s33713x1_2
private theorem p33713x0_1 : Sum (page 33713) 0 32 27283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33713x1_2 : Sum (page 33713) 32 32 (-21940) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33713x0_2 : Sum (page 33713) 0 64 5343 := join (a:=0) (n:=32) (m:=32) (z:=27283) (w:=(-21940)) p33713x0_1 p33713x1_2
private theorem p33713x2_3 : Sum (page 33713) 64 32 (-28069) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33713x3_4 : Sum (page 33713) 96 32 19849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33713x2_4 : Sum (page 33713) 64 64 (-8220) := join (a:=64) (n:=32) (m:=32) (z:=(-28069)) (w:=19849) p33713x2_3 p33713x3_4
private theorem p33713x0_4 : Sum (page 33713) 0 128 (-2877) := join (a:=0) (n:=64) (m:=64) (z:=5343) (w:=(-8220)) p33713x0_2 p33713x2_4
private theorem r33713 : Mixed 33713 33714 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1642)) (t:=(-2877)) (by decide +kernel) s33713x0_2 p33713x0_4 (by decide +kernel))
private theorem g33713 : Mixed 33714 33721 := from_sparse (skip_interval (n:=7) (w:=0x200e02018100a02) (by decide +kernel))
private theorem s33721x0_1 : Sum (candidate 33721) 1 192 222 := checked (by decide +kernel)
private theorem s33721x1_2 : Sum (candidate 33721) 193 34 (-1832) := checked (by decide +kernel)
private theorem s33721x0_2 : Sum (candidate 33721) 1 226 (-1610) := join (a:=1) (n:=192) (m:=34) (z:=222) (w:=(-1832)) s33721x0_1 s33721x1_2
private theorem p33721x0_1 : Sum (page 33721) 0 32 27354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33721x1_2 : Sum (page 33721) 32 32 (-22078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33721x0_2 : Sum (page 33721) 0 64 5276 := join (a:=0) (n:=32) (m:=32) (z:=27354) (w:=(-22078)) p33721x0_1 p33721x1_2
private theorem p33721x2_3 : Sum (page 33721) 64 32 (-28072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33721x3_4 : Sum (page 33721) 96 32 19887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33721x2_4 : Sum (page 33721) 64 64 (-8185) := join (a:=64) (n:=32) (m:=32) (z:=(-28072)) (w:=19887) p33721x2_3 p33721x3_4
private theorem p33721x0_4 : Sum (page 33721) 0 128 (-2909) := join (a:=0) (n:=64) (m:=64) (z:=5276) (w:=(-8185)) p33721x0_2 p33721x2_4
private theorem r33721 : Mixed 33721 33722 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1610)) (t:=(-2909)) (by decide +kernel) s33721x0_2 p33721x0_4 (by decide +kernel))
private theorem g33721 : Mixed 33722 33739 := from_sparse (skip_interval (n:=17) (w:=0x205820060203810b202019003a020c8103602) (by decide +kernel))
private theorem s33739x0_1 : Sum (candidate 33739) 1 192 160 := checked (by decide +kernel)
private theorem s33739x1_2 : Sum (candidate 33739) 193 34 (-1824) := checked (by decide +kernel)
private theorem s33739x0_2 : Sum (candidate 33739) 1 226 (-1664) := join (a:=1) (n:=192) (m:=34) (z:=160) (w:=(-1824)) s33739x0_1 s33739x1_2
private theorem p33739x0_1 : Sum (page 33739) 0 32 27295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33739x1_2 : Sum (page 33739) 32 32 (-22012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33739x0_2 : Sum (page 33739) 0 64 5283 := join (a:=0) (n:=32) (m:=32) (z:=27295) (w:=(-22012)) p33739x0_1 p33739x1_2
private theorem p33739x2_3 : Sum (page 33739) 64 32 (-28078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33739x3_4 : Sum (page 33739) 96 32 19940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33739x2_4 : Sum (page 33739) 64 64 (-8138) := join (a:=64) (n:=32) (m:=32) (z:=(-28078)) (w:=19940) p33739x2_3 p33739x3_4
private theorem p33739x0_4 : Sum (page 33739) 0 128 (-2855) := join (a:=0) (n:=64) (m:=64) (z:=5283) (w:=(-8138)) p33739x0_2 p33739x2_4
private theorem r33739 : Mixed 33739 33740 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1664)) (t:=(-2855)) (by decide +kernel) s33739x0_2 p33739x0_4 (by decide +kernel))
private theorem g33739 : Mixed 33740 33749 := from_sparse (skip_interval (n:=9) (w:=0x4018080a10148081204) (by decide +kernel))
private theorem s33749x0_1 : Sum (candidate 33749) 1 192 99 := checked (by decide +kernel)
private theorem s33749x1_2 : Sum (candidate 33749) 193 34 (-1852) := checked (by decide +kernel)
private theorem s33749x0_2 : Sum (candidate 33749) 1 226 (-1753) := join (a:=1) (n:=192) (m:=34) (z:=99) (w:=(-1852)) s33749x0_1 s33749x1_2
private theorem p33749x0_1 : Sum (page 33749) 0 32 27274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33749x1_2 : Sum (page 33749) 32 32 (-21885) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33749x0_2 : Sum (page 33749) 0 64 5389 := join (a:=0) (n:=32) (m:=32) (z:=27274) (w:=(-21885)) p33749x0_1 p33749x1_2
private theorem p33749x2_3 : Sum (page 33749) 64 32 (-28118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33749x3_4 : Sum (page 33749) 96 32 19963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33749x2_4 : Sum (page 33749) 64 64 (-8155) := join (a:=64) (n:=32) (m:=32) (z:=(-28118)) (w:=19963) p33749x2_3 p33749x3_4
private theorem p33749x0_4 : Sum (page 33749) 0 128 (-2766) := join (a:=0) (n:=64) (m:=64) (z:=5389) (w:=(-8155)) p33749x0_2 p33749x2_4
private theorem r33749 : Mixed 33749 33750 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1753)) (t:=(-2766)) (by decide +kernel) s33749x0_2 p33749x0_4 (by decide +kernel))
private theorem g33749 : Mixed 33750 33751 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s33751x0_1 : Sum (candidate 33751) 1 192 101 := checked (by decide +kernel)
private theorem s33751x1_2 : Sum (candidate 33751) 193 34 (-1832) := checked (by decide +kernel)
private theorem s33751x0_2 : Sum (candidate 33751) 1 226 (-1731) := join (a:=1) (n:=192) (m:=34) (z:=101) (w:=(-1832)) s33751x0_1 s33751x1_2
private theorem p33751x0_1 : Sum (page 33751) 0 32 27289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33751x1_2 : Sum (page 33751) 32 32 (-21886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33751x0_2 : Sum (page 33751) 0 64 5403 := join (a:=0) (n:=32) (m:=32) (z:=27289) (w:=(-21886)) p33751x0_1 p33751x1_2
private theorem p33751x2_3 : Sum (page 33751) 64 32 (-28124) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33751x3_4 : Sum (page 33751) 96 32 19933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33751x2_4 : Sum (page 33751) 64 64 (-8191) := join (a:=64) (n:=32) (m:=32) (z:=(-28124)) (w:=19933) p33751x2_3 p33751x3_4
private theorem p33751x0_4 : Sum (page 33751) 0 128 (-2788) := join (a:=0) (n:=64) (m:=64) (z:=5403) (w:=(-8191)) p33751x0_2 p33751x2_4
private theorem r33751 : Mixed 33751 33752 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1731)) (t:=(-2788)) (by decide +kernel) s33751x0_2 p33751x0_4 (by decide +kernel))
private theorem g33751 : Mixed 33752 33757 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s33757x0_1 : Sum (candidate 33757) 1 192 10 := checked (by decide +kernel)
private theorem s33757x1_2 : Sum (candidate 33757) 193 34 (-1787) := checked (by decide +kernel)
private theorem s33757x0_2 : Sum (candidate 33757) 1 226 (-1777) := join (a:=1) (n:=192) (m:=34) (z:=10) (w:=(-1787)) s33757x0_1 s33757x1_2
private theorem p33757x0_1 : Sum (page 33757) 0 32 27338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33757x1_2 : Sum (page 33757) 32 32 (-21928) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33757x0_2 : Sum (page 33757) 0 64 5410 := join (a:=0) (n:=32) (m:=32) (z:=27338) (w:=(-21928)) p33757x0_1 p33757x1_2
private theorem p33757x2_3 : Sum (page 33757) 64 32 (-28122) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33757x3_4 : Sum (page 33757) 96 32 19970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33757x2_4 : Sum (page 33757) 64 64 (-8152) := join (a:=64) (n:=32) (m:=32) (z:=(-28122)) (w:=19970) p33757x2_3 p33757x3_4
private theorem p33757x0_4 : Sum (page 33757) 0 128 (-2742) := join (a:=0) (n:=64) (m:=64) (z:=5410) (w:=(-8152)) p33757x0_2 p33757x2_4
private theorem r33757 : Mixed 33757 33758 := rect_one (certify (K:=226) (blocks:=128) (s:=(-1777)) (t:=(-2742)) (by decide +kernel) s33757x0_2 p33757x0_4 (by decide +kernel))
private theorem g33757 : Mixed 33758 33767 := from_sparse (skip_interval (n:=9) (w:=0x2018102602188801202) (by decide +kernel))
private theorem s33767x0_1 : Sum (candidate 33767) 1 192 169 := checked (by decide +kernel)
private theorem s33767x1_2 : Sum (candidate 33767) 193 33 (-1806) := checked (by decide +kernel)
private theorem s33767x0_2 : Sum (candidate 33767) 1 225 (-1637) := join (a:=1) (n:=192) (m:=33) (z:=169) (w:=(-1806)) s33767x0_1 s33767x1_2
private theorem p33767x0_1 : Sum (page 33767) 0 32 27253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33767x1_2 : Sum (page 33767) 32 32 (-22000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33767x0_2 : Sum (page 33767) 0 64 5253 := join (a:=0) (n:=32) (m:=32) (z:=27253) (w:=(-22000)) p33767x0_1 p33767x1_2
private theorem p33767x2_3 : Sum (page 33767) 64 32 (-28084) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33767x3_4 : Sum (page 33767) 96 32 19969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33767x2_4 : Sum (page 33767) 64 64 (-8115) := join (a:=64) (n:=32) (m:=32) (z:=(-28084)) (w:=19969) p33767x2_3 p33767x3_4
private theorem p33767x0_4 : Sum (page 33767) 0 128 (-2862) := join (a:=0) (n:=64) (m:=64) (z:=5253) (w:=(-8115)) p33767x0_2 p33767x2_4
private theorem r33767 : Mixed 33767 33768 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1637)) (t:=(-2862)) (by decide +kernel) s33767x0_2 p33767x0_4 (by decide +kernel))
private theorem g33767 : Mixed 33768 33769 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s33769x0_1 : Sum (candidate 33769) 1 192 164 := checked (by decide +kernel)
private theorem s33769x1_2 : Sum (candidate 33769) 193 33 (-1808) := checked (by decide +kernel)
private theorem s33769x0_2 : Sum (candidate 33769) 1 225 (-1644) := join (a:=1) (n:=192) (m:=33) (z:=164) (w:=(-1808)) s33769x0_1 s33769x1_2
private theorem p33769x0_1 : Sum (page 33769) 0 32 27227 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33769x1_2 : Sum (page 33769) 32 32 (-22001) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33769x0_2 : Sum (page 33769) 0 64 5226 := join (a:=0) (n:=32) (m:=32) (z:=27227) (w:=(-22001)) p33769x0_1 p33769x1_2
private theorem p33769x2_3 : Sum (page 33769) 64 32 (-28024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33769x3_4 : Sum (page 33769) 96 32 19943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33769x2_4 : Sum (page 33769) 64 64 (-8081) := join (a:=64) (n:=32) (m:=32) (z:=(-28024)) (w:=19943) p33769x2_3 p33769x3_4
private theorem p33769x0_4 : Sum (page 33769) 0 128 (-2855) := join (a:=0) (n:=64) (m:=64) (z:=5226) (w:=(-8081)) p33769x0_2 p33769x2_4
private theorem r33769 : Mixed 33769 33770 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1644)) (t:=(-2855)) (by decide +kernel) s33769x0_2 p33769x0_4 (by decide +kernel))
private theorem g33769 : Mixed 33770 33773 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s33773x0_1 : Sum (candidate 33773) 1 192 154 := checked (by decide +kernel)
private theorem s33773x1_2 : Sum (candidate 33773) 193 33 (-1759) := checked (by decide +kernel)
private theorem s33773x0_2 : Sum (candidate 33773) 1 225 (-1605) := join (a:=1) (n:=192) (m:=33) (z:=154) (w:=(-1759)) s33773x0_1 s33773x1_2
private theorem p33773x0_1 : Sum (page 33773) 0 32 27255 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33773x1_2 : Sum (page 33773) 32 32 (-22077) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33773x0_2 : Sum (page 33773) 0 64 5178 := join (a:=0) (n:=32) (m:=32) (z:=27255) (w:=(-22077)) p33773x0_1 p33773x1_2
private theorem p33773x2_3 : Sum (page 33773) 64 32 (-28045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33773x3_4 : Sum (page 33773) 96 32 19973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p33773x2_4 : Sum (page 33773) 64 64 (-8072) := join (a:=64) (n:=32) (m:=32) (z:=(-28045)) (w:=19973) p33773x2_3 p33773x3_4
private theorem p33773x0_4 : Sum (page 33773) 0 128 (-2894) := join (a:=0) (n:=64) (m:=64) (z:=5178) (w:=(-8072)) p33773x0_2 p33773x2_4
private theorem r33773 : Mixed 33773 33774 := rect_one (certify (K:=225) (blocks:=128) (s:=(-1605)) (t:=(-2894)) (by decide +kernel) s33773x0_2 p33773x0_4 (by decide +kernel))
private theorem g33773 : Mixed 33774 33791 := from_sparse (skip_interval (n:=17) (w:=0x2018101a02028200602058102202458403202) (by decide +kernel))
private theorem h0_1 : Mixed 33347 33348 := r33347
private theorem h1_2 : Mixed 33348 33349 := g33347
private theorem h2_3 : Mixed 33349 33350 := r33349
private theorem h1_3 : Mixed 33348 33350 := mixed_join (b:=33349) h1_2 h2_3
private theorem h0_3 : Mixed 33347 33350 := mixed_join (b:=33348) h0_1 h1_3
private theorem h3_4 : Mixed 33350 33353 := g33349
private theorem h4_5 : Mixed 33353 33354 := r33353
private theorem h5_6 : Mixed 33354 33359 := g33353
private theorem h4_6 : Mixed 33353 33359 := mixed_join (b:=33354) h4_5 h5_6
private theorem h3_6 : Mixed 33350 33359 := mixed_join (b:=33353) h3_4 h4_6
private theorem h0_6 : Mixed 33347 33359 := mixed_join (b:=33350) h0_3 h3_6
private theorem h6_7 : Mixed 33359 33360 := r33359
private theorem h7_8 : Mixed 33360 33377 := g33359
private theorem h8_9 : Mixed 33377 33378 := r33377
private theorem h7_9 : Mixed 33360 33378 := mixed_join (b:=33377) h7_8 h8_9
private theorem h6_9 : Mixed 33359 33378 := mixed_join (b:=33360) h6_7 h7_9
private theorem h9_10 : Mixed 33378 33391 := g33377
private theorem h10_11 : Mixed 33391 33392 := r33391
private theorem h11_12 : Mixed 33392 33403 := g33391
private theorem h10_12 : Mixed 33391 33403 := mixed_join (b:=33392) h10_11 h11_12
private theorem h9_12 : Mixed 33378 33403 := mixed_join (b:=33391) h9_10 h10_12
private theorem h6_12 : Mixed 33359 33403 := mixed_join (b:=33378) h6_9 h9_12
private theorem h0_12 : Mixed 33347 33403 := mixed_join (b:=33359) h0_6 h6_12
private theorem h12_13 : Mixed 33403 33404 := r33403
private theorem h13_14 : Mixed 33404 33409 := g33403
private theorem h14_15 : Mixed 33409 33410 := r33409
private theorem h13_15 : Mixed 33404 33410 := mixed_join (b:=33409) h13_14 h14_15
private theorem h12_15 : Mixed 33403 33410 := mixed_join (b:=33404) h12_13 h13_15
private theorem h15_16 : Mixed 33410 33413 := g33409
private theorem h16_17 : Mixed 33413 33414 := r33413
private theorem h17_18 : Mixed 33414 33427 := g33413
private theorem h16_18 : Mixed 33413 33427 := mixed_join (b:=33414) h16_17 h17_18
private theorem h15_18 : Mixed 33410 33427 := mixed_join (b:=33413) h15_16 h16_18
private theorem h12_18 : Mixed 33403 33427 := mixed_join (b:=33410) h12_15 h15_18
private theorem h18_19 : Mixed 33427 33428 := r33427
private theorem h19_20 : Mixed 33428 33457 := g33427
private theorem h20_21 : Mixed 33457 33458 := r33457
private theorem h19_21 : Mixed 33428 33458 := mixed_join (b:=33457) h19_20 h20_21
private theorem h18_21 : Mixed 33427 33458 := mixed_join (b:=33428) h18_19 h19_21
private theorem h21_22 : Mixed 33458 33461 := g33457
private theorem h22_23 : Mixed 33461 33462 := r33461
private theorem h23_24 : Mixed 33462 33469 := g33461
private theorem h22_24 : Mixed 33461 33469 := mixed_join (b:=33462) h22_23 h23_24
private theorem h21_24 : Mixed 33458 33469 := mixed_join (b:=33461) h21_22 h22_24
private theorem h18_24 : Mixed 33427 33469 := mixed_join (b:=33458) h18_21 h21_24
private theorem h12_24 : Mixed 33403 33469 := mixed_join (b:=33427) h12_18 h18_24
private theorem h0_24 : Mixed 33347 33469 := mixed_join (b:=33403) h0_12 h12_24
private theorem h24_25 : Mixed 33469 33470 := r33469
private theorem h25_26 : Mixed 33470 33479 := g33469
private theorem h26_27 : Mixed 33479 33480 := r33479
private theorem h25_27 : Mixed 33470 33480 := mixed_join (b:=33479) h25_26 h26_27
private theorem h24_27 : Mixed 33469 33480 := mixed_join (b:=33470) h24_25 h25_27
private theorem h27_28 : Mixed 33480 33487 := g33479
private theorem h28_29 : Mixed 33487 33488 := r33487
private theorem h29_30 : Mixed 33488 33493 := g33487
private theorem h28_30 : Mixed 33487 33493 := mixed_join (b:=33488) h28_29 h29_30
private theorem h27_30 : Mixed 33480 33493 := mixed_join (b:=33487) h27_28 h28_30
private theorem h24_30 : Mixed 33469 33493 := mixed_join (b:=33480) h24_27 h27_30
private theorem h30_31 : Mixed 33493 33494 := r33493
private theorem h31_32 : Mixed 33494 33503 := g33493
private theorem h32_33 : Mixed 33503 33504 := r33503
private theorem h31_33 : Mixed 33494 33504 := mixed_join (b:=33503) h31_32 h32_33
private theorem h30_33 : Mixed 33493 33504 := mixed_join (b:=33494) h30_31 h31_33
private theorem h33_34 : Mixed 33504 33521 := g33503
private theorem h34_35 : Mixed 33521 33522 := r33521
private theorem h35_36 : Mixed 33522 33529 := g33521
private theorem h34_36 : Mixed 33521 33529 := mixed_join (b:=33522) h34_35 h35_36
private theorem h33_36 : Mixed 33504 33529 := mixed_join (b:=33521) h33_34 h34_36
private theorem h30_36 : Mixed 33493 33529 := mixed_join (b:=33504) h30_33 h33_36
private theorem h24_36 : Mixed 33469 33529 := mixed_join (b:=33493) h24_30 h30_36
private theorem h36_37 : Mixed 33529 33530 := r33529
private theorem h37_38 : Mixed 33530 33533 := g33529
private theorem h38_39 : Mixed 33533 33534 := r33533
private theorem h37_39 : Mixed 33530 33534 := mixed_join (b:=33533) h37_38 h38_39
private theorem h36_39 : Mixed 33529 33534 := mixed_join (b:=33530) h36_37 h37_39
private theorem h39_40 : Mixed 33534 33547 := g33533
private theorem h40_41 : Mixed 33547 33548 := r33547
private theorem h41_42 : Mixed 33548 33563 := g33547
private theorem h40_42 : Mixed 33547 33563 := mixed_join (b:=33548) h40_41 h41_42
private theorem h39_42 : Mixed 33534 33563 := mixed_join (b:=33547) h39_40 h40_42
private theorem h36_42 : Mixed 33529 33563 := mixed_join (b:=33534) h36_39 h39_42
private theorem h42_43 : Mixed 33563 33564 := r33563
private theorem h43_44 : Mixed 33564 33569 := g33563
private theorem h44_45 : Mixed 33569 33570 := r33569
private theorem h43_45 : Mixed 33564 33570 := mixed_join (b:=33569) h43_44 h44_45
private theorem h42_45 : Mixed 33563 33570 := mixed_join (b:=33564) h42_43 h43_45
private theorem h45_46 : Mixed 33570 33577 := g33569
private theorem h46_47 : Mixed 33577 33578 := r33577
private theorem h47_48 : Mixed 33578 33581 := g33577
private theorem h46_48 : Mixed 33577 33581 := mixed_join (b:=33578) h46_47 h47_48
private theorem h45_48 : Mixed 33570 33581 := mixed_join (b:=33577) h45_46 h46_48
private theorem h42_48 : Mixed 33563 33581 := mixed_join (b:=33570) h42_45 h45_48
private theorem h36_48 : Mixed 33529 33581 := mixed_join (b:=33563) h36_42 h42_48
private theorem h24_48 : Mixed 33469 33581 := mixed_join (b:=33529) h24_36 h36_48
private theorem h0_48 : Mixed 33347 33581 := mixed_join (b:=33469) h0_24 h24_48
private theorem h48_49 : Mixed 33581 33582 := r33581
private theorem h49_50 : Mixed 33582 33587 := g33581
private theorem h50_51 : Mixed 33587 33588 := r33587
private theorem h49_51 : Mixed 33582 33588 := mixed_join (b:=33587) h49_50 h50_51
private theorem h48_51 : Mixed 33581 33588 := mixed_join (b:=33582) h48_49 h49_51
private theorem h51_52 : Mixed 33588 33589 := g33587
private theorem h52_53 : Mixed 33589 33590 := r33589
private theorem h53_54 : Mixed 33590 33599 := g33589
private theorem h52_54 : Mixed 33589 33599 := mixed_join (b:=33590) h52_53 h53_54
private theorem h51_54 : Mixed 33588 33599 := mixed_join (b:=33589) h51_52 h52_54
private theorem h48_54 : Mixed 33581 33599 := mixed_join (b:=33588) h48_51 h51_54
private theorem h54_55 : Mixed 33599 33600 := r33599
private theorem h55_56 : Mixed 33600 33601 := g33599
private theorem h56_57 : Mixed 33601 33602 := r33601
private theorem h55_57 : Mixed 33600 33602 := mixed_join (b:=33601) h55_56 h56_57
private theorem h54_57 : Mixed 33599 33602 := mixed_join (b:=33600) h54_55 h55_57
private theorem h57_58 : Mixed 33602 33613 := g33601
private theorem h58_59 : Mixed 33613 33614 := r33613
private theorem h59_60 : Mixed 33614 33617 := g33613
private theorem h58_60 : Mixed 33613 33617 := mixed_join (b:=33614) h58_59 h59_60
private theorem h57_60 : Mixed 33602 33617 := mixed_join (b:=33613) h57_58 h58_60
private theorem h54_60 : Mixed 33599 33617 := mixed_join (b:=33602) h54_57 h57_60
private theorem h48_60 : Mixed 33581 33617 := mixed_join (b:=33599) h48_54 h54_60
private theorem h60_61 : Mixed 33617 33618 := r33617
private theorem h61_62 : Mixed 33618 33619 := g33617
private theorem h62_63 : Mixed 33619 33620 := r33619
private theorem h61_63 : Mixed 33618 33620 := mixed_join (b:=33619) h61_62 h62_63
private theorem h60_63 : Mixed 33617 33620 := mixed_join (b:=33618) h60_61 h61_63
private theorem h63_64 : Mixed 33620 33623 := g33619
private theorem h64_65 : Mixed 33623 33624 := r33623
private theorem h65_66 : Mixed 33624 33629 := g33623
private theorem h64_66 : Mixed 33623 33629 := mixed_join (b:=33624) h64_65 h65_66
private theorem h63_66 : Mixed 33620 33629 := mixed_join (b:=33623) h63_64 h64_66
private theorem h60_66 : Mixed 33617 33629 := mixed_join (b:=33620) h60_63 h63_66
private theorem h66_67 : Mixed 33629 33630 := r33629
private theorem h67_68 : Mixed 33630 33637 := g33629
private theorem h68_69 : Mixed 33637 33638 := r33637
private theorem h67_69 : Mixed 33630 33638 := mixed_join (b:=33637) h67_68 h68_69
private theorem h66_69 : Mixed 33629 33638 := mixed_join (b:=33630) h66_67 h67_69
private theorem h69_70 : Mixed 33638 33641 := g33637
private theorem h70_71 : Mixed 33641 33642 := r33641
private theorem h71_72 : Mixed 33642 33647 := g33641
private theorem h70_72 : Mixed 33641 33647 := mixed_join (b:=33642) h70_71 h71_72
private theorem h69_72 : Mixed 33638 33647 := mixed_join (b:=33641) h69_70 h70_72
private theorem h66_72 : Mixed 33629 33647 := mixed_join (b:=33638) h66_69 h69_72
private theorem h60_72 : Mixed 33617 33647 := mixed_join (b:=33629) h60_66 h66_72
private theorem h48_72 : Mixed 33581 33647 := mixed_join (b:=33617) h48_60 h60_72
private theorem h72_73 : Mixed 33647 33648 := r33647
private theorem h73_74 : Mixed 33648 33679 := g33647
private theorem h74_75 : Mixed 33679 33680 := r33679
private theorem h73_75 : Mixed 33648 33680 := mixed_join (b:=33679) h73_74 h74_75
private theorem h72_75 : Mixed 33647 33680 := mixed_join (b:=33648) h72_73 h73_75
private theorem h75_76 : Mixed 33680 33703 := g33679
private theorem h76_77 : Mixed 33703 33704 := r33703
private theorem h77_78 : Mixed 33704 33713 := g33703
private theorem h76_78 : Mixed 33703 33713 := mixed_join (b:=33704) h76_77 h77_78
private theorem h75_78 : Mixed 33680 33713 := mixed_join (b:=33703) h75_76 h76_78
private theorem h72_78 : Mixed 33647 33713 := mixed_join (b:=33680) h72_75 h75_78
private theorem h78_79 : Mixed 33713 33714 := r33713
private theorem h79_80 : Mixed 33714 33721 := g33713
private theorem h80_81 : Mixed 33721 33722 := r33721
private theorem h79_81 : Mixed 33714 33722 := mixed_join (b:=33721) h79_80 h80_81
private theorem h78_81 : Mixed 33713 33722 := mixed_join (b:=33714) h78_79 h79_81
private theorem h81_82 : Mixed 33722 33739 := g33721
private theorem h82_83 : Mixed 33739 33740 := r33739
private theorem h83_84 : Mixed 33740 33749 := g33739
private theorem h82_84 : Mixed 33739 33749 := mixed_join (b:=33740) h82_83 h83_84
private theorem h81_84 : Mixed 33722 33749 := mixed_join (b:=33739) h81_82 h82_84
private theorem h78_84 : Mixed 33713 33749 := mixed_join (b:=33722) h78_81 h81_84
private theorem h72_84 : Mixed 33647 33749 := mixed_join (b:=33713) h72_78 h78_84
private theorem h84_85 : Mixed 33749 33750 := r33749
private theorem h85_86 : Mixed 33750 33751 := g33749
private theorem h86_87 : Mixed 33751 33752 := r33751
private theorem h85_87 : Mixed 33750 33752 := mixed_join (b:=33751) h85_86 h86_87
private theorem h84_87 : Mixed 33749 33752 := mixed_join (b:=33750) h84_85 h85_87
private theorem h87_88 : Mixed 33752 33757 := g33751
private theorem h88_89 : Mixed 33757 33758 := r33757
private theorem h89_90 : Mixed 33758 33767 := g33757
private theorem h88_90 : Mixed 33757 33767 := mixed_join (b:=33758) h88_89 h89_90
private theorem h87_90 : Mixed 33752 33767 := mixed_join (b:=33757) h87_88 h88_90
private theorem h84_90 : Mixed 33749 33767 := mixed_join (b:=33752) h84_87 h87_90
private theorem h90_91 : Mixed 33767 33768 := r33767
private theorem h91_92 : Mixed 33768 33769 := g33767
private theorem h92_93 : Mixed 33769 33770 := r33769
private theorem h91_93 : Mixed 33768 33770 := mixed_join (b:=33769) h91_92 h92_93
private theorem h90_93 : Mixed 33767 33770 := mixed_join (b:=33768) h90_91 h91_93
private theorem h93_94 : Mixed 33770 33773 := g33769
private theorem h94_95 : Mixed 33773 33774 := r33773
private theorem h95_96 : Mixed 33774 33791 := g33773
private theorem h94_96 : Mixed 33773 33791 := mixed_join (b:=33774) h94_95 h95_96
private theorem h93_96 : Mixed 33770 33791 := mixed_join (b:=33773) h93_94 h94_96
private theorem h90_96 : Mixed 33767 33791 := mixed_join (b:=33770) h90_93 h93_96
private theorem h84_96 : Mixed 33749 33791 := mixed_join (b:=33767) h84_90 h90_96
private theorem h72_96 : Mixed 33647 33791 := mixed_join (b:=33749) h72_84 h84_96
private theorem h48_96 : Mixed 33581 33791 := mixed_join (b:=33647) h48_72 h72_96
private theorem h0_96 : Mixed 33347 33791 := mixed_join (b:=33581) h0_48 h48_96
public theorem rows : Mixed 33347 33791 := h0_96
end ButheNumeric.Rect.RectGroup076
