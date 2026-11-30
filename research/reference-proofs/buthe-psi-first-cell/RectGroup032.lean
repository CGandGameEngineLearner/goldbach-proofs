module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup032
private theorem s12409x0_1 : Sum (candidate 12409) 1 192 381 := checked (by decide +kernel)
private theorem s12409x1_2 : Sum (candidate 12409) 193 180 (-2277) := checked (by decide +kernel)
private theorem s12409x0_2 : Sum (candidate 12409) 1 372 (-1896) := join (a:=1) (n:=192) (m:=180) (z:=381) (w:=(-2277)) s12409x0_1 s12409x1_2
private theorem p12409x0_1 : Sum (page 12409) 0 32 74175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12409x1_2 : Sum (page 12409) 32 32 (-59814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12409x2_3 : Sum (page 12409) 64 32 (-76398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12409x1_3 : Sum (page 12409) 32 64 (-136212) := join (a:=32) (n:=32) (m:=32) (z:=(-59814)) (w:=(-76398)) p12409x1_2 p12409x2_3
private theorem p12409x0_3 : Sum (page 12409) 0 96 (-62037) := join (a:=0) (n:=32) (m:=64) (z:=74175) (w:=(-136212)) p12409x0_1 p12409x1_3
private theorem p12409x3_4 : Sum (page 12409) 96 32 54184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12409x4_5 : Sum (page 12409) 128 32 8023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12409x3_5 : Sum (page 12409) 96 64 62207 := join (a:=96) (n:=32) (m:=32) (z:=54184) (w:=8023) p12409x3_4 p12409x4_5
private theorem p12409x5_6 : Sum (page 12409) 160 32 2657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12409x6_7 : Sum (page 12409) 192 19 (-10602) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12409x5_7 : Sum (page 12409) 160 51 (-7945) := join (a:=160) (n:=32) (m:=19) (z:=2657) (w:=(-10602)) p12409x5_6 p12409x6_7
private theorem p12409x3_7 : Sum (page 12409) 96 115 54262 := join (a:=96) (n:=64) (m:=51) (z:=62207) (w:=(-7945)) p12409x3_5 p12409x5_7
private theorem p12409x0_7 : Sum (page 12409) 0 211 (-7775) := join (a:=0) (n:=96) (m:=115) (z:=(-62037)) (w:=54262) p12409x0_3 p12409x3_7
private theorem r12409 : Mixed 12409 12410 := rect_one (certify (K:=372) (blocks:=211) (s:=(-1896)) (t:=(-7775)) (by decide +kernel) s12409x0_2 p12409x0_7 (by decide +kernel))
private theorem g12409 : Mixed 12410 12413 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s12413x0_1 : Sum (candidate 12413) 1 192 295 := checked (by decide +kernel)
private theorem s12413x1_2 : Sum (candidate 12413) 193 180 (-2250) := checked (by decide +kernel)
private theorem s12413x0_2 : Sum (candidate 12413) 1 372 (-1955) := join (a:=1) (n:=192) (m:=180) (z:=295) (w:=(-2250)) s12413x0_1 s12413x1_2
private theorem p12413x0_1 : Sum (page 12413) 0 32 74236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12413x1_2 : Sum (page 12413) 32 32 (-59796) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12413x2_3 : Sum (page 12413) 64 32 (-76335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12413x1_3 : Sum (page 12413) 32 64 (-136131) := join (a:=32) (n:=32) (m:=32) (z:=(-59796)) (w:=(-76335)) p12413x1_2 p12413x2_3
private theorem p12413x0_3 : Sum (page 12413) 0 96 (-61895) := join (a:=0) (n:=32) (m:=64) (z:=74236) (w:=(-136131)) p12413x0_1 p12413x1_3
private theorem p12413x3_4 : Sum (page 12413) 96 32 54140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12413x4_5 : Sum (page 12413) 128 32 8037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12413x3_5 : Sum (page 12413) 96 64 62177 := join (a:=96) (n:=32) (m:=32) (z:=54140) (w:=8037) p12413x3_4 p12413x4_5
private theorem p12413x5_6 : Sum (page 12413) 160 32 2571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12413x6_7 : Sum (page 12413) 192 19 (-10569) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12413x5_7 : Sum (page 12413) 160 51 (-7998) := join (a:=160) (n:=32) (m:=19) (z:=2571) (w:=(-10569)) p12413x5_6 p12413x6_7
private theorem p12413x3_7 : Sum (page 12413) 96 115 54179 := join (a:=96) (n:=64) (m:=51) (z:=62177) (w:=(-7998)) p12413x3_5 p12413x5_7
private theorem p12413x0_7 : Sum (page 12413) 0 211 (-7716) := join (a:=0) (n:=96) (m:=115) (z:=(-61895)) (w:=54179) p12413x0_3 p12413x3_7
private theorem r12413 : Mixed 12413 12414 := rect_one (certify (K:=372) (blocks:=211) (s:=(-1955)) (t:=(-7716)) (by decide +kernel) s12413x0_2 p12413x0_7 (by decide +kernel))
private theorem g12413 : Mixed 12414 12421 := from_sparse (skip_interval (n:=7) (w:=0x101602019840a02) (by decide +kernel))
private theorem s12421x0_1 : Sum (candidate 12421) 1 192 237 := checked (by decide +kernel)
private theorem s12421x1_2 : Sum (candidate 12421) 193 180 (-2411) := checked (by decide +kernel)
private theorem s12421x0_2 : Sum (candidate 12421) 1 372 (-2174) := join (a:=1) (n:=192) (m:=180) (z:=237) (w:=(-2411)) s12421x0_1 s12421x1_2
private theorem p12421x0_1 : Sum (page 12421) 0 32 74150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12421x1_2 : Sum (page 12421) 32 32 (-59729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12421x2_3 : Sum (page 12421) 64 32 (-76325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12421x1_3 : Sum (page 12421) 32 64 (-136054) := join (a:=32) (n:=32) (m:=32) (z:=(-59729)) (w:=(-76325)) p12421x1_2 p12421x2_3
private theorem p12421x0_3 : Sum (page 12421) 0 96 (-61904) := join (a:=0) (n:=32) (m:=64) (z:=74150) (w:=(-136054)) p12421x0_1 p12421x1_3
private theorem p12421x3_4 : Sum (page 12421) 96 32 54209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12421x4_5 : Sum (page 12421) 128 32 8052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12421x3_5 : Sum (page 12421) 96 64 62261 := join (a:=96) (n:=32) (m:=32) (z:=54209) (w:=8052) p12421x3_4 p12421x4_5
private theorem p12421x5_6 : Sum (page 12421) 160 32 2605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12421x6_7 : Sum (page 12421) 192 19 (-10459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12421x5_7 : Sum (page 12421) 160 51 (-7854) := join (a:=160) (n:=32) (m:=19) (z:=2605) (w:=(-10459)) p12421x5_6 p12421x6_7
private theorem p12421x3_7 : Sum (page 12421) 96 115 54407 := join (a:=96) (n:=64) (m:=51) (z:=62261) (w:=(-7854)) p12421x3_5 p12421x5_7
private theorem p12421x0_7 : Sum (page 12421) 0 211 (-7497) := join (a:=0) (n:=96) (m:=115) (z:=(-61904)) (w:=54407) p12421x0_3 p12421x3_7
private theorem r12421 : Mixed 12421 12422 := rect_one (certify (K:=372) (blocks:=211) (s:=(-2174)) (t:=(-7497)) (by decide +kernel) s12421x0_2 p12421x0_7 (by decide +kernel))
private theorem g12421 : Mixed 12422 12433 := from_sparse (skip_interval (n:=11) (w:=0x403e020481056020c8200602) (by decide +kernel))
private theorem s12433x0_1 : Sum (candidate 12433) 1 192 427 := checked (by decide +kernel)
private theorem s12433x1_2 : Sum (candidate 12433) 193 180 (-2403) := checked (by decide +kernel)
private theorem s12433x0_2 : Sum (candidate 12433) 1 372 (-1976) := join (a:=1) (n:=192) (m:=180) (z:=427) (w:=(-2403)) s12433x0_1 s12433x1_2
private theorem p12433x0_1 : Sum (page 12433) 0 32 74045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12433x1_2 : Sum (page 12433) 32 32 (-59739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12433x2_3 : Sum (page 12433) 64 32 (-76255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12433x1_3 : Sum (page 12433) 32 64 (-135994) := join (a:=32) (n:=32) (m:=32) (z:=(-59739)) (w:=(-76255)) p12433x1_2 p12433x2_3
private theorem p12433x0_3 : Sum (page 12433) 0 96 (-61949) := join (a:=0) (n:=32) (m:=64) (z:=74045) (w:=(-135994)) p12433x0_1 p12433x1_3
private theorem p12433x3_4 : Sum (page 12433) 96 32 54080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12433x4_5 : Sum (page 12433) 128 32 8030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12433x3_5 : Sum (page 12433) 96 64 62110 := join (a:=96) (n:=32) (m:=32) (z:=54080) (w:=8030) p12433x3_4 p12433x4_5
private theorem p12433x5_6 : Sum (page 12433) 160 32 2646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12433x6_7 : Sum (page 12433) 192 19 (-10502) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12433x5_7 : Sum (page 12433) 160 51 (-7856) := join (a:=160) (n:=32) (m:=19) (z:=2646) (w:=(-10502)) p12433x5_6 p12433x6_7
private theorem p12433x3_7 : Sum (page 12433) 96 115 54254 := join (a:=96) (n:=64) (m:=51) (z:=62110) (w:=(-7856)) p12433x3_5 p12433x5_7
private theorem p12433x0_7 : Sum (page 12433) 0 211 (-7695) := join (a:=0) (n:=96) (m:=115) (z:=(-61949)) (w:=54254) p12433x0_3 p12433x3_7
private theorem r12433 : Mixed 12433 12434 := rect_one (certify (K:=372) (blocks:=211) (s:=(-1976)) (t:=(-7695)) (by decide +kernel) s12433x0_2 p12433x0_7 (by decide +kernel))
private theorem g12433 : Mixed 12434 12437 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s12437x0_1 : Sum (candidate 12437) 1 192 493 := checked (by decide +kernel)
private theorem s12437x1_2 : Sum (candidate 12437) 193 180 (-2562) := checked (by decide +kernel)
private theorem s12437x0_2 : Sum (candidate 12437) 1 372 (-2069) := join (a:=1) (n:=192) (m:=180) (z:=493) (w:=(-2562)) s12437x0_1 s12437x1_2
private theorem p12437x0_1 : Sum (page 12437) 0 32 74104 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12437x1_2 : Sum (page 12437) 32 32 (-59664) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12437x2_3 : Sum (page 12437) 64 32 (-76202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12437x1_3 : Sum (page 12437) 32 64 (-135866) := join (a:=32) (n:=32) (m:=32) (z:=(-59664)) (w:=(-76202)) p12437x1_2 p12437x2_3
private theorem p12437x0_3 : Sum (page 12437) 0 96 (-61762) := join (a:=0) (n:=32) (m:=64) (z:=74104) (w:=(-135866)) p12437x0_1 p12437x1_3
private theorem p12437x3_4 : Sum (page 12437) 96 32 54106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12437x4_5 : Sum (page 12437) 128 32 7942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12437x3_5 : Sum (page 12437) 96 64 62048 := join (a:=96) (n:=32) (m:=32) (z:=54106) (w:=7942) p12437x3_4 p12437x4_5
private theorem p12437x5_6 : Sum (page 12437) 160 32 2689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12437x6_7 : Sum (page 12437) 192 19 (-10577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12437x5_7 : Sum (page 12437) 160 51 (-7888) := join (a:=160) (n:=32) (m:=19) (z:=2689) (w:=(-10577)) p12437x5_6 p12437x6_7
private theorem p12437x3_7 : Sum (page 12437) 96 115 54160 := join (a:=96) (n:=64) (m:=51) (z:=62048) (w:=(-7888)) p12437x3_5 p12437x5_7
private theorem p12437x0_7 : Sum (page 12437) 0 211 (-7602) := join (a:=0) (n:=96) (m:=115) (z:=(-61762)) (w:=54160) p12437x0_3 p12437x3_7
private theorem r12437 : Mixed 12437 12438 := rect_one (certify (K:=372) (blocks:=211) (s:=(-2069)) (t:=(-7602)) (by decide +kernel) s12437x0_2 p12437x0_7 (by decide +kernel))
private theorem g12437 : Mixed 12438 12451 := from_sparse (skip_interval (n:=13) (w:=0x21d8803602028102e02018200e02) (by decide +kernel))
private theorem s12451x0_1 : Sum (candidate 12451) 1 192 350 := checked (by decide +kernel)
private theorem s12451x1_2 : Sum (candidate 12451) 193 179 (-2386) := checked (by decide +kernel)
private theorem s12451x0_2 : Sum (candidate 12451) 1 371 (-2036) := join (a:=1) (n:=192) (m:=179) (z:=350) (w:=(-2386)) s12451x0_1 s12451x1_2
private theorem p12451x0_1 : Sum (page 12451) 0 32 73950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12451x1_2 : Sum (page 12451) 32 32 (-59630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12451x2_3 : Sum (page 12451) 64 32 (-76191) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12451x1_3 : Sum (page 12451) 32 64 (-135821) := join (a:=32) (n:=32) (m:=32) (z:=(-59630)) (w:=(-76191)) p12451x1_2 p12451x2_3
private theorem p12451x0_3 : Sum (page 12451) 0 96 (-61871) := join (a:=0) (n:=32) (m:=64) (z:=73950) (w:=(-135821)) p12451x0_1 p12451x1_3
private theorem p12451x3_4 : Sum (page 12451) 96 32 54036 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12451x4_5 : Sum (page 12451) 128 32 8037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12451x3_5 : Sum (page 12451) 96 64 62073 := join (a:=96) (n:=32) (m:=32) (z:=54036) (w:=8037) p12451x3_4 p12451x4_5
private theorem p12451x5_6 : Sum (page 12451) 160 32 2640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12451x6_7 : Sum (page 12451) 192 19 (-10451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12451x5_7 : Sum (page 12451) 160 51 (-7811) := join (a:=160) (n:=32) (m:=19) (z:=2640) (w:=(-10451)) p12451x5_6 p12451x6_7
private theorem p12451x3_7 : Sum (page 12451) 96 115 54262 := join (a:=96) (n:=64) (m:=51) (z:=62073) (w:=(-7811)) p12451x3_5 p12451x5_7
private theorem p12451x0_7 : Sum (page 12451) 0 211 (-7609) := join (a:=0) (n:=96) (m:=115) (z:=(-61871)) (w:=54262) p12451x0_3 p12451x3_7
private theorem r12451 : Mixed 12451 12452 := rect_one (certify (K:=371) (blocks:=211) (s:=(-2036)) (t:=(-7609)) (by decide +kernel) s12451x0_2 p12451x0_7 (by decide +kernel))
private theorem g12451 : Mixed 12452 12457 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s12457x0_1 : Sum (candidate 12457) 1 192 211 := checked (by decide +kernel)
private theorem s12457x1_2 : Sum (candidate 12457) 193 181 (-2440) := checked (by decide +kernel)
private theorem s12457x0_2 : Sum (candidate 12457) 1 373 (-2229) := join (a:=1) (n:=192) (m:=181) (z:=211) (w:=(-2440)) s12457x0_1 s12457x1_2
private theorem p12457x0_1 : Sum (page 12457) 0 32 73971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12457x1_2 : Sum (page 12457) 32 32 (-59615) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12457x2_3 : Sum (page 12457) 64 32 (-76091) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12457x1_3 : Sum (page 12457) 32 64 (-135706) := join (a:=32) (n:=32) (m:=32) (z:=(-59615)) (w:=(-76091)) p12457x1_2 p12457x2_3
private theorem p12457x0_3 : Sum (page 12457) 0 96 (-61735) := join (a:=0) (n:=32) (m:=64) (z:=73971) (w:=(-135706)) p12457x0_1 p12457x1_3
private theorem p12457x3_4 : Sum (page 12457) 96 32 54022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12457x4_5 : Sum (page 12457) 128 32 8075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12457x3_5 : Sum (page 12457) 96 64 62097 := join (a:=96) (n:=32) (m:=32) (z:=54022) (w:=8075) p12457x3_4 p12457x4_5
private theorem p12457x5_6 : Sum (page 12457) 160 32 2632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12457x6_7 : Sum (page 12457) 192 18 (-2629) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12457x5_7 : Sum (page 12457) 160 50 3 := join (a:=160) (n:=32) (m:=18) (z:=2632) (w:=(-2629)) p12457x5_6 p12457x6_7
private theorem p12457x3_7 : Sum (page 12457) 96 114 62100 := join (a:=96) (n:=64) (m:=50) (z:=62097) (w:=3) p12457x3_5 p12457x5_7
private theorem p12457x0_7 : Sum (page 12457) 0 210 365 := join (a:=0) (n:=96) (m:=114) (z:=(-61735)) (w:=62100) p12457x0_3 p12457x3_7
private theorem r12457 : Mixed 12457 12458 := rect_one (certify (K:=373) (blocks:=210) (s:=(-2229)) (t:=365) (by decide +kernel) s12457x0_2 p12457x0_7 (by decide +kernel))
private theorem g12457 : Mixed 12458 12473 := from_sparse (skip_interval (n:=15) (w:=0x200602128100e0204840ce02088100602) (by decide +kernel))
private theorem s12473x0_1 : Sum (candidate 12473) 1 192 549 := checked (by decide +kernel)
private theorem s12473x1_2 : Sum (candidate 12473) 193 180 (-2524) := checked (by decide +kernel)
private theorem s12473x0_2 : Sum (candidate 12473) 1 372 (-1975) := join (a:=1) (n:=192) (m:=180) (z:=549) (w:=(-2524)) s12473x0_1 s12473x1_2
private theorem p12473x0_1 : Sum (page 12473) 0 32 73870 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12473x1_2 : Sum (page 12473) 32 32 (-59477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12473x2_3 : Sum (page 12473) 64 32 (-76014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12473x1_3 : Sum (page 12473) 32 64 (-135491) := join (a:=32) (n:=32) (m:=32) (z:=(-59477)) (w:=(-76014)) p12473x1_2 p12473x2_3
private theorem p12473x0_3 : Sum (page 12473) 0 96 (-61621) := join (a:=0) (n:=32) (m:=64) (z:=73870) (w:=(-135491)) p12473x0_1 p12473x1_3
private theorem p12473x3_4 : Sum (page 12473) 96 32 53917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12473x4_5 : Sum (page 12473) 128 32 7987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12473x3_5 : Sum (page 12473) 96 64 61904 := join (a:=96) (n:=32) (m:=32) (z:=53917) (w:=7987) p12473x3_4 p12473x4_5
private theorem p12473x5_6 : Sum (page 12473) 160 32 2554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12473x6_7 : Sum (page 12473) 192 18 (-2721) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12473x5_7 : Sum (page 12473) 160 50 (-167) := join (a:=160) (n:=32) (m:=18) (z:=2554) (w:=(-2721)) p12473x5_6 p12473x6_7
private theorem p12473x3_7 : Sum (page 12473) 96 114 61737 := join (a:=96) (n:=64) (m:=50) (z:=61904) (w:=(-167)) p12473x3_5 p12473x5_7
private theorem p12473x0_7 : Sum (page 12473) 0 210 116 := join (a:=0) (n:=96) (m:=114) (z:=(-61621)) (w:=61737) p12473x0_3 p12473x3_7
private theorem r12473 : Mixed 12473 12474 := rect_one (certify (K:=372) (blocks:=210) (s:=(-1975)) (t:=116) (by decide +kernel) s12473x0_2 p12473x0_7 (by decide +kernel))
private theorem g12473 : Mixed 12474 12479 := from_sparse (skip_interval (n:=5) (w:=0x2018103202) (by decide +kernel))
private theorem s12479x0_1 : Sum (candidate 12479) 1 192 489 := checked (by decide +kernel)
private theorem s12479x1_2 : Sum (candidate 12479) 193 180 (-2538) := checked (by decide +kernel)
private theorem s12479x0_2 : Sum (candidate 12479) 1 372 (-2049) := join (a:=1) (n:=192) (m:=180) (z:=489) (w:=(-2538)) s12479x0_1 s12479x1_2
private theorem p12479x0_1 : Sum (page 12479) 0 32 73791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12479x1_2 : Sum (page 12479) 32 32 (-59452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12479x2_3 : Sum (page 12479) 64 32 (-75944) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12479x1_3 : Sum (page 12479) 32 64 (-135396) := join (a:=32) (n:=32) (m:=32) (z:=(-59452)) (w:=(-75944)) p12479x1_2 p12479x2_3
private theorem p12479x0_3 : Sum (page 12479) 0 96 (-61605) := join (a:=0) (n:=32) (m:=64) (z:=73791) (w:=(-135396)) p12479x0_1 p12479x1_3
private theorem p12479x3_4 : Sum (page 12479) 96 32 53889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12479x4_5 : Sum (page 12479) 128 32 8013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12479x3_5 : Sum (page 12479) 96 64 61902 := join (a:=96) (n:=32) (m:=32) (z:=53889) (w:=8013) p12479x3_4 p12479x4_5
private theorem p12479x5_6 : Sum (page 12479) 160 32 2606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12479x6_7 : Sum (page 12479) 192 18 (-2713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12479x5_7 : Sum (page 12479) 160 50 (-107) := join (a:=160) (n:=32) (m:=18) (z:=2606) (w:=(-2713)) p12479x5_6 p12479x6_7
private theorem p12479x3_7 : Sum (page 12479) 96 114 61795 := join (a:=96) (n:=64) (m:=50) (z:=61902) (w:=(-107)) p12479x3_5 p12479x5_7
private theorem p12479x0_7 : Sum (page 12479) 0 210 190 := join (a:=0) (n:=96) (m:=114) (z:=(-61605)) (w:=61795) p12479x0_3 p12479x3_7
private theorem r12479 : Mixed 12479 12480 := rect_one (certify (K:=372) (blocks:=210) (s:=(-2049)) (t:=190) (by decide +kernel) s12479x0_2 p12479x0_7 (by decide +kernel))
private theorem g12479 : Mixed 12480 12487 := from_sparse (skip_interval (n:=7) (w:=0x80a04048080e40) (by decide +kernel))
private theorem s12487x0_1 : Sum (candidate 12487) 1 192 599 := checked (by decide +kernel)
private theorem s12487x1_2 : Sum (candidate 12487) 193 180 (-2724) := checked (by decide +kernel)
private theorem s12487x0_2 : Sum (candidate 12487) 1 372 (-2125) := join (a:=1) (n:=192) (m:=180) (z:=599) (w:=(-2724)) s12487x0_1 s12487x1_2
private theorem p12487x0_1 : Sum (page 12487) 0 32 73765 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12487x1_2 : Sum (page 12487) 32 32 (-59447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12487x2_3 : Sum (page 12487) 64 32 (-75918) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12487x1_3 : Sum (page 12487) 32 64 (-135365) := join (a:=32) (n:=32) (m:=32) (z:=(-59447)) (w:=(-75918)) p12487x1_2 p12487x2_3
private theorem p12487x0_3 : Sum (page 12487) 0 96 (-61600) := join (a:=0) (n:=32) (m:=64) (z:=73765) (w:=(-135365)) p12487x0_1 p12487x1_3
private theorem p12487x3_4 : Sum (page 12487) 96 32 53909 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12487x4_5 : Sum (page 12487) 128 32 7969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12487x3_5 : Sum (page 12487) 96 64 61878 := join (a:=96) (n:=32) (m:=32) (z:=53909) (w:=7969) p12487x3_4 p12487x4_5
private theorem p12487x5_6 : Sum (page 12487) 160 32 2608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12487x6_7 : Sum (page 12487) 192 18 (-2620) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12487x5_7 : Sum (page 12487) 160 50 (-12) := join (a:=160) (n:=32) (m:=18) (z:=2608) (w:=(-2620)) p12487x5_6 p12487x6_7
private theorem p12487x3_7 : Sum (page 12487) 96 114 61866 := join (a:=96) (n:=64) (m:=50) (z:=61878) (w:=(-12)) p12487x3_5 p12487x5_7
private theorem p12487x0_7 : Sum (page 12487) 0 210 266 := join (a:=0) (n:=96) (m:=114) (z:=(-61600)) (w:=61866) p12487x0_3 p12487x3_7
private theorem r12487 : Mixed 12487 12488 := rect_one (certify (K:=372) (blocks:=210) (s:=(-2125)) (t:=266) (by decide +kernel) s12487x0_2 p12487x0_7 (by decide +kernel))
private theorem g12487 : Mixed 12488 12491 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s12491x0_1 : Sum (candidate 12491) 1 192 624 := checked (by decide +kernel)
private theorem s12491x1_2 : Sum (candidate 12491) 193 180 (-2735) := checked (by decide +kernel)
private theorem s12491x0_2 : Sum (candidate 12491) 1 372 (-2111) := join (a:=1) (n:=192) (m:=180) (z:=624) (w:=(-2735)) s12491x0_1 s12491x1_2
private theorem p12491x0_1 : Sum (page 12491) 0 32 73706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12491x1_2 : Sum (page 12491) 32 32 (-59393) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12491x2_3 : Sum (page 12491) 64 32 (-75849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12491x1_3 : Sum (page 12491) 32 64 (-135242) := join (a:=32) (n:=32) (m:=32) (z:=(-59393)) (w:=(-75849)) p12491x1_2 p12491x2_3
private theorem p12491x0_3 : Sum (page 12491) 0 96 (-61536) := join (a:=0) (n:=32) (m:=64) (z:=73706) (w:=(-135242)) p12491x0_1 p12491x1_3
private theorem p12491x3_4 : Sum (page 12491) 96 32 53855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12491x4_5 : Sum (page 12491) 128 32 7951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12491x3_5 : Sum (page 12491) 96 64 61806 := join (a:=96) (n:=32) (m:=32) (z:=53855) (w:=7951) p12491x3_4 p12491x4_5
private theorem p12491x5_6 : Sum (page 12491) 160 32 2580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12491x6_7 : Sum (page 12491) 192 18 (-2598) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12491x5_7 : Sum (page 12491) 160 50 (-18) := join (a:=160) (n:=32) (m:=18) (z:=2580) (w:=(-2598)) p12491x5_6 p12491x6_7
private theorem p12491x3_7 : Sum (page 12491) 96 114 61788 := join (a:=96) (n:=64) (m:=50) (z:=61806) (w:=(-18)) p12491x3_5 p12491x5_7
private theorem p12491x0_7 : Sum (page 12491) 0 210 252 := join (a:=0) (n:=96) (m:=114) (z:=(-61536)) (w:=61788) p12491x0_3 p12491x3_7
private theorem r12491 : Mixed 12491 12492 := rect_one (certify (K:=372) (blocks:=210) (s:=(-2111)) (t:=252) (by decide +kernel) s12491x0_2 p12491x0_7 (by decide +kernel))
private theorem g12491 : Mixed 12492 12497 := from_sparse (skip_interval (n:=5) (w:=0x10018081a04) (by decide +kernel))
private theorem s12497x0_1 : Sum (candidate 12497) 1 192 632 := checked (by decide +kernel)
private theorem s12497x1_2 : Sum (candidate 12497) 193 180 (-2569) := checked (by decide +kernel)
private theorem s12497x0_2 : Sum (candidate 12497) 1 372 (-1937) := join (a:=1) (n:=192) (m:=180) (z:=632) (w:=(-2569)) s12497x0_1 s12497x1_2
private theorem p12497x0_1 : Sum (page 12497) 0 32 73750 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12497x1_2 : Sum (page 12497) 32 32 (-59464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12497x2_3 : Sum (page 12497) 64 32 (-75872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12497x1_3 : Sum (page 12497) 32 64 (-135336) := join (a:=32) (n:=32) (m:=32) (z:=(-59464)) (w:=(-75872)) p12497x1_2 p12497x2_3
private theorem p12497x0_3 : Sum (page 12497) 0 96 (-61586) := join (a:=0) (n:=32) (m:=64) (z:=73750) (w:=(-135336)) p12497x0_1 p12497x1_3
private theorem p12497x3_4 : Sum (page 12497) 96 32 53789 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12497x4_5 : Sum (page 12497) 128 32 7964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12497x3_5 : Sum (page 12497) 96 64 61753 := join (a:=96) (n:=32) (m:=32) (z:=53789) (w:=7964) p12497x3_4 p12497x4_5
private theorem p12497x5_6 : Sum (page 12497) 160 32 2585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12497x6_7 : Sum (page 12497) 192 18 (-2674) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12497x5_7 : Sum (page 12497) 160 50 (-89) := join (a:=160) (n:=32) (m:=18) (z:=2585) (w:=(-2674)) p12497x5_6 p12497x6_7
private theorem p12497x3_7 : Sum (page 12497) 96 114 61664 := join (a:=96) (n:=64) (m:=50) (z:=61753) (w:=(-89)) p12497x3_5 p12497x5_7
private theorem p12497x0_7 : Sum (page 12497) 0 210 78 := join (a:=0) (n:=96) (m:=114) (z:=(-61586)) (w:=61664) p12497x0_3 p12497x3_7
private theorem r12497 : Mixed 12497 12498 := rect_one (certify (K:=372) (blocks:=210) (s:=(-1937)) (t:=78) (by decide +kernel) s12497x0_2 p12497x0_7 (by decide +kernel))
private theorem g12497 : Mixed 12498 12503 := from_sparse (skip_interval (n:=5) (w:=0x20d8103a02) (by decide +kernel))
private theorem s12503x0_1 : Sum (candidate 12503) 1 192 494 := checked (by decide +kernel)
private theorem s12503x1_2 : Sum (candidate 12503) 193 179 (-2534) := checked (by decide +kernel)
private theorem s12503x0_2 : Sum (candidate 12503) 1 371 (-2040) := join (a:=1) (n:=192) (m:=179) (z:=494) (w:=(-2534)) s12503x0_1 s12503x1_2
private theorem p12503x0_1 : Sum (page 12503) 0 32 73693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12503x1_2 : Sum (page 12503) 32 32 (-59397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12503x2_3 : Sum (page 12503) 64 32 (-75791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12503x1_3 : Sum (page 12503) 32 64 (-135188) := join (a:=32) (n:=32) (m:=32) (z:=(-59397)) (w:=(-75791)) p12503x1_2 p12503x2_3
private theorem p12503x0_3 : Sum (page 12503) 0 96 (-61495) := join (a:=0) (n:=32) (m:=64) (z:=73693) (w:=(-135188)) p12503x0_1 p12503x1_3
private theorem p12503x3_4 : Sum (page 12503) 96 32 53798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12503x4_5 : Sum (page 12503) 128 32 8036 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12503x3_5 : Sum (page 12503) 96 64 61834 := join (a:=96) (n:=32) (m:=32) (z:=53798) (w:=8036) p12503x3_4 p12503x4_5
private theorem p12503x5_6 : Sum (page 12503) 160 32 2558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12503x6_7 : Sum (page 12503) 192 18 (-2711) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12503x5_7 : Sum (page 12503) 160 50 (-153) := join (a:=160) (n:=32) (m:=18) (z:=2558) (w:=(-2711)) p12503x5_6 p12503x6_7
private theorem p12503x3_7 : Sum (page 12503) 96 114 61681 := join (a:=96) (n:=64) (m:=50) (z:=61834) (w:=(-153)) p12503x3_5 p12503x5_7
private theorem p12503x0_7 : Sum (page 12503) 0 210 186 := join (a:=0) (n:=96) (m:=114) (z:=(-61495)) (w:=61681) p12503x0_3 p12503x3_7
private theorem r12503 : Mixed 12503 12504 := rect_one (certify (K:=371) (blocks:=210) (s:=(-2040)) (t:=186) (by decide +kernel) s12503x0_2 p12503x0_7 (by decide +kernel))
private theorem g12503 : Mixed 12504 12511 := from_sparse (skip_interval (n:=7) (w:=0x80e04018080a08) (by decide +kernel))
private theorem s12511x0_1 : Sum (candidate 12511) 1 192 448 := checked (by decide +kernel)
private theorem s12511x1_2 : Sum (candidate 12511) 193 179 (-2448) := checked (by decide +kernel)
private theorem s12511x0_2 : Sum (candidate 12511) 1 371 (-2000) := join (a:=1) (n:=192) (m:=179) (z:=448) (w:=(-2448)) s12511x0_1 s12511x1_2
private theorem p12511x0_1 : Sum (page 12511) 0 32 73640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12511x1_2 : Sum (page 12511) 32 32 (-59360) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12511x2_3 : Sum (page 12511) 64 32 (-75800) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12511x1_3 : Sum (page 12511) 32 64 (-135160) := join (a:=32) (n:=32) (m:=32) (z:=(-59360)) (w:=(-75800)) p12511x1_2 p12511x2_3
private theorem p12511x0_3 : Sum (page 12511) 0 96 (-61520) := join (a:=0) (n:=32) (m:=64) (z:=73640) (w:=(-135160)) p12511x0_1 p12511x1_3
private theorem p12511x3_4 : Sum (page 12511) 96 32 53762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12511x4_5 : Sum (page 12511) 128 32 7978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12511x3_5 : Sum (page 12511) 96 64 61740 := join (a:=96) (n:=32) (m:=32) (z:=53762) (w:=7978) p12511x3_4 p12511x4_5
private theorem p12511x5_6 : Sum (page 12511) 160 32 2631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12511x6_7 : Sum (page 12511) 192 18 (-2705) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12511x5_7 : Sum (page 12511) 160 50 (-74) := join (a:=160) (n:=32) (m:=18) (z:=2631) (w:=(-2705)) p12511x5_6 p12511x6_7
private theorem p12511x3_7 : Sum (page 12511) 96 114 61666 := join (a:=96) (n:=64) (m:=50) (z:=61740) (w:=(-74)) p12511x3_5 p12511x5_7
private theorem p12511x0_7 : Sum (page 12511) 0 210 146 := join (a:=0) (n:=96) (m:=114) (z:=(-61520)) (w:=61666) p12511x0_3 p12511x3_7
private theorem r12511 : Mixed 12511 12512 := rect_one (certify (K:=371) (blocks:=210) (s:=(-2000)) (t:=146) (by decide +kernel) s12511x0_2 p12511x0_7 (by decide +kernel))
private theorem g12511 : Mixed 12512 12517 := from_sparse (skip_interval (n:=5) (w:=0x4028080620) (by decide +kernel))
private theorem s12517x0_1 : Sum (candidate 12517) 1 192 542 := checked (by decide +kernel)
private theorem s12517x1_2 : Sum (candidate 12517) 193 179 (-2676) := checked (by decide +kernel)
private theorem s12517x0_2 : Sum (candidate 12517) 1 371 (-2134) := join (a:=1) (n:=192) (m:=179) (z:=542) (w:=(-2676)) s12517x0_1 s12517x1_2
private theorem p12517x0_1 : Sum (page 12517) 0 32 73611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12517x1_2 : Sum (page 12517) 32 32 (-59324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12517x2_3 : Sum (page 12517) 64 32 (-75693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12517x1_3 : Sum (page 12517) 32 64 (-135017) := join (a:=32) (n:=32) (m:=32) (z:=(-59324)) (w:=(-75693)) p12517x1_2 p12517x2_3
private theorem p12517x0_3 : Sum (page 12517) 0 96 (-61406) := join (a:=0) (n:=32) (m:=64) (z:=73611) (w:=(-135017)) p12517x0_1 p12517x1_3
private theorem p12517x3_4 : Sum (page 12517) 96 32 53741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12517x4_5 : Sum (page 12517) 128 32 7947 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12517x3_5 : Sum (page 12517) 96 64 61688 := join (a:=96) (n:=32) (m:=32) (z:=53741) (w:=7947) p12517x3_4 p12517x4_5
private theorem p12517x5_6 : Sum (page 12517) 160 32 2627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12517x6_7 : Sum (page 12517) 192 18 (-2629) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12517x5_7 : Sum (page 12517) 160 50 (-2) := join (a:=160) (n:=32) (m:=18) (z:=2627) (w:=(-2629)) p12517x5_6 p12517x6_7
private theorem p12517x3_7 : Sum (page 12517) 96 114 61686 := join (a:=96) (n:=64) (m:=50) (z:=61688) (w:=(-2)) p12517x3_5 p12517x5_7
private theorem p12517x0_7 : Sum (page 12517) 0 210 280 := join (a:=0) (n:=96) (m:=114) (z:=(-61406)) (w:=61686) p12517x0_3 p12517x3_7
private theorem r12517 : Mixed 12517 12518 := rect_one (certify (K:=371) (blocks:=210) (s:=(-2134)) (t:=280) (by decide +kernel) s12517x0_2 p12517x0_7 (by decide +kernel))
private theorem g12517 : Mixed 12518 12527 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02098201202) (by decide +kernel))
private theorem s12527x0_1 : Sum (candidate 12527) 1 192 617 := checked (by decide +kernel)
private theorem s12527x1_2 : Sum (candidate 12527) 193 179 (-2646) := checked (by decide +kernel)
private theorem s12527x0_2 : Sum (candidate 12527) 1 371 (-2029) := join (a:=1) (n:=192) (m:=179) (z:=617) (w:=(-2646)) s12527x0_1 s12527x1_2
private theorem p12527x0_1 : Sum (page 12527) 0 32 73494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12527x1_2 : Sum (page 12527) 32 32 (-59241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12527x2_3 : Sum (page 12527) 64 32 (-75691) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12527x1_3 : Sum (page 12527) 32 64 (-134932) := join (a:=32) (n:=32) (m:=32) (z:=(-59241)) (w:=(-75691)) p12527x1_2 p12527x2_3
private theorem p12527x0_3 : Sum (page 12527) 0 96 (-61438) := join (a:=0) (n:=32) (m:=64) (z:=73494) (w:=(-134932)) p12527x0_1 p12527x1_3
private theorem p12527x3_4 : Sum (page 12527) 96 32 53672 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12527x4_5 : Sum (page 12527) 128 32 7968 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12527x3_5 : Sum (page 12527) 96 64 61640 := join (a:=96) (n:=32) (m:=32) (z:=53672) (w:=7968) p12527x3_4 p12527x4_5
private theorem p12527x5_6 : Sum (page 12527) 160 32 2616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12527x6_7 : Sum (page 12527) 192 18 (-2643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12527x5_7 : Sum (page 12527) 160 50 (-27) := join (a:=160) (n:=32) (m:=18) (z:=2616) (w:=(-2643)) p12527x5_6 p12527x6_7
private theorem p12527x3_7 : Sum (page 12527) 96 114 61613 := join (a:=96) (n:=64) (m:=50) (z:=61640) (w:=(-27)) p12527x3_5 p12527x5_7
private theorem p12527x0_7 : Sum (page 12527) 0 210 175 := join (a:=0) (n:=96) (m:=114) (z:=(-61438)) (w:=61613) p12527x0_3 p12527x3_7
private theorem r12527 : Mixed 12527 12528 := rect_one (certify (K:=371) (blocks:=210) (s:=(-2029)) (t:=175) (by decide +kernel) s12527x0_2 p12527x0_7 (by decide +kernel))
private theorem g12527 : Mixed 12528 12539 := from_sparse (skip_interval (n:=11) (w:=0x8120802808a604018081610) (by decide +kernel))
private theorem s12539x0_1 : Sum (candidate 12539) 1 192 711 := checked (by decide +kernel)
private theorem s12539x1_2 : Sum (candidate 12539) 193 178 (-2642) := checked (by decide +kernel)
private theorem s12539x0_2 : Sum (candidate 12539) 1 370 (-1931) := join (a:=1) (n:=192) (m:=178) (z:=711) (w:=(-2642)) s12539x0_1 s12539x1_2
private theorem p12539x0_1 : Sum (page 12539) 0 32 73516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12539x1_2 : Sum (page 12539) 32 32 (-59167) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12539x2_3 : Sum (page 12539) 64 32 (-75656) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12539x1_3 : Sum (page 12539) 32 64 (-134823) := join (a:=32) (n:=32) (m:=32) (z:=(-59167)) (w:=(-75656)) p12539x1_2 p12539x2_3
private theorem p12539x0_3 : Sum (page 12539) 0 96 (-61307) := join (a:=0) (n:=32) (m:=64) (z:=73516) (w:=(-134823)) p12539x0_1 p12539x1_3
private theorem p12539x3_4 : Sum (page 12539) 96 32 53613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12539x4_5 : Sum (page 12539) 128 32 7903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12539x3_5 : Sum (page 12539) 96 64 61516 := join (a:=96) (n:=32) (m:=32) (z:=53613) (w:=7903) p12539x3_4 p12539x4_5
private theorem p12539x5_6 : Sum (page 12539) 160 32 2566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12539x6_7 : Sum (page 12539) 192 18 (-2693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12539x5_7 : Sum (page 12539) 160 50 (-127) := join (a:=160) (n:=32) (m:=18) (z:=2566) (w:=(-2693)) p12539x5_6 p12539x6_7
private theorem p12539x3_7 : Sum (page 12539) 96 114 61389 := join (a:=96) (n:=64) (m:=50) (z:=61516) (w:=(-127)) p12539x3_5 p12539x5_7
private theorem p12539x0_7 : Sum (page 12539) 0 210 82 := join (a:=0) (n:=96) (m:=114) (z:=(-61307)) (w:=61389) p12539x0_3 p12539x3_7
private theorem r12539 : Mixed 12539 12540 := rect_one (certify (K:=370) (blocks:=210) (s:=(-1931)) (t:=82) (by decide +kernel) s12539x0_2 p12539x0_7 (by decide +kernel))
private theorem g12539 : Mixed 12540 12541 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s12541x0_1 : Sum (candidate 12541) 1 192 610 := checked (by decide +kernel)
private theorem s12541x1_2 : Sum (candidate 12541) 193 178 (-2644) := checked (by decide +kernel)
private theorem s12541x0_2 : Sum (candidate 12541) 1 370 (-2034) := join (a:=1) (n:=192) (m:=178) (z:=610) (w:=(-2644)) s12541x0_1 s12541x1_2
private theorem p12541x0_1 : Sum (page 12541) 0 32 73387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12541x1_2 : Sum (page 12541) 32 32 (-59175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12541x2_3 : Sum (page 12541) 64 32 (-75500) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12541x1_3 : Sum (page 12541) 32 64 (-134675) := join (a:=32) (n:=32) (m:=32) (z:=(-59175)) (w:=(-75500)) p12541x1_2 p12541x2_3
private theorem p12541x0_3 : Sum (page 12541) 0 96 (-61288) := join (a:=0) (n:=32) (m:=64) (z:=73387) (w:=(-134675)) p12541x0_1 p12541x1_3
private theorem p12541x3_4 : Sum (page 12541) 96 32 53622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12541x4_5 : Sum (page 12541) 128 32 7936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12541x3_5 : Sum (page 12541) 96 64 61558 := join (a:=96) (n:=32) (m:=32) (z:=53622) (w:=7936) p12541x3_4 p12541x4_5
private theorem p12541x5_6 : Sum (page 12541) 160 32 2622 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12541x6_7 : Sum (page 12541) 192 18 (-2707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12541x5_7 : Sum (page 12541) 160 50 (-85) := join (a:=160) (n:=32) (m:=18) (z:=2622) (w:=(-2707)) p12541x5_6 p12541x6_7
private theorem p12541x3_7 : Sum (page 12541) 96 114 61473 := join (a:=96) (n:=64) (m:=50) (z:=61558) (w:=(-85)) p12541x3_5 p12541x5_7
private theorem p12541x0_7 : Sum (page 12541) 0 210 185 := join (a:=0) (n:=96) (m:=114) (z:=(-61288)) (w:=61473) p12541x0_3 p12541x3_7
private theorem r12541 : Mixed 12541 12542 := rect_one (certify (K:=370) (blocks:=210) (s:=(-2034)) (t:=185) (by decide +kernel) s12541x0_2 p12541x0_7 (by decide +kernel))
private theorem g12541 : Mixed 12542 12547 := from_sparse (skip_interval (n:=5) (w:=0x2028c40602) (by decide +kernel))
private theorem s12547x0_1 : Sum (candidate 12547) 1 192 543 := checked (by decide +kernel)
private theorem s12547x1_2 : Sum (candidate 12547) 193 178 (-2619) := checked (by decide +kernel)
private theorem s12547x0_2 : Sum (candidate 12547) 1 370 (-2076) := join (a:=1) (n:=192) (m:=178) (z:=543) (w:=(-2619)) s12547x0_1 s12547x1_2
private theorem p12547x0_1 : Sum (page 12547) 0 32 73444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12547x1_2 : Sum (page 12547) 32 32 (-59201) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12547x2_3 : Sum (page 12547) 64 32 (-75556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12547x1_3 : Sum (page 12547) 32 64 (-134757) := join (a:=32) (n:=32) (m:=32) (z:=(-59201)) (w:=(-75556)) p12547x1_2 p12547x2_3
private theorem p12547x0_3 : Sum (page 12547) 0 96 (-61313) := join (a:=0) (n:=32) (m:=64) (z:=73444) (w:=(-134757)) p12547x0_1 p12547x1_3
private theorem p12547x3_4 : Sum (page 12547) 96 32 53561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12547x4_5 : Sum (page 12547) 128 32 8016 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12547x3_5 : Sum (page 12547) 96 64 61577 := join (a:=96) (n:=32) (m:=32) (z:=53561) (w:=8016) p12547x3_4 p12547x4_5
private theorem p12547x5_6 : Sum (page 12547) 160 32 2589 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12547x6_7 : Sum (page 12547) 192 18 (-2626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12547x5_7 : Sum (page 12547) 160 50 (-37) := join (a:=160) (n:=32) (m:=18) (z:=2589) (w:=(-2626)) p12547x5_6 p12547x6_7
private theorem p12547x3_7 : Sum (page 12547) 96 114 61540 := join (a:=96) (n:=64) (m:=50) (z:=61577) (w:=(-37)) p12547x3_5 p12547x5_7
private theorem p12547x0_7 : Sum (page 12547) 0 210 227 := join (a:=0) (n:=96) (m:=114) (z:=(-61313)) (w:=61540) p12547x0_3 p12547x3_7
private theorem r12547 : Mixed 12547 12548 := rect_one (certify (K:=370) (blocks:=210) (s:=(-2076)) (t:=227) (by decide +kernel) s12547x0_2 p12547x0_7 (by decide +kernel))
private theorem g12547 : Mixed 12548 12553 := from_sparse (skip_interval (n:=5) (w:=0x8038080604) (by decide +kernel))
private theorem s12553x0_1 : Sum (candidate 12553) 1 192 442 := checked (by decide +kernel)
private theorem s12553x1_2 : Sum (candidate 12553) 193 178 (-2544) := checked (by decide +kernel)
private theorem s12553x0_2 : Sum (candidate 12553) 1 370 (-2102) := join (a:=1) (n:=192) (m:=178) (z:=442) (w:=(-2544)) s12553x0_1 s12553x1_2
private theorem p12553x0_1 : Sum (page 12553) 0 32 73376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12553x1_2 : Sum (page 12553) 32 32 (-59115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12553x2_3 : Sum (page 12553) 64 32 (-75515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12553x1_3 : Sum (page 12553) 32 64 (-134630) := join (a:=32) (n:=32) (m:=32) (z:=(-59115)) (w:=(-75515)) p12553x1_2 p12553x2_3
private theorem p12553x0_3 : Sum (page 12553) 0 96 (-61254) := join (a:=0) (n:=32) (m:=64) (z:=73376) (w:=(-134630)) p12553x0_1 p12553x1_3
private theorem p12553x3_4 : Sum (page 12553) 96 32 53583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12553x4_5 : Sum (page 12553) 128 32 7919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12553x3_5 : Sum (page 12553) 96 64 61502 := join (a:=96) (n:=32) (m:=32) (z:=53583) (w:=7919) p12553x3_4 p12553x4_5
private theorem p12553x5_6 : Sum (page 12553) 160 32 2571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12553x6_7 : Sum (page 12553) 192 18 (-2566) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12553x5_7 : Sum (page 12553) 160 50 5 := join (a:=160) (n:=32) (m:=18) (z:=2571) (w:=(-2566)) p12553x5_6 p12553x6_7
private theorem p12553x3_7 : Sum (page 12553) 96 114 61507 := join (a:=96) (n:=64) (m:=50) (z:=61502) (w:=5) p12553x3_5 p12553x5_7
private theorem p12553x0_7 : Sum (page 12553) 0 210 253 := join (a:=0) (n:=96) (m:=114) (z:=(-61254)) (w:=61507) p12553x0_3 p12553x3_7
private theorem r12553 : Mixed 12553 12554 := rect_one (certify (K:=370) (blocks:=210) (s:=(-2102)) (t:=253) (by decide +kernel) s12553x0_2 p12553x0_7 (by decide +kernel))
private theorem g12553 : Mixed 12554 12569 := from_sparse (skip_interval (n:=15) (w:=0x2006020281022020184026020e810a202) (by decide +kernel))
private theorem s12569x0_1 : Sum (candidate 12569) 1 192 855 := checked (by decide +kernel)
private theorem s12569x1_2 : Sum (candidate 12569) 193 177 (-2799) := checked (by decide +kernel)
private theorem s12569x0_2 : Sum (candidate 12569) 1 369 (-1944) := join (a:=1) (n:=192) (m:=177) (z:=855) (w:=(-2799)) s12569x0_1 s12569x1_2
private theorem p12569x0_1 : Sum (page 12569) 0 32 73241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12569x1_2 : Sum (page 12569) 32 32 (-59067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12569x2_3 : Sum (page 12569) 64 32 (-75441) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12569x1_3 : Sum (page 12569) 32 64 (-134508) := join (a:=32) (n:=32) (m:=32) (z:=(-59067)) (w:=(-75441)) p12569x1_2 p12569x2_3
private theorem p12569x0_3 : Sum (page 12569) 0 96 (-61267) := join (a:=0) (n:=32) (m:=64) (z:=73241) (w:=(-134508)) p12569x0_1 p12569x1_3
private theorem p12569x3_4 : Sum (page 12569) 96 32 53535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12569x4_5 : Sum (page 12569) 128 32 7945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12569x3_5 : Sum (page 12569) 96 64 61480 := join (a:=96) (n:=32) (m:=32) (z:=53535) (w:=7945) p12569x3_4 p12569x4_5
private theorem p12569x5_6 : Sum (page 12569) 160 32 2576 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12569x6_7 : Sum (page 12569) 192 18 (-2689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12569x5_7 : Sum (page 12569) 160 50 (-113) := join (a:=160) (n:=32) (m:=18) (z:=2576) (w:=(-2689)) p12569x5_6 p12569x6_7
private theorem p12569x3_7 : Sum (page 12569) 96 114 61367 := join (a:=96) (n:=64) (m:=50) (z:=61480) (w:=(-113)) p12569x3_5 p12569x5_7
private theorem p12569x0_7 : Sum (page 12569) 0 210 100 := join (a:=0) (n:=96) (m:=114) (z:=(-61267)) (w:=61367) p12569x0_3 p12569x3_7
private theorem r12569 : Mixed 12569 12570 := rect_one (certify (K:=369) (blocks:=210) (s:=(-1944)) (t:=100) (by decide +kernel) s12569x0_2 p12569x0_7 (by decide +kernel))
private theorem g12569 : Mixed 12570 12577 := from_sparse (skip_interval (n:=7) (w:=0x803202048101a02) (by decide +kernel))
private theorem s12577x0_1 : Sum (candidate 12577) 1 192 756 := checked (by decide +kernel)
private theorem s12577x1_2 : Sum (candidate 12577) 193 179 (-2798) := checked (by decide +kernel)
private theorem s12577x0_2 : Sum (candidate 12577) 1 371 (-2042) := join (a:=1) (n:=192) (m:=179) (z:=756) (w:=(-2798)) s12577x0_1 s12577x1_2
private theorem p12577x0_1 : Sum (page 12577) 0 32 73249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12577x1_2 : Sum (page 12577) 32 32 (-58971) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12577x2_3 : Sum (page 12577) 64 32 (-75356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12577x1_3 : Sum (page 12577) 32 64 (-134327) := join (a:=32) (n:=32) (m:=32) (z:=(-58971)) (w:=(-75356)) p12577x1_2 p12577x2_3
private theorem p12577x0_3 : Sum (page 12577) 0 96 (-61078) := join (a:=0) (n:=32) (m:=64) (z:=73249) (w:=(-134327)) p12577x0_1 p12577x1_3
private theorem p12577x3_4 : Sum (page 12577) 96 32 53456 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12577x4_5 : Sum (page 12577) 128 32 7942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12577x3_5 : Sum (page 12577) 96 64 61398 := join (a:=96) (n:=32) (m:=32) (z:=53456) (w:=7942) p12577x3_4 p12577x4_5
private theorem p12577x5_6 : Sum (page 12577) 160 32 2565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12577x6_7 : Sum (page 12577) 192 17 (-4552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12577x5_7 : Sum (page 12577) 160 49 (-1987) := join (a:=160) (n:=32) (m:=17) (z:=2565) (w:=(-4552)) p12577x5_6 p12577x6_7
private theorem p12577x3_7 : Sum (page 12577) 96 113 59411 := join (a:=96) (n:=64) (m:=49) (z:=61398) (w:=(-1987)) p12577x3_5 p12577x5_7
private theorem p12577x0_7 : Sum (page 12577) 0 209 (-1667) := join (a:=0) (n:=96) (m:=113) (z:=(-61078)) (w:=59411) p12577x0_3 p12577x3_7
private theorem r12577 : Mixed 12577 12578 := rect_one (certify (K:=371) (blocks:=209) (s:=(-2042)) (t:=(-1667)) (by decide +kernel) s12577x0_2 p12577x0_7 (by decide +kernel))
private theorem g12577 : Mixed 12578 12583 := from_sparse (skip_interval (n:=5) (w:=0x20b8100602) (by decide +kernel))
private theorem s12583x0_1 : Sum (candidate 12583) 1 192 577 := checked (by decide +kernel)
private theorem s12583x1_2 : Sum (candidate 12583) 193 179 (-2653) := checked (by decide +kernel)
private theorem s12583x0_2 : Sum (candidate 12583) 1 371 (-2076) := join (a:=1) (n:=192) (m:=179) (z:=577) (w:=(-2653)) s12583x0_1 s12583x1_2
private theorem p12583x0_1 : Sum (page 12583) 0 32 73179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12583x1_2 : Sum (page 12583) 32 32 (-58963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12583x2_3 : Sum (page 12583) 64 32 (-75307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12583x1_3 : Sum (page 12583) 32 64 (-134270) := join (a:=32) (n:=32) (m:=32) (z:=(-58963)) (w:=(-75307)) p12583x1_2 p12583x2_3
private theorem p12583x0_3 : Sum (page 12583) 0 96 (-61091) := join (a:=0) (n:=32) (m:=64) (z:=73179) (w:=(-134270)) p12583x0_1 p12583x1_3
private theorem p12583x3_4 : Sum (page 12583) 96 32 53453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12583x4_5 : Sum (page 12583) 128 32 7916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12583x3_5 : Sum (page 12583) 96 64 61369 := join (a:=96) (n:=32) (m:=32) (z:=53453) (w:=7916) p12583x3_4 p12583x4_5
private theorem p12583x5_6 : Sum (page 12583) 160 32 2570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12583x6_7 : Sum (page 12583) 192 17 (-4481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12583x5_7 : Sum (page 12583) 160 49 (-1911) := join (a:=160) (n:=32) (m:=17) (z:=2570) (w:=(-4481)) p12583x5_6 p12583x6_7
private theorem p12583x3_7 : Sum (page 12583) 96 113 59458 := join (a:=96) (n:=64) (m:=49) (z:=61369) (w:=(-1911)) p12583x3_5 p12583x5_7
private theorem p12583x0_7 : Sum (page 12583) 0 209 (-1633) := join (a:=0) (n:=96) (m:=113) (z:=(-61091)) (w:=59458) p12583x0_3 p12583x3_7
private theorem r12583 : Mixed 12583 12584 := rect_one (certify (K:=371) (blocks:=209) (s:=(-2076)) (t:=(-1633)) (by decide +kernel) s12583x0_2 p12583x0_7 (by decide +kernel))
private theorem g12583 : Mixed 12584 12589 := from_sparse (skip_interval (n:=5) (w:=0x4148080608) (by decide +kernel))
private theorem s12589x0_1 : Sum (candidate 12589) 1 192 583 := checked (by decide +kernel)
private theorem s12589x1_2 : Sum (candidate 12589) 193 179 (-2738) := checked (by decide +kernel)
private theorem s12589x0_2 : Sum (candidate 12589) 1 371 (-2155) := join (a:=1) (n:=192) (m:=179) (z:=583) (w:=(-2738)) s12589x0_1 s12589x1_2
private theorem p12589x0_1 : Sum (page 12589) 0 32 73171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12589x1_2 : Sum (page 12589) 32 32 (-58932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12589x2_3 : Sum (page 12589) 64 32 (-75265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12589x1_3 : Sum (page 12589) 32 64 (-134197) := join (a:=32) (n:=32) (m:=32) (z:=(-58932)) (w:=(-75265)) p12589x1_2 p12589x2_3
private theorem p12589x0_3 : Sum (page 12589) 0 96 (-61026) := join (a:=0) (n:=32) (m:=64) (z:=73171) (w:=(-134197)) p12589x0_1 p12589x1_3
private theorem p12589x3_4 : Sum (page 12589) 96 32 53457 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12589x4_5 : Sum (page 12589) 128 32 7933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12589x3_5 : Sum (page 12589) 96 64 61390 := join (a:=96) (n:=32) (m:=32) (z:=53457) (w:=7933) p12589x3_4 p12589x4_5
private theorem p12589x5_6 : Sum (page 12589) 160 32 2559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12589x6_7 : Sum (page 12589) 192 17 (-4477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12589x5_7 : Sum (page 12589) 160 49 (-1918) := join (a:=160) (n:=32) (m:=17) (z:=2559) (w:=(-4477)) p12589x5_6 p12589x6_7
private theorem p12589x3_7 : Sum (page 12589) 96 113 59472 := join (a:=96) (n:=64) (m:=49) (z:=61390) (w:=(-1918)) p12589x3_5 p12589x5_7
private theorem p12589x0_7 : Sum (page 12589) 0 209 (-1554) := join (a:=0) (n:=96) (m:=113) (z:=(-61026)) (w:=59472) p12589x0_3 p12589x3_7
private theorem r12589 : Mixed 12589 12590 := rect_one (certify (K:=371) (blocks:=209) (s:=(-2155)) (t:=(-1554)) (by decide +kernel) s12589x0_2 p12589x0_7 (by decide +kernel))
private theorem g12589 : Mixed 12590 12601 := from_sparse (skip_interval (n:=11) (w:=0x205602018100a02188401202) (by decide +kernel))
private theorem s12601x0_1 : Sum (candidate 12601) 1 192 765 := checked (by decide +kernel)
private theorem s12601x1_2 : Sum (candidate 12601) 193 178 (-2750) := checked (by decide +kernel)
private theorem s12601x0_2 : Sum (candidate 12601) 1 370 (-1985) := join (a:=1) (n:=192) (m:=178) (z:=765) (w:=(-2750)) s12601x0_1 s12601x1_2
private theorem p12601x0_1 : Sum (page 12601) 0 32 73103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12601x1_2 : Sum (page 12601) 32 32 (-58911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12601x2_3 : Sum (page 12601) 64 32 (-75205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12601x1_3 : Sum (page 12601) 32 64 (-134116) := join (a:=32) (n:=32) (m:=32) (z:=(-58911)) (w:=(-75205)) p12601x1_2 p12601x2_3
private theorem p12601x0_3 : Sum (page 12601) 0 96 (-61013) := join (a:=0) (n:=32) (m:=64) (z:=73103) (w:=(-134116)) p12601x0_1 p12601x1_3
private theorem p12601x3_4 : Sum (page 12601) 96 32 53341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12601x4_5 : Sum (page 12601) 128 32 7926 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12601x3_5 : Sum (page 12601) 96 64 61267 := join (a:=96) (n:=32) (m:=32) (z:=53341) (w:=7926) p12601x3_4 p12601x4_5
private theorem p12601x5_6 : Sum (page 12601) 160 32 2577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12601x6_7 : Sum (page 12601) 192 17 (-4545) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12601x5_7 : Sum (page 12601) 160 49 (-1968) := join (a:=160) (n:=32) (m:=17) (z:=2577) (w:=(-4545)) p12601x5_6 p12601x6_7
private theorem p12601x3_7 : Sum (page 12601) 96 113 59299 := join (a:=96) (n:=64) (m:=49) (z:=61267) (w:=(-1968)) p12601x3_5 p12601x5_7
private theorem p12601x0_7 : Sum (page 12601) 0 209 (-1714) := join (a:=0) (n:=96) (m:=113) (z:=(-61013)) (w:=59299) p12601x0_3 p12601x3_7
private theorem r12601 : Mixed 12601 12602 := rect_one (certify (K:=370) (blocks:=209) (s:=(-1985)) (t:=(-1714)) (by decide +kernel) s12601x0_2 p12601x0_7 (by decide +kernel))
private theorem g12601 : Mixed 12602 12611 := from_sparse (skip_interval (n:=9) (w:=0x20d9000e02028100602) (by decide +kernel))
private theorem s12611x0_1 : Sum (candidate 12611) 1 192 916 := checked (by decide +kernel)
private theorem s12611x1_2 : Sum (candidate 12611) 193 178 (-2985) := checked (by decide +kernel)
private theorem s12611x0_2 : Sum (candidate 12611) 1 370 (-2069) := join (a:=1) (n:=192) (m:=178) (z:=916) (w:=(-2985)) s12611x0_1 s12611x1_2
private theorem p12611x0_1 : Sum (page 12611) 0 32 73056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12611x1_2 : Sum (page 12611) 32 32 (-58861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12611x2_3 : Sum (page 12611) 64 32 (-75216) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12611x1_3 : Sum (page 12611) 32 64 (-134077) := join (a:=32) (n:=32) (m:=32) (z:=(-58861)) (w:=(-75216)) p12611x1_2 p12611x2_3
private theorem p12611x0_3 : Sum (page 12611) 0 96 (-61021) := join (a:=0) (n:=32) (m:=64) (z:=73056) (w:=(-134077)) p12611x0_1 p12611x1_3
private theorem p12611x3_4 : Sum (page 12611) 96 32 53373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12611x4_5 : Sum (page 12611) 128 32 7949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12611x3_5 : Sum (page 12611) 96 64 61322 := join (a:=96) (n:=32) (m:=32) (z:=53373) (w:=7949) p12611x3_4 p12611x4_5
private theorem p12611x5_6 : Sum (page 12611) 160 32 2597 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12611x6_7 : Sum (page 12611) 192 17 (-4528) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12611x5_7 : Sum (page 12611) 160 49 (-1931) := join (a:=160) (n:=32) (m:=17) (z:=2597) (w:=(-4528)) p12611x5_6 p12611x6_7
private theorem p12611x3_7 : Sum (page 12611) 96 113 59391 := join (a:=96) (n:=64) (m:=49) (z:=61322) (w:=(-1931)) p12611x3_5 p12611x5_7
private theorem p12611x0_7 : Sum (page 12611) 0 209 (-1630) := join (a:=0) (n:=96) (m:=113) (z:=(-61021)) (w:=59391) p12611x0_3 p12611x3_7
private theorem r12611 : Mixed 12611 12612 := rect_one (certify (K:=370) (blocks:=209) (s:=(-2069)) (t:=(-1630)) (by decide +kernel) s12611x0_2 p12611x0_7 (by decide +kernel))
private theorem g12611 : Mixed 12612 12613 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s12613x0_1 : Sum (candidate 12613) 1 192 858 := checked (by decide +kernel)
private theorem s12613x1_2 : Sum (candidate 12613) 193 178 (-2912) := checked (by decide +kernel)
private theorem s12613x0_2 : Sum (candidate 12613) 1 370 (-2054) := join (a:=1) (n:=192) (m:=178) (z:=858) (w:=(-2912)) s12613x0_1 s12613x1_2
private theorem p12613x0_1 : Sum (page 12613) 0 32 73036 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12613x1_2 : Sum (page 12613) 32 32 (-58866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12613x2_3 : Sum (page 12613) 64 32 (-75189) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12613x1_3 : Sum (page 12613) 32 64 (-134055) := join (a:=32) (n:=32) (m:=32) (z:=(-58866)) (w:=(-75189)) p12613x1_2 p12613x2_3
private theorem p12613x0_3 : Sum (page 12613) 0 96 (-61019) := join (a:=0) (n:=32) (m:=64) (z:=73036) (w:=(-134055)) p12613x0_1 p12613x1_3
private theorem p12613x3_4 : Sum (page 12613) 96 32 53315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12613x4_5 : Sum (page 12613) 128 32 7916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12613x3_5 : Sum (page 12613) 96 64 61231 := join (a:=96) (n:=32) (m:=32) (z:=53315) (w:=7916) p12613x3_4 p12613x4_5
private theorem p12613x5_6 : Sum (page 12613) 160 32 2602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12613x6_7 : Sum (page 12613) 192 17 (-4459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12613x5_7 : Sum (page 12613) 160 49 (-1857) := join (a:=160) (n:=32) (m:=17) (z:=2602) (w:=(-4459)) p12613x5_6 p12613x6_7
private theorem p12613x3_7 : Sum (page 12613) 96 113 59374 := join (a:=96) (n:=64) (m:=49) (z:=61231) (w:=(-1857)) p12613x3_5 p12613x5_7
private theorem p12613x0_7 : Sum (page 12613) 0 209 (-1645) := join (a:=0) (n:=96) (m:=113) (z:=(-61019)) (w:=59374) p12613x0_3 p12613x3_7
private theorem r12613 : Mixed 12613 12614 := rect_one (certify (K:=370) (blocks:=209) (s:=(-2054)) (t:=(-1645)) (by decide +kernel) s12613x0_2 p12613x0_7 (by decide +kernel))
private theorem g12613 : Mixed 12614 12619 := from_sparse (skip_interval (n:=5) (w:=0x2058200602) (by decide +kernel))
private theorem s12619x0_1 : Sum (candidate 12619) 1 192 647 := checked (by decide +kernel)
private theorem s12619x1_2 : Sum (candidate 12619) 193 178 (-2730) := checked (by decide +kernel)
private theorem s12619x0_2 : Sum (candidate 12619) 1 370 (-2083) := join (a:=1) (n:=192) (m:=178) (z:=647) (w:=(-2730)) s12619x0_1 s12619x1_2
private theorem p12619x0_1 : Sum (page 12619) 0 32 72964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12619x1_2 : Sum (page 12619) 32 32 (-58749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12619x2_3 : Sum (page 12619) 64 32 (-75118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12619x1_3 : Sum (page 12619) 32 64 (-133867) := join (a:=32) (n:=32) (m:=32) (z:=(-58749)) (w:=(-75118)) p12619x1_2 p12619x2_3
private theorem p12619x0_3 : Sum (page 12619) 0 96 (-60903) := join (a:=0) (n:=32) (m:=64) (z:=72964) (w:=(-133867)) p12619x0_1 p12619x1_3
private theorem p12619x3_4 : Sum (page 12619) 96 32 53216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12619x4_5 : Sum (page 12619) 128 32 7927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12619x3_5 : Sum (page 12619) 96 64 61143 := join (a:=96) (n:=32) (m:=32) (z:=53216) (w:=7927) p12619x3_4 p12619x4_5
private theorem p12619x5_6 : Sum (page 12619) 160 32 2568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12619x6_7 : Sum (page 12619) 192 17 (-4424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12619x5_7 : Sum (page 12619) 160 49 (-1856) := join (a:=160) (n:=32) (m:=17) (z:=2568) (w:=(-4424)) p12619x5_6 p12619x6_7
private theorem p12619x3_7 : Sum (page 12619) 96 113 59287 := join (a:=96) (n:=64) (m:=49) (z:=61143) (w:=(-1856)) p12619x3_5 p12619x5_7
private theorem p12619x0_7 : Sum (page 12619) 0 209 (-1616) := join (a:=0) (n:=96) (m:=113) (z:=(-60903)) (w:=59287) p12619x0_3 p12619x3_7
private theorem r12619 : Mixed 12619 12620 := rect_one (certify (K:=370) (blocks:=209) (s:=(-2083)) (t:=(-1616)) (by decide +kernel) s12619x0_2 p12619x0_7 (by decide +kernel))
private theorem g12619 : Mixed 12620 12637 := from_sparse (skip_interval (n:=17) (w:=0x402808060808808920404808ca10068080604) (by decide +kernel))
private theorem s12637x0_1 : Sum (candidate 12637) 1 192 838 := checked (by decide +kernel)
private theorem s12637x1_2 : Sum (candidate 12637) 193 177 (-2817) := checked (by decide +kernel)
private theorem s12637x0_2 : Sum (candidate 12637) 1 369 (-1979) := join (a:=1) (n:=192) (m:=177) (z:=838) (w:=(-2817)) s12637x0_1 s12637x1_2
private theorem p12637x0_1 : Sum (page 12637) 0 32 72942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12637x1_2 : Sum (page 12637) 32 32 (-58768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12637x2_3 : Sum (page 12637) 64 32 (-75035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12637x1_3 : Sum (page 12637) 32 64 (-133803) := join (a:=32) (n:=32) (m:=32) (z:=(-58768)) (w:=(-75035)) p12637x1_2 p12637x2_3
private theorem p12637x0_3 : Sum (page 12637) 0 96 (-60861) := join (a:=0) (n:=32) (m:=64) (z:=72942) (w:=(-133803)) p12637x0_1 p12637x1_3
private theorem p12637x3_4 : Sum (page 12637) 96 32 53152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12637x4_5 : Sum (page 12637) 128 32 7892 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12637x3_5 : Sum (page 12637) 96 64 61044 := join (a:=96) (n:=32) (m:=32) (z:=53152) (w:=7892) p12637x3_4 p12637x4_5
private theorem p12637x5_6 : Sum (page 12637) 160 32 2599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12637x6_7 : Sum (page 12637) 192 17 (-4492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12637x5_7 : Sum (page 12637) 160 49 (-1893) := join (a:=160) (n:=32) (m:=17) (z:=2599) (w:=(-4492)) p12637x5_6 p12637x6_7
private theorem p12637x3_7 : Sum (page 12637) 96 113 59151 := join (a:=96) (n:=64) (m:=49) (z:=61044) (w:=(-1893)) p12637x3_5 p12637x5_7
private theorem p12637x0_7 : Sum (page 12637) 0 209 (-1710) := join (a:=0) (n:=96) (m:=113) (z:=(-60861)) (w:=59151) p12637x0_3 p12637x3_7
private theorem r12637 : Mixed 12637 12638 := rect_one (certify (K:=369) (blocks:=209) (s:=(-1979)) (t:=(-1710)) (by decide +kernel) s12637x0_2 p12637x0_7 (by decide +kernel))
private theorem g12637 : Mixed 12638 12641 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s12641x0_1 : Sum (candidate 12641) 1 192 698 := checked (by decide +kernel)
private theorem s12641x1_2 : Sum (candidate 12641) 193 177 (-2754) := checked (by decide +kernel)
private theorem s12641x0_2 : Sum (candidate 12641) 1 369 (-2056) := join (a:=1) (n:=192) (m:=177) (z:=698) (w:=(-2754)) s12641x0_1 s12641x1_2
private theorem p12641x0_1 : Sum (page 12641) 0 32 72890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12641x1_2 : Sum (page 12641) 32 32 (-58741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12641x2_3 : Sum (page 12641) 64 32 (-75020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12641x1_3 : Sum (page 12641) 32 64 (-133761) := join (a:=32) (n:=32) (m:=32) (z:=(-58741)) (w:=(-75020)) p12641x1_2 p12641x2_3
private theorem p12641x0_3 : Sum (page 12641) 0 96 (-60871) := join (a:=0) (n:=32) (m:=64) (z:=72890) (w:=(-133761)) p12641x0_1 p12641x1_3
private theorem p12641x3_4 : Sum (page 12641) 96 32 53242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12641x4_5 : Sum (page 12641) 128 32 7911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12641x3_5 : Sum (page 12641) 96 64 61153 := join (a:=96) (n:=32) (m:=32) (z:=53242) (w:=7911) p12641x3_4 p12641x4_5
private theorem p12641x5_6 : Sum (page 12641) 160 32 2617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12641x6_7 : Sum (page 12641) 192 17 (-4532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12641x5_7 : Sum (page 12641) 160 49 (-1915) := join (a:=160) (n:=32) (m:=17) (z:=2617) (w:=(-4532)) p12641x5_6 p12641x6_7
private theorem p12641x3_7 : Sum (page 12641) 96 113 59238 := join (a:=96) (n:=64) (m:=49) (z:=61153) (w:=(-1915)) p12641x3_5 p12641x5_7
private theorem p12641x0_7 : Sum (page 12641) 0 209 (-1633) := join (a:=0) (n:=96) (m:=113) (z:=(-60871)) (w:=59238) p12641x0_3 p12641x3_7
private theorem r12641 : Mixed 12641 12642 := rect_one (certify (K:=369) (blocks:=209) (s:=(-2056)) (t:=(-1633)) (by decide +kernel) s12641x0_2 p12641x0_7 (by decide +kernel))
private theorem g12641 : Mixed 12642 12647 := from_sparse (skip_interval (n:=5) (w:=0x2048105e02) (by decide +kernel))
private theorem s12647x0_1 : Sum (candidate 12647) 1 192 947 := checked (by decide +kernel)
private theorem s12647x1_2 : Sum (candidate 12647) 193 177 (-2964) := checked (by decide +kernel)
private theorem s12647x0_2 : Sum (candidate 12647) 1 369 (-2017) := join (a:=1) (n:=192) (m:=177) (z:=947) (w:=(-2964)) s12647x0_1 s12647x1_2
private theorem p12647x0_1 : Sum (page 12647) 0 32 72792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12647x1_2 : Sum (page 12647) 32 32 (-58660) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12647x2_3 : Sum (page 12647) 64 32 (-74974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12647x1_3 : Sum (page 12647) 32 64 (-133634) := join (a:=32) (n:=32) (m:=32) (z:=(-58660)) (w:=(-74974)) p12647x1_2 p12647x2_3
private theorem p12647x0_3 : Sum (page 12647) 0 96 (-60842) := join (a:=0) (n:=32) (m:=64) (z:=72792) (w:=(-133634)) p12647x0_1 p12647x1_3
private theorem p12647x3_4 : Sum (page 12647) 96 32 53139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12647x4_5 : Sum (page 12647) 128 32 7871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12647x3_5 : Sum (page 12647) 96 64 61010 := join (a:=96) (n:=32) (m:=32) (z:=53139) (w:=7871) p12647x3_4 p12647x4_5
private theorem p12647x5_6 : Sum (page 12647) 160 32 2571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12647x6_7 : Sum (page 12647) 192 17 (-4411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12647x5_7 : Sum (page 12647) 160 49 (-1840) := join (a:=160) (n:=32) (m:=17) (z:=2571) (w:=(-4411)) p12647x5_6 p12647x6_7
private theorem p12647x3_7 : Sum (page 12647) 96 113 59170 := join (a:=96) (n:=64) (m:=49) (z:=61010) (w:=(-1840)) p12647x3_5 p12647x5_7
private theorem p12647x0_7 : Sum (page 12647) 0 209 (-1672) := join (a:=0) (n:=96) (m:=113) (z:=(-60842)) (w:=59170) p12647x0_3 p12647x3_7
private theorem r12647 : Mixed 12647 12648 := rect_one (certify (K:=369) (blocks:=209) (s:=(-2017)) (t:=(-1672)) (by decide +kernel) s12647x0_2 p12647x0_7 (by decide +kernel))
private theorem g12647 : Mixed 12648 12653 := from_sparse (skip_interval (n:=5) (w:=0x4018080e08) (by decide +kernel))
private theorem s12653x0_1 : Sum (candidate 12653) 1 192 892 := checked (by decide +kernel)
private theorem s12653x1_2 : Sum (candidate 12653) 193 177 (-2925) := checked (by decide +kernel)
private theorem s12653x0_2 : Sum (candidate 12653) 1 369 (-2033) := join (a:=1) (n:=192) (m:=177) (z:=892) (w:=(-2925)) s12653x0_1 s12653x1_2
private theorem p12653x0_1 : Sum (page 12653) 0 32 72825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12653x1_2 : Sum (page 12653) 32 32 (-58616) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12653x2_3 : Sum (page 12653) 64 32 (-74942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12653x1_3 : Sum (page 12653) 32 64 (-133558) := join (a:=32) (n:=32) (m:=32) (z:=(-58616)) (w:=(-74942)) p12653x1_2 p12653x2_3
private theorem p12653x0_3 : Sum (page 12653) 0 96 (-60733) := join (a:=0) (n:=32) (m:=64) (z:=72825) (w:=(-133558)) p12653x0_1 p12653x1_3
private theorem p12653x3_4 : Sum (page 12653) 96 32 53110 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12653x4_5 : Sum (page 12653) 128 32 7886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12653x3_5 : Sum (page 12653) 96 64 60996 := join (a:=96) (n:=32) (m:=32) (z:=53110) (w:=7886) p12653x3_4 p12653x4_5
private theorem p12653x5_6 : Sum (page 12653) 160 32 2518 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12653x6_7 : Sum (page 12653) 192 17 (-4437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12653x5_7 : Sum (page 12653) 160 49 (-1919) := join (a:=160) (n:=32) (m:=17) (z:=2518) (w:=(-4437)) p12653x5_6 p12653x6_7
private theorem p12653x3_7 : Sum (page 12653) 96 113 59077 := join (a:=96) (n:=64) (m:=49) (z:=60996) (w:=(-1919)) p12653x3_5 p12653x5_7
private theorem p12653x0_7 : Sum (page 12653) 0 209 (-1656) := join (a:=0) (n:=96) (m:=113) (z:=(-60733)) (w:=59077) p12653x0_3 p12653x3_7
private theorem r12653 : Mixed 12653 12654 := rect_one (certify (K:=369) (blocks:=209) (s:=(-2033)) (t:=(-1656)) (by decide +kernel) s12653x0_2 p12653x0_7 (by decide +kernel))
private theorem g12653 : Mixed 12654 12659 := from_sparse (skip_interval (n:=5) (w:=0x2018400a02) (by decide +kernel))
private theorem s12659x0_1 : Sum (candidate 12659) 1 192 901 := checked (by decide +kernel)
private theorem s12659x1_2 : Sum (candidate 12659) 193 177 (-2950) := checked (by decide +kernel)
private theorem s12659x0_2 : Sum (candidate 12659) 1 369 (-2049) := join (a:=1) (n:=192) (m:=177) (z:=901) (w:=(-2950)) s12659x0_1 s12659x1_2
private theorem p12659x0_1 : Sum (page 12659) 0 32 72696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12659x1_2 : Sum (page 12659) 32 32 (-58612) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12659x2_3 : Sum (page 12659) 64 32 (-74838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12659x1_3 : Sum (page 12659) 32 64 (-133450) := join (a:=32) (n:=32) (m:=32) (z:=(-58612)) (w:=(-74838)) p12659x1_2 p12659x2_3
private theorem p12659x0_3 : Sum (page 12659) 0 96 (-60754) := join (a:=0) (n:=32) (m:=64) (z:=72696) (w:=(-133450)) p12659x0_1 p12659x1_3
private theorem p12659x3_4 : Sum (page 12659) 96 32 53163 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12659x4_5 : Sum (page 12659) 128 32 7915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12659x3_5 : Sum (page 12659) 96 64 61078 := join (a:=96) (n:=32) (m:=32) (z:=53163) (w:=7915) p12659x3_4 p12659x4_5
private theorem p12659x5_6 : Sum (page 12659) 160 32 2522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12659x6_7 : Sum (page 12659) 192 17 (-4486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12659x5_7 : Sum (page 12659) 160 49 (-1964) := join (a:=160) (n:=32) (m:=17) (z:=2522) (w:=(-4486)) p12659x5_6 p12659x6_7
private theorem p12659x3_7 : Sum (page 12659) 96 113 59114 := join (a:=96) (n:=64) (m:=49) (z:=61078) (w:=(-1964)) p12659x3_5 p12659x5_7
private theorem p12659x0_7 : Sum (page 12659) 0 209 (-1640) := join (a:=0) (n:=96) (m:=113) (z:=(-60754)) (w:=59114) p12659x0_3 p12659x3_7
private theorem r12659 : Mixed 12659 12660 := rect_one (certify (K:=369) (blocks:=209) (s:=(-2049)) (t:=(-1640)) (by decide +kernel) s12659x0_2 p12659x0_7 (by decide +kernel))
private theorem g12659 : Mixed 12660 12671 := from_sparse (skip_interval (n:=11) (w:=0x806041a8080a080d8081604) (by decide +kernel))
private theorem s12671x0_1 : Sum (candidate 12671) 1 192 734 := checked (by decide +kernel)
private theorem s12671x1_2 : Sum (candidate 12671) 193 176 (-2731) := checked (by decide +kernel)
private theorem s12671x0_2 : Sum (candidate 12671) 1 368 (-1997) := join (a:=1) (n:=192) (m:=176) (z:=734) (w:=(-2731)) s12671x0_1 s12671x1_2
private theorem p12671x0_1 : Sum (page 12671) 0 32 72710 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12671x1_2 : Sum (page 12671) 32 32 (-58599) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12671x2_3 : Sum (page 12671) 64 32 (-74868) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12671x1_3 : Sum (page 12671) 32 64 (-133467) := join (a:=32) (n:=32) (m:=32) (z:=(-58599)) (w:=(-74868)) p12671x1_2 p12671x2_3
private theorem p12671x0_3 : Sum (page 12671) 0 96 (-60757) := join (a:=0) (n:=32) (m:=64) (z:=72710) (w:=(-133467)) p12671x0_1 p12671x1_3
private theorem p12671x3_4 : Sum (page 12671) 96 32 53139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12671x4_5 : Sum (page 12671) 128 32 7847 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12671x3_5 : Sum (page 12671) 96 64 60986 := join (a:=96) (n:=32) (m:=32) (z:=53139) (w:=7847) p12671x3_4 p12671x4_5
private theorem p12671x5_6 : Sum (page 12671) 160 32 2630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12671x6_7 : Sum (page 12671) 192 17 (-4541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12671x5_7 : Sum (page 12671) 160 49 (-1911) := join (a:=160) (n:=32) (m:=17) (z:=2630) (w:=(-4541)) p12671x5_6 p12671x6_7
private theorem p12671x3_7 : Sum (page 12671) 96 113 59075 := join (a:=96) (n:=64) (m:=49) (z:=60986) (w:=(-1911)) p12671x3_5 p12671x5_7
private theorem p12671x0_7 : Sum (page 12671) 0 209 (-1682) := join (a:=0) (n:=96) (m:=113) (z:=(-60757)) (w:=59075) p12671x0_3 p12671x3_7
private theorem r12671 : Mixed 12671 12672 := rect_one (certify (K:=368) (blocks:=209) (s:=(-1997)) (t:=(-1682)) (by decide +kernel) s12671x0_2 p12671x0_7 (by decide +kernel))
private theorem g12671 : Mixed 12672 12689 := from_sparse (skip_interval (n:=17) (w:=0x10018080a040580812080f8080e04018082663) (by decide +kernel))
private theorem s12689x0_1 : Sum (candidate 12689) 1 192 777 := checked (by decide +kernel)
private theorem s12689x1_2 : Sum (candidate 12689) 193 176 (-2855) := checked (by decide +kernel)
private theorem s12689x0_2 : Sum (candidate 12689) 1 368 (-2078) := join (a:=1) (n:=192) (m:=176) (z:=777) (w:=(-2855)) s12689x0_1 s12689x1_2
private theorem p12689x0_1 : Sum (page 12689) 0 32 72635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12689x1_2 : Sum (page 12689) 32 32 (-58590) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12689x2_3 : Sum (page 12689) 64 32 (-74631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12689x1_3 : Sum (page 12689) 32 64 (-133221) := join (a:=32) (n:=32) (m:=32) (z:=(-58590)) (w:=(-74631)) p12689x1_2 p12689x2_3
private theorem p12689x0_3 : Sum (page 12689) 0 96 (-60586) := join (a:=0) (n:=32) (m:=64) (z:=72635) (w:=(-133221)) p12689x0_1 p12689x1_3
private theorem p12689x3_4 : Sum (page 12689) 96 32 53060 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12689x4_5 : Sum (page 12689) 128 32 7887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12689x3_5 : Sum (page 12689) 96 64 60947 := join (a:=96) (n:=32) (m:=32) (z:=53060) (w:=7887) p12689x3_4 p12689x4_5
private theorem p12689x5_6 : Sum (page 12689) 160 32 2511 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12689x6_7 : Sum (page 12689) 192 17 (-4473) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12689x5_7 : Sum (page 12689) 160 49 (-1962) := join (a:=160) (n:=32) (m:=17) (z:=2511) (w:=(-4473)) p12689x5_6 p12689x6_7
private theorem p12689x3_7 : Sum (page 12689) 96 113 58985 := join (a:=96) (n:=64) (m:=49) (z:=60947) (w:=(-1962)) p12689x3_5 p12689x5_7
private theorem p12689x0_7 : Sum (page 12689) 0 209 (-1601) := join (a:=0) (n:=96) (m:=113) (z:=(-60586)) (w:=58985) p12689x0_3 p12689x3_7
private theorem r12689 : Mixed 12689 12690 := rect_one (certify (K:=368) (blocks:=209) (s:=(-2078)) (t:=(-1601)) (by decide +kernel) s12689x0_2 p12689x0_7 (by decide +kernel))
private theorem g12689 : Mixed 12690 12697 := from_sparse (skip_interval (n:=7) (w:=0x200a02018104a02) (by decide +kernel))
private theorem s12697x0_1 : Sum (candidate 12697) 1 192 974 := checked (by decide +kernel)
private theorem s12697x1_2 : Sum (candidate 12697) 193 177 (-3069) := checked (by decide +kernel)
private theorem s12697x0_2 : Sum (candidate 12697) 1 369 (-2095) := join (a:=1) (n:=192) (m:=177) (z:=974) (w:=(-3069)) s12697x0_1 s12697x1_2
private theorem p12697x0_1 : Sum (page 12697) 0 32 72501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12697x1_2 : Sum (page 12697) 32 32 (-58455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12697x2_3 : Sum (page 12697) 64 32 (-74672) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12697x1_3 : Sum (page 12697) 32 64 (-133127) := join (a:=32) (n:=32) (m:=32) (z:=(-58455)) (w:=(-74672)) p12697x1_2 p12697x2_3
private theorem p12697x0_3 : Sum (page 12697) 0 96 (-60626) := join (a:=0) (n:=32) (m:=64) (z:=72501) (w:=(-133127)) p12697x0_1 p12697x1_3
private theorem p12697x3_4 : Sum (page 12697) 96 32 52982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12697x4_5 : Sum (page 12697) 128 32 7881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12697x3_5 : Sum (page 12697) 96 64 60863 := join (a:=96) (n:=32) (m:=32) (z:=52982) (w:=7881) p12697x3_4 p12697x4_5
private theorem p12697x5_6 : Sum (page 12697) 160 32 2616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12697x6_7 : Sum (page 12697) 192 16 (-10351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12697x5_7 : Sum (page 12697) 160 48 (-7735) := join (a:=160) (n:=32) (m:=16) (z:=2616) (w:=(-10351)) p12697x5_6 p12697x6_7
private theorem p12697x3_7 : Sum (page 12697) 96 112 53128 := join (a:=96) (n:=64) (m:=48) (z:=60863) (w:=(-7735)) p12697x3_5 p12697x5_7
private theorem p12697x0_7 : Sum (page 12697) 0 208 (-7498) := join (a:=0) (n:=96) (m:=112) (z:=(-60626)) (w:=53128) p12697x0_3 p12697x3_7
private theorem r12697 : Mixed 12697 12698 := rect_one (certify (K:=369) (blocks:=208) (s:=(-2095)) (t:=(-7498)) (by decide +kernel) s12697x0_2 p12697x0_7 (by decide +kernel))
private theorem g12697 : Mixed 12698 12703 := from_sparse (skip_interval (n:=5) (w:=0x2068101202) (by decide +kernel))
private theorem s12703x0_1 : Sum (candidate 12703) 1 192 999 := checked (by decide +kernel)
private theorem s12703x1_2 : Sum (candidate 12703) 193 177 (-2992) := checked (by decide +kernel)
private theorem s12703x0_2 : Sum (candidate 12703) 1 369 (-1993) := join (a:=1) (n:=192) (m:=177) (z:=999) (w:=(-2992)) s12703x0_1 s12703x1_2
private theorem p12703x0_1 : Sum (page 12703) 0 32 72523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12703x1_2 : Sum (page 12703) 32 32 (-58448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12703x2_3 : Sum (page 12703) 64 32 (-74604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12703x1_3 : Sum (page 12703) 32 64 (-133052) := join (a:=32) (n:=32) (m:=32) (z:=(-58448)) (w:=(-74604)) p12703x1_2 p12703x2_3
private theorem p12703x0_3 : Sum (page 12703) 0 96 (-60529) := join (a:=0) (n:=32) (m:=64) (z:=72523) (w:=(-133052)) p12703x0_1 p12703x1_3
private theorem p12703x3_4 : Sum (page 12703) 96 32 52916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12703x4_5 : Sum (page 12703) 128 32 7844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12703x3_5 : Sum (page 12703) 96 64 60760 := join (a:=96) (n:=32) (m:=32) (z:=52916) (w:=7844) p12703x3_4 p12703x4_5
private theorem p12703x5_6 : Sum (page 12703) 160 32 2547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12703x6_7 : Sum (page 12703) 192 16 (-10378) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12703x5_7 : Sum (page 12703) 160 48 (-7831) := join (a:=160) (n:=32) (m:=16) (z:=2547) (w:=(-10378)) p12703x5_6 p12703x6_7
private theorem p12703x3_7 : Sum (page 12703) 96 112 52929 := join (a:=96) (n:=64) (m:=48) (z:=60760) (w:=(-7831)) p12703x3_5 p12703x5_7
private theorem p12703x0_7 : Sum (page 12703) 0 208 (-7600) := join (a:=0) (n:=96) (m:=112) (z:=(-60529)) (w:=52929) p12703x0_3 p12703x3_7
private theorem r12703 : Mixed 12703 12704 := rect_one (certify (K:=369) (blocks:=208) (s:=(-1993)) (t:=(-7600)) (by decide +kernel) s12703x0_2 p12703x0_7 (by decide +kernel))
private theorem g12703 : Mixed 12704 12713 := from_sparse (skip_interval (n:=9) (w:=0x8018088e04308080620) (by decide +kernel))
private theorem s12713x0_1 : Sum (candidate 12713) 1 192 819 := checked (by decide +kernel)
private theorem s12713x1_2 : Sum (candidate 12713) 193 177 (-2944) := checked (by decide +kernel)
private theorem s12713x0_2 : Sum (candidate 12713) 1 369 (-2125) := join (a:=1) (n:=192) (m:=177) (z:=819) (w:=(-2944)) s12713x0_1 s12713x1_2
private theorem p12713x0_1 : Sum (page 12713) 0 32 72469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12713x1_2 : Sum (page 12713) 32 32 (-58413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12713x2_3 : Sum (page 12713) 64 32 (-74523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12713x1_3 : Sum (page 12713) 32 64 (-132936) := join (a:=32) (n:=32) (m:=32) (z:=(-58413)) (w:=(-74523)) p12713x1_2 p12713x2_3
private theorem p12713x0_3 : Sum (page 12713) 0 96 (-60467) := join (a:=0) (n:=32) (m:=64) (z:=72469) (w:=(-132936)) p12713x0_1 p12713x1_3
private theorem p12713x3_4 : Sum (page 12713) 96 32 52881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12713x4_5 : Sum (page 12713) 128 32 7862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12713x3_5 : Sum (page 12713) 96 64 60743 := join (a:=96) (n:=32) (m:=32) (z:=52881) (w:=7862) p12713x3_4 p12713x4_5
private theorem p12713x5_6 : Sum (page 12713) 160 32 2536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12713x6_7 : Sum (page 12713) 192 16 (-10280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12713x5_7 : Sum (page 12713) 160 48 (-7744) := join (a:=160) (n:=32) (m:=16) (z:=2536) (w:=(-10280)) p12713x5_6 p12713x6_7
private theorem p12713x3_7 : Sum (page 12713) 96 112 52999 := join (a:=96) (n:=64) (m:=48) (z:=60743) (w:=(-7744)) p12713x3_5 p12713x5_7
private theorem p12713x0_7 : Sum (page 12713) 0 208 (-7468) := join (a:=0) (n:=96) (m:=112) (z:=(-60467)) (w:=52999) p12713x0_3 p12713x3_7
private theorem r12713 : Mixed 12713 12714 := rect_one (certify (K:=369) (blocks:=208) (s:=(-2125)) (t:=(-7468)) (by decide +kernel) s12713x0_2 p12713x0_7 (by decide +kernel))
private theorem g12713 : Mixed 12714 12721 := from_sparse (skip_interval (n:=7) (w:=0x400e02288100a02) (by decide +kernel))
private theorem s12721x0_1 : Sum (candidate 12721) 1 192 912 := checked (by decide +kernel)
private theorem s12721x1_2 : Sum (candidate 12721) 193 177 (-2891) := checked (by decide +kernel)
private theorem s12721x0_2 : Sum (candidate 12721) 1 369 (-1979) := join (a:=1) (n:=192) (m:=177) (z:=912) (w:=(-2891)) s12721x0_1 s12721x1_2
private theorem p12721x0_1 : Sum (page 12721) 0 32 72437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12721x1_2 : Sum (page 12721) 32 32 (-58386) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12721x2_3 : Sum (page 12721) 64 32 (-74559) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12721x1_3 : Sum (page 12721) 32 64 (-132945) := join (a:=32) (n:=32) (m:=32) (z:=(-58386)) (w:=(-74559)) p12721x1_2 p12721x2_3
private theorem p12721x0_3 : Sum (page 12721) 0 96 (-60508) := join (a:=0) (n:=32) (m:=64) (z:=72437) (w:=(-132945)) p12721x0_1 p12721x1_3
private theorem p12721x3_4 : Sum (page 12721) 96 32 52857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12721x4_5 : Sum (page 12721) 128 32 7808 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12721x3_5 : Sum (page 12721) 96 64 60665 := join (a:=96) (n:=32) (m:=32) (z:=52857) (w:=7808) p12721x3_4 p12721x4_5
private theorem p12721x5_6 : Sum (page 12721) 160 32 2555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12721x6_7 : Sum (page 12721) 192 16 (-10326) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12721x5_7 : Sum (page 12721) 160 48 (-7771) := join (a:=160) (n:=32) (m:=16) (z:=2555) (w:=(-10326)) p12721x5_6 p12721x6_7
private theorem p12721x3_7 : Sum (page 12721) 96 112 52894 := join (a:=96) (n:=64) (m:=48) (z:=60665) (w:=(-7771)) p12721x3_5 p12721x5_7
private theorem p12721x0_7 : Sum (page 12721) 0 208 (-7614) := join (a:=0) (n:=96) (m:=112) (z:=(-60508)) (w:=52894) p12721x0_3 p12721x3_7
private theorem r12721 : Mixed 12721 12722 := rect_one (certify (K:=369) (blocks:=208) (s:=(-1979)) (t:=(-7614)) (by decide +kernel) s12721x0_2 p12721x0_7 (by decide +kernel))
private theorem g12721 : Mixed 12722 12739 := from_sparse (skip_interval (n:=17) (w:=0x2179001202038103a020182016020c8100602) (by decide +kernel))
private theorem s12739x0_1 : Sum (candidate 12739) 1 192 1192 := checked (by decide +kernel)
private theorem s12739x1_2 : Sum (candidate 12739) 193 176 (-3162) := checked (by decide +kernel)
private theorem s12739x0_2 : Sum (candidate 12739) 1 368 (-1970) := join (a:=1) (n:=192) (m:=176) (z:=1192) (w:=(-3162)) s12739x0_1 s12739x1_2
private theorem p12739x0_1 : Sum (page 12739) 0 32 72297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12739x1_2 : Sum (page 12739) 32 32 (-58254) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12739x2_3 : Sum (page 12739) 64 32 (-74430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12739x1_3 : Sum (page 12739) 32 64 (-132684) := join (a:=32) (n:=32) (m:=32) (z:=(-58254)) (w:=(-74430)) p12739x1_2 p12739x2_3
private theorem p12739x0_3 : Sum (page 12739) 0 96 (-60387) := join (a:=0) (n:=32) (m:=64) (z:=72297) (w:=(-132684)) p12739x0_1 p12739x1_3
private theorem p12739x3_4 : Sum (page 12739) 96 32 52779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12739x4_5 : Sum (page 12739) 128 32 7870 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12739x3_5 : Sum (page 12739) 96 64 60649 := join (a:=96) (n:=32) (m:=32) (z:=52779) (w:=7870) p12739x3_4 p12739x4_5
private theorem p12739x5_6 : Sum (page 12739) 160 32 2512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12739x6_7 : Sum (page 12739) 192 16 (-10371) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12739x5_7 : Sum (page 12739) 160 48 (-7859) := join (a:=160) (n:=32) (m:=16) (z:=2512) (w:=(-10371)) p12739x5_6 p12739x6_7
private theorem p12739x3_7 : Sum (page 12739) 96 112 52790 := join (a:=96) (n:=64) (m:=48) (z:=60649) (w:=(-7859)) p12739x3_5 p12739x5_7
private theorem p12739x0_7 : Sum (page 12739) 0 208 (-7597) := join (a:=0) (n:=96) (m:=112) (z:=(-60387)) (w:=52790) p12739x0_3 p12739x3_7
private theorem r12739 : Mixed 12739 12740 := rect_one (certify (K:=368) (blocks:=208) (s:=(-1970)) (t:=(-7597)) (by decide +kernel) s12739x0_2 p12739x0_7 (by decide +kernel))
private theorem g12739 : Mixed 12740 12743 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s12743x0_1 : Sum (candidate 12743) 1 192 1013 := checked (by decide +kernel)
private theorem s12743x1_2 : Sum (candidate 12743) 193 176 (-3038) := checked (by decide +kernel)
private theorem s12743x0_2 : Sum (candidate 12743) 1 368 (-2025) := join (a:=1) (n:=192) (m:=176) (z:=1013) (w:=(-3038)) s12743x0_1 s12743x1_2
private theorem p12743x0_1 : Sum (page 12743) 0 32 72302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12743x1_2 : Sum (page 12743) 32 32 (-58251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12743x2_3 : Sum (page 12743) 64 32 (-74369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12743x1_3 : Sum (page 12743) 32 64 (-132620) := join (a:=32) (n:=32) (m:=32) (z:=(-58251)) (w:=(-74369)) p12743x1_2 p12743x2_3
private theorem p12743x0_3 : Sum (page 12743) 0 96 (-60318) := join (a:=0) (n:=32) (m:=64) (z:=72302) (w:=(-132620)) p12743x0_1 p12743x1_3
private theorem p12743x3_4 : Sum (page 12743) 96 32 52745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12743x4_5 : Sum (page 12743) 128 32 7822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12743x3_5 : Sum (page 12743) 96 64 60567 := join (a:=96) (n:=32) (m:=32) (z:=52745) (w:=7822) p12743x3_4 p12743x4_5
private theorem p12743x5_6 : Sum (page 12743) 160 32 2508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12743x6_7 : Sum (page 12743) 192 16 (-10299) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12743x5_7 : Sum (page 12743) 160 48 (-7791) := join (a:=160) (n:=32) (m:=16) (z:=2508) (w:=(-10299)) p12743x5_6 p12743x6_7
private theorem p12743x3_7 : Sum (page 12743) 96 112 52776 := join (a:=96) (n:=64) (m:=48) (z:=60567) (w:=(-7791)) p12743x3_5 p12743x5_7
private theorem p12743x0_7 : Sum (page 12743) 0 208 (-7542) := join (a:=0) (n:=96) (m:=112) (z:=(-60318)) (w:=52776) p12743x0_3 p12743x3_7
private theorem r12743 : Mixed 12743 12744 := rect_one (certify (K:=368) (blocks:=208) (s:=(-2025)) (t:=(-7542)) (by decide +kernel) s12743x0_2 p12743x0_7 (by decide +kernel))
private theorem g12743 : Mixed 12744 12757 := from_sparse (skip_interval (n:=13) (w:=0x4028081210148081604018080a08) (by decide +kernel))
private theorem s12757x0_1 : Sum (candidate 12757) 1 192 792 := checked (by decide +kernel)
private theorem s12757x1_2 : Sum (candidate 12757) 193 176 (-2909) := checked (by decide +kernel)
private theorem s12757x0_2 : Sum (candidate 12757) 1 368 (-2117) := join (a:=1) (n:=192) (m:=176) (z:=792) (w:=(-2909)) s12757x0_1 s12757x1_2
private theorem p12757x0_1 : Sum (page 12757) 0 32 72216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12757x1_2 : Sum (page 12757) 32 32 (-58169) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12757x2_3 : Sum (page 12757) 64 32 (-74333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12757x1_3 : Sum (page 12757) 32 64 (-132502) := join (a:=32) (n:=32) (m:=32) (z:=(-58169)) (w:=(-74333)) p12757x1_2 p12757x2_3
private theorem p12757x0_3 : Sum (page 12757) 0 96 (-60286) := join (a:=0) (n:=32) (m:=64) (z:=72216) (w:=(-132502)) p12757x0_1 p12757x1_3
private theorem p12757x3_4 : Sum (page 12757) 96 32 52732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12757x4_5 : Sum (page 12757) 128 32 7869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12757x3_5 : Sum (page 12757) 96 64 60601 := join (a:=96) (n:=32) (m:=32) (z:=52732) (w:=7869) p12757x3_4 p12757x4_5
private theorem p12757x5_6 : Sum (page 12757) 160 32 2560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12757x6_7 : Sum (page 12757) 192 16 (-10325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12757x5_7 : Sum (page 12757) 160 48 (-7765) := join (a:=160) (n:=32) (m:=16) (z:=2560) (w:=(-10325)) p12757x5_6 p12757x6_7
private theorem p12757x3_7 : Sum (page 12757) 96 112 52836 := join (a:=96) (n:=64) (m:=48) (z:=60601) (w:=(-7765)) p12757x3_5 p12757x5_7
private theorem p12757x0_7 : Sum (page 12757) 0 208 (-7450) := join (a:=0) (n:=96) (m:=112) (z:=(-60286)) (w:=52836) p12757x0_3 p12757x3_7
private theorem r12757 : Mixed 12757 12758 := rect_one (certify (K:=368) (blocks:=208) (s:=(-2117)) (t:=(-7450)) (by decide +kernel) s12757x0_2 p12757x0_7 (by decide +kernel))
private theorem g12757 : Mixed 12758 12763 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s12763x0_1 : Sum (candidate 12763) 1 192 1056 := checked (by decide +kernel)
private theorem s12763x1_2 : Sum (candidate 12763) 193 175 (-3011) := checked (by decide +kernel)
private theorem s12763x0_2 : Sum (candidate 12763) 1 367 (-1955) := join (a:=1) (n:=192) (m:=175) (z:=1056) (w:=(-3011)) s12763x0_1 s12763x1_2
private theorem p12763x0_1 : Sum (page 12763) 0 32 72101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12763x1_2 : Sum (page 12763) 32 32 (-58125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12763x2_3 : Sum (page 12763) 64 32 (-74317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12763x1_3 : Sum (page 12763) 32 64 (-132442) := join (a:=32) (n:=32) (m:=32) (z:=(-58125)) (w:=(-74317)) p12763x1_2 p12763x2_3
private theorem p12763x0_3 : Sum (page 12763) 0 96 (-60341) := join (a:=0) (n:=32) (m:=64) (z:=72101) (w:=(-132442)) p12763x0_1 p12763x1_3
private theorem p12763x3_4 : Sum (page 12763) 96 32 52631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12763x4_5 : Sum (page 12763) 128 32 7867 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12763x3_5 : Sum (page 12763) 96 64 60498 := join (a:=96) (n:=32) (m:=32) (z:=52631) (w:=7867) p12763x3_4 p12763x4_5
private theorem p12763x5_6 : Sum (page 12763) 160 32 2531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12763x6_7 : Sum (page 12763) 192 16 (-10274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12763x5_7 : Sum (page 12763) 160 48 (-7743) := join (a:=160) (n:=32) (m:=16) (z:=2531) (w:=(-10274)) p12763x5_6 p12763x6_7
private theorem p12763x3_7 : Sum (page 12763) 96 112 52755 := join (a:=96) (n:=64) (m:=48) (z:=60498) (w:=(-7743)) p12763x3_5 p12763x5_7
private theorem p12763x0_7 : Sum (page 12763) 0 208 (-7586) := join (a:=0) (n:=96) (m:=112) (z:=(-60341)) (w:=52755) p12763x0_3 p12763x3_7
private theorem r12763 : Mixed 12763 12764 := rect_one (certify (K:=367) (blocks:=208) (s:=(-1955)) (t:=(-7586)) (by decide +kernel) s12763x0_2 p12763x0_7 (by decide +kernel))
private theorem g12763 : Mixed 12764 12769 := from_sparse (skip_interval (n:=5) (w:=0x20088080604) (by decide +kernel))
private theorem s12769x0_1 : Sum (candidate 12769) 1 192 1094 := checked (by decide +kernel)
private theorem s12769x1_2 : Sum (candidate 12769) 193 175 (-3099) := checked (by decide +kernel)
private theorem s12769x0_2 : Sum (candidate 12769) 1 367 (-2005) := join (a:=1) (n:=192) (m:=175) (z:=1094) (w:=(-3099)) s12769x0_1 s12769x1_2
private theorem p12769x0_1 : Sum (page 12769) 0 32 72120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12769x1_2 : Sum (page 12769) 32 32 (-58140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12769x2_3 : Sum (page 12769) 64 32 (-74205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12769x1_3 : Sum (page 12769) 32 64 (-132345) := join (a:=32) (n:=32) (m:=32) (z:=(-58140)) (w:=(-74205)) p12769x1_2 p12769x2_3
private theorem p12769x0_3 : Sum (page 12769) 0 96 (-60225) := join (a:=0) (n:=32) (m:=64) (z:=72120) (w:=(-132345)) p12769x0_1 p12769x1_3
private theorem p12769x3_4 : Sum (page 12769) 96 32 52683 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12769x4_5 : Sum (page 12769) 128 32 7813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12769x3_5 : Sum (page 12769) 96 64 60496 := join (a:=96) (n:=32) (m:=32) (z:=52683) (w:=7813) p12769x3_4 p12769x4_5
private theorem p12769x5_6 : Sum (page 12769) 160 32 2549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12769x6_7 : Sum (page 12769) 192 16 (-10356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12769x5_7 : Sum (page 12769) 160 48 (-7807) := join (a:=160) (n:=32) (m:=16) (z:=2549) (w:=(-10356)) p12769x5_6 p12769x6_7
private theorem p12769x3_7 : Sum (page 12769) 96 112 52689 := join (a:=96) (n:=64) (m:=48) (z:=60496) (w:=(-7807)) p12769x3_5 p12769x5_7
private theorem p12769x0_7 : Sum (page 12769) 0 208 (-7536) := join (a:=0) (n:=96) (m:=112) (z:=(-60225)) (w:=52689) p12769x0_3 p12769x3_7
private theorem r12769 : Mixed 12769 12770 := rect_one (certify (K:=367) (blocks:=208) (s:=(-2005)) (t:=(-7536)) (by decide +kernel) s12769x0_2 p12769x0_7 (by decide +kernel))
private theorem g12769 : Mixed 12770 12781 := from_sparse (skip_interval (n:=11) (w:=0x101a020182032021a8103602) (by decide +kernel))
private theorem s12781x0_1 : Sum (candidate 12781) 1 192 952 := checked (by decide +kernel)
private theorem s12781x1_2 : Sum (candidate 12781) 193 175 (-3063) := checked (by decide +kernel)
private theorem s12781x0_2 : Sum (candidate 12781) 1 367 (-2111) := join (a:=1) (n:=192) (m:=175) (z:=952) (w:=(-3063)) s12781x0_1 s12781x1_2
private theorem p12781x0_1 : Sum (page 12781) 0 32 72120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12781x1_2 : Sum (page 12781) 32 32 (-58076) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12781x2_3 : Sum (page 12781) 64 32 (-74155) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12781x1_3 : Sum (page 12781) 32 64 (-132231) := join (a:=32) (n:=32) (m:=32) (z:=(-58076)) (w:=(-74155)) p12781x1_2 p12781x2_3
private theorem p12781x0_3 : Sum (page 12781) 0 96 (-60111) := join (a:=0) (n:=32) (m:=64) (z:=72120) (w:=(-132231)) p12781x0_1 p12781x1_3
private theorem p12781x3_4 : Sum (page 12781) 96 32 52605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12781x4_5 : Sum (page 12781) 128 32 7819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12781x3_5 : Sum (page 12781) 96 64 60424 := join (a:=96) (n:=32) (m:=32) (z:=52605) (w:=7819) p12781x3_4 p12781x4_5
private theorem p12781x5_6 : Sum (page 12781) 160 32 2502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12781x6_7 : Sum (page 12781) 192 16 (-10245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12781x5_7 : Sum (page 12781) 160 48 (-7743) := join (a:=160) (n:=32) (m:=16) (z:=2502) (w:=(-10245)) p12781x5_6 p12781x6_7
private theorem p12781x3_7 : Sum (page 12781) 96 112 52681 := join (a:=96) (n:=64) (m:=48) (z:=60424) (w:=(-7743)) p12781x3_5 p12781x5_7
private theorem p12781x0_7 : Sum (page 12781) 0 208 (-7430) := join (a:=0) (n:=96) (m:=112) (z:=(-60111)) (w:=52681) p12781x0_3 p12781x3_7
private theorem r12781 : Mixed 12781 12782 := rect_one (certify (K:=367) (blocks:=208) (s:=(-2111)) (t:=(-7430)) (by decide +kernel) s12781x0_2 p12781x0_7 (by decide +kernel))
private theorem g12781 : Mixed 12782 12791 := from_sparse (skip_interval (n:=9) (w:=0x2048102602028400602) (by decide +kernel))
private theorem s12791x0_1 : Sum (candidate 12791) 1 192 944 := checked (by decide +kernel)
private theorem s12791x1_2 : Sum (candidate 12791) 193 175 (-2997) := checked (by decide +kernel)
private theorem s12791x0_2 : Sum (candidate 12791) 1 367 (-2053) := join (a:=1) (n:=192) (m:=175) (z:=944) (w:=(-2997)) s12791x0_1 s12791x1_2
private theorem p12791x0_1 : Sum (page 12791) 0 32 72048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12791x1_2 : Sum (page 12791) 32 32 (-58044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12791x2_3 : Sum (page 12791) 64 32 (-74101) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12791x1_3 : Sum (page 12791) 32 64 (-132145) := join (a:=32) (n:=32) (m:=32) (z:=(-58044)) (w:=(-74101)) p12791x1_2 p12791x2_3
private theorem p12791x0_3 : Sum (page 12791) 0 96 (-60097) := join (a:=0) (n:=32) (m:=64) (z:=72048) (w:=(-132145)) p12791x0_1 p12791x1_3
private theorem p12791x3_4 : Sum (page 12791) 96 32 52600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12791x4_5 : Sum (page 12791) 128 32 7799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12791x3_5 : Sum (page 12791) 96 64 60399 := join (a:=96) (n:=32) (m:=32) (z:=52600) (w:=7799) p12791x3_4 p12791x4_5
private theorem p12791x5_6 : Sum (page 12791) 160 32 2516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12791x6_7 : Sum (page 12791) 192 16 (-10306) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12791x5_7 : Sum (page 12791) 160 48 (-7790) := join (a:=160) (n:=32) (m:=16) (z:=2516) (w:=(-10306)) p12791x5_6 p12791x6_7
private theorem p12791x3_7 : Sum (page 12791) 96 112 52609 := join (a:=96) (n:=64) (m:=48) (z:=60399) (w:=(-7790)) p12791x3_5 p12791x5_7
private theorem p12791x0_7 : Sum (page 12791) 0 208 (-7488) := join (a:=0) (n:=96) (m:=112) (z:=(-60097)) (w:=52609) p12791x0_3 p12791x3_7
private theorem r12791 : Mixed 12791 12792 := rect_one (certify (K:=367) (blocks:=208) (s:=(-2053)) (t:=(-7488)) (by decide +kernel) s12791x0_2 p12791x0_7 (by decide +kernel))
private theorem g12791 : Mixed 12792 12799 := from_sparse (skip_interval (n:=7) (w:=0x88604018081608) (by decide +kernel))
private theorem s12799x0_1 : Sum (candidate 12799) 1 192 886 := checked (by decide +kernel)
private theorem s12799x1_2 : Sum (candidate 12799) 193 174 (-2961) := checked (by decide +kernel)
private theorem s12799x0_2 : Sum (candidate 12799) 1 366 (-2075) := join (a:=1) (n:=192) (m:=174) (z:=886) (w:=(-2961)) s12799x0_1 s12799x1_2
private theorem p12799x0_1 : Sum (page 12799) 0 32 71954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12799x1_2 : Sum (page 12799) 32 32 (-57973) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12799x2_3 : Sum (page 12799) 64 32 (-74036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12799x1_3 : Sum (page 12799) 32 64 (-132009) := join (a:=32) (n:=32) (m:=32) (z:=(-57973)) (w:=(-74036)) p12799x1_2 p12799x2_3
private theorem p12799x0_3 : Sum (page 12799) 0 96 (-60055) := join (a:=0) (n:=32) (m:=64) (z:=71954) (w:=(-132009)) p12799x0_1 p12799x1_3
private theorem p12799x3_4 : Sum (page 12799) 96 32 52547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12799x4_5 : Sum (page 12799) 128 32 7819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12799x3_5 : Sum (page 12799) 96 64 60366 := join (a:=96) (n:=32) (m:=32) (z:=52547) (w:=7819) p12799x3_4 p12799x4_5
private theorem p12799x5_6 : Sum (page 12799) 160 32 2536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12799x6_7 : Sum (page 12799) 192 16 (-10287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12799x5_7 : Sum (page 12799) 160 48 (-7751) := join (a:=160) (n:=32) (m:=16) (z:=2536) (w:=(-10287)) p12799x5_6 p12799x6_7
private theorem p12799x3_7 : Sum (page 12799) 96 112 52615 := join (a:=96) (n:=64) (m:=48) (z:=60366) (w:=(-7751)) p12799x3_5 p12799x5_7
private theorem p12799x0_7 : Sum (page 12799) 0 208 (-7440) := join (a:=0) (n:=96) (m:=112) (z:=(-60055)) (w:=52615) p12799x0_3 p12799x3_7
private theorem r12799 : Mixed 12799 12800 := rect_one (certify (K:=366) (blocks:=208) (s:=(-2075)) (t:=(-7440)) (by decide +kernel) s12799x0_2 p12799x0_7 (by decide +kernel))
private theorem g12799 : Mixed 12800 12809 := from_sparse (skip_interval (n:=9) (w:=0x8048080a04038080619) (by decide +kernel))
private theorem s12809x0_1 : Sum (candidate 12809) 1 192 1120 := checked (by decide +kernel)
private theorem s12809x1_2 : Sum (candidate 12809) 193 174 (-3127) := checked (by decide +kernel)
private theorem s12809x0_2 : Sum (candidate 12809) 1 366 (-2007) := join (a:=1) (n:=192) (m:=174) (z:=1120) (w:=(-3127)) s12809x0_1 s12809x1_2
private theorem p12809x0_1 : Sum (page 12809) 0 32 71869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12809x1_2 : Sum (page 12809) 32 32 (-57876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12809x2_3 : Sum (page 12809) 64 32 (-74054) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12809x1_3 : Sum (page 12809) 32 64 (-131930) := join (a:=32) (n:=32) (m:=32) (z:=(-57876)) (w:=(-74054)) p12809x1_2 p12809x2_3
private theorem p12809x0_3 : Sum (page 12809) 0 96 (-60061) := join (a:=0) (n:=32) (m:=64) (z:=71869) (w:=(-131930)) p12809x0_1 p12809x1_3
private theorem p12809x3_4 : Sum (page 12809) 96 32 52511 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12809x4_5 : Sum (page 12809) 128 32 7814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12809x3_5 : Sum (page 12809) 96 64 60325 := join (a:=96) (n:=32) (m:=32) (z:=52511) (w:=7814) p12809x3_4 p12809x4_5
private theorem p12809x5_6 : Sum (page 12809) 160 32 2478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12809x6_7 : Sum (page 12809) 192 16 (-10250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p12809x5_7 : Sum (page 12809) 160 48 (-7772) := join (a:=160) (n:=32) (m:=16) (z:=2478) (w:=(-10250)) p12809x5_6 p12809x6_7
private theorem p12809x3_7 : Sum (page 12809) 96 112 52553 := join (a:=96) (n:=64) (m:=48) (z:=60325) (w:=(-7772)) p12809x3_5 p12809x5_7
private theorem p12809x0_7 : Sum (page 12809) 0 208 (-7508) := join (a:=0) (n:=96) (m:=112) (z:=(-60061)) (w:=52553) p12809x0_3 p12809x3_7
private theorem r12809 : Mixed 12809 12810 := rect_one (certify (K:=366) (blocks:=208) (s:=(-2007)) (t:=(-7508)) (by decide +kernel) s12809x0_2 p12809x0_7 (by decide +kernel))
private theorem g12809 : Mixed 12810 12821 := from_sparse (skip_interval (n:=11) (w:=0x100602038400a02018102e02) (by decide +kernel))
private theorem h0_1 : Mixed 12409 12410 := r12409
private theorem h1_2 : Mixed 12410 12413 := g12409
private theorem h2_3 : Mixed 12413 12414 := r12413
private theorem h1_3 : Mixed 12410 12414 := mixed_join (b:=12413) h1_2 h2_3
private theorem h0_3 : Mixed 12409 12414 := mixed_join (b:=12410) h0_1 h1_3
private theorem h3_4 : Mixed 12414 12421 := g12413
private theorem h4_5 : Mixed 12421 12422 := r12421
private theorem h5_6 : Mixed 12422 12433 := g12421
private theorem h4_6 : Mixed 12421 12433 := mixed_join (b:=12422) h4_5 h5_6
private theorem h3_6 : Mixed 12414 12433 := mixed_join (b:=12421) h3_4 h4_6
private theorem h0_6 : Mixed 12409 12433 := mixed_join (b:=12414) h0_3 h3_6
private theorem h6_7 : Mixed 12433 12434 := r12433
private theorem h7_8 : Mixed 12434 12437 := g12433
private theorem h8_9 : Mixed 12437 12438 := r12437
private theorem h7_9 : Mixed 12434 12438 := mixed_join (b:=12437) h7_8 h8_9
private theorem h6_9 : Mixed 12433 12438 := mixed_join (b:=12434) h6_7 h7_9
private theorem h9_10 : Mixed 12438 12451 := g12437
private theorem h10_11 : Mixed 12451 12452 := r12451
private theorem h11_12 : Mixed 12452 12457 := g12451
private theorem h10_12 : Mixed 12451 12457 := mixed_join (b:=12452) h10_11 h11_12
private theorem h9_12 : Mixed 12438 12457 := mixed_join (b:=12451) h9_10 h10_12
private theorem h6_12 : Mixed 12433 12457 := mixed_join (b:=12438) h6_9 h9_12
private theorem h0_12 : Mixed 12409 12457 := mixed_join (b:=12433) h0_6 h6_12
private theorem h12_13 : Mixed 12457 12458 := r12457
private theorem h13_14 : Mixed 12458 12473 := g12457
private theorem h14_15 : Mixed 12473 12474 := r12473
private theorem h13_15 : Mixed 12458 12474 := mixed_join (b:=12473) h13_14 h14_15
private theorem h12_15 : Mixed 12457 12474 := mixed_join (b:=12458) h12_13 h13_15
private theorem h15_16 : Mixed 12474 12479 := g12473
private theorem h16_17 : Mixed 12479 12480 := r12479
private theorem h17_18 : Mixed 12480 12487 := g12479
private theorem h16_18 : Mixed 12479 12487 := mixed_join (b:=12480) h16_17 h17_18
private theorem h15_18 : Mixed 12474 12487 := mixed_join (b:=12479) h15_16 h16_18
private theorem h12_18 : Mixed 12457 12487 := mixed_join (b:=12474) h12_15 h15_18
private theorem h18_19 : Mixed 12487 12488 := r12487
private theorem h19_20 : Mixed 12488 12491 := g12487
private theorem h20_21 : Mixed 12491 12492 := r12491
private theorem h19_21 : Mixed 12488 12492 := mixed_join (b:=12491) h19_20 h20_21
private theorem h18_21 : Mixed 12487 12492 := mixed_join (b:=12488) h18_19 h19_21
private theorem h21_22 : Mixed 12492 12497 := g12491
private theorem h22_23 : Mixed 12497 12498 := r12497
private theorem h23_24 : Mixed 12498 12503 := g12497
private theorem h22_24 : Mixed 12497 12503 := mixed_join (b:=12498) h22_23 h23_24
private theorem h21_24 : Mixed 12492 12503 := mixed_join (b:=12497) h21_22 h22_24
private theorem h18_24 : Mixed 12487 12503 := mixed_join (b:=12492) h18_21 h21_24
private theorem h12_24 : Mixed 12457 12503 := mixed_join (b:=12487) h12_18 h18_24
private theorem h0_24 : Mixed 12409 12503 := mixed_join (b:=12457) h0_12 h12_24
private theorem h24_25 : Mixed 12503 12504 := r12503
private theorem h25_26 : Mixed 12504 12511 := g12503
private theorem h26_27 : Mixed 12511 12512 := r12511
private theorem h25_27 : Mixed 12504 12512 := mixed_join (b:=12511) h25_26 h26_27
private theorem h24_27 : Mixed 12503 12512 := mixed_join (b:=12504) h24_25 h25_27
private theorem h27_28 : Mixed 12512 12517 := g12511
private theorem h28_29 : Mixed 12517 12518 := r12517
private theorem h29_30 : Mixed 12518 12527 := g12517
private theorem h28_30 : Mixed 12517 12527 := mixed_join (b:=12518) h28_29 h29_30
private theorem h27_30 : Mixed 12512 12527 := mixed_join (b:=12517) h27_28 h28_30
private theorem h24_30 : Mixed 12503 12527 := mixed_join (b:=12512) h24_27 h27_30
private theorem h30_31 : Mixed 12527 12528 := r12527
private theorem h31_32 : Mixed 12528 12539 := g12527
private theorem h32_33 : Mixed 12539 12540 := r12539
private theorem h31_33 : Mixed 12528 12540 := mixed_join (b:=12539) h31_32 h32_33
private theorem h30_33 : Mixed 12527 12540 := mixed_join (b:=12528) h30_31 h31_33
private theorem h33_34 : Mixed 12540 12541 := g12539
private theorem h34_35 : Mixed 12541 12542 := r12541
private theorem h35_36 : Mixed 12542 12547 := g12541
private theorem h34_36 : Mixed 12541 12547 := mixed_join (b:=12542) h34_35 h35_36
private theorem h33_36 : Mixed 12540 12547 := mixed_join (b:=12541) h33_34 h34_36
private theorem h30_36 : Mixed 12527 12547 := mixed_join (b:=12540) h30_33 h33_36
private theorem h24_36 : Mixed 12503 12547 := mixed_join (b:=12527) h24_30 h30_36
private theorem h36_37 : Mixed 12547 12548 := r12547
private theorem h37_38 : Mixed 12548 12553 := g12547
private theorem h38_39 : Mixed 12553 12554 := r12553
private theorem h37_39 : Mixed 12548 12554 := mixed_join (b:=12553) h37_38 h38_39
private theorem h36_39 : Mixed 12547 12554 := mixed_join (b:=12548) h36_37 h37_39
private theorem h39_40 : Mixed 12554 12569 := g12553
private theorem h40_41 : Mixed 12569 12570 := r12569
private theorem h41_42 : Mixed 12570 12577 := g12569
private theorem h40_42 : Mixed 12569 12577 := mixed_join (b:=12570) h40_41 h41_42
private theorem h39_42 : Mixed 12554 12577 := mixed_join (b:=12569) h39_40 h40_42
private theorem h36_42 : Mixed 12547 12577 := mixed_join (b:=12554) h36_39 h39_42
private theorem h42_43 : Mixed 12577 12578 := r12577
private theorem h43_44 : Mixed 12578 12583 := g12577
private theorem h44_45 : Mixed 12583 12584 := r12583
private theorem h43_45 : Mixed 12578 12584 := mixed_join (b:=12583) h43_44 h44_45
private theorem h42_45 : Mixed 12577 12584 := mixed_join (b:=12578) h42_43 h43_45
private theorem h45_46 : Mixed 12584 12589 := g12583
private theorem h46_47 : Mixed 12589 12590 := r12589
private theorem h47_48 : Mixed 12590 12601 := g12589
private theorem h46_48 : Mixed 12589 12601 := mixed_join (b:=12590) h46_47 h47_48
private theorem h45_48 : Mixed 12584 12601 := mixed_join (b:=12589) h45_46 h46_48
private theorem h42_48 : Mixed 12577 12601 := mixed_join (b:=12584) h42_45 h45_48
private theorem h36_48 : Mixed 12547 12601 := mixed_join (b:=12577) h36_42 h42_48
private theorem h24_48 : Mixed 12503 12601 := mixed_join (b:=12547) h24_36 h36_48
private theorem h0_48 : Mixed 12409 12601 := mixed_join (b:=12503) h0_24 h24_48
private theorem h48_49 : Mixed 12601 12602 := r12601
private theorem h49_50 : Mixed 12602 12611 := g12601
private theorem h50_51 : Mixed 12611 12612 := r12611
private theorem h49_51 : Mixed 12602 12612 := mixed_join (b:=12611) h49_50 h50_51
private theorem h48_51 : Mixed 12601 12612 := mixed_join (b:=12602) h48_49 h49_51
private theorem h51_52 : Mixed 12612 12613 := g12611
private theorem h52_53 : Mixed 12613 12614 := r12613
private theorem h53_54 : Mixed 12614 12619 := g12613
private theorem h52_54 : Mixed 12613 12619 := mixed_join (b:=12614) h52_53 h53_54
private theorem h51_54 : Mixed 12612 12619 := mixed_join (b:=12613) h51_52 h52_54
private theorem h48_54 : Mixed 12601 12619 := mixed_join (b:=12612) h48_51 h51_54
private theorem h54_55 : Mixed 12619 12620 := r12619
private theorem h55_56 : Mixed 12620 12637 := g12619
private theorem h56_57 : Mixed 12637 12638 := r12637
private theorem h55_57 : Mixed 12620 12638 := mixed_join (b:=12637) h55_56 h56_57
private theorem h54_57 : Mixed 12619 12638 := mixed_join (b:=12620) h54_55 h55_57
private theorem h57_58 : Mixed 12638 12641 := g12637
private theorem h58_59 : Mixed 12641 12642 := r12641
private theorem h59_60 : Mixed 12642 12647 := g12641
private theorem h58_60 : Mixed 12641 12647 := mixed_join (b:=12642) h58_59 h59_60
private theorem h57_60 : Mixed 12638 12647 := mixed_join (b:=12641) h57_58 h58_60
private theorem h54_60 : Mixed 12619 12647 := mixed_join (b:=12638) h54_57 h57_60
private theorem h48_60 : Mixed 12601 12647 := mixed_join (b:=12619) h48_54 h54_60
private theorem h60_61 : Mixed 12647 12648 := r12647
private theorem h61_62 : Mixed 12648 12653 := g12647
private theorem h62_63 : Mixed 12653 12654 := r12653
private theorem h61_63 : Mixed 12648 12654 := mixed_join (b:=12653) h61_62 h62_63
private theorem h60_63 : Mixed 12647 12654 := mixed_join (b:=12648) h60_61 h61_63
private theorem h63_64 : Mixed 12654 12659 := g12653
private theorem h64_65 : Mixed 12659 12660 := r12659
private theorem h65_66 : Mixed 12660 12671 := g12659
private theorem h64_66 : Mixed 12659 12671 := mixed_join (b:=12660) h64_65 h65_66
private theorem h63_66 : Mixed 12654 12671 := mixed_join (b:=12659) h63_64 h64_66
private theorem h60_66 : Mixed 12647 12671 := mixed_join (b:=12654) h60_63 h63_66
private theorem h66_67 : Mixed 12671 12672 := r12671
private theorem h67_68 : Mixed 12672 12689 := g12671
private theorem h68_69 : Mixed 12689 12690 := r12689
private theorem h67_69 : Mixed 12672 12690 := mixed_join (b:=12689) h67_68 h68_69
private theorem h66_69 : Mixed 12671 12690 := mixed_join (b:=12672) h66_67 h67_69
private theorem h69_70 : Mixed 12690 12697 := g12689
private theorem h70_71 : Mixed 12697 12698 := r12697
private theorem h71_72 : Mixed 12698 12703 := g12697
private theorem h70_72 : Mixed 12697 12703 := mixed_join (b:=12698) h70_71 h71_72
private theorem h69_72 : Mixed 12690 12703 := mixed_join (b:=12697) h69_70 h70_72
private theorem h66_72 : Mixed 12671 12703 := mixed_join (b:=12690) h66_69 h69_72
private theorem h60_72 : Mixed 12647 12703 := mixed_join (b:=12671) h60_66 h66_72
private theorem h48_72 : Mixed 12601 12703 := mixed_join (b:=12647) h48_60 h60_72
private theorem h72_73 : Mixed 12703 12704 := r12703
private theorem h73_74 : Mixed 12704 12713 := g12703
private theorem h74_75 : Mixed 12713 12714 := r12713
private theorem h73_75 : Mixed 12704 12714 := mixed_join (b:=12713) h73_74 h74_75
private theorem h72_75 : Mixed 12703 12714 := mixed_join (b:=12704) h72_73 h73_75
private theorem h75_76 : Mixed 12714 12721 := g12713
private theorem h76_77 : Mixed 12721 12722 := r12721
private theorem h77_78 : Mixed 12722 12739 := g12721
private theorem h76_78 : Mixed 12721 12739 := mixed_join (b:=12722) h76_77 h77_78
private theorem h75_78 : Mixed 12714 12739 := mixed_join (b:=12721) h75_76 h76_78
private theorem h72_78 : Mixed 12703 12739 := mixed_join (b:=12714) h72_75 h75_78
private theorem h78_79 : Mixed 12739 12740 := r12739
private theorem h79_80 : Mixed 12740 12743 := g12739
private theorem h80_81 : Mixed 12743 12744 := r12743
private theorem h79_81 : Mixed 12740 12744 := mixed_join (b:=12743) h79_80 h80_81
private theorem h78_81 : Mixed 12739 12744 := mixed_join (b:=12740) h78_79 h79_81
private theorem h81_82 : Mixed 12744 12757 := g12743
private theorem h82_83 : Mixed 12757 12758 := r12757
private theorem h83_84 : Mixed 12758 12763 := g12757
private theorem h82_84 : Mixed 12757 12763 := mixed_join (b:=12758) h82_83 h83_84
private theorem h81_84 : Mixed 12744 12763 := mixed_join (b:=12757) h81_82 h82_84
private theorem h78_84 : Mixed 12739 12763 := mixed_join (b:=12744) h78_81 h81_84
private theorem h72_84 : Mixed 12703 12763 := mixed_join (b:=12739) h72_78 h78_84
private theorem h84_85 : Mixed 12763 12764 := r12763
private theorem h85_86 : Mixed 12764 12769 := g12763
private theorem h86_87 : Mixed 12769 12770 := r12769
private theorem h85_87 : Mixed 12764 12770 := mixed_join (b:=12769) h85_86 h86_87
private theorem h84_87 : Mixed 12763 12770 := mixed_join (b:=12764) h84_85 h85_87
private theorem h87_88 : Mixed 12770 12781 := g12769
private theorem h88_89 : Mixed 12781 12782 := r12781
private theorem h89_90 : Mixed 12782 12791 := g12781
private theorem h88_90 : Mixed 12781 12791 := mixed_join (b:=12782) h88_89 h89_90
private theorem h87_90 : Mixed 12770 12791 := mixed_join (b:=12781) h87_88 h88_90
private theorem h84_90 : Mixed 12763 12791 := mixed_join (b:=12770) h84_87 h87_90
private theorem h90_91 : Mixed 12791 12792 := r12791
private theorem h91_92 : Mixed 12792 12799 := g12791
private theorem h92_93 : Mixed 12799 12800 := r12799
private theorem h91_93 : Mixed 12792 12800 := mixed_join (b:=12799) h91_92 h92_93
private theorem h90_93 : Mixed 12791 12800 := mixed_join (b:=12792) h90_91 h91_93
private theorem h93_94 : Mixed 12800 12809 := g12799
private theorem h94_95 : Mixed 12809 12810 := r12809
private theorem h95_96 : Mixed 12810 12821 := g12809
private theorem h94_96 : Mixed 12809 12821 := mixed_join (b:=12810) h94_95 h95_96
private theorem h93_96 : Mixed 12800 12821 := mixed_join (b:=12809) h93_94 h94_96
private theorem h90_96 : Mixed 12791 12821 := mixed_join (b:=12800) h90_93 h93_96
private theorem h84_96 : Mixed 12763 12821 := mixed_join (b:=12791) h84_90 h90_96
private theorem h72_96 : Mixed 12703 12821 := mixed_join (b:=12763) h72_84 h84_96
private theorem h48_96 : Mixed 12601 12821 := mixed_join (b:=12703) h48_72 h72_96
private theorem h0_96 : Mixed 12409 12821 := mixed_join (b:=12601) h0_48 h48_96
public theorem rows : Mixed 12409 12821 := h0_96
end ButheNumeric.Rect.RectGroup032
