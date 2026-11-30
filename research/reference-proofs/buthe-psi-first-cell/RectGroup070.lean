module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup070
private theorem s30427x0_1 : Sum (candidate 30427) 1 192 449 := checked (by decide +kernel)
private theorem s30427x1_2 : Sum (candidate 30427) 193 45 (-1920) := checked (by decide +kernel)
private theorem s30427x0_2 : Sum (candidate 30427) 1 237 (-1471) := join (a:=1) (n:=192) (m:=45) (z:=449) (w:=(-1920)) s30427x0_1 s30427x1_2
private theorem p30427x0_1 : Sum (page 30427) 0 32 30276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30427x1_2 : Sum (page 30427) 32 32 (-24415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30427x0_2 : Sum (page 30427) 0 64 5861 := join (a:=0) (n:=32) (m:=32) (z:=30276) (w:=(-24415)) p30427x0_1 p30427x1_2
private theorem p30427x2_3 : Sum (page 30427) 64 32 (-31116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30427x3_4 : Sum (page 30427) 96 32 22062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30427x4_5 : Sum (page 30427) 128 7 (-15954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30427x3_5 : Sum (page 30427) 96 39 6108 := join (a:=96) (n:=32) (m:=7) (z:=22062) (w:=(-15954)) p30427x3_4 p30427x4_5
private theorem p30427x2_5 : Sum (page 30427) 64 71 (-25008) := join (a:=64) (n:=32) (m:=39) (z:=(-31116)) (w:=6108) p30427x2_3 p30427x3_5
private theorem p30427x0_5 : Sum (page 30427) 0 135 (-19147) := join (a:=0) (n:=64) (m:=71) (z:=5861) (w:=(-25008)) p30427x0_2 p30427x2_5
private theorem r30427 : Mixed 30427 30428 := rect_one (certify (K:=237) (blocks:=135) (s:=(-1471)) (t:=(-19147)) (by decide +kernel) s30427x0_2 p30427x0_5 (by decide +kernel))
private theorem g30427 : Mixed 30428 30431 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s30431x0_1 : Sum (candidate 30431) 1 192 354 := checked (by decide +kernel)
private theorem s30431x1_2 : Sum (candidate 30431) 193 45 (-1932) := checked (by decide +kernel)
private theorem s30431x0_2 : Sum (candidate 30431) 1 237 (-1578) := join (a:=1) (n:=192) (m:=45) (z:=354) (w:=(-1932)) s30431x0_1 s30431x1_2
private theorem p30431x0_1 : Sum (page 30431) 0 32 30281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30431x1_2 : Sum (page 30431) 32 32 (-24386) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30431x0_2 : Sum (page 30431) 0 64 5895 := join (a:=0) (n:=32) (m:=32) (z:=30281) (w:=(-24386)) p30431x0_1 p30431x1_2
private theorem p30431x2_3 : Sum (page 30431) 64 32 (-31088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30431x3_4 : Sum (page 30431) 96 32 22113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30431x4_5 : Sum (page 30431) 128 7 (-15960) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30431x3_5 : Sum (page 30431) 96 39 6153 := join (a:=96) (n:=32) (m:=7) (z:=22113) (w:=(-15960)) p30431x3_4 p30431x4_5
private theorem p30431x2_5 : Sum (page 30431) 64 71 (-24935) := join (a:=64) (n:=32) (m:=39) (z:=(-31088)) (w:=6153) p30431x2_3 p30431x3_5
private theorem p30431x0_5 : Sum (page 30431) 0 135 (-19040) := join (a:=0) (n:=64) (m:=71) (z:=5895) (w:=(-24935)) p30431x0_2 p30431x2_5
private theorem r30431 : Mixed 30431 30432 := rect_one (certify (K:=237) (blocks:=135) (s:=(-1578)) (t:=(-19040)) (by decide +kernel) s30431x0_2 p30431x0_5 (by decide +kernel))
private theorem g30431 : Mixed 30432 30449 := from_sparse (skip_interval (n:=17) (w:=0x10048080a040380806081e8081604018081a20) (by decide +kernel))
private theorem s30449x0_1 : Sum (candidate 30449) 1 192 336 := checked (by decide +kernel)
private theorem s30449x1_2 : Sum (candidate 30449) 193 45 (-1854) := checked (by decide +kernel)
private theorem s30449x0_2 : Sum (candidate 30449) 1 237 (-1518) := join (a:=1) (n:=192) (m:=45) (z:=336) (w:=(-1854)) s30449x0_1 s30449x1_2
private theorem p30449x0_1 : Sum (page 30449) 0 32 30253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30449x1_2 : Sum (page 30449) 32 32 (-24326) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30449x0_2 : Sum (page 30449) 0 64 5927 := join (a:=0) (n:=32) (m:=32) (z:=30253) (w:=(-24326)) p30449x0_1 p30449x1_2
private theorem p30449x2_3 : Sum (page 30449) 64 32 (-31145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30449x3_4 : Sum (page 30449) 96 32 22067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30449x4_5 : Sum (page 30449) 128 7 (-15949) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30449x3_5 : Sum (page 30449) 96 39 6118 := join (a:=96) (n:=32) (m:=7) (z:=22067) (w:=(-15949)) p30449x3_4 p30449x4_5
private theorem p30449x2_5 : Sum (page 30449) 64 71 (-25027) := join (a:=64) (n:=32) (m:=39) (z:=(-31145)) (w:=6118) p30449x2_3 p30449x3_5
private theorem p30449x0_5 : Sum (page 30449) 0 135 (-19100) := join (a:=0) (n:=64) (m:=71) (z:=5927) (w:=(-25027)) p30449x0_2 p30449x2_5
private theorem r30449 : Mixed 30449 30450 := rect_one (certify (K:=237) (blocks:=135) (s:=(-1518)) (t:=(-19100)) (by decide +kernel) s30449x0_2 p30449x0_5 (by decide +kernel))
private theorem g30449 : Mixed 30450 30467 := from_sparse (skip_interval (n:=17) (w:=0x2049dc5202298100602038200a02018104a02) (by decide +kernel))
private theorem s30467x0_1 : Sum (candidate 30467) 1 192 351 := checked (by decide +kernel)
private theorem s30467x1_2 : Sum (candidate 30467) 193 45 (-1916) := checked (by decide +kernel)
private theorem s30467x0_2 : Sum (candidate 30467) 1 237 (-1565) := join (a:=1) (n:=192) (m:=45) (z:=351) (w:=(-1916)) s30467x0_1 s30467x1_2
private theorem p30467x0_1 : Sum (page 30467) 0 32 30207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30467x1_2 : Sum (page 30467) 32 32 (-24327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30467x0_2 : Sum (page 30467) 0 64 5880 := join (a:=0) (n:=32) (m:=32) (z:=30207) (w:=(-24327)) p30467x0_1 p30467x1_2
private theorem p30467x2_3 : Sum (page 30467) 64 32 (-31066) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30467x3_4 : Sum (page 30467) 96 32 22065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30467x4_5 : Sum (page 30467) 128 7 (-15932) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30467x3_5 : Sum (page 30467) 96 39 6133 := join (a:=96) (n:=32) (m:=7) (z:=22065) (w:=(-15932)) p30467x3_4 p30467x4_5
private theorem p30467x2_5 : Sum (page 30467) 64 71 (-24933) := join (a:=64) (n:=32) (m:=39) (z:=(-31066)) (w:=6133) p30467x2_3 p30467x3_5
private theorem p30467x0_5 : Sum (page 30467) 0 135 (-19053) := join (a:=0) (n:=64) (m:=71) (z:=5880) (w:=(-24933)) p30467x0_2 p30467x2_5
private theorem r30467 : Mixed 30467 30468 := rect_one (certify (K:=237) (blocks:=135) (s:=(-1565)) (t:=(-19053)) (by decide +kernel) s30467x0_2 p30467x0_5 (by decide +kernel))
private theorem g30467 : Mixed 30468 30469 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s30469x0_1 : Sum (candidate 30469) 1 192 380 := checked (by decide +kernel)
private theorem s30469x1_2 : Sum (candidate 30469) 193 45 (-1927) := checked (by decide +kernel)
private theorem s30469x0_2 : Sum (candidate 30469) 1 237 (-1547) := join (a:=1) (n:=192) (m:=45) (z:=380) (w:=(-1927)) s30469x0_1 s30469x1_2
private theorem p30469x0_1 : Sum (page 30469) 0 32 30259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30469x1_2 : Sum (page 30469) 32 32 (-24369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30469x0_2 : Sum (page 30469) 0 64 5890 := join (a:=0) (n:=32) (m:=32) (z:=30259) (w:=(-24369)) p30469x0_1 p30469x1_2
private theorem p30469x2_3 : Sum (page 30469) 64 32 (-31092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30469x3_4 : Sum (page 30469) 96 32 22062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30469x4_5 : Sum (page 30469) 128 7 (-15931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30469x3_5 : Sum (page 30469) 96 39 6131 := join (a:=96) (n:=32) (m:=7) (z:=22062) (w:=(-15931)) p30469x3_4 p30469x4_5
private theorem p30469x2_5 : Sum (page 30469) 64 71 (-24961) := join (a:=64) (n:=32) (m:=39) (z:=(-31092)) (w:=6131) p30469x2_3 p30469x3_5
private theorem p30469x0_5 : Sum (page 30469) 0 135 (-19071) := join (a:=0) (n:=64) (m:=71) (z:=5890) (w:=(-24961)) p30469x0_2 p30469x2_5
private theorem r30469 : Mixed 30469 30470 := rect_one (certify (K:=237) (blocks:=135) (s:=(-1547)) (t:=(-19071)) (by decide +kernel) s30469x0_2 p30469x0_5 (by decide +kernel))
private theorem g30469 : Mixed 30470 30491 := from_sparse (skip_interval (n:=21) (w:=0x2018205602028103602058403a020181032020f8200602) (by decide +kernel))
private theorem s30491x0_1 : Sum (candidate 30491) 1 192 531 := checked (by decide +kernel)
private theorem s30491x1_2 : Sum (candidate 30491) 193 45 (-1975) := checked (by decide +kernel)
private theorem s30491x0_2 : Sum (candidate 30491) 1 237 (-1444) := join (a:=1) (n:=192) (m:=45) (z:=531) (w:=(-1975)) s30491x0_1 s30491x1_2
private theorem p30491x0_1 : Sum (page 30491) 0 32 30203 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30491x1_2 : Sum (page 30491) 32 32 (-24367) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30491x0_2 : Sum (page 30491) 0 64 5836 := join (a:=0) (n:=32) (m:=32) (z:=30203) (w:=(-24367)) p30491x0_1 p30491x1_2
private theorem p30491x2_3 : Sum (page 30491) 64 32 (-31075) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30491x3_4 : Sum (page 30491) 96 32 22020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30491x4_5 : Sum (page 30491) 128 7 (-15955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30491x3_5 : Sum (page 30491) 96 39 6065 := join (a:=96) (n:=32) (m:=7) (z:=22020) (w:=(-15955)) p30491x3_4 p30491x4_5
private theorem p30491x2_5 : Sum (page 30491) 64 71 (-25010) := join (a:=64) (n:=32) (m:=39) (z:=(-31075)) (w:=6065) p30491x2_3 p30491x3_5
private theorem p30491x0_5 : Sum (page 30491) 0 135 (-19174) := join (a:=0) (n:=64) (m:=71) (z:=5836) (w:=(-25010)) p30491x0_2 p30491x2_5
private theorem r30491 : Mixed 30491 30492 := rect_one (certify (K:=237) (blocks:=135) (s:=(-1444)) (t:=(-19174)) (by decide +kernel) s30491x0_2 p30491x0_5 (by decide +kernel))
private theorem g30491 : Mixed 30492 30493 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s30493x0_1 : Sum (candidate 30493) 1 192 554 := checked (by decide +kernel)
private theorem s30493x1_2 : Sum (candidate 30493) 193 45 (-1978) := checked (by decide +kernel)
private theorem s30493x0_2 : Sum (candidate 30493) 1 237 (-1424) := join (a:=1) (n:=192) (m:=45) (z:=554) (w:=(-1978)) s30493x0_1 s30493x1_2
private theorem p30493x0_1 : Sum (page 30493) 0 32 30260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30493x1_2 : Sum (page 30493) 32 32 (-24408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30493x0_2 : Sum (page 30493) 0 64 5852 := join (a:=0) (n:=32) (m:=32) (z:=30260) (w:=(-24408)) p30493x0_1 p30493x1_2
private theorem p30493x2_3 : Sum (page 30493) 64 32 (-31078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30493x3_4 : Sum (page 30493) 96 32 21991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30493x4_5 : Sum (page 30493) 128 7 (-15959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30493x3_5 : Sum (page 30493) 96 39 6032 := join (a:=96) (n:=32) (m:=7) (z:=21991) (w:=(-15959)) p30493x3_4 p30493x4_5
private theorem p30493x2_5 : Sum (page 30493) 64 71 (-25046) := join (a:=64) (n:=32) (m:=39) (z:=(-31078)) (w:=6032) p30493x2_3 p30493x3_5
private theorem p30493x0_5 : Sum (page 30493) 0 135 (-19194) := join (a:=0) (n:=64) (m:=71) (z:=5852) (w:=(-25046)) p30493x0_2 p30493x2_5
private theorem r30493 : Mixed 30493 30494 := rect_one (certify (K:=237) (blocks:=135) (s:=(-1424)) (t:=(-19194)) (by decide +kernel) s30493x0_2 p30493x0_5 (by decide +kernel))
private theorem g30493 : Mixed 30494 30497 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s30497x0_1 : Sum (candidate 30497) 1 192 544 := checked (by decide +kernel)
private theorem s30497x1_2 : Sum (candidate 30497) 193 45 (-2006) := checked (by decide +kernel)
private theorem s30497x0_2 : Sum (candidate 30497) 1 237 (-1462) := join (a:=1) (n:=192) (m:=45) (z:=544) (w:=(-2006)) s30497x0_1 s30497x1_2
private theorem p30497x0_1 : Sum (page 30497) 0 32 30229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30497x1_2 : Sum (page 30497) 32 32 (-24406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30497x0_2 : Sum (page 30497) 0 64 5823 := join (a:=0) (n:=32) (m:=32) (z:=30229) (w:=(-24406)) p30497x0_1 p30497x1_2
private theorem p30497x2_3 : Sum (page 30497) 64 32 (-31012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30497x3_4 : Sum (page 30497) 96 32 21986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30497x4_5 : Sum (page 30497) 128 7 (-15953) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30497x3_5 : Sum (page 30497) 96 39 6033 := join (a:=96) (n:=32) (m:=7) (z:=21986) (w:=(-15953)) p30497x3_4 p30497x4_5
private theorem p30497x2_5 : Sum (page 30497) 64 71 (-24979) := join (a:=64) (n:=32) (m:=39) (z:=(-31012)) (w:=6033) p30497x2_3 p30497x3_5
private theorem p30497x0_5 : Sum (page 30497) 0 135 (-19156) := join (a:=0) (n:=64) (m:=71) (z:=5823) (w:=(-24979)) p30497x0_2 p30497x2_5
private theorem r30497 : Mixed 30497 30498 := rect_one (certify (K:=237) (blocks:=135) (s:=(-1462)) (t:=(-19156)) (by decide +kernel) s30497x0_2 p30497x0_5 (by decide +kernel))
private theorem g30497 : Mixed 30498 30509 := from_sparse (skip_interval (n:=11) (w:=0x100602028201602048100e02) (by decide +kernel))
private theorem s30509x0_1 : Sum (candidate 30509) 1 192 602 := checked (by decide +kernel)
private theorem s30509x1_2 : Sum (candidate 30509) 193 45 (-2100) := checked (by decide +kernel)
private theorem s30509x0_2 : Sum (candidate 30509) 1 237 (-1498) := join (a:=1) (n:=192) (m:=45) (z:=602) (w:=(-2100)) s30509x0_1 s30509x1_2
private theorem p30509x0_1 : Sum (page 30509) 0 32 30171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30509x1_2 : Sum (page 30509) 32 32 (-24344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30509x0_2 : Sum (page 30509) 0 64 5827 := join (a:=0) (n:=32) (m:=32) (z:=30171) (w:=(-24344)) p30509x0_1 p30509x1_2
private theorem p30509x2_3 : Sum (page 30509) 64 32 (-30972) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30509x3_4 : Sum (page 30509) 96 32 21948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30509x4_5 : Sum (page 30509) 128 7 (-15923) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30509x3_5 : Sum (page 30509) 96 39 6025 := join (a:=96) (n:=32) (m:=7) (z:=21948) (w:=(-15923)) p30509x3_4 p30509x4_5
private theorem p30509x2_5 : Sum (page 30509) 64 71 (-24947) := join (a:=64) (n:=32) (m:=39) (z:=(-30972)) (w:=6025) p30509x2_3 p30509x3_5
private theorem p30509x0_5 : Sum (page 30509) 0 135 (-19120) := join (a:=0) (n:=64) (m:=71) (z:=5827) (w:=(-24947)) p30509x0_2 p30509x2_5
private theorem r30509 : Mixed 30509 30510 := rect_one (certify (K:=237) (blocks:=135) (s:=(-1498)) (t:=(-19120)) (by decide +kernel) s30509x0_2 p30509x0_5 (by decide +kernel))
private theorem g30509 : Mixed 30510 30517 := from_sparse (skip_interval (n:=7) (w:=0x100a02018401a02) (by decide +kernel))
private theorem s30517x0_1 : Sum (candidate 30517) 1 192 563 := checked (by decide +kernel)
private theorem s30517x1_2 : Sum (candidate 30517) 193 45 (-2094) := checked (by decide +kernel)
private theorem s30517x0_2 : Sum (candidate 30517) 1 237 (-1531) := join (a:=1) (n:=192) (m:=45) (z:=563) (w:=(-2094)) s30517x0_1 s30517x1_2
private theorem p30517x0_1 : Sum (page 30517) 0 32 30208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30517x1_2 : Sum (page 30517) 32 32 (-24274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30517x0_2 : Sum (page 30517) 0 64 5934 := join (a:=0) (n:=32) (m:=32) (z:=30208) (w:=(-24274)) p30517x0_1 p30517x1_2
private theorem p30517x2_3 : Sum (page 30517) 64 32 (-31049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30517x3_4 : Sum (page 30517) 96 32 21961 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30517x4_5 : Sum (page 30517) 128 7 (-15933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30517x3_5 : Sum (page 30517) 96 39 6028 := join (a:=96) (n:=32) (m:=7) (z:=21961) (w:=(-15933)) p30517x3_4 p30517x4_5
private theorem p30517x2_5 : Sum (page 30517) 64 71 (-25021) := join (a:=64) (n:=32) (m:=39) (z:=(-31049)) (w:=6028) p30517x2_3 p30517x3_5
private theorem p30517x0_5 : Sum (page 30517) 0 135 (-19087) := join (a:=0) (n:=64) (m:=71) (z:=5934) (w:=(-25021)) p30517x0_2 p30517x2_5
private theorem r30517 : Mixed 30517 30518 := rect_one (certify (K:=237) (blocks:=135) (s:=(-1531)) (t:=(-19087)) (by decide +kernel) s30517x0_2 p30517x0_5 (by decide +kernel))
private theorem g30517 : Mixed 30518 30529 := from_sparse (skip_interval (n:=11) (w:=0x100b2020181106020b8201202) (by decide +kernel))
private theorem s30529x0_1 : Sum (candidate 30529) 1 192 549 := checked (by decide +kernel)
private theorem s30529x1_2 : Sum (candidate 30529) 193 44 (-1971) := checked (by decide +kernel)
private theorem s30529x0_2 : Sum (candidate 30529) 1 236 (-1422) := join (a:=1) (n:=192) (m:=44) (z:=549) (w:=(-1971)) s30529x0_1 s30529x1_2
private theorem p30529x0_1 : Sum (page 30529) 0 32 30158 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30529x1_2 : Sum (page 30529) 32 32 (-24299) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30529x0_2 : Sum (page 30529) 0 64 5859 := join (a:=0) (n:=32) (m:=32) (z:=30158) (w:=(-24299)) p30529x0_1 p30529x1_2
private theorem p30529x2_3 : Sum (page 30529) 64 32 (-31017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30529x3_4 : Sum (page 30529) 96 32 21978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30529x4_5 : Sum (page 30529) 128 7 (-15929) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30529x3_5 : Sum (page 30529) 96 39 6049 := join (a:=96) (n:=32) (m:=7) (z:=21978) (w:=(-15929)) p30529x3_4 p30529x4_5
private theorem p30529x2_5 : Sum (page 30529) 64 71 (-24968) := join (a:=64) (n:=32) (m:=39) (z:=(-31017)) (w:=6049) p30529x2_3 p30529x3_5
private theorem p30529x0_5 : Sum (page 30529) 0 135 (-19109) := join (a:=0) (n:=64) (m:=71) (z:=5859) (w:=(-24968)) p30529x0_2 p30529x2_5
private theorem r30529 : Mixed 30529 30530 := rect_one (certify (K:=236) (blocks:=135) (s:=(-1422)) (t:=(-19109)) (by decide +kernel) s30529x0_2 p30529x0_5 (by decide +kernel))
private theorem g30529 : Mixed 30530 30539 := from_sparse (skip_interval (n:=9) (w:=0x2288200a02098100602) (by decide +kernel))
private theorem s30539x0_1 : Sum (candidate 30539) 1 192 527 := checked (by decide +kernel)
private theorem s30539x1_2 : Sum (candidate 30539) 193 44 (-1975) := checked (by decide +kernel)
private theorem s30539x0_2 : Sum (candidate 30539) 1 236 (-1448) := join (a:=1) (n:=192) (m:=44) (z:=527) (w:=(-1975)) s30539x0_1 s30539x1_2
private theorem p30539x0_1 : Sum (page 30539) 0 32 30123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30539x1_2 : Sum (page 30539) 32 32 (-24261) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30539x0_2 : Sum (page 30539) 0 64 5862 := join (a:=0) (n:=32) (m:=32) (z:=30123) (w:=(-24261)) p30539x0_1 p30539x1_2
private theorem p30539x2_3 : Sum (page 30539) 64 32 (-31033) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30539x3_4 : Sum (page 30539) 96 32 22006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30539x4_5 : Sum (page 30539) 128 7 (-15918) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30539x3_5 : Sum (page 30539) 96 39 6088 := join (a:=96) (n:=32) (m:=7) (z:=22006) (w:=(-15918)) p30539x3_4 p30539x4_5
private theorem p30539x2_5 : Sum (page 30539) 64 71 (-24945) := join (a:=64) (n:=32) (m:=39) (z:=(-31033)) (w:=6088) p30539x2_3 p30539x3_5
private theorem p30539x0_5 : Sum (page 30539) 0 135 (-19083) := join (a:=0) (n:=64) (m:=71) (z:=5862) (w:=(-24945)) p30539x0_2 p30539x2_5
private theorem r30539 : Mixed 30539 30540 := rect_one (certify (K:=236) (blocks:=135) (s:=(-1448)) (t:=(-19083)) (by decide +kernel) s30539x0_2 p30539x0_5 (by decide +kernel))
private theorem g30539 : Mixed 30540 30553 := from_sparse (skip_interval (n:=13) (w:=0x8448080604058080a10018080e04) (by decide +kernel))
private theorem s30553x0_1 : Sum (candidate 30553) 1 192 523 := checked (by decide +kernel)
private theorem s30553x1_2 : Sum (candidate 30553) 193 44 (-1989) := checked (by decide +kernel)
private theorem s30553x0_2 : Sum (candidate 30553) 1 236 (-1466) := join (a:=1) (n:=192) (m:=44) (z:=523) (w:=(-1989)) s30553x0_1 s30553x1_2
private theorem p30553x0_1 : Sum (page 30553) 0 32 30140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30553x1_2 : Sum (page 30553) 32 32 (-24303) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30553x0_2 : Sum (page 30553) 0 64 5837 := join (a:=0) (n:=32) (m:=32) (z:=30140) (w:=(-24303)) p30553x0_1 p30553x1_2
private theorem p30553x2_3 : Sum (page 30553) 64 32 (-31058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30553x3_4 : Sum (page 30553) 96 32 22061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30553x4_5 : Sum (page 30553) 128 7 (-15905) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30553x3_5 : Sum (page 30553) 96 39 6156 := join (a:=96) (n:=32) (m:=7) (z:=22061) (w:=(-15905)) p30553x3_4 p30553x4_5
private theorem p30553x2_5 : Sum (page 30553) 64 71 (-24902) := join (a:=64) (n:=32) (m:=39) (z:=(-31058)) (w:=6156) p30553x2_3 p30553x3_5
private theorem p30553x0_5 : Sum (page 30553) 0 135 (-19065) := join (a:=0) (n:=64) (m:=71) (z:=5837) (w:=(-24902)) p30553x0_2 p30553x2_5
private theorem r30553 : Mixed 30553 30554 := rect_one (certify (K:=236) (blocks:=135) (s:=(-1466)) (t:=(-19065)) (by decide +kernel) s30553x0_2 p30553x0_5 (by decide +kernel))
private theorem g30553 : Mixed 30554 30557 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s30557x0_1 : Sum (candidate 30557) 1 192 482 := checked (by decide +kernel)
private theorem s30557x1_2 : Sum (candidate 30557) 193 44 (-1989) := checked (by decide +kernel)
private theorem s30557x0_2 : Sum (candidate 30557) 1 236 (-1507) := join (a:=1) (n:=192) (m:=44) (z:=482) (w:=(-1989)) s30557x0_1 s30557x1_2
private theorem p30557x0_1 : Sum (page 30557) 0 32 30112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30557x1_2 : Sum (page 30557) 32 32 (-24327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30557x0_2 : Sum (page 30557) 0 64 5785 := join (a:=0) (n:=32) (m:=32) (z:=30112) (w:=(-24327)) p30557x0_1 p30557x1_2
private theorem p30557x2_3 : Sum (page 30557) 64 32 (-31026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30557x3_4 : Sum (page 30557) 96 32 22103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30557x4_5 : Sum (page 30557) 128 7 (-15886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30557x3_5 : Sum (page 30557) 96 39 6217 := join (a:=96) (n:=32) (m:=7) (z:=22103) (w:=(-15886)) p30557x3_4 p30557x4_5
private theorem p30557x2_5 : Sum (page 30557) 64 71 (-24809) := join (a:=64) (n:=32) (m:=39) (z:=(-31026)) (w:=6217) p30557x2_3 p30557x3_5
private theorem p30557x0_5 : Sum (page 30557) 0 135 (-19024) := join (a:=0) (n:=64) (m:=71) (z:=5785) (w:=(-24809)) p30557x0_2 p30557x2_5
private theorem r30557 : Mixed 30557 30558 := rect_one (certify (K:=236) (blocks:=135) (s:=(-1507)) (t:=(-19024)) (by decide +kernel) s30557x0_2 p30557x0_5 (by decide +kernel))
private theorem g30557 : Mixed 30558 30559 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s30559x0_1 : Sum (candidate 30559) 1 192 515 := checked (by decide +kernel)
private theorem s30559x1_2 : Sum (candidate 30559) 193 44 (-2007) := checked (by decide +kernel)
private theorem s30559x0_2 : Sum (candidate 30559) 1 236 (-1492) := join (a:=1) (n:=192) (m:=44) (z:=515) (w:=(-2007)) s30559x0_1 s30559x1_2
private theorem p30559x0_1 : Sum (page 30559) 0 32 30115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30559x1_2 : Sum (page 30559) 32 32 (-24313) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30559x0_2 : Sum (page 30559) 0 64 5802 := join (a:=0) (n:=32) (m:=32) (z:=30115) (w:=(-24313)) p30559x0_1 p30559x1_2
private theorem p30559x2_3 : Sum (page 30559) 64 32 (-31025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30559x3_4 : Sum (page 30559) 96 32 22083 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30559x4_5 : Sum (page 30559) 128 7 (-15899) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30559x3_5 : Sum (page 30559) 96 39 6184 := join (a:=96) (n:=32) (m:=7) (z:=22083) (w:=(-15899)) p30559x3_4 p30559x4_5
private theorem p30559x2_5 : Sum (page 30559) 64 71 (-24841) := join (a:=64) (n:=32) (m:=39) (z:=(-31025)) (w:=6184) p30559x2_3 p30559x3_5
private theorem p30559x0_5 : Sum (page 30559) 0 135 (-19039) := join (a:=0) (n:=64) (m:=71) (z:=5802) (w:=(-24841)) p30559x0_2 p30559x2_5
private theorem r30559 : Mixed 30559 30560 := rect_one (certify (K:=236) (blocks:=135) (s:=(-1492)) (t:=(-19039)) (by decide +kernel) s30559x0_2 p30559x0_5 (by decide +kernel))
private theorem g30559 : Mixed 30560 30577 := from_sparse (skip_interval (n:=17) (w:=0x100c8081204098080e08018080a04068080620) (by decide +kernel))
private theorem s30577x0_1 : Sum (candidate 30577) 1 192 361 := checked (by decide +kernel)
private theorem s30577x1_2 : Sum (candidate 30577) 193 44 (-1971) := checked (by decide +kernel)
private theorem s30577x0_2 : Sum (candidate 30577) 1 236 (-1610) := join (a:=1) (n:=192) (m:=44) (z:=361) (w:=(-1971)) s30577x0_1 s30577x1_2
private theorem p30577x0_1 : Sum (page 30577) 0 32 30120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30577x1_2 : Sum (page 30577) 32 32 (-24238) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30577x0_2 : Sum (page 30577) 0 64 5882 := join (a:=0) (n:=32) (m:=32) (z:=30120) (w:=(-24238)) p30577x0_1 p30577x1_2
private theorem p30577x2_3 : Sum (page 30577) 64 32 (-30916) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30577x3_4 : Sum (page 30577) 96 32 21993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30577x4_5 : Sum (page 30577) 128 7 (-15880) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30577x3_5 : Sum (page 30577) 96 39 6113 := join (a:=96) (n:=32) (m:=7) (z:=21993) (w:=(-15880)) p30577x3_4 p30577x4_5
private theorem p30577x2_5 : Sum (page 30577) 64 71 (-24803) := join (a:=64) (n:=32) (m:=39) (z:=(-30916)) (w:=6113) p30577x2_3 p30577x3_5
private theorem p30577x0_5 : Sum (page 30577) 0 135 (-18921) := join (a:=0) (n:=64) (m:=71) (z:=5882) (w:=(-24803)) p30577x0_2 p30577x2_5
private theorem r30577 : Mixed 30577 30578 := rect_one (certify (K:=236) (blocks:=135) (s:=(-1610)) (t:=(-18921)) (by decide +kernel) s30577x0_2 p30577x0_5 (by decide +kernel))
private theorem g30577 : Mixed 30578 30593 := from_sparse (skip_interval (n:=15) (w:=0x2003602548109202018200e021a8100602) (by decide +kernel))
private theorem s30593x0_1 : Sum (candidate 30593) 1 192 438 := checked (by decide +kernel)
private theorem s30593x1_2 : Sum (candidate 30593) 193 46 (-2122) := checked (by decide +kernel)
private theorem s30593x0_2 : Sum (candidate 30593) 1 238 (-1684) := join (a:=1) (n:=192) (m:=46) (z:=438) (w:=(-2122)) s30593x0_1 s30593x1_2
private theorem p30593x0_1 : Sum (page 30593) 0 32 30081 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30593x1_2 : Sum (page 30593) 32 32 (-24273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30593x0_2 : Sum (page 30593) 0 64 5808 := join (a:=0) (n:=32) (m:=32) (z:=30081) (w:=(-24273)) p30593x0_1 p30593x1_2
private theorem p30593x2_3 : Sum (page 30593) 64 32 (-30918) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30593x3_4 : Sum (page 30593) 96 32 21987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30593x4_5 : Sum (page 30593) 128 6 (-10424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30593x3_5 : Sum (page 30593) 96 38 11563 := join (a:=96) (n:=32) (m:=6) (z:=21987) (w:=(-10424)) p30593x3_4 p30593x4_5
private theorem p30593x2_5 : Sum (page 30593) 64 70 (-19355) := join (a:=64) (n:=32) (m:=38) (z:=(-30918)) (w:=11563) p30593x2_3 p30593x3_5
private theorem p30593x0_5 : Sum (page 30593) 0 134 (-13547) := join (a:=0) (n:=64) (m:=70) (z:=5808) (w:=(-19355)) p30593x0_2 p30593x2_5
private theorem r30593 : Mixed 30593 30594 := rect_one (certify (K:=238) (blocks:=134) (s:=(-1684)) (t:=(-13547)) (by decide +kernel) s30593x0_2 p30593x0_5 (by decide +kernel))
private theorem g30593 : Mixed 30594 30631 := from_sparse (skip_interval (n:=37) (w:=0x236810120218880e2020181086020882006020b8100e0204840fe02028100602238204a02018100a02) (by decide +kernel))
private theorem s30631x0_1 : Sum (candidate 30631) 1 192 540 := checked (by decide +kernel)
private theorem s30631x1_2 : Sum (candidate 30631) 193 45 (-2096) := checked (by decide +kernel)
private theorem s30631x0_2 : Sum (candidate 30631) 1 237 (-1556) := join (a:=1) (n:=192) (m:=45) (z:=540) (w:=(-2096)) s30631x0_1 s30631x1_2
private theorem p30631x0_1 : Sum (page 30631) 0 32 30102 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30631x1_2 : Sum (page 30631) 32 32 (-24257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30631x0_2 : Sum (page 30631) 0 64 5845 := join (a:=0) (n:=32) (m:=32) (z:=30102) (w:=(-24257)) p30631x0_1 p30631x1_2
private theorem p30631x2_3 : Sum (page 30631) 64 32 (-30951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30631x3_4 : Sum (page 30631) 96 32 21927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30631x4_5 : Sum (page 30631) 128 6 (-10432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30631x3_5 : Sum (page 30631) 96 38 11495 := join (a:=96) (n:=32) (m:=6) (z:=21927) (w:=(-10432)) p30631x3_4 p30631x4_5
private theorem p30631x2_5 : Sum (page 30631) 64 70 (-19456) := join (a:=64) (n:=32) (m:=38) (z:=(-30951)) (w:=11495) p30631x2_3 p30631x3_5
private theorem p30631x0_5 : Sum (page 30631) 0 134 (-13611) := join (a:=0) (n:=64) (m:=70) (z:=5845) (w:=(-19456)) p30631x0_2 p30631x2_5
private theorem r30631 : Mixed 30631 30632 := rect_one (certify (K:=237) (blocks:=134) (s:=(-1556)) (t:=(-13611)) (by decide +kernel) s30631x0_2 p30631x0_5 (by decide +kernel))
private theorem g30631 : Mixed 30632 30637 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s30637x0_1 : Sum (candidate 30637) 1 192 547 := checked (by decide +kernel)
private theorem s30637x1_2 : Sum (candidate 30637) 193 45 (-2150) := checked (by decide +kernel)
private theorem s30637x0_2 : Sum (candidate 30637) 1 237 (-1603) := join (a:=1) (n:=192) (m:=45) (z:=547) (w:=(-2150)) s30637x0_1 s30637x1_2
private theorem p30637x0_1 : Sum (page 30637) 0 32 30013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30637x1_2 : Sum (page 30637) 32 32 (-24171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30637x0_2 : Sum (page 30637) 0 64 5842 := join (a:=0) (n:=32) (m:=32) (z:=30013) (w:=(-24171)) p30637x0_1 p30637x1_2
private theorem p30637x2_3 : Sum (page 30637) 64 32 (-30901) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30637x3_4 : Sum (page 30637) 96 32 21898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30637x4_5 : Sum (page 30637) 128 6 (-10403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30637x3_5 : Sum (page 30637) 96 38 11495 := join (a:=96) (n:=32) (m:=6) (z:=21898) (w:=(-10403)) p30637x3_4 p30637x4_5
private theorem p30637x2_5 : Sum (page 30637) 64 70 (-19406) := join (a:=64) (n:=32) (m:=38) (z:=(-30901)) (w:=11495) p30637x2_3 p30637x3_5
private theorem p30637x0_5 : Sum (page 30637) 0 134 (-13564) := join (a:=0) (n:=64) (m:=70) (z:=5842) (w:=(-19406)) p30637x0_2 p30637x2_5
private theorem r30637 : Mixed 30637 30638 := rect_one (certify (K:=237) (blocks:=134) (s:=(-1603)) (t:=(-13564)) (by decide +kernel) s30637x0_2 p30637x0_5 (by decide +kernel))
private theorem g30637 : Mixed 30638 30643 := from_sparse (skip_interval (n:=5) (w:=0x2068400602) (by decide +kernel))
private theorem s30643x0_1 : Sum (candidate 30643) 1 192 561 := checked (by decide +kernel)
private theorem s30643x1_2 : Sum (candidate 30643) 193 45 (-2175) := checked (by decide +kernel)
private theorem s30643x0_2 : Sum (candidate 30643) 1 237 (-1614) := join (a:=1) (n:=192) (m:=45) (z:=561) (w:=(-2175)) s30643x0_1 s30643x1_2
private theorem p30643x0_1 : Sum (page 30643) 0 32 30076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30643x1_2 : Sum (page 30643) 32 32 (-24158) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30643x0_2 : Sum (page 30643) 0 64 5918 := join (a:=0) (n:=32) (m:=32) (z:=30076) (w:=(-24158)) p30643x0_1 p30643x1_2
private theorem p30643x2_3 : Sum (page 30643) 64 32 (-30943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30643x3_4 : Sum (page 30643) 96 32 21900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30643x4_5 : Sum (page 30643) 128 6 (-10428) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30643x3_5 : Sum (page 30643) 96 38 11472 := join (a:=96) (n:=32) (m:=6) (z:=21900) (w:=(-10428)) p30643x3_4 p30643x4_5
private theorem p30643x2_5 : Sum (page 30643) 64 70 (-19471) := join (a:=64) (n:=32) (m:=38) (z:=(-30943)) (w:=11472) p30643x2_3 p30643x3_5
private theorem p30643x0_5 : Sum (page 30643) 0 134 (-13553) := join (a:=0) (n:=64) (m:=70) (z:=5918) (w:=(-19471)) p30643x0_2 p30643x2_5
private theorem r30643 : Mixed 30643 30644 := rect_one (certify (K:=237) (blocks:=134) (s:=(-1614)) (t:=(-13553)) (by decide +kernel) s30643x0_2 p30643x0_5 (by decide +kernel))
private theorem g30643 : Mixed 30644 30649 := from_sparse (skip_interval (n:=5) (w:=0x8098083604) (by decide +kernel))
private theorem s30649x0_1 : Sum (candidate 30649) 1 192 549 := checked (by decide +kernel)
private theorem s30649x1_2 : Sum (candidate 30649) 193 45 (-2220) := checked (by decide +kernel)
private theorem s30649x0_2 : Sum (candidate 30649) 1 237 (-1671) := join (a:=1) (n:=192) (m:=45) (z:=549) (w:=(-2220)) s30649x0_1 s30649x1_2
private theorem p30649x0_1 : Sum (page 30649) 0 32 30046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30649x1_2 : Sum (page 30649) 32 32 (-24161) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30649x0_2 : Sum (page 30649) 0 64 5885 := join (a:=0) (n:=32) (m:=32) (z:=30046) (w:=(-24161)) p30649x0_1 p30649x1_2
private theorem p30649x2_3 : Sum (page 30649) 64 32 (-30891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30649x3_4 : Sum (page 30649) 96 32 21926 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30649x4_5 : Sum (page 30649) 128 6 (-10416) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30649x3_5 : Sum (page 30649) 96 38 11510 := join (a:=96) (n:=32) (m:=6) (z:=21926) (w:=(-10416)) p30649x3_4 p30649x4_5
private theorem p30649x2_5 : Sum (page 30649) 64 70 (-19381) := join (a:=64) (n:=32) (m:=38) (z:=(-30891)) (w:=11510) p30649x2_3 p30649x3_5
private theorem p30649x0_5 : Sum (page 30649) 0 134 (-13496) := join (a:=0) (n:=64) (m:=70) (z:=5885) (w:=(-19381)) p30649x0_2 p30649x2_5
private theorem r30649 : Mixed 30649 30650 := rect_one (certify (K:=237) (blocks:=134) (s:=(-1671)) (t:=(-13496)) (by decide +kernel) s30649x0_2 p30649x0_5 (by decide +kernel))
private theorem g30649 : Mixed 30650 30661 := from_sparse (skip_interval (n:=11) (w:=0x102e02019000a02038100602) (by decide +kernel))
private theorem s30661x0_1 : Sum (candidate 30661) 1 192 499 := checked (by decide +kernel)
private theorem s30661x1_2 : Sum (candidate 30661) 193 45 (-2267) := checked (by decide +kernel)
private theorem s30661x0_2 : Sum (candidate 30661) 1 237 (-1768) := join (a:=1) (n:=192) (m:=45) (z:=499) (w:=(-2267)) s30661x0_1 s30661x1_2
private theorem p30661x0_1 : Sum (page 30661) 0 32 30028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30661x1_2 : Sum (page 30661) 32 32 (-24241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30661x0_2 : Sum (page 30661) 0 64 5787 := join (a:=0) (n:=32) (m:=32) (z:=30028) (w:=(-24241)) p30661x0_1 p30661x1_2
private theorem p30661x2_3 : Sum (page 30661) 64 32 (-30816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30661x3_4 : Sum (page 30661) 96 32 22046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30661x4_5 : Sum (page 30661) 128 6 (-10416) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30661x3_5 : Sum (page 30661) 96 38 11630 := join (a:=96) (n:=32) (m:=6) (z:=22046) (w:=(-10416)) p30661x3_4 p30661x4_5
private theorem p30661x2_5 : Sum (page 30661) 64 70 (-19186) := join (a:=64) (n:=32) (m:=38) (z:=(-30816)) (w:=11630) p30661x2_3 p30661x3_5
private theorem p30661x0_5 : Sum (page 30661) 0 134 (-13399) := join (a:=0) (n:=64) (m:=70) (z:=5787) (w:=(-19186)) p30661x0_2 p30661x2_5
private theorem r30661 : Mixed 30661 30662 := rect_one (certify (K:=237) (blocks:=134) (s:=(-1768)) (t:=(-13399)) (by decide +kernel) s30661x0_2 p30661x0_5 (by decide +kernel))
private theorem g30661 : Mixed 30662 30671 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02028201202) (by decide +kernel))
private theorem s30671x0_1 : Sum (candidate 30671) 1 192 587 := checked (by decide +kernel)
private theorem s30671x1_2 : Sum (candidate 30671) 193 45 (-2228) := checked (by decide +kernel)
private theorem s30671x0_2 : Sum (candidate 30671) 1 237 (-1641) := join (a:=1) (n:=192) (m:=45) (z:=587) (w:=(-2228)) s30671x0_1 s30671x1_2
private theorem p30671x0_1 : Sum (page 30671) 0 32 29983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30671x1_2 : Sum (page 30671) 32 32 (-24277) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30671x0_2 : Sum (page 30671) 0 64 5706 := join (a:=0) (n:=32) (m:=32) (z:=29983) (w:=(-24277)) p30671x0_1 p30671x1_2
private theorem p30671x2_3 : Sum (page 30671) 64 32 (-30843) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30671x3_4 : Sum (page 30671) 96 32 22017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30671x4_5 : Sum (page 30671) 128 6 (-10406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30671x3_5 : Sum (page 30671) 96 38 11611 := join (a:=96) (n:=32) (m:=6) (z:=22017) (w:=(-10406)) p30671x3_4 p30671x4_5
private theorem p30671x2_5 : Sum (page 30671) 64 70 (-19232) := join (a:=64) (n:=32) (m:=38) (z:=(-30843)) (w:=11611) p30671x2_3 p30671x3_5
private theorem p30671x0_5 : Sum (page 30671) 0 134 (-13526) := join (a:=0) (n:=64) (m:=70) (z:=5706) (w:=(-19232)) p30671x0_2 p30671x2_5
private theorem r30671 : Mixed 30671 30672 := rect_one (certify (K:=237) (blocks:=134) (s:=(-1641)) (t:=(-13526)) (by decide +kernel) s30671x0_2 p30671x0_5 (by decide +kernel))
private theorem g30671 : Mixed 30672 30677 := from_sparse (skip_interval (n:=5) (w:=0x4018084a10) (by decide +kernel))
private theorem s30677x0_1 : Sum (candidate 30677) 1 192 564 := checked (by decide +kernel)
private theorem s30677x1_2 : Sum (candidate 30677) 193 45 (-2205) := checked (by decide +kernel)
private theorem s30677x0_2 : Sum (candidate 30677) 1 237 (-1641) := join (a:=1) (n:=192) (m:=45) (z:=564) (w:=(-2205)) s30677x0_1 s30677x1_2
private theorem p30677x0_1 : Sum (page 30677) 0 32 30017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30677x1_2 : Sum (page 30677) 32 32 (-24188) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30677x0_2 : Sum (page 30677) 0 64 5829 := join (a:=0) (n:=32) (m:=32) (z:=30017) (w:=(-24188)) p30677x0_1 p30677x1_2
private theorem p30677x2_3 : Sum (page 30677) 64 32 (-30888) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30677x3_4 : Sum (page 30677) 96 32 21924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30677x4_5 : Sum (page 30677) 128 6 (-10391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30677x3_5 : Sum (page 30677) 96 38 11533 := join (a:=96) (n:=32) (m:=6) (z:=21924) (w:=(-10391)) p30677x3_4 p30677x4_5
private theorem p30677x2_5 : Sum (page 30677) 64 70 (-19355) := join (a:=64) (n:=32) (m:=38) (z:=(-30888)) (w:=11533) p30677x2_3 p30677x3_5
private theorem p30677x0_5 : Sum (page 30677) 0 134 (-13526) := join (a:=0) (n:=64) (m:=70) (z:=5829) (w:=(-19355)) p30677x0_2 p30677x2_5
private theorem r30677 : Mixed 30677 30678 := rect_one (certify (K:=237) (blocks:=134) (s:=(-1641)) (t:=(-13526)) (by decide +kernel) s30677x0_2 p30677x0_5 (by decide +kernel))
private theorem g30677 : Mixed 30678 30689 := from_sparse (skip_interval (n:=11) (w:=0x800602028107a02048201602) (by decide +kernel))
private theorem s30689x0_1 : Sum (candidate 30689) 1 192 588 := checked (by decide +kernel)
private theorem s30689x1_2 : Sum (candidate 30689) 193 45 (-2233) := checked (by decide +kernel)
private theorem s30689x0_2 : Sum (candidate 30689) 1 237 (-1645) := join (a:=1) (n:=192) (m:=45) (z:=588) (w:=(-2233)) s30689x0_1 s30689x1_2
private theorem p30689x0_1 : Sum (page 30689) 0 32 30006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30689x1_2 : Sum (page 30689) 32 32 (-24144) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30689x0_2 : Sum (page 30689) 0 64 5862 := join (a:=0) (n:=32) (m:=32) (z:=30006) (w:=(-24144)) p30689x0_1 p30689x1_2
private theorem p30689x2_3 : Sum (page 30689) 64 32 (-30858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30689x3_4 : Sum (page 30689) 96 32 21875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30689x4_5 : Sum (page 30689) 128 6 (-10401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30689x3_5 : Sum (page 30689) 96 38 11474 := join (a:=96) (n:=32) (m:=6) (z:=21875) (w:=(-10401)) p30689x3_4 p30689x4_5
private theorem p30689x2_5 : Sum (page 30689) 64 70 (-19384) := join (a:=64) (n:=32) (m:=38) (z:=(-30858)) (w:=11474) p30689x2_3 p30689x3_5
private theorem p30689x0_5 : Sum (page 30689) 0 134 (-13522) := join (a:=0) (n:=64) (m:=70) (z:=5862) (w:=(-19384)) p30689x0_2 p30689x2_5
private theorem r30689 : Mixed 30689 30690 := rect_one (certify (K:=237) (blocks:=134) (s:=(-1645)) (t:=(-13522)) (by decide +kernel) s30689x0_2 p30689x0_5 (by decide +kernel))
private theorem g30689 : Mixed 30690 30697 := from_sparse (skip_interval (n:=7) (w:=0x200a02018105e02) (by decide +kernel))
private theorem s30697x0_1 : Sum (candidate 30697) 1 192 628 := checked (by decide +kernel)
private theorem s30697x1_2 : Sum (candidate 30697) 193 45 (-2275) := checked (by decide +kernel)
private theorem s30697x0_2 : Sum (candidate 30697) 1 237 (-1647) := join (a:=1) (n:=192) (m:=45) (z:=628) (w:=(-2275)) s30697x0_1 s30697x1_2
private theorem p30697x0_1 : Sum (page 30697) 0 32 30005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30697x1_2 : Sum (page 30697) 32 32 (-24112) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30697x0_2 : Sum (page 30697) 0 64 5893 := join (a:=0) (n:=32) (m:=32) (z:=30005) (w:=(-24112)) p30697x0_1 p30697x1_2
private theorem p30697x2_3 : Sum (page 30697) 64 32 (-30895) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30697x3_4 : Sum (page 30697) 96 32 21877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30697x4_5 : Sum (page 30697) 128 6 (-10395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30697x3_5 : Sum (page 30697) 96 38 11482 := join (a:=96) (n:=32) (m:=6) (z:=21877) (w:=(-10395)) p30697x3_4 p30697x4_5
private theorem p30697x2_5 : Sum (page 30697) 64 70 (-19413) := join (a:=64) (n:=32) (m:=38) (z:=(-30895)) (w:=11482) p30697x2_3 p30697x3_5
private theorem p30697x0_5 : Sum (page 30697) 0 134 (-13520) := join (a:=0) (n:=64) (m:=70) (z:=5893) (w:=(-19413)) p30697x0_2 p30697x2_5
private theorem r30697 : Mixed 30697 30698 := rect_one (certify (K:=237) (blocks:=134) (s:=(-1647)) (t:=(-13520)) (by decide +kernel) s30697x0_2 p30697x0_5 (by decide +kernel))
private theorem g30697 : Mixed 30698 30703 := from_sparse (skip_interval (n:=5) (w:=0x205810a202) (by decide +kernel))
private theorem s30703x0_1 : Sum (candidate 30703) 1 192 740 := checked (by decide +kernel)
private theorem s30703x1_2 : Sum (candidate 30703) 193 45 (-2250) := checked (by decide +kernel)
private theorem s30703x0_2 : Sum (candidate 30703) 1 237 (-1510) := join (a:=1) (n:=192) (m:=45) (z:=740) (w:=(-2250)) s30703x0_1 s30703x1_2
private theorem p30703x0_1 : Sum (page 30703) 0 32 30006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30703x1_2 : Sum (page 30703) 32 32 (-24153) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30703x0_2 : Sum (page 30703) 0 64 5853 := join (a:=0) (n:=32) (m:=32) (z:=30006) (w:=(-24153)) p30703x0_1 p30703x1_2
private theorem p30703x2_3 : Sum (page 30703) 64 32 (-30911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30703x3_4 : Sum (page 30703) 96 32 21788 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30703x4_5 : Sum (page 30703) 128 6 (-10387) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30703x3_5 : Sum (page 30703) 96 38 11401 := join (a:=96) (n:=32) (m:=6) (z:=21788) (w:=(-10387)) p30703x3_4 p30703x4_5
private theorem p30703x2_5 : Sum (page 30703) 64 70 (-19510) := join (a:=64) (n:=32) (m:=38) (z:=(-30911)) (w:=11401) p30703x2_3 p30703x3_5
private theorem p30703x0_5 : Sum (page 30703) 0 134 (-13657) := join (a:=0) (n:=64) (m:=70) (z:=5853) (w:=(-19510)) p30703x0_2 p30703x2_5
private theorem r30703 : Mixed 30703 30704 := rect_one (certify (K:=237) (blocks:=134) (s:=(-1510)) (t:=(-13657)) (by decide +kernel) s30703x0_2 p30703x0_5 (by decide +kernel))
private theorem g30703 : Mixed 30704 30707 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s30707x0_1 : Sum (candidate 30707) 1 192 654 := checked (by decide +kernel)
private theorem s30707x1_2 : Sum (candidate 30707) 193 45 (-2203) := checked (by decide +kernel)
private theorem s30707x0_2 : Sum (candidate 30707) 1 237 (-1549) := join (a:=1) (n:=192) (m:=45) (z:=654) (w:=(-2203)) s30707x0_1 s30707x1_2
private theorem p30707x0_1 : Sum (page 30707) 0 32 30021 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30707x1_2 : Sum (page 30707) 32 32 (-24179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30707x0_2 : Sum (page 30707) 0 64 5842 := join (a:=0) (n:=32) (m:=32) (z:=30021) (w:=(-24179)) p30707x0_1 p30707x1_2
private theorem p30707x2_3 : Sum (page 30707) 64 32 (-30880) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30707x3_4 : Sum (page 30707) 96 32 21809 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30707x4_5 : Sum (page 30707) 128 6 (-10389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30707x3_5 : Sum (page 30707) 96 38 11420 := join (a:=96) (n:=32) (m:=6) (z:=21809) (w:=(-10389)) p30707x3_4 p30707x4_5
private theorem p30707x2_5 : Sum (page 30707) 64 70 (-19460) := join (a:=64) (n:=32) (m:=38) (z:=(-30880)) (w:=11420) p30707x2_3 p30707x3_5
private theorem p30707x0_5 : Sum (page 30707) 0 134 (-13618) := join (a:=0) (n:=64) (m:=70) (z:=5842) (w:=(-19460)) p30707x0_2 p30707x2_5
private theorem r30707 : Mixed 30707 30708 := rect_one (certify (K:=237) (blocks:=134) (s:=(-1549)) (t:=(-13618)) (by decide +kernel) s30707x0_2 p30707x0_5 (by decide +kernel))
private theorem g30707 : Mixed 30708 30713 := from_sparse (skip_interval (n:=5) (w:=0x8018080e04) (by decide +kernel))
private theorem s30713x0_1 : Sum (candidate 30713) 1 192 694 := checked (by decide +kernel)
private theorem s30713x1_2 : Sum (candidate 30713) 193 45 (-2245) := checked (by decide +kernel)
private theorem s30713x0_2 : Sum (candidate 30713) 1 237 (-1551) := join (a:=1) (n:=192) (m:=45) (z:=694) (w:=(-2245)) s30713x0_1 s30713x1_2
private theorem p30713x0_1 : Sum (page 30713) 0 32 29994 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30713x1_2 : Sum (page 30713) 32 32 (-24177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30713x0_2 : Sum (page 30713) 0 64 5817 := join (a:=0) (n:=32) (m:=32) (z:=29994) (w:=(-24177)) p30713x0_1 p30713x1_2
private theorem p30713x2_3 : Sum (page 30713) 64 32 (-30849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30713x3_4 : Sum (page 30713) 96 32 21801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30713x4_5 : Sum (page 30713) 128 6 (-10385) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30713x3_5 : Sum (page 30713) 96 38 11416 := join (a:=96) (n:=32) (m:=6) (z:=21801) (w:=(-10385)) p30713x3_4 p30713x4_5
private theorem p30713x2_5 : Sum (page 30713) 64 70 (-19433) := join (a:=64) (n:=32) (m:=38) (z:=(-30849)) (w:=11416) p30713x2_3 p30713x3_5
private theorem p30713x0_5 : Sum (page 30713) 0 134 (-13616) := join (a:=0) (n:=64) (m:=70) (z:=5817) (w:=(-19433)) p30713x0_2 p30713x2_5
private theorem r30713 : Mixed 30713 30714 := rect_one (certify (K:=237) (blocks:=134) (s:=(-1551)) (t:=(-13616)) (by decide +kernel) s30713x0_2 p30713x0_5 (by decide +kernel))
private theorem g30713 : Mixed 30714 30727 := from_sparse (skip_interval (n:=13) (w:=0x20c81006020f83c1a02048100a02) (by decide +kernel))
private theorem s30727x0_1 : Sum (candidate 30727) 1 192 540 := checked (by decide +kernel)
private theorem s30727x1_2 : Sum (candidate 30727) 193 45 (-2211) := checked (by decide +kernel)
private theorem s30727x0_2 : Sum (candidate 30727) 1 237 (-1671) := join (a:=1) (n:=192) (m:=45) (z:=540) (w:=(-2211)) s30727x0_1 s30727x1_2
private theorem p30727x0_1 : Sum (page 30727) 0 32 29995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30727x1_2 : Sum (page 30727) 32 32 (-24176) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30727x0_2 : Sum (page 30727) 0 64 5819 := join (a:=0) (n:=32) (m:=32) (z:=29995) (w:=(-24176)) p30727x0_1 p30727x1_2
private theorem p30727x2_3 : Sum (page 30727) 64 32 (-30796) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30727x3_4 : Sum (page 30727) 96 32 21848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30727x4_5 : Sum (page 30727) 128 6 (-10367) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30727x3_5 : Sum (page 30727) 96 38 11481 := join (a:=96) (n:=32) (m:=6) (z:=21848) (w:=(-10367)) p30727x3_4 p30727x4_5
private theorem p30727x2_5 : Sum (page 30727) 64 70 (-19315) := join (a:=64) (n:=32) (m:=38) (z:=(-30796)) (w:=11481) p30727x2_3 p30727x3_5
private theorem p30727x0_5 : Sum (page 30727) 0 134 (-13496) := join (a:=0) (n:=64) (m:=70) (z:=5819) (w:=(-19315)) p30727x0_2 p30727x2_5
private theorem r30727 : Mixed 30727 30728 := rect_one (certify (K:=237) (blocks:=134) (s:=(-1671)) (t:=(-13496)) (by decide +kernel) s30727x0_2 p30727x0_5 (by decide +kernel))
private theorem g30727 : Mixed 30728 30757 := from_sparse (skip_interval (n:=29) (w:=0x402808362003808c204018080a082380806041d8080e10048089204278080608) (by decide +kernel))
private theorem s30757x0_1 : Sum (candidate 30757) 1 192 579 := checked (by decide +kernel)
private theorem s30757x1_2 : Sum (candidate 30757) 193 44 (-2217) := checked (by decide +kernel)
private theorem s30757x0_2 : Sum (candidate 30757) 1 236 (-1638) := join (a:=1) (n:=192) (m:=44) (z:=579) (w:=(-2217)) s30757x0_1 s30757x1_2
private theorem p30757x0_1 : Sum (page 30757) 0 32 29959 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30757x1_2 : Sum (page 30757) 32 32 (-24104) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30757x0_2 : Sum (page 30757) 0 64 5855 := join (a:=0) (n:=32) (m:=32) (z:=29959) (w:=(-24104)) p30757x0_1 p30757x1_2
private theorem p30757x2_3 : Sum (page 30757) 64 32 (-30798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30757x3_4 : Sum (page 30757) 96 32 21861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30757x4_5 : Sum (page 30757) 128 6 (-10383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30757x3_5 : Sum (page 30757) 96 38 11478 := join (a:=96) (n:=32) (m:=6) (z:=21861) (w:=(-10383)) p30757x3_4 p30757x4_5
private theorem p30757x2_5 : Sum (page 30757) 64 70 (-19320) := join (a:=64) (n:=32) (m:=38) (z:=(-30798)) (w:=11478) p30757x2_3 p30757x3_5
private theorem p30757x0_5 : Sum (page 30757) 0 134 (-13465) := join (a:=0) (n:=64) (m:=70) (z:=5855) (w:=(-19320)) p30757x0_2 p30757x2_5
private theorem r30757 : Mixed 30757 30758 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1638)) (t:=(-13465)) (by decide +kernel) s30757x0_2 p30757x0_5 (by decide +kernel))
private theorem g30757 : Mixed 30758 30763 := from_sparse (skip_interval (n:=5) (w:=0x2098200602) (by decide +kernel))
private theorem s30763x0_1 : Sum (candidate 30763) 1 192 519 := checked (by decide +kernel)
private theorem s30763x1_2 : Sum (candidate 30763) 193 44 (-2182) := checked (by decide +kernel)
private theorem s30763x0_2 : Sum (candidate 30763) 1 236 (-1663) := join (a:=1) (n:=192) (m:=44) (z:=519) (w:=(-2182)) s30763x0_1 s30763x1_2
private theorem p30763x0_1 : Sum (page 30763) 0 32 29963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30763x1_2 : Sum (page 30763) 32 32 (-24175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30763x0_2 : Sum (page 30763) 0 64 5788 := join (a:=0) (n:=32) (m:=32) (z:=29963) (w:=(-24175)) p30763x0_1 p30763x1_2
private theorem p30763x2_3 : Sum (page 30763) 64 32 (-30791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30763x3_4 : Sum (page 30763) 96 32 21933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30763x4_5 : Sum (page 30763) 128 6 (-10370) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30763x3_5 : Sum (page 30763) 96 38 11563 := join (a:=96) (n:=32) (m:=6) (z:=21933) (w:=(-10370)) p30763x3_4 p30763x4_5
private theorem p30763x2_5 : Sum (page 30763) 64 70 (-19228) := join (a:=64) (n:=32) (m:=38) (z:=(-30791)) (w:=11563) p30763x2_3 p30763x3_5
private theorem p30763x0_5 : Sum (page 30763) 0 134 (-13440) := join (a:=0) (n:=64) (m:=70) (z:=5788) (w:=(-19228)) p30763x0_2 p30763x2_5
private theorem r30763 : Mixed 30763 30764 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1663)) (t:=(-13440)) (by decide +kernel) s30763x0_2 p30763x0_5 (by decide +kernel))
private theorem g30763 : Mixed 30764 30773 := from_sparse (skip_interval (n:=9) (w:=0x4048083a10058080604) (by decide +kernel))
private theorem s30773x0_1 : Sum (candidate 30773) 1 192 549 := checked (by decide +kernel)
private theorem s30773x1_2 : Sum (candidate 30773) 193 44 (-2214) := checked (by decide +kernel)
private theorem s30773x0_2 : Sum (candidate 30773) 1 236 (-1665) := join (a:=1) (n:=192) (m:=44) (z:=549) (w:=(-2214)) s30773x0_1 s30773x1_2
private theorem p30773x0_1 : Sum (page 30773) 0 32 29917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30773x1_2 : Sum (page 30773) 32 32 (-24125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30773x0_2 : Sum (page 30773) 0 64 5792 := join (a:=0) (n:=32) (m:=32) (z:=29917) (w:=(-24125)) p30773x0_1 p30773x1_2
private theorem p30773x2_3 : Sum (page 30773) 64 32 (-30791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30773x3_4 : Sum (page 30773) 96 32 21925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30773x4_5 : Sum (page 30773) 128 6 (-10364) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30773x3_5 : Sum (page 30773) 96 38 11561 := join (a:=96) (n:=32) (m:=6) (z:=21925) (w:=(-10364)) p30773x3_4 p30773x4_5
private theorem p30773x2_5 : Sum (page 30773) 64 70 (-19230) := join (a:=64) (n:=32) (m:=38) (z:=(-30791)) (w:=11561) p30773x2_3 p30773x3_5
private theorem p30773x0_5 : Sum (page 30773) 0 134 (-13438) := join (a:=0) (n:=64) (m:=70) (z:=5792) (w:=(-19230)) p30773x0_2 p30773x2_5
private theorem r30773 : Mixed 30773 30774 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1665)) (t:=(-13438)) (by decide +kernel) s30773x0_2 p30773x0_5 (by decide +kernel))
private theorem g30773 : Mixed 30774 30781 := from_sparse (skip_interval (n:=7) (w:=0x100e02018203202) (by decide +kernel))
private theorem s30781x0_1 : Sum (candidate 30781) 1 192 641 := checked (by decide +kernel)
private theorem s30781x1_2 : Sum (candidate 30781) 193 44 (-2287) := checked (by decide +kernel)
private theorem s30781x0_2 : Sum (candidate 30781) 1 236 (-1646) := join (a:=1) (n:=192) (m:=44) (z:=641) (w:=(-2287)) s30781x0_1 s30781x1_2
private theorem p30781x0_1 : Sum (page 30781) 0 32 29887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30781x1_2 : Sum (page 30781) 32 32 (-24091) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30781x0_2 : Sum (page 30781) 0 64 5796 := join (a:=0) (n:=32) (m:=32) (z:=29887) (w:=(-24091)) p30781x0_1 p30781x1_2
private theorem p30781x2_3 : Sum (page 30781) 64 32 (-30783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30781x3_4 : Sum (page 30781) 96 32 21894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30781x4_5 : Sum (page 30781) 128 6 (-10364) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30781x3_5 : Sum (page 30781) 96 38 11530 := join (a:=96) (n:=32) (m:=6) (z:=21894) (w:=(-10364)) p30781x3_4 p30781x4_5
private theorem p30781x2_5 : Sum (page 30781) 64 70 (-19253) := join (a:=64) (n:=32) (m:=38) (z:=(-30783)) (w:=11530) p30781x2_3 p30781x3_5
private theorem p30781x0_5 : Sum (page 30781) 0 134 (-13457) := join (a:=0) (n:=64) (m:=70) (z:=5796) (w:=(-19253)) p30781x0_2 p30781x2_5
private theorem r30781 : Mixed 30781 30782 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1646)) (t:=(-13457)) (by decide +kernel) s30781x0_2 p30781x0_5 (by decide +kernel))
private theorem g30781 : Mixed 30782 30803 := from_sparse (skip_interval (n:=21) (w:=0x2018402602068100602038205202048102202029000602) (by decide +kernel))
private theorem s30803x0_1 : Sum (candidate 30803) 1 192 750 := checked (by decide +kernel)
private theorem s30803x1_2 : Sum (candidate 30803) 193 44 (-2306) := checked (by decide +kernel)
private theorem s30803x0_2 : Sum (candidate 30803) 1 236 (-1556) := join (a:=1) (n:=192) (m:=44) (z:=750) (w:=(-2306)) s30803x0_1 s30803x1_2
private theorem p30803x0_1 : Sum (page 30803) 0 32 29857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30803x1_2 : Sum (page 30803) 32 32 (-24093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30803x0_2 : Sum (page 30803) 0 64 5764 := join (a:=0) (n:=32) (m:=32) (z:=29857) (w:=(-24093)) p30803x0_1 p30803x1_2
private theorem p30803x2_3 : Sum (page 30803) 64 32 (-30764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30803x3_4 : Sum (page 30803) 96 32 21809 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30803x4_5 : Sum (page 30803) 128 6 (-10356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30803x3_5 : Sum (page 30803) 96 38 11453 := join (a:=96) (n:=32) (m:=6) (z:=21809) (w:=(-10356)) p30803x3_4 p30803x4_5
private theorem p30803x2_5 : Sum (page 30803) 64 70 (-19311) := join (a:=64) (n:=32) (m:=38) (z:=(-30764)) (w:=11453) p30803x2_3 p30803x3_5
private theorem p30803x0_5 : Sum (page 30803) 0 134 (-13547) := join (a:=0) (n:=64) (m:=70) (z:=5764) (w:=(-19311)) p30803x0_2 p30803x2_5
private theorem r30803 : Mixed 30803 30804 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1556)) (t:=(-13547)) (by decide +kernel) s30803x0_2 p30803x0_5 (by decide +kernel))
private theorem g30803 : Mixed 30804 30809 := from_sparse (skip_interval (n:=5) (w:=0x80d8080a04) (by decide +kernel))
private theorem s30809x0_1 : Sum (candidate 30809) 1 192 738 := checked (by decide +kernel)
private theorem s30809x1_2 : Sum (candidate 30809) 193 44 (-2333) := checked (by decide +kernel)
private theorem s30809x0_2 : Sum (candidate 30809) 1 236 (-1595) := join (a:=1) (n:=192) (m:=44) (z:=738) (w:=(-2333)) s30809x0_1 s30809x1_2
private theorem p30809x0_1 : Sum (page 30809) 0 32 29937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30809x1_2 : Sum (page 30809) 32 32 (-24047) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30809x0_2 : Sum (page 30809) 0 64 5890 := join (a:=0) (n:=32) (m:=32) (z:=29937) (w:=(-24047)) p30809x0_1 p30809x1_2
private theorem p30809x2_3 : Sum (page 30809) 64 32 (-30765) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30809x3_4 : Sum (page 30809) 96 32 21715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30809x4_5 : Sum (page 30809) 128 6 (-10348) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30809x3_5 : Sum (page 30809) 96 38 11367 := join (a:=96) (n:=32) (m:=6) (z:=21715) (w:=(-10348)) p30809x3_4 p30809x4_5
private theorem p30809x2_5 : Sum (page 30809) 64 70 (-19398) := join (a:=64) (n:=32) (m:=38) (z:=(-30765)) (w:=11367) p30809x2_3 p30809x3_5
private theorem p30809x0_5 : Sum (page 30809) 0 134 (-13508) := join (a:=0) (n:=64) (m:=70) (z:=5890) (w:=(-19398)) p30809x0_2 p30809x2_5
private theorem r30809 : Mixed 30809 30810 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1595)) (t:=(-13508)) (by decide +kernel) s30809x0_2 p30809x0_5 (by decide +kernel))
private theorem g30809 : Mixed 30810 30817 := from_sparse (skip_interval (n:=7) (w:=0x800a02018101602) (by decide +kernel))
private theorem s30817x0_1 : Sum (candidate 30817) 1 192 821 := checked (by decide +kernel)
private theorem s30817x1_2 : Sum (candidate 30817) 193 44 (-2329) := checked (by decide +kernel)
private theorem s30817x0_2 : Sum (candidate 30817) 1 236 (-1508) := join (a:=1) (n:=192) (m:=44) (z:=821) (w:=(-2329)) s30817x0_1 s30817x1_2
private theorem p30817x0_1 : Sum (page 30817) 0 32 29878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30817x1_2 : Sum (page 30817) 32 32 (-24087) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30817x0_2 : Sum (page 30817) 0 64 5791 := join (a:=0) (n:=32) (m:=32) (z:=29878) (w:=(-24087)) p30817x0_1 p30817x1_2
private theorem p30817x2_3 : Sum (page 30817) 64 32 (-30720) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30817x3_4 : Sum (page 30817) 96 32 21683 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30817x4_5 : Sum (page 30817) 128 6 (-10349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30817x3_5 : Sum (page 30817) 96 38 11334 := join (a:=96) (n:=32) (m:=6) (z:=21683) (w:=(-10349)) p30817x3_4 p30817x4_5
private theorem p30817x2_5 : Sum (page 30817) 64 70 (-19386) := join (a:=64) (n:=32) (m:=38) (z:=(-30720)) (w:=11334) p30817x2_3 p30817x3_5
private theorem p30817x0_5 : Sum (page 30817) 0 134 (-13595) := join (a:=0) (n:=64) (m:=70) (z:=5791) (w:=(-19386)) p30817x0_2 p30817x2_5
private theorem r30817 : Mixed 30817 30818 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1508)) (t:=(-13595)) (by decide +kernel) s30817x0_2 p30817x0_5 (by decide +kernel))
private theorem g30817 : Mixed 30818 30829 := from_sparse (skip_interval (n:=11) (w:=0x103a02048201a02188100602) (by decide +kernel))
private theorem s30829x0_1 : Sum (candidate 30829) 1 192 745 := checked (by decide +kernel)
private theorem s30829x1_2 : Sum (candidate 30829) 193 44 (-2300) := checked (by decide +kernel)
private theorem s30829x0_2 : Sum (candidate 30829) 1 236 (-1555) := join (a:=1) (n:=192) (m:=44) (z:=745) (w:=(-2300)) s30829x0_1 s30829x1_2
private theorem p30829x0_1 : Sum (page 30829) 0 32 29898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30829x1_2 : Sum (page 30829) 32 32 (-24132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30829x0_2 : Sum (page 30829) 0 64 5766 := join (a:=0) (n:=32) (m:=32) (z:=29898) (w:=(-24132)) p30829x0_1 p30829x1_2
private theorem p30829x2_3 : Sum (page 30829) 64 32 (-30778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30829x3_4 : Sum (page 30829) 96 32 21814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30829x4_5 : Sum (page 30829) 128 6 (-10350) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30829x3_5 : Sum (page 30829) 96 38 11464 := join (a:=96) (n:=32) (m:=6) (z:=21814) (w:=(-10350)) p30829x3_4 p30829x4_5
private theorem p30829x2_5 : Sum (page 30829) 64 70 (-19314) := join (a:=64) (n:=32) (m:=38) (z:=(-30778)) (w:=11464) p30829x2_3 p30829x3_5
private theorem p30829x0_5 : Sum (page 30829) 0 134 (-13548) := join (a:=0) (n:=64) (m:=70) (z:=5766) (w:=(-19314)) p30829x0_2 p30829x2_5
private theorem r30829 : Mixed 30829 30830 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1555)) (t:=(-13548)) (by decide +kernel) s30829x0_2 p30829x0_5 (by decide +kernel))
private theorem g30829 : Mixed 30830 30839 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02058400602) (by decide +kernel))
private theorem s30839x0_1 : Sum (candidate 30839) 1 192 624 := checked (by decide +kernel)
private theorem s30839x1_2 : Sum (candidate 30839) 193 44 (-2287) := checked (by decide +kernel)
private theorem s30839x0_2 : Sum (candidate 30839) 1 236 (-1663) := join (a:=1) (n:=192) (m:=44) (z:=624) (w:=(-2287)) s30839x0_1 s30839x1_2
private theorem p30839x0_1 : Sum (page 30839) 0 32 29864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30839x1_2 : Sum (page 30839) 32 32 (-24032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30839x0_2 : Sum (page 30839) 0 64 5832 := join (a:=0) (n:=32) (m:=32) (z:=29864) (w:=(-24032)) p30839x0_1 p30839x1_2
private theorem p30839x2_3 : Sum (page 30839) 64 32 (-30722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30839x3_4 : Sum (page 30839) 96 32 21791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30839x4_5 : Sum (page 30839) 128 6 (-10341) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30839x3_5 : Sum (page 30839) 96 38 11450 := join (a:=96) (n:=32) (m:=6) (z:=21791) (w:=(-10341)) p30839x3_4 p30839x4_5
private theorem p30839x2_5 : Sum (page 30839) 64 70 (-19272) := join (a:=64) (n:=32) (m:=38) (z:=(-30722)) (w:=11450) p30839x2_3 p30839x3_5
private theorem p30839x0_5 : Sum (page 30839) 0 134 (-13440) := join (a:=0) (n:=64) (m:=70) (z:=5832) (w:=(-19272)) p30839x0_2 p30839x2_5
private theorem r30839 : Mixed 30839 30840 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1663)) (t:=(-13440)) (by decide +kernel) s30839x0_2 p30839x0_5 (by decide +kernel))
private theorem g30839 : Mixed 30840 30841 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s30841x0_1 : Sum (candidate 30841) 1 192 614 := checked (by decide +kernel)
private theorem s30841x1_2 : Sum (candidate 30841) 193 44 (-2270) := checked (by decide +kernel)
private theorem s30841x0_2 : Sum (candidate 30841) 1 236 (-1656) := join (a:=1) (n:=192) (m:=44) (z:=614) (w:=(-2270)) s30841x0_1 s30841x1_2
private theorem p30841x0_1 : Sum (page 30841) 0 32 29856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30841x1_2 : Sum (page 30841) 32 32 (-24014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30841x0_2 : Sum (page 30841) 0 64 5842 := join (a:=0) (n:=32) (m:=32) (z:=29856) (w:=(-24014)) p30841x0_1 p30841x1_2
private theorem p30841x2_3 : Sum (page 30841) 64 32 (-30719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30841x3_4 : Sum (page 30841) 96 32 21769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30841x4_5 : Sum (page 30841) 128 6 (-10339) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30841x3_5 : Sum (page 30841) 96 38 11430 := join (a:=96) (n:=32) (m:=6) (z:=21769) (w:=(-10339)) p30841x3_4 p30841x4_5
private theorem p30841x2_5 : Sum (page 30841) 64 70 (-19289) := join (a:=64) (n:=32) (m:=38) (z:=(-30719)) (w:=11430) p30841x2_3 p30841x3_5
private theorem p30841x0_5 : Sum (page 30841) 0 134 (-13447) := join (a:=0) (n:=64) (m:=70) (z:=5842) (w:=(-19289)) p30841x0_2 p30841x2_5
private theorem r30841 : Mixed 30841 30842 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1656)) (t:=(-13447)) (by decide +kernel) s30841x0_2 p30841x0_5 (by decide +kernel))
private theorem g30841 : Mixed 30842 30851 := from_sparse (skip_interval (n:=9) (w:=0x201a00da02028101202) (by decide +kernel))
private theorem s30851x0_1 : Sum (candidate 30851) 1 192 619 := checked (by decide +kernel)
private theorem s30851x1_2 : Sum (candidate 30851) 193 44 (-2288) := checked (by decide +kernel)
private theorem s30851x0_2 : Sum (candidate 30851) 1 236 (-1669) := join (a:=1) (n:=192) (m:=44) (z:=619) (w:=(-2288)) s30851x0_1 s30851x1_2
private theorem p30851x0_1 : Sum (page 30851) 0 32 29861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30851x1_2 : Sum (page 30851) 32 32 (-24059) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30851x0_2 : Sum (page 30851) 0 64 5802 := join (a:=0) (n:=32) (m:=32) (z:=29861) (w:=(-24059)) p30851x0_1 p30851x1_2
private theorem p30851x2_3 : Sum (page 30851) 64 32 (-30695) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30851x3_4 : Sum (page 30851) 96 32 21781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30851x4_5 : Sum (page 30851) 128 6 (-10322) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30851x3_5 : Sum (page 30851) 96 38 11459 := join (a:=96) (n:=32) (m:=6) (z:=21781) (w:=(-10322)) p30851x3_4 p30851x4_5
private theorem p30851x2_5 : Sum (page 30851) 64 70 (-19236) := join (a:=64) (n:=32) (m:=38) (z:=(-30695)) (w:=11459) p30851x2_3 p30851x3_5
private theorem p30851x0_5 : Sum (page 30851) 0 134 (-13434) := join (a:=0) (n:=64) (m:=70) (z:=5802) (w:=(-19236)) p30851x0_2 p30851x2_5
private theorem r30851 : Mixed 30851 30852 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1669)) (t:=(-13434)) (by decide +kernel) s30851x0_2 p30851x0_5 (by decide +kernel))
private theorem g30851 : Mixed 30852 30853 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s30853x0_1 : Sum (candidate 30853) 1 192 651 := checked (by decide +kernel)
private theorem s30853x1_2 : Sum (candidate 30853) 193 44 (-2304) := checked (by decide +kernel)
private theorem s30853x0_2 : Sum (candidate 30853) 1 236 (-1653) := join (a:=1) (n:=192) (m:=44) (z:=651) (w:=(-2304)) s30853x0_1 s30853x1_2
private theorem p30853x0_1 : Sum (page 30853) 0 32 29876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30853x1_2 : Sum (page 30853) 32 32 (-24116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30853x0_2 : Sum (page 30853) 0 64 5760 := join (a:=0) (n:=32) (m:=32) (z:=29876) (w:=(-24116)) p30853x0_1 p30853x1_2
private theorem p30853x2_3 : Sum (page 30853) 64 32 (-30676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30853x3_4 : Sum (page 30853) 96 32 21794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30853x4_5 : Sum (page 30853) 128 6 (-10328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30853x3_5 : Sum (page 30853) 96 38 11466 := join (a:=96) (n:=32) (m:=6) (z:=21794) (w:=(-10328)) p30853x3_4 p30853x4_5
private theorem p30853x2_5 : Sum (page 30853) 64 70 (-19210) := join (a:=64) (n:=32) (m:=38) (z:=(-30676)) (w:=11466) p30853x2_3 p30853x3_5
private theorem p30853x0_5 : Sum (page 30853) 0 134 (-13450) := join (a:=0) (n:=64) (m:=70) (z:=5760) (w:=(-19210)) p30853x0_2 p30853x2_5
private theorem r30853 : Mixed 30853 30854 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1653)) (t:=(-13450)) (by decide +kernel) s30853x0_2 p30853x0_5 (by decide +kernel))
private theorem g30853 : Mixed 30854 30859 := from_sparse (skip_interval (n:=5) (w:=0x21d8200602) (by decide +kernel))
private theorem s30859x0_1 : Sum (candidate 30859) 1 192 659 := checked (by decide +kernel)
private theorem s30859x1_2 : Sum (candidate 30859) 193 44 (-2346) := checked (by decide +kernel)
private theorem s30859x0_2 : Sum (candidate 30859) 1 236 (-1687) := join (a:=1) (n:=192) (m:=44) (z:=659) (w:=(-2346)) s30859x0_1 s30859x1_2
private theorem p30859x0_1 : Sum (page 30859) 0 32 29838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30859x1_2 : Sum (page 30859) 32 32 (-24099) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30859x0_2 : Sum (page 30859) 0 64 5739 := join (a:=0) (n:=32) (m:=32) (z:=29838) (w:=(-24099)) p30859x0_1 p30859x1_2
private theorem p30859x2_3 : Sum (page 30859) 64 32 (-30658) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30859x3_4 : Sum (page 30859) 96 32 21837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30859x4_5 : Sum (page 30859) 128 6 (-10334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30859x3_5 : Sum (page 30859) 96 38 11503 := join (a:=96) (n:=32) (m:=6) (z:=21837) (w:=(-10334)) p30859x3_4 p30859x4_5
private theorem p30859x2_5 : Sum (page 30859) 64 70 (-19155) := join (a:=64) (n:=32) (m:=38) (z:=(-30658)) (w:=11503) p30859x2_3 p30859x3_5
private theorem p30859x0_5 : Sum (page 30859) 0 134 (-13416) := join (a:=0) (n:=64) (m:=70) (z:=5739) (w:=(-19155)) p30859x0_2 p30859x2_5
private theorem r30859 : Mixed 30859 30860 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1687)) (t:=(-13416)) (by decide +kernel) s30859x0_2 p30859x0_5 (by decide +kernel))
private theorem g30859 : Mixed 30860 30869 := from_sparse (skip_interval (n:=9) (w:=0x4018080a1003808fe04) (by decide +kernel))
private theorem s30869x0_1 : Sum (candidate 30869) 1 192 569 := checked (by decide +kernel)
private theorem s30869x1_2 : Sum (candidate 30869) 193 44 (-2319) := checked (by decide +kernel)
private theorem s30869x0_2 : Sum (candidate 30869) 1 236 (-1750) := join (a:=1) (n:=192) (m:=44) (z:=569) (w:=(-2319)) s30869x0_1 s30869x1_2
private theorem p30869x0_1 : Sum (page 30869) 0 32 29839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30869x1_2 : Sum (page 30869) 32 32 (-24031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30869x0_2 : Sum (page 30869) 0 64 5808 := join (a:=0) (n:=32) (m:=32) (z:=29839) (w:=(-24031)) p30869x0_1 p30869x1_2
private theorem p30869x2_3 : Sum (page 30869) 64 32 (-30642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30869x3_4 : Sum (page 30869) 96 32 21823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30869x4_5 : Sum (page 30869) 128 6 (-10342) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30869x3_5 : Sum (page 30869) 96 38 11481 := join (a:=96) (n:=32) (m:=6) (z:=21823) (w:=(-10342)) p30869x3_4 p30869x4_5
private theorem p30869x2_5 : Sum (page 30869) 64 70 (-19161) := join (a:=64) (n:=32) (m:=38) (z:=(-30642)) (w:=11481) p30869x2_3 p30869x3_5
private theorem p30869x0_5 : Sum (page 30869) 0 134 (-13353) := join (a:=0) (n:=64) (m:=70) (z:=5808) (w:=(-19161)) p30869x0_2 p30869x2_5
private theorem r30869 : Mixed 30869 30870 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1750)) (t:=(-13353)) (by decide +kernel) s30869x0_2 p30869x0_5 (by decide +kernel))
private theorem g30869 : Mixed 30870 30871 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s30871x0_1 : Sum (candidate 30871) 1 192 571 := checked (by decide +kernel)
private theorem s30871x1_2 : Sum (candidate 30871) 193 44 (-2298) := checked (by decide +kernel)
private theorem s30871x0_2 : Sum (candidate 30871) 1 236 (-1727) := join (a:=1) (n:=192) (m:=44) (z:=571) (w:=(-2298)) s30871x0_1 s30871x1_2
private theorem p30871x0_1 : Sum (page 30871) 0 32 29857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30871x1_2 : Sum (page 30871) 32 32 (-24041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30871x0_2 : Sum (page 30871) 0 64 5816 := join (a:=0) (n:=32) (m:=32) (z:=29857) (w:=(-24041)) p30871x0_1 p30871x1_2
private theorem p30871x2_3 : Sum (page 30871) 64 32 (-30657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30871x3_4 : Sum (page 30871) 96 32 21819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30871x4_5 : Sum (page 30871) 128 6 (-10354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30871x3_5 : Sum (page 30871) 96 38 11465 := join (a:=96) (n:=32) (m:=6) (z:=21819) (w:=(-10354)) p30871x3_4 p30871x4_5
private theorem p30871x2_5 : Sum (page 30871) 64 70 (-19192) := join (a:=64) (n:=32) (m:=38) (z:=(-30657)) (w:=11465) p30871x2_3 p30871x3_5
private theorem p30871x0_5 : Sum (page 30871) 0 134 (-13376) := join (a:=0) (n:=64) (m:=70) (z:=5816) (w:=(-19192)) p30871x0_2 p30871x2_5
private theorem r30871 : Mixed 30871 30872 := rect_one (certify (K:=236) (blocks:=134) (s:=(-1727)) (t:=(-13376)) (by decide +kernel) s30871x0_2 p30871x0_5 (by decide +kernel))
private theorem g30871 : Mixed 30872 30881 := from_sparse (skip_interval (n:=9) (w:=0x20048080e043e8080608) (by decide +kernel))
private theorem s30881x0_1 : Sum (candidate 30881) 1 192 769 := checked (by decide +kernel)
private theorem s30881x1_2 : Sum (candidate 30881) 193 43 (-2269) := checked (by decide +kernel)
private theorem s30881x0_2 : Sum (candidate 30881) 1 235 (-1500) := join (a:=1) (n:=192) (m:=43) (z:=769) (w:=(-2269)) s30881x0_1 s30881x1_2
private theorem p30881x0_1 : Sum (page 30881) 0 32 29823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30881x1_2 : Sum (page 30881) 32 32 (-23982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30881x0_2 : Sum (page 30881) 0 64 5841 := join (a:=0) (n:=32) (m:=32) (z:=29823) (w:=(-23982)) p30881x0_1 p30881x1_2
private theorem p30881x2_3 : Sum (page 30881) 64 32 (-30775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30881x3_4 : Sum (page 30881) 96 32 21753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30881x4_5 : Sum (page 30881) 128 6 (-10358) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30881x3_5 : Sum (page 30881) 96 38 11395 := join (a:=96) (n:=32) (m:=6) (z:=21753) (w:=(-10358)) p30881x3_4 p30881x4_5
private theorem p30881x2_5 : Sum (page 30881) 64 70 (-19380) := join (a:=64) (n:=32) (m:=38) (z:=(-30775)) (w:=11395) p30881x2_3 p30881x3_5
private theorem p30881x0_5 : Sum (page 30881) 0 134 (-13539) := join (a:=0) (n:=64) (m:=70) (z:=5841) (w:=(-19380)) p30881x0_2 p30881x2_5
private theorem r30881 : Mixed 30881 30882 := rect_one (certify (K:=235) (blocks:=134) (s:=(-1500)) (t:=(-13539)) (by decide +kernel) s30881x0_2 p30881x0_5 (by decide +kernel))
private theorem g30881 : Mixed 30882 30893 := from_sparse (skip_interval (n:=11) (w:=0x10060208820860201810b202) (by decide +kernel))
private theorem s30893x0_1 : Sum (candidate 30893) 1 192 746 := checked (by decide +kernel)
private theorem s30893x1_2 : Sum (candidate 30893) 193 43 (-2294) := checked (by decide +kernel)
private theorem s30893x0_2 : Sum (candidate 30893) 1 235 (-1548) := join (a:=1) (n:=192) (m:=43) (z:=746) (w:=(-2294)) s30893x0_1 s30893x1_2
private theorem p30893x0_1 : Sum (page 30893) 0 32 29776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30893x1_2 : Sum (page 30893) 32 32 (-24005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30893x0_2 : Sum (page 30893) 0 64 5771 := join (a:=0) (n:=32) (m:=32) (z:=29776) (w:=(-24005)) p30893x0_1 p30893x1_2
private theorem p30893x2_3 : Sum (page 30893) 64 32 (-30670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30893x3_4 : Sum (page 30893) 96 32 21737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30893x4_5 : Sum (page 30893) 128 6 (-10329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30893x3_5 : Sum (page 30893) 96 38 11408 := join (a:=96) (n:=32) (m:=6) (z:=21737) (w:=(-10329)) p30893x3_4 p30893x4_5
private theorem p30893x2_5 : Sum (page 30893) 64 70 (-19262) := join (a:=64) (n:=32) (m:=38) (z:=(-30670)) (w:=11408) p30893x2_3 p30893x3_5
private theorem p30893x0_5 : Sum (page 30893) 0 134 (-13491) := join (a:=0) (n:=64) (m:=70) (z:=5771) (w:=(-19262)) p30893x0_2 p30893x2_5
private theorem r30893 : Mixed 30893 30894 := rect_one (certify (K:=235) (blocks:=134) (s:=(-1548)) (t:=(-13491)) (by decide +kernel) s30893x0_2 p30893x0_5 (by decide +kernel))
private theorem g30893 : Mixed 30894 30911 := from_sparse (skip_interval (n:=17) (w:=0x2018103e02028200602068101602048400a02) (by decide +kernel))
private theorem s30911x0_1 : Sum (candidate 30911) 1 192 755 := checked (by decide +kernel)
private theorem s30911x1_2 : Sum (candidate 30911) 193 43 (-2272) := checked (by decide +kernel)
private theorem s30911x0_2 : Sum (candidate 30911) 1 235 (-1517) := join (a:=1) (n:=192) (m:=43) (z:=755) (w:=(-2272)) s30911x0_1 s30911x1_2
private theorem p30911x0_1 : Sum (page 30911) 0 32 29851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30911x1_2 : Sum (page 30911) 32 32 (-24045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30911x0_2 : Sum (page 30911) 0 64 5806 := join (a:=0) (n:=32) (m:=32) (z:=29851) (w:=(-24045)) p30911x0_1 p30911x1_2
private theorem p30911x2_3 : Sum (page 30911) 64 32 (-30684) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30911x3_4 : Sum (page 30911) 96 32 21681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30911x4_5 : Sum (page 30911) 128 6 (-10325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30911x3_5 : Sum (page 30911) 96 38 11356 := join (a:=96) (n:=32) (m:=6) (z:=21681) (w:=(-10325)) p30911x3_4 p30911x4_5
private theorem p30911x2_5 : Sum (page 30911) 64 70 (-19328) := join (a:=64) (n:=32) (m:=38) (z:=(-30684)) (w:=11356) p30911x2_3 p30911x3_5
private theorem p30911x0_5 : Sum (page 30911) 0 134 (-13522) := join (a:=0) (n:=64) (m:=70) (z:=5806) (w:=(-19328)) p30911x0_2 p30911x2_5
private theorem r30911 : Mixed 30911 30912 := rect_one (certify (K:=235) (blocks:=134) (s:=(-1517)) (t:=(-13522)) (by decide +kernel) s30911x0_2 p30911x0_5 (by decide +kernel))
private theorem g30911 : Mixed 30912 30931 := from_sparse (skip_interval (n:=19) (w:=0x93a100180832043580806081880856040d8082640) (by decide +kernel))
private theorem h0_1 : Mixed 30427 30428 := r30427
private theorem h1_2 : Mixed 30428 30431 := g30427
private theorem h2_3 : Mixed 30431 30432 := r30431
private theorem h1_3 : Mixed 30428 30432 := mixed_join (b:=30431) h1_2 h2_3
private theorem h0_3 : Mixed 30427 30432 := mixed_join (b:=30428) h0_1 h1_3
private theorem h3_4 : Mixed 30432 30449 := g30431
private theorem h4_5 : Mixed 30449 30450 := r30449
private theorem h5_6 : Mixed 30450 30467 := g30449
private theorem h4_6 : Mixed 30449 30467 := mixed_join (b:=30450) h4_5 h5_6
private theorem h3_6 : Mixed 30432 30467 := mixed_join (b:=30449) h3_4 h4_6
private theorem h0_6 : Mixed 30427 30467 := mixed_join (b:=30432) h0_3 h3_6
private theorem h6_7 : Mixed 30467 30468 := r30467
private theorem h7_8 : Mixed 30468 30469 := g30467
private theorem h8_9 : Mixed 30469 30470 := r30469
private theorem h7_9 : Mixed 30468 30470 := mixed_join (b:=30469) h7_8 h8_9
private theorem h6_9 : Mixed 30467 30470 := mixed_join (b:=30468) h6_7 h7_9
private theorem h9_10 : Mixed 30470 30491 := g30469
private theorem h10_11 : Mixed 30491 30492 := r30491
private theorem h11_12 : Mixed 30492 30493 := g30491
private theorem h10_12 : Mixed 30491 30493 := mixed_join (b:=30492) h10_11 h11_12
private theorem h9_12 : Mixed 30470 30493 := mixed_join (b:=30491) h9_10 h10_12
private theorem h6_12 : Mixed 30467 30493 := mixed_join (b:=30470) h6_9 h9_12
private theorem h0_12 : Mixed 30427 30493 := mixed_join (b:=30467) h0_6 h6_12
private theorem h12_13 : Mixed 30493 30494 := r30493
private theorem h13_14 : Mixed 30494 30497 := g30493
private theorem h14_15 : Mixed 30497 30498 := r30497
private theorem h13_15 : Mixed 30494 30498 := mixed_join (b:=30497) h13_14 h14_15
private theorem h12_15 : Mixed 30493 30498 := mixed_join (b:=30494) h12_13 h13_15
private theorem h15_16 : Mixed 30498 30509 := g30497
private theorem h16_17 : Mixed 30509 30510 := r30509
private theorem h17_18 : Mixed 30510 30517 := g30509
private theorem h16_18 : Mixed 30509 30517 := mixed_join (b:=30510) h16_17 h17_18
private theorem h15_18 : Mixed 30498 30517 := mixed_join (b:=30509) h15_16 h16_18
private theorem h12_18 : Mixed 30493 30517 := mixed_join (b:=30498) h12_15 h15_18
private theorem h18_19 : Mixed 30517 30518 := r30517
private theorem h19_20 : Mixed 30518 30529 := g30517
private theorem h20_21 : Mixed 30529 30530 := r30529
private theorem h19_21 : Mixed 30518 30530 := mixed_join (b:=30529) h19_20 h20_21
private theorem h18_21 : Mixed 30517 30530 := mixed_join (b:=30518) h18_19 h19_21
private theorem h21_22 : Mixed 30530 30539 := g30529
private theorem h22_23 : Mixed 30539 30540 := r30539
private theorem h23_24 : Mixed 30540 30553 := g30539
private theorem h22_24 : Mixed 30539 30553 := mixed_join (b:=30540) h22_23 h23_24
private theorem h21_24 : Mixed 30530 30553 := mixed_join (b:=30539) h21_22 h22_24
private theorem h18_24 : Mixed 30517 30553 := mixed_join (b:=30530) h18_21 h21_24
private theorem h12_24 : Mixed 30493 30553 := mixed_join (b:=30517) h12_18 h18_24
private theorem h0_24 : Mixed 30427 30553 := mixed_join (b:=30493) h0_12 h12_24
private theorem h24_25 : Mixed 30553 30554 := r30553
private theorem h25_26 : Mixed 30554 30557 := g30553
private theorem h26_27 : Mixed 30557 30558 := r30557
private theorem h25_27 : Mixed 30554 30558 := mixed_join (b:=30557) h25_26 h26_27
private theorem h24_27 : Mixed 30553 30558 := mixed_join (b:=30554) h24_25 h25_27
private theorem h27_28 : Mixed 30558 30559 := g30557
private theorem h28_29 : Mixed 30559 30560 := r30559
private theorem h29_30 : Mixed 30560 30577 := g30559
private theorem h28_30 : Mixed 30559 30577 := mixed_join (b:=30560) h28_29 h29_30
private theorem h27_30 : Mixed 30558 30577 := mixed_join (b:=30559) h27_28 h28_30
private theorem h24_30 : Mixed 30553 30577 := mixed_join (b:=30558) h24_27 h27_30
private theorem h30_31 : Mixed 30577 30578 := r30577
private theorem h31_32 : Mixed 30578 30593 := g30577
private theorem h32_33 : Mixed 30593 30594 := r30593
private theorem h31_33 : Mixed 30578 30594 := mixed_join (b:=30593) h31_32 h32_33
private theorem h30_33 : Mixed 30577 30594 := mixed_join (b:=30578) h30_31 h31_33
private theorem h33_34 : Mixed 30594 30631 := g30593
private theorem h34_35 : Mixed 30631 30632 := r30631
private theorem h35_36 : Mixed 30632 30637 := g30631
private theorem h34_36 : Mixed 30631 30637 := mixed_join (b:=30632) h34_35 h35_36
private theorem h33_36 : Mixed 30594 30637 := mixed_join (b:=30631) h33_34 h34_36
private theorem h30_36 : Mixed 30577 30637 := mixed_join (b:=30594) h30_33 h33_36
private theorem h24_36 : Mixed 30553 30637 := mixed_join (b:=30577) h24_30 h30_36
private theorem h36_37 : Mixed 30637 30638 := r30637
private theorem h37_38 : Mixed 30638 30643 := g30637
private theorem h38_39 : Mixed 30643 30644 := r30643
private theorem h37_39 : Mixed 30638 30644 := mixed_join (b:=30643) h37_38 h38_39
private theorem h36_39 : Mixed 30637 30644 := mixed_join (b:=30638) h36_37 h37_39
private theorem h39_40 : Mixed 30644 30649 := g30643
private theorem h40_41 : Mixed 30649 30650 := r30649
private theorem h41_42 : Mixed 30650 30661 := g30649
private theorem h40_42 : Mixed 30649 30661 := mixed_join (b:=30650) h40_41 h41_42
private theorem h39_42 : Mixed 30644 30661 := mixed_join (b:=30649) h39_40 h40_42
private theorem h36_42 : Mixed 30637 30661 := mixed_join (b:=30644) h36_39 h39_42
private theorem h42_43 : Mixed 30661 30662 := r30661
private theorem h43_44 : Mixed 30662 30671 := g30661
private theorem h44_45 : Mixed 30671 30672 := r30671
private theorem h43_45 : Mixed 30662 30672 := mixed_join (b:=30671) h43_44 h44_45
private theorem h42_45 : Mixed 30661 30672 := mixed_join (b:=30662) h42_43 h43_45
private theorem h45_46 : Mixed 30672 30677 := g30671
private theorem h46_47 : Mixed 30677 30678 := r30677
private theorem h47_48 : Mixed 30678 30689 := g30677
private theorem h46_48 : Mixed 30677 30689 := mixed_join (b:=30678) h46_47 h47_48
private theorem h45_48 : Mixed 30672 30689 := mixed_join (b:=30677) h45_46 h46_48
private theorem h42_48 : Mixed 30661 30689 := mixed_join (b:=30672) h42_45 h45_48
private theorem h36_48 : Mixed 30637 30689 := mixed_join (b:=30661) h36_42 h42_48
private theorem h24_48 : Mixed 30553 30689 := mixed_join (b:=30637) h24_36 h36_48
private theorem h0_48 : Mixed 30427 30689 := mixed_join (b:=30553) h0_24 h24_48
private theorem h48_49 : Mixed 30689 30690 := r30689
private theorem h49_50 : Mixed 30690 30697 := g30689
private theorem h50_51 : Mixed 30697 30698 := r30697
private theorem h49_51 : Mixed 30690 30698 := mixed_join (b:=30697) h49_50 h50_51
private theorem h48_51 : Mixed 30689 30698 := mixed_join (b:=30690) h48_49 h49_51
private theorem h51_52 : Mixed 30698 30703 := g30697
private theorem h52_53 : Mixed 30703 30704 := r30703
private theorem h53_54 : Mixed 30704 30707 := g30703
private theorem h52_54 : Mixed 30703 30707 := mixed_join (b:=30704) h52_53 h53_54
private theorem h51_54 : Mixed 30698 30707 := mixed_join (b:=30703) h51_52 h52_54
private theorem h48_54 : Mixed 30689 30707 := mixed_join (b:=30698) h48_51 h51_54
private theorem h54_55 : Mixed 30707 30708 := r30707
private theorem h55_56 : Mixed 30708 30713 := g30707
private theorem h56_57 : Mixed 30713 30714 := r30713
private theorem h55_57 : Mixed 30708 30714 := mixed_join (b:=30713) h55_56 h56_57
private theorem h54_57 : Mixed 30707 30714 := mixed_join (b:=30708) h54_55 h55_57
private theorem h57_58 : Mixed 30714 30727 := g30713
private theorem h58_59 : Mixed 30727 30728 := r30727
private theorem h59_60 : Mixed 30728 30757 := g30727
private theorem h58_60 : Mixed 30727 30757 := mixed_join (b:=30728) h58_59 h59_60
private theorem h57_60 : Mixed 30714 30757 := mixed_join (b:=30727) h57_58 h58_60
private theorem h54_60 : Mixed 30707 30757 := mixed_join (b:=30714) h54_57 h57_60
private theorem h48_60 : Mixed 30689 30757 := mixed_join (b:=30707) h48_54 h54_60
private theorem h60_61 : Mixed 30757 30758 := r30757
private theorem h61_62 : Mixed 30758 30763 := g30757
private theorem h62_63 : Mixed 30763 30764 := r30763
private theorem h61_63 : Mixed 30758 30764 := mixed_join (b:=30763) h61_62 h62_63
private theorem h60_63 : Mixed 30757 30764 := mixed_join (b:=30758) h60_61 h61_63
private theorem h63_64 : Mixed 30764 30773 := g30763
private theorem h64_65 : Mixed 30773 30774 := r30773
private theorem h65_66 : Mixed 30774 30781 := g30773
private theorem h64_66 : Mixed 30773 30781 := mixed_join (b:=30774) h64_65 h65_66
private theorem h63_66 : Mixed 30764 30781 := mixed_join (b:=30773) h63_64 h64_66
private theorem h60_66 : Mixed 30757 30781 := mixed_join (b:=30764) h60_63 h63_66
private theorem h66_67 : Mixed 30781 30782 := r30781
private theorem h67_68 : Mixed 30782 30803 := g30781
private theorem h68_69 : Mixed 30803 30804 := r30803
private theorem h67_69 : Mixed 30782 30804 := mixed_join (b:=30803) h67_68 h68_69
private theorem h66_69 : Mixed 30781 30804 := mixed_join (b:=30782) h66_67 h67_69
private theorem h69_70 : Mixed 30804 30809 := g30803
private theorem h70_71 : Mixed 30809 30810 := r30809
private theorem h71_72 : Mixed 30810 30817 := g30809
private theorem h70_72 : Mixed 30809 30817 := mixed_join (b:=30810) h70_71 h71_72
private theorem h69_72 : Mixed 30804 30817 := mixed_join (b:=30809) h69_70 h70_72
private theorem h66_72 : Mixed 30781 30817 := mixed_join (b:=30804) h66_69 h69_72
private theorem h60_72 : Mixed 30757 30817 := mixed_join (b:=30781) h60_66 h66_72
private theorem h48_72 : Mixed 30689 30817 := mixed_join (b:=30757) h48_60 h60_72
private theorem h72_73 : Mixed 30817 30818 := r30817
private theorem h73_74 : Mixed 30818 30829 := g30817
private theorem h74_75 : Mixed 30829 30830 := r30829
private theorem h73_75 : Mixed 30818 30830 := mixed_join (b:=30829) h73_74 h74_75
private theorem h72_75 : Mixed 30817 30830 := mixed_join (b:=30818) h72_73 h73_75
private theorem h75_76 : Mixed 30830 30839 := g30829
private theorem h76_77 : Mixed 30839 30840 := r30839
private theorem h77_78 : Mixed 30840 30841 := g30839
private theorem h76_78 : Mixed 30839 30841 := mixed_join (b:=30840) h76_77 h77_78
private theorem h75_78 : Mixed 30830 30841 := mixed_join (b:=30839) h75_76 h76_78
private theorem h72_78 : Mixed 30817 30841 := mixed_join (b:=30830) h72_75 h75_78
private theorem h78_79 : Mixed 30841 30842 := r30841
private theorem h79_80 : Mixed 30842 30851 := g30841
private theorem h80_81 : Mixed 30851 30852 := r30851
private theorem h79_81 : Mixed 30842 30852 := mixed_join (b:=30851) h79_80 h80_81
private theorem h78_81 : Mixed 30841 30852 := mixed_join (b:=30842) h78_79 h79_81
private theorem h81_82 : Mixed 30852 30853 := g30851
private theorem h82_83 : Mixed 30853 30854 := r30853
private theorem h83_84 : Mixed 30854 30859 := g30853
private theorem h82_84 : Mixed 30853 30859 := mixed_join (b:=30854) h82_83 h83_84
private theorem h81_84 : Mixed 30852 30859 := mixed_join (b:=30853) h81_82 h82_84
private theorem h78_84 : Mixed 30841 30859 := mixed_join (b:=30852) h78_81 h81_84
private theorem h72_84 : Mixed 30817 30859 := mixed_join (b:=30841) h72_78 h78_84
private theorem h84_85 : Mixed 30859 30860 := r30859
private theorem h85_86 : Mixed 30860 30869 := g30859
private theorem h86_87 : Mixed 30869 30870 := r30869
private theorem h85_87 : Mixed 30860 30870 := mixed_join (b:=30869) h85_86 h86_87
private theorem h84_87 : Mixed 30859 30870 := mixed_join (b:=30860) h84_85 h85_87
private theorem h87_88 : Mixed 30870 30871 := g30869
private theorem h88_89 : Mixed 30871 30872 := r30871
private theorem h89_90 : Mixed 30872 30881 := g30871
private theorem h88_90 : Mixed 30871 30881 := mixed_join (b:=30872) h88_89 h89_90
private theorem h87_90 : Mixed 30870 30881 := mixed_join (b:=30871) h87_88 h88_90
private theorem h84_90 : Mixed 30859 30881 := mixed_join (b:=30870) h84_87 h87_90
private theorem h90_91 : Mixed 30881 30882 := r30881
private theorem h91_92 : Mixed 30882 30893 := g30881
private theorem h92_93 : Mixed 30893 30894 := r30893
private theorem h91_93 : Mixed 30882 30894 := mixed_join (b:=30893) h91_92 h92_93
private theorem h90_93 : Mixed 30881 30894 := mixed_join (b:=30882) h90_91 h91_93
private theorem h93_94 : Mixed 30894 30911 := g30893
private theorem h94_95 : Mixed 30911 30912 := r30911
private theorem h95_96 : Mixed 30912 30931 := g30911
private theorem h94_96 : Mixed 30911 30931 := mixed_join (b:=30912) h94_95 h95_96
private theorem h93_96 : Mixed 30894 30931 := mixed_join (b:=30911) h93_94 h94_96
private theorem h90_96 : Mixed 30881 30931 := mixed_join (b:=30894) h90_93 h93_96
private theorem h84_96 : Mixed 30859 30931 := mixed_join (b:=30881) h84_90 h90_96
private theorem h72_96 : Mixed 30817 30931 := mixed_join (b:=30859) h72_84 h84_96
private theorem h48_96 : Mixed 30689 30931 := mixed_join (b:=30817) h48_72 h72_96
private theorem h0_96 : Mixed 30427 30931 := mixed_join (b:=30689) h0_48 h48_96
public theorem rows : Mixed 30427 30931 := h0_96
end ButheNumeric.Rect.RectGroup070
