module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup114
private theorem s52757x0_1 : Sum (candidate 52757) 1 179 288 := checked (by decide +kernel)
private theorem p52757x0_1 : Sum (page 52757) 0 32 17435 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52757x1_2 : Sum (page 52757) 32 32 (-14007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52757x0_2 : Sum (page 52757) 0 64 3428 := join (a:=0) (n:=32) (m:=32) (z:=17435) (w:=(-14007)) p52757x0_1 p52757x1_2
private theorem p52757x2_3 : Sum (page 52757) 64 32 (-17885) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52757x3_4 : Sum (page 52757) 96 7 10411 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52757x2_4 : Sum (page 52757) 64 39 (-7474) := join (a:=64) (n:=32) (m:=7) (z:=(-17885)) (w:=10411) p52757x2_3 p52757x3_4
private theorem p52757x0_4 : Sum (page 52757) 0 103 (-4046) := join (a:=0) (n:=64) (m:=39) (z:=3428) (w:=(-7474)) p52757x0_2 p52757x2_4
private theorem r52757 : Mixed 52757 52758 := rect_one (certify (K:=179) (blocks:=103) (s:=288) (t:=(-4046)) (by decide +kernel) s52757x0_1 p52757x0_4 (by decide +kernel))
private theorem g52757 : Mixed 52758 52769 := from_sparse (skip_interval (n:=11) (w:=0x801202028102602018200e02) (by decide +kernel))
private theorem s52769x0_1 : Sum (candidate 52769) 1 179 298 := checked (by decide +kernel)
private theorem p52769x0_1 : Sum (page 52769) 0 32 17440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52769x1_2 : Sum (page 52769) 32 32 (-14042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52769x0_2 : Sum (page 52769) 0 64 3398 := join (a:=0) (n:=32) (m:=32) (z:=17440) (w:=(-14042)) p52769x0_1 p52769x1_2
private theorem p52769x2_3 : Sum (page 52769) 64 32 (-17861) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52769x3_4 : Sum (page 52769) 96 7 10407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52769x2_4 : Sum (page 52769) 64 39 (-7454) := join (a:=64) (n:=32) (m:=7) (z:=(-17861)) (w:=10407) p52769x2_3 p52769x3_4
private theorem p52769x0_4 : Sum (page 52769) 0 103 (-4056) := join (a:=0) (n:=64) (m:=39) (z:=3398) (w:=(-7454)) p52769x0_2 p52769x2_4
private theorem r52769 : Mixed 52769 52770 := rect_one (certify (K:=179) (blocks:=103) (s:=298) (t:=(-4056)) (by decide +kernel) s52769x0_1 p52769x0_4 (by decide +kernel))
private theorem g52769 : Mixed 52770 52783 := from_sparse (skip_interval (n:=13) (w:=0x21781006022c820320201810e202) (by decide +kernel))
private theorem s52783x0_1 : Sum (candidate 52783) 1 181 292 := checked (by decide +kernel)
private theorem p52783x0_1 : Sum (page 52783) 0 32 17458 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52783x1_2 : Sum (page 52783) 32 32 (-14061) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52783x0_2 : Sum (page 52783) 0 64 3397 := join (a:=0) (n:=32) (m:=32) (z:=17458) (w:=(-14061)) p52783x0_1 p52783x1_2
private theorem p52783x2_3 : Sum (page 52783) 64 32 (-17883) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52783x3_4 : Sum (page 52783) 96 6 14014 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52783x2_4 : Sum (page 52783) 64 38 (-3869) := join (a:=64) (n:=32) (m:=6) (z:=(-17883)) (w:=14014) p52783x2_3 p52783x3_4
private theorem p52783x0_4 : Sum (page 52783) 0 102 (-472) := join (a:=0) (n:=64) (m:=38) (z:=3397) (w:=(-3869)) p52783x0_2 p52783x2_4
private theorem r52783 : Mixed 52783 52784 := rect_one (certify (K:=181) (blocks:=102) (s:=292) (t:=(-472)) (by decide +kernel) s52783x0_1 p52783x0_4 (by decide +kernel))
private theorem g52783 : Mixed 52784 52807 := from_sparse (skip_interval (n:=23) (w:=0x80a04048080e40128080604028081a08018081604038083610) (by decide +kernel))
private theorem s52807x0_1 : Sum (candidate 52807) 1 181 362 := checked (by decide +kernel)
private theorem p52807x0_1 : Sum (page 52807) 0 32 17442 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52807x1_2 : Sum (page 52807) 32 32 (-14074) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52807x0_2 : Sum (page 52807) 0 64 3368 := join (a:=0) (n:=32) (m:=32) (z:=17442) (w:=(-14074)) p52807x0_1 p52807x1_2
private theorem p52807x2_3 : Sum (page 52807) 64 32 (-17901) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52807x3_4 : Sum (page 52807) 96 6 13991 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52807x2_4 : Sum (page 52807) 64 38 (-3910) := join (a:=64) (n:=32) (m:=6) (z:=(-17901)) (w:=13991) p52807x2_3 p52807x3_4
private theorem p52807x0_4 : Sum (page 52807) 0 102 (-542) := join (a:=0) (n:=64) (m:=38) (z:=3368) (w:=(-3910)) p52807x0_2 p52807x2_4
private theorem r52807 : Mixed 52807 52808 := rect_one (certify (K:=181) (blocks:=102) (s:=362) (t:=(-542)) (by decide +kernel) s52807x0_1 p52807x0_4 (by decide +kernel))
private theorem g52807 : Mixed 52808 52813 := from_sparse (skip_interval (n:=5) (w:=0x4058080608) (by decide +kernel))
private theorem s52813x0_1 : Sum (candidate 52813) 1 181 367 := checked (by decide +kernel)
private theorem p52813x0_1 : Sum (page 52813) 0 32 17472 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52813x1_2 : Sum (page 52813) 32 32 (-14098) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52813x0_2 : Sum (page 52813) 0 64 3374 := join (a:=0) (n:=32) (m:=32) (z:=17472) (w:=(-14098)) p52813x0_1 p52813x1_2
private theorem p52813x2_3 : Sum (page 52813) 64 32 (-17930) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52813x3_4 : Sum (page 52813) 96 6 14009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52813x2_4 : Sum (page 52813) 64 38 (-3921) := join (a:=64) (n:=32) (m:=6) (z:=(-17930)) (w:=14009) p52813x2_3 p52813x3_4
private theorem p52813x0_4 : Sum (page 52813) 0 102 (-547) := join (a:=0) (n:=64) (m:=38) (z:=3374) (w:=(-3921)) p52813x0_2 p52813x2_4
private theorem r52813 : Mixed 52813 52814 := rect_one (certify (K:=181) (blocks:=102) (s:=367) (t:=(-547)) (by decide +kernel) s52813x0_1 p52813x0_4 (by decide +kernel))
private theorem g52813 : Mixed 52814 52817 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s52817x0_1 : Sum (candidate 52817) 1 181 369 := checked (by decide +kernel)
private theorem p52817x0_1 : Sum (page 52817) 0 32 17504 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52817x1_2 : Sum (page 52817) 32 32 (-14108) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52817x0_2 : Sum (page 52817) 0 64 3396 := join (a:=0) (n:=32) (m:=32) (z:=17504) (w:=(-14108)) p52817x0_1 p52817x1_2
private theorem p52817x2_3 : Sum (page 52817) 64 32 (-17945) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52817x3_4 : Sum (page 52817) 96 6 14000 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52817x2_4 : Sum (page 52817) 64 38 (-3945) := join (a:=64) (n:=32) (m:=6) (z:=(-17945)) (w:=14000) p52817x2_3 p52817x3_4
private theorem p52817x0_4 : Sum (page 52817) 0 102 (-549) := join (a:=0) (n:=64) (m:=38) (z:=3396) (w:=(-3945)) p52817x0_2 p52817x2_4
private theorem r52817 : Mixed 52817 52818 := rect_one (certify (K:=181) (blocks:=102) (s:=369) (t:=(-549)) (by decide +kernel) s52817x0_1 p52817x0_4 (by decide +kernel))
private theorem g52817 : Mixed 52818 52837 := from_sparse (skip_interval (n:=19) (w:=0x100a02018802e020381006020c820ca02048101a02) (by decide +kernel))
private theorem s52837x0_1 : Sum (candidate 52837) 1 181 406 := checked (by decide +kernel)
private theorem p52837x0_1 : Sum (page 52837) 0 32 17420 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52837x1_2 : Sum (page 52837) 32 32 (-14054) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52837x0_2 : Sum (page 52837) 0 64 3366 := join (a:=0) (n:=32) (m:=32) (z:=17420) (w:=(-14054)) p52837x0_1 p52837x1_2
private theorem p52837x2_3 : Sum (page 52837) 64 32 (-17941) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52837x3_4 : Sum (page 52837) 96 6 13989 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52837x2_4 : Sum (page 52837) 64 38 (-3952) := join (a:=64) (n:=32) (m:=6) (z:=(-17941)) (w:=13989) p52837x2_3 p52837x3_4
private theorem p52837x0_4 : Sum (page 52837) 0 102 (-586) := join (a:=0) (n:=64) (m:=38) (z:=3366) (w:=(-3952)) p52837x0_2 p52837x2_4
private theorem r52837 : Mixed 52837 52838 := rect_one (certify (K:=181) (blocks:=102) (s:=406) (t:=(-586)) (by decide +kernel) s52837x0_1 p52837x0_4 (by decide +kernel))
private theorem g52837 : Mixed 52838 52859 := from_sparse (skip_interval (n:=21) (w:=0x2048200a02088100602148405602018100e021a8203602) (by decide +kernel))
private theorem s52859x0_1 : Sum (candidate 52859) 1 181 362 := checked (by decide +kernel)
private theorem p52859x0_1 : Sum (page 52859) 0 32 17421 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52859x1_2 : Sum (page 52859) 32 32 (-14026) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52859x0_2 : Sum (page 52859) 0 64 3395 := join (a:=0) (n:=32) (m:=32) (z:=17421) (w:=(-14026)) p52859x0_1 p52859x1_2
private theorem p52859x2_3 : Sum (page 52859) 64 32 (-17924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52859x3_4 : Sum (page 52859) 96 6 13987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52859x2_4 : Sum (page 52859) 64 38 (-3937) := join (a:=64) (n:=32) (m:=6) (z:=(-17924)) (w:=13987) p52859x2_3 p52859x3_4
private theorem p52859x0_4 : Sum (page 52859) 0 102 (-542) := join (a:=0) (n:=64) (m:=38) (z:=3395) (w:=(-3937)) p52859x0_2 p52859x2_4
private theorem r52859 : Mixed 52859 52860 := rect_one (certify (K:=181) (blocks:=102) (s:=362) (t:=(-542)) (by decide +kernel) s52859x0_1 p52859x0_4 (by decide +kernel))
private theorem g52859 : Mixed 52860 52861 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s52861x0_1 : Sum (candidate 52861) 1 181 345 := checked (by decide +kernel)
private theorem p52861x0_1 : Sum (page 52861) 0 32 17429 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52861x1_2 : Sum (page 52861) 32 32 (-14016) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52861x0_2 : Sum (page 52861) 0 64 3413 := join (a:=0) (n:=32) (m:=32) (z:=17429) (w:=(-14016)) p52861x0_1 p52861x1_2
private theorem p52861x2_3 : Sum (page 52861) 64 32 (-17916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52861x3_4 : Sum (page 52861) 96 6 13978 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52861x2_4 : Sum (page 52861) 64 38 (-3938) := join (a:=64) (n:=32) (m:=6) (z:=(-17916)) (w:=13978) p52861x2_3 p52861x3_4
private theorem p52861x0_4 : Sum (page 52861) 0 102 (-525) := join (a:=0) (n:=64) (m:=38) (z:=3413) (w:=(-3938)) p52861x0_2 p52861x2_4
private theorem r52861 : Mixed 52861 52862 := rect_one (certify (K:=181) (blocks:=102) (s:=345) (t:=(-525)) (by decide +kernel) s52861x0_1 p52861x0_4 (by decide +kernel))
private theorem g52861 : Mixed 52862 52879 := from_sparse (skip_interval (n:=17) (w:=0x23c8101202128206202018103a0202a000602) (by decide +kernel))
private theorem s52879x0_1 : Sum (candidate 52879) 1 181 402 := checked (by decide +kernel)
private theorem p52879x0_1 : Sum (page 52879) 0 32 17407 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52879x1_2 : Sum (page 52879) 32 32 (-14059) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52879x0_2 : Sum (page 52879) 0 64 3348 := join (a:=0) (n:=32) (m:=32) (z:=17407) (w:=(-14059)) p52879x0_1 p52879x1_2
private theorem p52879x2_3 : Sum (page 52879) 64 32 (-17904) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52879x3_4 : Sum (page 52879) 96 6 13974 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52879x2_4 : Sum (page 52879) 64 38 (-3930) := join (a:=64) (n:=32) (m:=6) (z:=(-17904)) (w:=13974) p52879x2_3 p52879x3_4
private theorem p52879x0_4 : Sum (page 52879) 0 102 (-582) := join (a:=0) (n:=64) (m:=38) (z:=3348) (w:=(-3930)) p52879x0_2 p52879x2_4
private theorem r52879 : Mixed 52879 52880 := rect_one (certify (K:=181) (blocks:=102) (s:=402) (t:=(-582)) (by decide +kernel) s52879x0_1 p52879x0_4 (by decide +kernel))
private theorem g52879 : Mixed 52880 52883 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s52883x0_1 : Sum (candidate 52883) 1 181 430 := checked (by decide +kernel)
private theorem p52883x0_1 : Sum (page 52883) 0 32 17386 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52883x1_2 : Sum (page 52883) 32 32 (-14051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52883x0_2 : Sum (page 52883) 0 64 3335 := join (a:=0) (n:=32) (m:=32) (z:=17386) (w:=(-14051)) p52883x0_1 p52883x1_2
private theorem p52883x2_3 : Sum (page 52883) 64 32 (-17912) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52883x3_4 : Sum (page 52883) 96 6 13967 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52883x2_4 : Sum (page 52883) 64 38 (-3945) := join (a:=64) (n:=32) (m:=6) (z:=(-17912)) (w:=13967) p52883x2_3 p52883x3_4
private theorem p52883x0_4 : Sum (page 52883) 0 102 (-610) := join (a:=0) (n:=64) (m:=38) (z:=3335) (w:=(-3945)) p52883x0_2 p52883x2_4
private theorem r52883 : Mixed 52883 52884 := rect_one (certify (K:=181) (blocks:=102) (s:=430) (t:=(-610)) (by decide +kernel) s52883x0_1 p52883x0_4 (by decide +kernel))
private theorem g52883 : Mixed 52884 52889 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s52889x0_1 : Sum (candidate 52889) 1 181 445 := checked (by decide +kernel)
private theorem p52889x0_1 : Sum (page 52889) 0 32 17398 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52889x1_2 : Sum (page 52889) 32 32 (-14034) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52889x0_2 : Sum (page 52889) 0 64 3364 := join (a:=0) (n:=32) (m:=32) (z:=17398) (w:=(-14034)) p52889x0_1 p52889x1_2
private theorem p52889x2_3 : Sum (page 52889) 64 32 (-17959) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52889x3_4 : Sum (page 52889) 96 6 13970 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52889x2_4 : Sum (page 52889) 64 38 (-3989) := join (a:=64) (n:=32) (m:=6) (z:=(-17959)) (w:=13970) p52889x2_3 p52889x3_4
private theorem p52889x0_4 : Sum (page 52889) 0 102 (-625) := join (a:=0) (n:=64) (m:=38) (z:=3364) (w:=(-3989)) p52889x0_2 p52889x2_4
private theorem r52889 : Mixed 52889 52890 := rect_one (certify (K:=181) (blocks:=102) (s:=445) (t:=(-625)) (by decide +kernel) s52889x0_1 p52889x0_4 (by decide +kernel))
private theorem g52889 : Mixed 52890 52901 := from_sparse (skip_interval (n:=11) (w:=0x100602548800a0228811c602) (by decide +kernel))
private theorem s52901x0_1 : Sum (candidate 52901) 1 180 353 := checked (by decide +kernel)
private theorem p52901x0_1 : Sum (page 52901) 0 32 17449 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52901x1_2 : Sum (page 52901) 32 32 (-14000) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52901x0_2 : Sum (page 52901) 0 64 3449 := join (a:=0) (n:=32) (m:=32) (z:=17449) (w:=(-14000)) p52901x0_1 p52901x1_2
private theorem p52901x2_3 : Sum (page 52901) 64 32 (-17957) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52901x3_4 : Sum (page 52901) 96 6 13976 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52901x2_4 : Sum (page 52901) 64 38 (-3981) := join (a:=64) (n:=32) (m:=6) (z:=(-17957)) (w:=13976) p52901x2_3 p52901x3_4
private theorem p52901x0_4 : Sum (page 52901) 0 102 (-532) := join (a:=0) (n:=64) (m:=38) (z:=3449) (w:=(-3981)) p52901x0_2 p52901x2_4
private theorem r52901 : Mixed 52901 52902 := rect_one (certify (K:=180) (blocks:=102) (s:=353) (t:=(-532)) (by decide +kernel) s52901x0_1 p52901x0_4 (by decide +kernel))
private theorem g52901 : Mixed 52902 52903 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s52903x0_1 : Sum (candidate 52903) 1 180 346 := checked (by decide +kernel)
private theorem p52903x0_1 : Sum (page 52903) 0 32 17444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52903x1_2 : Sum (page 52903) 32 32 (-13984) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52903x0_2 : Sum (page 52903) 0 64 3460 := join (a:=0) (n:=32) (m:=32) (z:=17444) (w:=(-13984)) p52903x0_1 p52903x1_2
private theorem p52903x2_3 : Sum (page 52903) 64 32 (-17965) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52903x3_4 : Sum (page 52903) 96 6 13980 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52903x2_4 : Sum (page 52903) 64 38 (-3985) := join (a:=64) (n:=32) (m:=6) (z:=(-17965)) (w:=13980) p52903x2_3 p52903x3_4
private theorem p52903x0_4 : Sum (page 52903) 0 102 (-525) := join (a:=0) (n:=64) (m:=38) (z:=3460) (w:=(-3985)) p52903x0_2 p52903x2_4
private theorem r52903 : Mixed 52903 52904 := rect_one (certify (K:=180) (blocks:=102) (s:=346) (t:=(-525)) (by decide +kernel) s52903x0_1 p52903x0_4 (by decide +kernel))
private theorem g52903 : Mixed 52904 52919 := from_sparse (skip_interval (n:=15) (w:=0x80604028080e10048093a045f8080608) (by decide +kernel))
private theorem s52919x0_1 : Sum (candidate 52919) 1 180 367 := checked (by decide +kernel)
private theorem p52919x0_1 : Sum (page 52919) 0 32 17378 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52919x1_2 : Sum (page 52919) 32 32 (-13987) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52919x0_2 : Sum (page 52919) 0 64 3391 := join (a:=0) (n:=32) (m:=32) (z:=17378) (w:=(-13987)) p52919x0_1 p52919x1_2
private theorem p52919x2_3 : Sum (page 52919) 64 32 (-17902) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52919x3_4 : Sum (page 52919) 96 6 13965 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52919x2_4 : Sum (page 52919) 64 38 (-3937) := join (a:=64) (n:=32) (m:=6) (z:=(-17902)) (w:=13965) p52919x2_3 p52919x3_4
private theorem p52919x0_4 : Sum (page 52919) 0 102 (-546) := join (a:=0) (n:=64) (m:=38) (z:=3391) (w:=(-3937)) p52919x0_2 p52919x2_4
private theorem r52919 : Mixed 52919 52920 := rect_one (certify (K:=180) (blocks:=102) (s:=367) (t:=(-546)) (by decide +kernel) s52919x0_1 p52919x0_4 (by decide +kernel))
private theorem g52919 : Mixed 52920 52937 := from_sparse (skip_interval (n:=17) (w:=0x8018085604148081240038083204018081608) (by decide +kernel))
private theorem s52937x0_1 : Sum (candidate 52937) 1 180 383 := checked (by decide +kernel)
private theorem p52937x0_1 : Sum (page 52937) 0 32 17403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52937x1_2 : Sum (page 52937) 32 32 (-14061) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52937x0_2 : Sum (page 52937) 0 64 3342 := join (a:=0) (n:=32) (m:=32) (z:=17403) (w:=(-14061)) p52937x0_1 p52937x1_2
private theorem p52937x2_3 : Sum (page 52937) 64 32 (-17861) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52937x3_4 : Sum (page 52937) 96 6 13957 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52937x2_4 : Sum (page 52937) 64 38 (-3904) := join (a:=64) (n:=32) (m:=6) (z:=(-17861)) (w:=13957) p52937x2_3 p52937x3_4
private theorem p52937x0_4 : Sum (page 52937) 0 102 (-562) := join (a:=0) (n:=64) (m:=38) (z:=3342) (w:=(-3904)) p52937x0_2 p52937x2_4
private theorem r52937 : Mixed 52937 52938 := rect_one (certify (K:=180) (blocks:=102) (s:=383) (t:=(-562)) (by decide +kernel) s52937x0_1 p52937x0_4 (by decide +kernel))
private theorem g52937 : Mixed 52938 52951 := from_sparse (skip_interval (n:=13) (w:=0x2068103602028401602018114e02) (by decide +kernel))
private theorem s52951x0_1 : Sum (candidate 52951) 1 180 328 := checked (by decide +kernel)
private theorem p52951x0_1 : Sum (page 52951) 0 32 17396 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52951x1_2 : Sum (page 52951) 32 32 (-14035) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52951x0_2 : Sum (page 52951) 0 64 3361 := join (a:=0) (n:=32) (m:=32) (z:=17396) (w:=(-14035)) p52951x0_1 p52951x1_2
private theorem p52951x2_3 : Sum (page 52951) 64 32 (-17836) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52951x3_4 : Sum (page 52951) 96 6 13968 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52951x2_4 : Sum (page 52951) 64 38 (-3868) := join (a:=64) (n:=32) (m:=6) (z:=(-17836)) (w:=13968) p52951x2_3 p52951x3_4
private theorem p52951x0_4 : Sum (page 52951) 0 102 (-507) := join (a:=0) (n:=64) (m:=38) (z:=3361) (w:=(-3868)) p52951x0_2 p52951x2_4
private theorem r52951 : Mixed 52951 52952 := rect_one (certify (K:=180) (blocks:=102) (s:=328) (t:=(-507)) (by decide +kernel) s52951x0_1 p52951x0_4 (by decide +kernel))
private theorem g52951 : Mixed 52952 52957 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s52957x0_1 : Sum (candidate 52957) 1 180 301 := checked (by decide +kernel)
private theorem p52957x0_1 : Sum (page 52957) 0 32 17389 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52957x1_2 : Sum (page 52957) 32 32 (-14010) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52957x0_2 : Sum (page 52957) 0 64 3379 := join (a:=0) (n:=32) (m:=32) (z:=17389) (w:=(-14010)) p52957x0_1 p52957x1_2
private theorem p52957x2_3 : Sum (page 52957) 64 32 (-17834) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52957x3_4 : Sum (page 52957) 96 6 13975 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52957x2_4 : Sum (page 52957) 64 38 (-3859) := join (a:=64) (n:=32) (m:=6) (z:=(-17834)) (w:=13975) p52957x2_3 p52957x3_4
private theorem p52957x0_4 : Sum (page 52957) 0 102 (-480) := join (a:=0) (n:=64) (m:=38) (z:=3379) (w:=(-3859)) p52957x0_2 p52957x2_4
private theorem r52957 : Mixed 52957 52958 := rect_one (certify (K:=180) (blocks:=102) (s:=301) (t:=(-480)) (by decide +kernel) s52957x0_1 p52957x0_4 (by decide +kernel))
private theorem g52957 : Mixed 52958 52963 := from_sparse (skip_interval (n:=5) (w:=0x2698800602) (by decide +kernel))
private theorem s52963x0_1 : Sum (candidate 52963) 1 180 352 := checked (by decide +kernel)
private theorem p52963x0_1 : Sum (page 52963) 0 32 17321 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52963x1_2 : Sum (page 52963) 32 32 (-14021) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52963x0_2 : Sum (page 52963) 0 64 3300 := join (a:=0) (n:=32) (m:=32) (z:=17321) (w:=(-14021)) p52963x0_1 p52963x1_2
private theorem p52963x2_3 : Sum (page 52963) 64 32 (-17809) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52963x3_4 : Sum (page 52963) 96 6 13978 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52963x2_4 : Sum (page 52963) 64 38 (-3831) := join (a:=64) (n:=32) (m:=6) (z:=(-17809)) (w:=13978) p52963x2_3 p52963x3_4
private theorem p52963x0_4 : Sum (page 52963) 0 102 (-531) := join (a:=0) (n:=64) (m:=38) (z:=3300) (w:=(-3831)) p52963x0_2 p52963x2_4
private theorem r52963 : Mixed 52963 52964 := rect_one (certify (K:=180) (blocks:=102) (s:=352) (t:=(-531)) (by decide +kernel) s52963x0_1 p52963x0_4 (by decide +kernel))
private theorem g52963 : Mixed 52964 52967 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s52967x0_1 : Sum (candidate 52967) 1 180 344 := checked (by decide +kernel)
private theorem p52967x0_1 : Sum (page 52967) 0 32 17384 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52967x1_2 : Sum (page 52967) 32 32 (-14046) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52967x0_2 : Sum (page 52967) 0 64 3338 := join (a:=0) (n:=32) (m:=32) (z:=17384) (w:=(-14046)) p52967x0_1 p52967x1_2
private theorem p52967x2_3 : Sum (page 52967) 64 32 (-17835) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52967x3_4 : Sum (page 52967) 96 6 13974 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52967x2_4 : Sum (page 52967) 64 38 (-3861) := join (a:=64) (n:=32) (m:=6) (z:=(-17835)) (w:=13974) p52967x2_3 p52967x3_4
private theorem p52967x0_4 : Sum (page 52967) 0 102 (-523) := join (a:=0) (n:=64) (m:=38) (z:=3338) (w:=(-3861)) p52967x0_2 p52967x2_4
private theorem r52967 : Mixed 52967 52968 := rect_one (certify (K:=180) (blocks:=102) (s:=344) (t:=(-523)) (by decide +kernel) s52967x0_1 p52967x0_4 (by decide +kernel))
private theorem g52967 : Mixed 52968 52973 := from_sparse (skip_interval (n:=5) (w:=0x4018086208) (by decide +kernel))
private theorem s52973x0_1 : Sum (candidate 52973) 1 180 328 := checked (by decide +kernel)
private theorem p52973x0_1 : Sum (page 52973) 0 32 17380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52973x1_2 : Sum (page 52973) 32 32 (-14019) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52973x0_2 : Sum (page 52973) 0 64 3361 := join (a:=0) (n:=32) (m:=32) (z:=17380) (w:=(-14019)) p52973x0_1 p52973x1_2
private theorem p52973x2_3 : Sum (page 52973) 64 32 (-17855) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52973x3_4 : Sum (page 52973) 96 6 13987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52973x2_4 : Sum (page 52973) 64 38 (-3868) := join (a:=64) (n:=32) (m:=6) (z:=(-17855)) (w:=13987) p52973x2_3 p52973x3_4
private theorem p52973x0_4 : Sum (page 52973) 0 102 (-507) := join (a:=0) (n:=64) (m:=38) (z:=3361) (w:=(-3868)) p52973x0_2 p52973x2_4
private theorem r52973 : Mixed 52973 52974 := rect_one (certify (K:=180) (blocks:=102) (s:=328) (t:=(-507)) (by decide +kernel) s52973x0_1 p52973x0_4 (by decide +kernel))
private theorem g52973 : Mixed 52974 52981 := from_sparse (skip_interval (n:=7) (w:=0x103e02018403202) (by decide +kernel))
private theorem s52981x0_1 : Sum (candidate 52981) 1 180 303 := checked (by decide +kernel)
private theorem p52981x0_1 : Sum (page 52981) 0 32 17378 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52981x1_2 : Sum (page 52981) 32 32 (-14047) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52981x0_2 : Sum (page 52981) 0 64 3331 := join (a:=0) (n:=32) (m:=32) (z:=17378) (w:=(-14047)) p52981x0_1 p52981x1_2
private theorem p52981x2_3 : Sum (page 52981) 64 32 (-17802) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52981x3_4 : Sum (page 52981) 96 6 13989 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52981x2_4 : Sum (page 52981) 64 38 (-3813) := join (a:=64) (n:=32) (m:=6) (z:=(-17802)) (w:=13989) p52981x2_3 p52981x3_4
private theorem p52981x0_4 : Sum (page 52981) 0 102 (-482) := join (a:=0) (n:=64) (m:=38) (z:=3331) (w:=(-3813)) p52981x0_2 p52981x2_4
private theorem r52981 : Mixed 52981 52982 := rect_one (certify (K:=180) (blocks:=102) (s:=303) (t:=(-482)) (by decide +kernel) s52981x0_1 p52981x0_4 (by decide +kernel))
private theorem g52981 : Mixed 52982 52999 := from_sparse (skip_interval (n:=17) (w:=0x203810060262b3c2602018101602028201202) (by decide +kernel))
private theorem s52999x0_1 : Sum (candidate 52999) 1 180 267 := checked (by decide +kernel)
private theorem p52999x0_1 : Sum (page 52999) 0 32 17340 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52999x1_2 : Sum (page 52999) 32 32 (-13973) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52999x0_2 : Sum (page 52999) 0 64 3367 := join (a:=0) (n:=32) (m:=32) (z:=17340) (w:=(-13973)) p52999x0_1 p52999x1_2
private theorem p52999x2_3 : Sum (page 52999) 64 32 (-17801) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52999x3_4 : Sum (page 52999) 96 6 13988 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52999x2_4 : Sum (page 52999) 64 38 (-3813) := join (a:=64) (n:=32) (m:=6) (z:=(-17801)) (w:=13988) p52999x2_3 p52999x3_4
private theorem p52999x0_4 : Sum (page 52999) 0 102 (-446) := join (a:=0) (n:=64) (m:=38) (z:=3367) (w:=(-3813)) p52999x0_2 p52999x2_4
private theorem r52999 : Mixed 52999 53000 := rect_one (certify (K:=180) (blocks:=102) (s:=267) (t:=(-446)) (by decide +kernel) s52999x0_1 p52999x0_4 (by decide +kernel))
private theorem g52999 : Mixed 53000 53003 := from_sparse (skip_interval (n:=3) (w:=0x83608) (by decide +kernel))
private theorem s53003x0_1 : Sum (candidate 53003) 1 180 276 := checked (by decide +kernel)
private theorem p53003x0_1 : Sum (page 53003) 0 32 17352 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53003x1_2 : Sum (page 53003) 32 32 (-13976) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53003x0_2 : Sum (page 53003) 0 64 3376 := join (a:=0) (n:=32) (m:=32) (z:=17352) (w:=(-13976)) p53003x0_1 p53003x1_2
private theorem p53003x2_3 : Sum (page 53003) 64 32 (-17821) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53003x3_4 : Sum (page 53003) 96 6 13990 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53003x2_4 : Sum (page 53003) 64 38 (-3831) := join (a:=64) (n:=32) (m:=6) (z:=(-17821)) (w:=13990) p53003x2_3 p53003x3_4
private theorem p53003x0_4 : Sum (page 53003) 0 102 (-455) := join (a:=0) (n:=64) (m:=38) (z:=3376) (w:=(-3831)) p53003x0_2 p53003x2_4
private theorem r53003 : Mixed 53003 53004 := rect_one (certify (K:=180) (blocks:=102) (s:=276) (t:=(-455)) (by decide +kernel) s53003x0_1 p53003x0_4 (by decide +kernel))
private theorem g53003 : Mixed 53004 53017 := from_sparse (skip_interval (n:=13) (w:=0x8028080604038081610018080a04) (by decide +kernel))
private theorem s53017x0_1 : Sum (candidate 53017) 1 180 275 := checked (by decide +kernel)
private theorem p53017x0_1 : Sum (page 53017) 0 32 17399 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53017x1_2 : Sum (page 53017) 32 32 (-14014) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53017x0_2 : Sum (page 53017) 0 64 3385 := join (a:=0) (n:=32) (m:=32) (z:=17399) (w:=(-14014)) p53017x0_1 p53017x1_2
private theorem p53017x2_3 : Sum (page 53017) 64 32 (-17815) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53017x3_4 : Sum (page 53017) 96 6 13976 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53017x2_4 : Sum (page 53017) 64 38 (-3839) := join (a:=64) (n:=32) (m:=6) (z:=(-17815)) (w:=13976) p53017x2_3 p53017x3_4
private theorem p53017x0_4 : Sum (page 53017) 0 102 (-454) := join (a:=0) (n:=64) (m:=38) (z:=3385) (w:=(-3839)) p53017x0_2 p53017x2_4
private theorem r53017 : Mixed 53017 53018 := rect_one (certify (K:=180) (blocks:=102) (s:=275) (t:=(-454)) (by decide +kernel) s53017x0_1 p53017x0_4 (by decide +kernel))
private theorem g53017 : Mixed 53018 53047 := from_sparse (skip_interval (n:=29) (w:=0x20281006020e8400e02048100a025a8200602098101a02018802202128101202) (by decide +kernel))
private theorem s53047x0_1 : Sum (candidate 53047) 1 180 342 := checked (by decide +kernel)
private theorem p53047x0_1 : Sum (page 53047) 0 32 17362 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53047x1_2 : Sum (page 53047) 32 32 (-13963) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53047x0_2 : Sum (page 53047) 0 64 3399 := join (a:=0) (n:=32) (m:=32) (z:=17362) (w:=(-13963)) p53047x0_1 p53047x1_2
private theorem p53047x2_3 : Sum (page 53047) 64 32 (-17861) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53047x3_4 : Sum (page 53047) 96 6 13941 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53047x2_4 : Sum (page 53047) 64 38 (-3920) := join (a:=64) (n:=32) (m:=6) (z:=(-17861)) (w:=13941) p53047x2_3 p53047x3_4
private theorem p53047x0_4 : Sum (page 53047) 0 102 (-521) := join (a:=0) (n:=64) (m:=38) (z:=3399) (w:=(-3920)) p53047x0_2 p53047x2_4
private theorem r53047 : Mixed 53047 53048 := rect_one (certify (K:=180) (blocks:=102) (s:=342) (t:=(-521)) (by decide +kernel) s53047x0_1 p53047x0_4 (by decide +kernel))
private theorem g53047 : Mixed 53048 53051 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s53051x0_1 : Sum (candidate 53051) 1 180 359 := checked (by decide +kernel)
private theorem p53051x0_1 : Sum (page 53051) 0 32 17338 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53051x1_2 : Sum (page 53051) 32 32 (-13986) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53051x0_2 : Sum (page 53051) 0 64 3352 := join (a:=0) (n:=32) (m:=32) (z:=17338) (w:=(-13986)) p53051x0_1 p53051x1_2
private theorem p53051x2_3 : Sum (page 53051) 64 32 (-17830) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53051x3_4 : Sum (page 53051) 96 6 13940 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53051x2_4 : Sum (page 53051) 64 38 (-3890) := join (a:=64) (n:=32) (m:=6) (z:=(-17830)) (w:=13940) p53051x2_3 p53051x3_4
private theorem p53051x0_4 : Sum (page 53051) 0 102 (-538) := join (a:=0) (n:=64) (m:=38) (z:=3352) (w:=(-3890)) p53051x0_2 p53051x2_4
private theorem r53051 : Mixed 53051 53052 := rect_one (certify (K:=180) (blocks:=102) (s:=359) (t:=(-538)) (by decide +kernel) s53051x0_1 p53051x0_4 (by decide +kernel))
private theorem g53051 : Mixed 53052 53069 := from_sparse (skip_interval (n:=17) (w:=0x4018080a08178080604308082240288080e04) (by decide +kernel))
private theorem s53069x0_1 : Sum (candidate 53069) 1 180 358 := checked (by decide +kernel)
private theorem p53069x0_1 : Sum (page 53069) 0 32 17275 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53069x1_2 : Sum (page 53069) 32 32 (-13935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53069x0_2 : Sum (page 53069) 0 64 3340 := join (a:=0) (n:=32) (m:=32) (z:=17275) (w:=(-13935)) p53069x0_1 p53069x1_2
private theorem p53069x2_3 : Sum (page 53069) 64 32 (-17821) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53069x3_4 : Sum (page 53069) 96 6 13944 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53069x2_4 : Sum (page 53069) 64 38 (-3877) := join (a:=64) (n:=32) (m:=6) (z:=(-17821)) (w:=13944) p53069x2_3 p53069x3_4
private theorem p53069x0_4 : Sum (page 53069) 0 102 (-537) := join (a:=0) (n:=64) (m:=38) (z:=3340) (w:=(-3877)) p53069x0_2 p53069x2_4
private theorem r53069 : Mixed 53069 53070 := rect_one (certify (K:=180) (blocks:=102) (s:=358) (t:=(-537)) (by decide +kernel) s53069x0_1 p53069x0_4 (by decide +kernel))
private theorem g53069 : Mixed 53070 53077 := from_sparse (skip_interval (n:=7) (w:=0x103202048409202) (by decide +kernel))
private theorem s53077x0_1 : Sum (candidate 53077) 1 180 338 := checked (by decide +kernel)
private theorem p53077x0_1 : Sum (page 53077) 0 32 17339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53077x1_2 : Sum (page 53077) 32 32 (-13934) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53077x0_2 : Sum (page 53077) 0 64 3405 := join (a:=0) (n:=32) (m:=32) (z:=17339) (w:=(-13934)) p53077x0_1 p53077x1_2
private theorem p53077x2_3 : Sum (page 53077) 64 32 (-17862) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53077x3_4 : Sum (page 53077) 96 6 13940 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53077x2_4 : Sum (page 53077) 64 38 (-3922) := join (a:=64) (n:=32) (m:=6) (z:=(-17862)) (w:=13940) p53077x2_3 p53077x3_4
private theorem p53077x0_4 : Sum (page 53077) 0 102 (-517) := join (a:=0) (n:=64) (m:=38) (z:=3405) (w:=(-3922)) p53077x0_2 p53077x2_4
private theorem r53077 : Mixed 53077 53078 := rect_one (certify (K:=180) (blocks:=102) (s:=338) (t:=(-517)) (by decide +kernel) s53077x0_1 p53077x0_4 (by decide +kernel))
private theorem g53077 : Mixed 53078 53087 := from_sparse (skip_interval (n:=9) (w:=0x201810da02038200602) (by decide +kernel))
private theorem s53087x0_1 : Sum (candidate 53087) 1 180 395 := checked (by decide +kernel)
private theorem p53087x0_1 : Sum (page 53087) 0 32 17378 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53087x1_2 : Sum (page 53087) 32 32 (-14020) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53087x0_2 : Sum (page 53087) 0 64 3358 := join (a:=0) (n:=32) (m:=32) (z:=17378) (w:=(-14020)) p53087x0_1 p53087x1_2
private theorem p53087x2_3 : Sum (page 53087) 64 32 (-17860) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53087x3_4 : Sum (page 53087) 96 6 13928 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53087x2_4 : Sum (page 53087) 64 38 (-3932) := join (a:=64) (n:=32) (m:=6) (z:=(-17860)) (w:=13928) p53087x2_3 p53087x3_4
private theorem p53087x0_4 : Sum (page 53087) 0 102 (-574) := join (a:=0) (n:=64) (m:=38) (z:=3358) (w:=(-3932)) p53087x0_2 p53087x2_4
private theorem r53087 : Mixed 53087 53088 := rect_one (certify (K:=180) (blocks:=102) (s:=395) (t:=(-574)) (by decide +kernel) s53087x0_1 p53087x0_4 (by decide +kernel))
private theorem g53087 : Mixed 53088 53089 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s53089x0_1 : Sum (candidate 53089) 1 180 401 := checked (by decide +kernel)
private theorem p53089x0_1 : Sum (page 53089) 0 32 17371 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53089x1_2 : Sum (page 53089) 32 32 (-14035) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53089x0_2 : Sum (page 53089) 0 64 3336 := join (a:=0) (n:=32) (m:=32) (z:=17371) (w:=(-14035)) p53089x0_1 p53089x1_2
private theorem p53089x2_3 : Sum (page 53089) 64 32 (-17845) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53089x3_4 : Sum (page 53089) 96 6 13929 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53089x2_4 : Sum (page 53089) 64 38 (-3916) := join (a:=64) (n:=32) (m:=6) (z:=(-17845)) (w:=13929) p53089x2_3 p53089x3_4
private theorem p53089x0_4 : Sum (page 53089) 0 102 (-580) := join (a:=0) (n:=64) (m:=38) (z:=3336) (w:=(-3916)) p53089x0_2 p53089x2_4
private theorem r53089 : Mixed 53089 53090 := rect_one (certify (K:=180) (blocks:=102) (s:=401) (t:=(-580)) (by decide +kernel) s53089x0_1 p53089x0_4 (by decide +kernel))
private theorem g53089 : Mixed 53090 53093 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s53093x0_1 : Sum (candidate 53093) 1 180 400 := checked (by decide +kernel)
private theorem p53093x0_1 : Sum (page 53093) 0 32 17358 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53093x1_2 : Sum (page 53093) 32 32 (-14051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53093x0_2 : Sum (page 53093) 0 64 3307 := join (a:=0) (n:=32) (m:=32) (z:=17358) (w:=(-14051)) p53093x0_1 p53093x1_2
private theorem p53093x2_3 : Sum (page 53093) 64 32 (-17818) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53093x3_4 : Sum (page 53093) 96 6 13932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53093x2_4 : Sum (page 53093) 64 38 (-3886) := join (a:=64) (n:=32) (m:=6) (z:=(-17818)) (w:=13932) p53093x2_3 p53093x3_4
private theorem p53093x0_4 : Sum (page 53093) 0 102 (-579) := join (a:=0) (n:=64) (m:=38) (z:=3307) (w:=(-3886)) p53093x0_2 p53093x2_4
private theorem r53093 : Mixed 53093 53094 := rect_one (certify (K:=180) (blocks:=102) (s:=400) (t:=(-579)) (by decide +kernel) s53093x0_1 p53093x0_4 (by decide +kernel))
private theorem g53093 : Mixed 53094 53101 := from_sparse (skip_interval (n:=7) (w:=0x103a02018200a02) (by decide +kernel))
private theorem s53101x0_1 : Sum (candidate 53101) 1 180 361 := checked (by decide +kernel)
private theorem p53101x0_1 : Sum (page 53101) 0 32 17321 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53101x1_2 : Sum (page 53101) 32 32 (-14012) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53101x0_2 : Sum (page 53101) 0 64 3309 := join (a:=0) (n:=32) (m:=32) (z:=17321) (w:=(-14012)) p53101x0_1 p53101x1_2
private theorem p53101x2_3 : Sum (page 53101) 64 32 (-17774) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53101x3_4 : Sum (page 53101) 96 6 13925 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53101x2_4 : Sum (page 53101) 64 38 (-3849) := join (a:=64) (n:=32) (m:=6) (z:=(-17774)) (w:=13925) p53101x2_3 p53101x3_4
private theorem p53101x0_4 : Sum (page 53101) 0 102 (-540) := join (a:=0) (n:=64) (m:=38) (z:=3309) (w:=(-3849)) p53101x0_2 p53101x2_4
private theorem r53101 : Mixed 53101 53102 := rect_one (certify (K:=180) (blocks:=102) (s:=361) (t:=(-540)) (by decide +kernel) s53101x0_1 p53101x0_4 (by decide +kernel))
private theorem g53101 : Mixed 53102 53113 := from_sparse (skip_interval (n:=11) (w:=0x215a020d8102e02028400602) (by decide +kernel))
private theorem s53113x0_1 : Sum (candidate 53113) 1 180 401 := checked (by decide +kernel)
private theorem p53113x0_1 : Sum (page 53113) 0 32 17390 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53113x1_2 : Sum (page 53113) 32 32 (-14027) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53113x0_2 : Sum (page 53113) 0 64 3363 := join (a:=0) (n:=32) (m:=32) (z:=17390) (w:=(-14027)) p53113x0_1 p53113x1_2
private theorem p53113x2_3 : Sum (page 53113) 64 32 (-17850) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53113x3_4 : Sum (page 53113) 96 6 13907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53113x2_4 : Sum (page 53113) 64 38 (-3943) := join (a:=64) (n:=32) (m:=6) (z:=(-17850)) (w:=13907) p53113x2_3 p53113x3_4
private theorem p53113x0_4 : Sum (page 53113) 0 102 (-580) := join (a:=0) (n:=64) (m:=38) (z:=3363) (w:=(-3943)) p53113x0_2 p53113x2_4
private theorem r53113 : Mixed 53113 53114 := rect_one (certify (K:=180) (blocks:=102) (s:=401) (t:=(-580)) (by decide +kernel) s53113x0_1 p53113x0_4 (by decide +kernel))
private theorem g53113 : Mixed 53114 53117 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s53117x0_1 : Sum (candidate 53117) 1 180 371 := checked (by decide +kernel)
private theorem p53117x0_1 : Sum (page 53117) 0 32 17384 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53117x1_2 : Sum (page 53117) 32 32 (-13993) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53117x0_2 : Sum (page 53117) 0 64 3391 := join (a:=0) (n:=32) (m:=32) (z:=17384) (w:=(-13993)) p53117x0_1 p53117x1_2
private theorem p53117x2_3 : Sum (page 53117) 64 32 (-17847) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53117x3_4 : Sum (page 53117) 96 6 13906 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53117x2_4 : Sum (page 53117) 64 38 (-3941) := join (a:=64) (n:=32) (m:=6) (z:=(-17847)) (w:=13906) p53117x2_3 p53117x3_4
private theorem p53117x0_4 : Sum (page 53117) 0 102 (-550) := join (a:=0) (n:=64) (m:=38) (z:=3391) (w:=(-3941)) p53117x0_2 p53117x2_4
private theorem r53117 : Mixed 53117 53118 := rect_one (certify (K:=180) (blocks:=102) (s:=371) (t:=(-550)) (by decide +kernel) s53117x0_1 p53117x0_4 (by decide +kernel))
private theorem g53117 : Mixed 53118 53129 := from_sparse (skip_interval (n:=11) (w:=0x201202088100e0201a00f202) (by decide +kernel))
private theorem s53129x0_1 : Sum (candidate 53129) 1 180 399 := checked (by decide +kernel)
private theorem p53129x0_1 : Sum (page 53129) 0 32 17320 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53129x1_2 : Sum (page 53129) 32 32 (-13965) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53129x0_2 : Sum (page 53129) 0 64 3355 := join (a:=0) (n:=32) (m:=32) (z:=17320) (w:=(-13965)) p53129x0_1 p53129x1_2
private theorem p53129x2_3 : Sum (page 53129) 64 32 (-17849) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53129x3_4 : Sum (page 53129) 96 6 13916 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53129x2_4 : Sum (page 53129) 64 38 (-3933) := join (a:=64) (n:=32) (m:=6) (z:=(-17849)) (w:=13916) p53129x2_3 p53129x3_4
private theorem p53129x0_4 : Sum (page 53129) 0 102 (-578) := join (a:=0) (n:=64) (m:=38) (z:=3355) (w:=(-3933)) p53129x0_2 p53129x2_4
private theorem r53129 : Mixed 53129 53130 := rect_one (certify (K:=180) (blocks:=102) (s:=399) (t:=(-578)) (by decide +kernel) s53129x0_1 p53129x0_4 (by decide +kernel))
private theorem g53129 : Mixed 53130 53147 := from_sparse (skip_interval (n:=17) (w:=0x2048202602058100602038400a02018101a02) (by decide +kernel))
private theorem s53147x0_1 : Sum (candidate 53147) 1 180 435 := checked (by decide +kernel)
private theorem p53147x0_1 : Sum (page 53147) 0 32 17251 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53147x1_2 : Sum (page 53147) 32 32 (-13938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53147x0_2 : Sum (page 53147) 0 64 3313 := join (a:=0) (n:=32) (m:=32) (z:=17251) (w:=(-13938)) p53147x0_1 p53147x1_2
private theorem p53147x2_3 : Sum (page 53147) 64 32 (-17833) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53147x3_4 : Sum (page 53147) 96 6 13906 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53147x2_4 : Sum (page 53147) 64 38 (-3927) := join (a:=64) (n:=32) (m:=6) (z:=(-17833)) (w:=13906) p53147x2_3 p53147x3_4
private theorem p53147x0_4 : Sum (page 53147) 0 102 (-614) := join (a:=0) (n:=64) (m:=38) (z:=3313) (w:=(-3927)) p53147x0_2 p53147x2_4
private theorem r53147 : Mixed 53147 53148 := rect_one (certify (K:=180) (blocks:=102) (s:=435) (t:=(-614)) (by decide +kernel) s53147x0_1 p53147x0_4 (by decide +kernel))
private theorem g53147 : Mixed 53148 53149 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s53149x0_1 : Sum (candidate 53149) 1 180 424 := checked (by decide +kernel)
private theorem p53149x0_1 : Sum (page 53149) 0 32 17266 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53149x1_2 : Sum (page 53149) 32 32 (-13938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53149x0_2 : Sum (page 53149) 0 64 3328 := join (a:=0) (n:=32) (m:=32) (z:=17266) (w:=(-13938)) p53149x0_1 p53149x1_2
private theorem p53149x2_3 : Sum (page 53149) 64 32 (-17839) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53149x3_4 : Sum (page 53149) 96 6 13908 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53149x2_4 : Sum (page 53149) 64 38 (-3931) := join (a:=64) (n:=32) (m:=6) (z:=(-17839)) (w:=13908) p53149x2_3 p53149x3_4
private theorem p53149x0_4 : Sum (page 53149) 0 102 (-603) := join (a:=0) (n:=64) (m:=38) (z:=3328) (w:=(-3931)) p53149x0_2 p53149x2_4
private theorem r53149 : Mixed 53149 53150 := rect_one (certify (K:=180) (blocks:=102) (s:=424) (t:=(-603)) (by decide +kernel) s53149x0_1 p53149x0_4 (by decide +kernel))
private theorem g53149 : Mixed 53150 53161 := from_sparse (skip_interval (n:=11) (w:=0x202202018100a020b8800602) (by decide +kernel))
private theorem s53161x0_1 : Sum (candidate 53161) 1 180 340 := checked (by decide +kernel)
private theorem p53161x0_1 : Sum (page 53161) 0 32 17338 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53161x1_2 : Sum (page 53161) 32 32 (-13955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53161x0_2 : Sum (page 53161) 0 64 3383 := join (a:=0) (n:=32) (m:=32) (z:=17338) (w:=(-13955)) p53161x0_1 p53161x1_2
private theorem p53161x2_3 : Sum (page 53161) 64 32 (-17799) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53161x3_4 : Sum (page 53161) 96 6 13897 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53161x2_4 : Sum (page 53161) 64 38 (-3902) := join (a:=64) (n:=32) (m:=6) (z:=(-17799)) (w:=13897) p53161x2_3 p53161x3_4
private theorem p53161x0_4 : Sum (page 53161) 0 102 (-519) := join (a:=0) (n:=64) (m:=38) (z:=3383) (w:=(-3902)) p53161x0_2 p53161x2_4
private theorem r53161 : Mixed 53161 53162 := rect_one (certify (K:=180) (blocks:=102) (s:=340) (t:=(-519)) (by decide +kernel) s53161x0_1 p53161x0_4 (by decide +kernel))
private theorem g53161 : Mixed 53162 53171 := from_sparse (skip_interval (n:=9) (w:=0x2018409e02028103602) (by decide +kernel))
private theorem s53171x0_1 : Sum (candidate 53171) 1 180 274 := checked (by decide +kernel)
private theorem p53171x0_1 : Sum (page 53171) 0 32 17301 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53171x1_2 : Sum (page 53171) 32 32 (-13908) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53171x0_2 : Sum (page 53171) 0 64 3393 := join (a:=0) (n:=32) (m:=32) (z:=17301) (w:=(-13908)) p53171x0_1 p53171x1_2
private theorem p53171x2_3 : Sum (page 53171) 64 32 (-17740) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53171x3_4 : Sum (page 53171) 96 6 13894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53171x2_4 : Sum (page 53171) 64 38 (-3846) := join (a:=64) (n:=32) (m:=6) (z:=(-17740)) (w:=13894) p53171x2_3 p53171x3_4
private theorem p53171x0_4 : Sum (page 53171) 0 102 (-453) := join (a:=0) (n:=64) (m:=38) (z:=3393) (w:=(-3846)) p53171x0_2 p53171x2_4
private theorem r53171 : Mixed 53171 53172 := rect_one (certify (K:=180) (blocks:=102) (s:=274) (t:=(-453)) (by decide +kernel) s53171x0_1 p53171x0_4 (by decide +kernel))
private theorem g53171 : Mixed 53172 53173 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s53173x0_1 : Sum (candidate 53173) 1 180 289 := checked (by decide +kernel)
private theorem p53173x0_1 : Sum (page 53173) 0 32 17280 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53173x1_2 : Sum (page 53173) 32 32 (-13918) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53173x0_2 : Sum (page 53173) 0 64 3362 := join (a:=0) (n:=32) (m:=32) (z:=17280) (w:=(-13918)) p53173x0_1 p53173x1_2
private theorem p53173x2_3 : Sum (page 53173) 64 32 (-17731) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53173x3_4 : Sum (page 53173) 96 6 13901 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53173x2_4 : Sum (page 53173) 64 38 (-3830) := join (a:=64) (n:=32) (m:=6) (z:=(-17731)) (w:=13901) p53173x2_3 p53173x3_4
private theorem p53173x0_4 : Sum (page 53173) 0 102 (-468) := join (a:=0) (n:=64) (m:=38) (z:=3362) (w:=(-3830)) p53173x0_2 p53173x2_4
private theorem r53173 : Mixed 53173 53174 := rect_one (certify (K:=180) (blocks:=102) (s:=289) (t:=(-468)) (by decide +kernel) s53173x0_1 p53173x0_4 (by decide +kernel))
private theorem g53173 : Mixed 53174 53189 := from_sparse (skip_interval (n:=15) (w:=0x100602029001a02048100e02148200602) (by decide +kernel))
private theorem s53189x0_1 : Sum (candidate 53189) 1 180 309 := checked (by decide +kernel)
private theorem p53189x0_1 : Sum (page 53189) 0 32 17364 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53189x1_2 : Sum (page 53189) 32 32 (-13961) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53189x0_2 : Sum (page 53189) 0 64 3403 := join (a:=0) (n:=32) (m:=32) (z:=17364) (w:=(-13961)) p53189x0_1 p53189x1_2
private theorem p53189x2_3 : Sum (page 53189) 64 32 (-17787) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53189x3_4 : Sum (page 53189) 96 6 13896 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53189x2_4 : Sum (page 53189) 64 38 (-3891) := join (a:=64) (n:=32) (m:=6) (z:=(-17787)) (w:=13896) p53189x2_3 p53189x3_4
private theorem p53189x0_4 : Sum (page 53189) 0 102 (-488) := join (a:=0) (n:=64) (m:=38) (z:=3403) (w:=(-3891)) p53189x0_2 p53189x2_4
private theorem r53189 : Mixed 53189 53190 := rect_one (certify (K:=180) (blocks:=102) (s:=309) (t:=(-488)) (by decide +kernel) s53189x0_1 p53189x0_4 (by decide +kernel))
private theorem g53189 : Mixed 53190 53197 := from_sparse (skip_interval (n:=7) (w:=0x100a02018205602) (by decide +kernel))
private theorem s53197x0_1 : Sum (candidate 53197) 1 179 362 := checked (by decide +kernel)
private theorem p53197x0_1 : Sum (page 53197) 0 32 17361 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53197x1_2 : Sum (page 53197) 32 32 (-14007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53197x0_2 : Sum (page 53197) 0 64 3354 := join (a:=0) (n:=32) (m:=32) (z:=17361) (w:=(-14007)) p53197x0_1 p53197x1_2
private theorem p53197x2_3 : Sum (page 53197) 64 32 (-17776) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53197x3_4 : Sum (page 53197) 96 6 13882 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53197x2_4 : Sum (page 53197) 64 38 (-3894) := join (a:=64) (n:=32) (m:=6) (z:=(-17776)) (w:=13882) p53197x2_3 p53197x3_4
private theorem p53197x0_4 : Sum (page 53197) 0 102 (-540) := join (a:=0) (n:=64) (m:=38) (z:=3354) (w:=(-3894)) p53197x0_2 p53197x2_4
private theorem r53197 : Mixed 53197 53198 := rect_one (certify (K:=179) (blocks:=102) (s:=362) (t:=(-540)) (by decide +kernel) s53197x0_1 p53197x0_4 (by decide +kernel))
private theorem g53197 : Mixed 53198 53201 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s53201x0_1 : Sum (candidate 53201) 1 179 388 := checked (by decide +kernel)
private theorem p53201x0_1 : Sum (page 53201) 0 32 17317 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53201x1_2 : Sum (page 53201) 32 32 (-14006) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53201x0_2 : Sum (page 53201) 0 64 3311 := join (a:=0) (n:=32) (m:=32) (z:=17317) (w:=(-14006)) p53201x0_1 p53201x1_2
private theorem p53201x2_3 : Sum (page 53201) 64 32 (-17766) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53201x3_4 : Sum (page 53201) 96 6 13889 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53201x2_4 : Sum (page 53201) 64 38 (-3877) := join (a:=64) (n:=32) (m:=6) (z:=(-17766)) (w:=13889) p53201x2_3 p53201x3_4
private theorem p53201x0_4 : Sum (page 53201) 0 102 (-566) := join (a:=0) (n:=64) (m:=38) (z:=3311) (w:=(-3877)) p53201x0_2 p53201x2_4
private theorem r53201 : Mixed 53201 53202 := rect_one (certify (K:=179) (blocks:=102) (s:=388) (t:=(-566)) (by decide +kernel) s53201x0_1 p53201x0_4 (by decide +kernel))
private theorem g53201 : Mixed 53202 53231 := from_sparse (skip_interval (n:=29) (w:=0x20181022020c8200602038102602248800a023f8100602068200e0201810a602) (by decide +kernel))
private theorem s53231x0_1 : Sum (candidate 53231) 1 179 349 := checked (by decide +kernel)
private theorem p53231x0_1 : Sum (page 53231) 0 32 17245 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53231x1_2 : Sum (page 53231) 32 32 (-13891) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53231x0_2 : Sum (page 53231) 0 64 3354 := join (a:=0) (n:=32) (m:=32) (z:=17245) (w:=(-13891)) p53231x0_1 p53231x1_2
private theorem p53231x2_3 : Sum (page 53231) 64 32 (-17778) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53231x3_4 : Sum (page 53231) 96 6 13897 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53231x2_4 : Sum (page 53231) 64 38 (-3881) := join (a:=64) (n:=32) (m:=6) (z:=(-17778)) (w:=13897) p53231x2_3 p53231x3_4
private theorem p53231x0_4 : Sum (page 53231) 0 102 (-527) := join (a:=0) (n:=64) (m:=38) (z:=3354) (w:=(-3881)) p53231x0_2 p53231x2_4
private theorem r53231 : Mixed 53231 53232 := rect_one (certify (K:=179) (blocks:=102) (s:=349) (t:=(-527)) (by decide +kernel) s53231x0_1 p53231x0_4 (by decide +kernel))
private theorem g53231 : Mixed 53232 53233 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s53233x0_1 : Sum (candidate 53233) 1 179 351 := checked (by decide +kernel)
private theorem p53233x0_1 : Sum (page 53233) 0 32 17240 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53233x1_2 : Sum (page 53233) 32 32 (-13878) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53233x0_2 : Sum (page 53233) 0 64 3362 := join (a:=0) (n:=32) (m:=32) (z:=17240) (w:=(-13878)) p53233x0_1 p53233x1_2
private theorem p53233x2_3 : Sum (page 53233) 64 32 (-17794) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53233x3_4 : Sum (page 53233) 96 6 13903 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53233x2_4 : Sum (page 53233) 64 38 (-3891) := join (a:=64) (n:=32) (m:=6) (z:=(-17794)) (w:=13903) p53233x2_3 p53233x3_4
private theorem p53233x0_4 : Sum (page 53233) 0 102 (-529) := join (a:=0) (n:=64) (m:=38) (z:=3362) (w:=(-3891)) p53233x0_2 p53233x2_4
private theorem r53233 : Mixed 53233 53234 := rect_one (certify (K:=179) (blocks:=102) (s:=351) (t:=(-529)) (by decide +kernel) s53233x0_1 p53233x0_4 (by decide +kernel))
private theorem g53233 : Mixed 53234 53239 := from_sparse (skip_interval (n:=5) (w:=0x2458101202) (by decide +kernel))
private theorem s53239x0_1 : Sum (candidate 53239) 1 179 368 := checked (by decide +kernel)
private theorem p53239x0_1 : Sum (page 53239) 0 32 17287 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53239x1_2 : Sum (page 53239) 32 32 (-13905) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53239x0_2 : Sum (page 53239) 0 64 3382 := join (a:=0) (n:=32) (m:=32) (z:=17287) (w:=(-13905)) p53239x0_1 p53239x1_2
private theorem p53239x2_3 : Sum (page 53239) 64 32 (-17823) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53239x3_4 : Sum (page 53239) 96 6 13895 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53239x2_4 : Sum (page 53239) 64 38 (-3928) := join (a:=64) (n:=32) (m:=6) (z:=(-17823)) (w:=13895) p53239x2_3 p53239x3_4
private theorem p53239x0_4 : Sum (page 53239) 0 102 (-546) := join (a:=0) (n:=64) (m:=38) (z:=3382) (w:=(-3928)) p53239x0_2 p53239x2_4
private theorem r53239 : Mixed 53239 53240 := rect_one (certify (K:=179) (blocks:=102) (s:=368) (t:=(-546)) (by decide +kernel) s53239x0_1 p53239x0_4 (by decide +kernel))
private theorem g53239 : Mixed 53240 53267 := from_sparse (skip_interval (n:=27) (w:=0x80610188081a04018082608028081204058080e0d018080a04128080608) (by decide +kernel))
private theorem s53267x0_1 : Sum (candidate 53267) 1 179 342 := checked (by decide +kernel)
private theorem p53267x0_1 : Sum (page 53267) 0 32 17285 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53267x1_2 : Sum (page 53267) 32 32 (-13926) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53267x0_2 : Sum (page 53267) 0 64 3359 := join (a:=0) (n:=32) (m:=32) (z:=17285) (w:=(-13926)) p53267x0_1 p53267x1_2
private theorem p53267x2_3 : Sum (page 53267) 64 32 (-17781) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53267x3_4 : Sum (page 53267) 96 6 13902 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p53267x2_4 : Sum (page 53267) 64 38 (-3879) := join (a:=64) (n:=32) (m:=6) (z:=(-17781)) (w:=13902) p53267x2_3 p53267x3_4
private theorem p53267x0_4 : Sum (page 53267) 0 102 (-520) := join (a:=0) (n:=64) (m:=38) (z:=3359) (w:=(-3879)) p53267x0_2 p53267x2_4
private theorem r53267 : Mixed 53267 53268 := rect_one (certify (K:=179) (blocks:=102) (s:=342) (t:=(-520)) (by decide +kernel) s53267x0_1 p53267x0_4 (by decide +kernel))
private theorem g53267 : Mixed 53268 53269 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem h0_1 : Mixed 52757 52758 := r52757
private theorem h1_2 : Mixed 52758 52769 := g52757
private theorem h2_3 : Mixed 52769 52770 := r52769
private theorem h1_3 : Mixed 52758 52770 := mixed_join (b:=52769) h1_2 h2_3
private theorem h0_3 : Mixed 52757 52770 := mixed_join (b:=52758) h0_1 h1_3
private theorem h3_4 : Mixed 52770 52783 := g52769
private theorem h4_5 : Mixed 52783 52784 := r52783
private theorem h5_6 : Mixed 52784 52807 := g52783
private theorem h4_6 : Mixed 52783 52807 := mixed_join (b:=52784) h4_5 h5_6
private theorem h3_6 : Mixed 52770 52807 := mixed_join (b:=52783) h3_4 h4_6
private theorem h0_6 : Mixed 52757 52807 := mixed_join (b:=52770) h0_3 h3_6
private theorem h6_7 : Mixed 52807 52808 := r52807
private theorem h7_8 : Mixed 52808 52813 := g52807
private theorem h8_9 : Mixed 52813 52814 := r52813
private theorem h7_9 : Mixed 52808 52814 := mixed_join (b:=52813) h7_8 h8_9
private theorem h6_9 : Mixed 52807 52814 := mixed_join (b:=52808) h6_7 h7_9
private theorem h9_10 : Mixed 52814 52817 := g52813
private theorem h10_11 : Mixed 52817 52818 := r52817
private theorem h11_12 : Mixed 52818 52837 := g52817
private theorem h10_12 : Mixed 52817 52837 := mixed_join (b:=52818) h10_11 h11_12
private theorem h9_12 : Mixed 52814 52837 := mixed_join (b:=52817) h9_10 h10_12
private theorem h6_12 : Mixed 52807 52837 := mixed_join (b:=52814) h6_9 h9_12
private theorem h0_12 : Mixed 52757 52837 := mixed_join (b:=52807) h0_6 h6_12
private theorem h12_13 : Mixed 52837 52838 := r52837
private theorem h13_14 : Mixed 52838 52859 := g52837
private theorem h14_15 : Mixed 52859 52860 := r52859
private theorem h13_15 : Mixed 52838 52860 := mixed_join (b:=52859) h13_14 h14_15
private theorem h12_15 : Mixed 52837 52860 := mixed_join (b:=52838) h12_13 h13_15
private theorem h15_16 : Mixed 52860 52861 := g52859
private theorem h16_17 : Mixed 52861 52862 := r52861
private theorem h17_18 : Mixed 52862 52879 := g52861
private theorem h16_18 : Mixed 52861 52879 := mixed_join (b:=52862) h16_17 h17_18
private theorem h15_18 : Mixed 52860 52879 := mixed_join (b:=52861) h15_16 h16_18
private theorem h12_18 : Mixed 52837 52879 := mixed_join (b:=52860) h12_15 h15_18
private theorem h18_19 : Mixed 52879 52880 := r52879
private theorem h19_20 : Mixed 52880 52883 := g52879
private theorem h20_21 : Mixed 52883 52884 := r52883
private theorem h19_21 : Mixed 52880 52884 := mixed_join (b:=52883) h19_20 h20_21
private theorem h18_21 : Mixed 52879 52884 := mixed_join (b:=52880) h18_19 h19_21
private theorem h21_22 : Mixed 52884 52889 := g52883
private theorem h22_23 : Mixed 52889 52890 := r52889
private theorem h23_24 : Mixed 52890 52901 := g52889
private theorem h22_24 : Mixed 52889 52901 := mixed_join (b:=52890) h22_23 h23_24
private theorem h21_24 : Mixed 52884 52901 := mixed_join (b:=52889) h21_22 h22_24
private theorem h18_24 : Mixed 52879 52901 := mixed_join (b:=52884) h18_21 h21_24
private theorem h12_24 : Mixed 52837 52901 := mixed_join (b:=52879) h12_18 h18_24
private theorem h0_24 : Mixed 52757 52901 := mixed_join (b:=52837) h0_12 h12_24
private theorem h24_25 : Mixed 52901 52902 := r52901
private theorem h25_26 : Mixed 52902 52903 := g52901
private theorem h26_27 : Mixed 52903 52904 := r52903
private theorem h25_27 : Mixed 52902 52904 := mixed_join (b:=52903) h25_26 h26_27
private theorem h24_27 : Mixed 52901 52904 := mixed_join (b:=52902) h24_25 h25_27
private theorem h27_28 : Mixed 52904 52919 := g52903
private theorem h28_29 : Mixed 52919 52920 := r52919
private theorem h29_30 : Mixed 52920 52937 := g52919
private theorem h28_30 : Mixed 52919 52937 := mixed_join (b:=52920) h28_29 h29_30
private theorem h27_30 : Mixed 52904 52937 := mixed_join (b:=52919) h27_28 h28_30
private theorem h24_30 : Mixed 52901 52937 := mixed_join (b:=52904) h24_27 h27_30
private theorem h30_31 : Mixed 52937 52938 := r52937
private theorem h31_32 : Mixed 52938 52951 := g52937
private theorem h32_33 : Mixed 52951 52952 := r52951
private theorem h31_33 : Mixed 52938 52952 := mixed_join (b:=52951) h31_32 h32_33
private theorem h30_33 : Mixed 52937 52952 := mixed_join (b:=52938) h30_31 h31_33
private theorem h33_34 : Mixed 52952 52957 := g52951
private theorem h34_35 : Mixed 52957 52958 := r52957
private theorem h35_36 : Mixed 52958 52963 := g52957
private theorem h34_36 : Mixed 52957 52963 := mixed_join (b:=52958) h34_35 h35_36
private theorem h33_36 : Mixed 52952 52963 := mixed_join (b:=52957) h33_34 h34_36
private theorem h30_36 : Mixed 52937 52963 := mixed_join (b:=52952) h30_33 h33_36
private theorem h24_36 : Mixed 52901 52963 := mixed_join (b:=52937) h24_30 h30_36
private theorem h36_37 : Mixed 52963 52964 := r52963
private theorem h37_38 : Mixed 52964 52967 := g52963
private theorem h38_39 : Mixed 52967 52968 := r52967
private theorem h37_39 : Mixed 52964 52968 := mixed_join (b:=52967) h37_38 h38_39
private theorem h36_39 : Mixed 52963 52968 := mixed_join (b:=52964) h36_37 h37_39
private theorem h39_40 : Mixed 52968 52973 := g52967
private theorem h40_41 : Mixed 52973 52974 := r52973
private theorem h41_42 : Mixed 52974 52981 := g52973
private theorem h40_42 : Mixed 52973 52981 := mixed_join (b:=52974) h40_41 h41_42
private theorem h39_42 : Mixed 52968 52981 := mixed_join (b:=52973) h39_40 h40_42
private theorem h36_42 : Mixed 52963 52981 := mixed_join (b:=52968) h36_39 h39_42
private theorem h42_43 : Mixed 52981 52982 := r52981
private theorem h43_44 : Mixed 52982 52999 := g52981
private theorem h44_45 : Mixed 52999 53000 := r52999
private theorem h43_45 : Mixed 52982 53000 := mixed_join (b:=52999) h43_44 h44_45
private theorem h42_45 : Mixed 52981 53000 := mixed_join (b:=52982) h42_43 h43_45
private theorem h45_46 : Mixed 53000 53003 := g52999
private theorem h46_47 : Mixed 53003 53004 := r53003
private theorem h47_48 : Mixed 53004 53017 := g53003
private theorem h46_48 : Mixed 53003 53017 := mixed_join (b:=53004) h46_47 h47_48
private theorem h45_48 : Mixed 53000 53017 := mixed_join (b:=53003) h45_46 h46_48
private theorem h42_48 : Mixed 52981 53017 := mixed_join (b:=53000) h42_45 h45_48
private theorem h36_48 : Mixed 52963 53017 := mixed_join (b:=52981) h36_42 h42_48
private theorem h24_48 : Mixed 52901 53017 := mixed_join (b:=52963) h24_36 h36_48
private theorem h0_48 : Mixed 52757 53017 := mixed_join (b:=52901) h0_24 h24_48
private theorem h48_49 : Mixed 53017 53018 := r53017
private theorem h49_50 : Mixed 53018 53047 := g53017
private theorem h50_51 : Mixed 53047 53048 := r53047
private theorem h49_51 : Mixed 53018 53048 := mixed_join (b:=53047) h49_50 h50_51
private theorem h48_51 : Mixed 53017 53048 := mixed_join (b:=53018) h48_49 h49_51
private theorem h51_52 : Mixed 53048 53051 := g53047
private theorem h52_53 : Mixed 53051 53052 := r53051
private theorem h53_54 : Mixed 53052 53069 := g53051
private theorem h52_54 : Mixed 53051 53069 := mixed_join (b:=53052) h52_53 h53_54
private theorem h51_54 : Mixed 53048 53069 := mixed_join (b:=53051) h51_52 h52_54
private theorem h48_54 : Mixed 53017 53069 := mixed_join (b:=53048) h48_51 h51_54
private theorem h54_55 : Mixed 53069 53070 := r53069
private theorem h55_56 : Mixed 53070 53077 := g53069
private theorem h56_57 : Mixed 53077 53078 := r53077
private theorem h55_57 : Mixed 53070 53078 := mixed_join (b:=53077) h55_56 h56_57
private theorem h54_57 : Mixed 53069 53078 := mixed_join (b:=53070) h54_55 h55_57
private theorem h57_58 : Mixed 53078 53087 := g53077
private theorem h58_59 : Mixed 53087 53088 := r53087
private theorem h59_60 : Mixed 53088 53089 := g53087
private theorem h58_60 : Mixed 53087 53089 := mixed_join (b:=53088) h58_59 h59_60
private theorem h57_60 : Mixed 53078 53089 := mixed_join (b:=53087) h57_58 h58_60
private theorem h54_60 : Mixed 53069 53089 := mixed_join (b:=53078) h54_57 h57_60
private theorem h48_60 : Mixed 53017 53089 := mixed_join (b:=53069) h48_54 h54_60
private theorem h60_61 : Mixed 53089 53090 := r53089
private theorem h61_62 : Mixed 53090 53093 := g53089
private theorem h62_63 : Mixed 53093 53094 := r53093
private theorem h61_63 : Mixed 53090 53094 := mixed_join (b:=53093) h61_62 h62_63
private theorem h60_63 : Mixed 53089 53094 := mixed_join (b:=53090) h60_61 h61_63
private theorem h63_64 : Mixed 53094 53101 := g53093
private theorem h64_65 : Mixed 53101 53102 := r53101
private theorem h65_66 : Mixed 53102 53113 := g53101
private theorem h64_66 : Mixed 53101 53113 := mixed_join (b:=53102) h64_65 h65_66
private theorem h63_66 : Mixed 53094 53113 := mixed_join (b:=53101) h63_64 h64_66
private theorem h60_66 : Mixed 53089 53113 := mixed_join (b:=53094) h60_63 h63_66
private theorem h66_67 : Mixed 53113 53114 := r53113
private theorem h67_68 : Mixed 53114 53117 := g53113
private theorem h68_69 : Mixed 53117 53118 := r53117
private theorem h67_69 : Mixed 53114 53118 := mixed_join (b:=53117) h67_68 h68_69
private theorem h66_69 : Mixed 53113 53118 := mixed_join (b:=53114) h66_67 h67_69
private theorem h69_70 : Mixed 53118 53129 := g53117
private theorem h70_71 : Mixed 53129 53130 := r53129
private theorem h71_72 : Mixed 53130 53147 := g53129
private theorem h70_72 : Mixed 53129 53147 := mixed_join (b:=53130) h70_71 h71_72
private theorem h69_72 : Mixed 53118 53147 := mixed_join (b:=53129) h69_70 h70_72
private theorem h66_72 : Mixed 53113 53147 := mixed_join (b:=53118) h66_69 h69_72
private theorem h60_72 : Mixed 53089 53147 := mixed_join (b:=53113) h60_66 h66_72
private theorem h48_72 : Mixed 53017 53147 := mixed_join (b:=53089) h48_60 h60_72
private theorem h72_73 : Mixed 53147 53148 := r53147
private theorem h73_74 : Mixed 53148 53149 := g53147
private theorem h74_75 : Mixed 53149 53150 := r53149
private theorem h73_75 : Mixed 53148 53150 := mixed_join (b:=53149) h73_74 h74_75
private theorem h72_75 : Mixed 53147 53150 := mixed_join (b:=53148) h72_73 h73_75
private theorem h75_76 : Mixed 53150 53161 := g53149
private theorem h76_77 : Mixed 53161 53162 := r53161
private theorem h77_78 : Mixed 53162 53171 := g53161
private theorem h76_78 : Mixed 53161 53171 := mixed_join (b:=53162) h76_77 h77_78
private theorem h75_78 : Mixed 53150 53171 := mixed_join (b:=53161) h75_76 h76_78
private theorem h72_78 : Mixed 53147 53171 := mixed_join (b:=53150) h72_75 h75_78
private theorem h78_79 : Mixed 53171 53172 := r53171
private theorem h79_80 : Mixed 53172 53173 := g53171
private theorem h80_81 : Mixed 53173 53174 := r53173
private theorem h79_81 : Mixed 53172 53174 := mixed_join (b:=53173) h79_80 h80_81
private theorem h78_81 : Mixed 53171 53174 := mixed_join (b:=53172) h78_79 h79_81
private theorem h81_82 : Mixed 53174 53189 := g53173
private theorem h82_83 : Mixed 53189 53190 := r53189
private theorem h83_84 : Mixed 53190 53197 := g53189
private theorem h82_84 : Mixed 53189 53197 := mixed_join (b:=53190) h82_83 h83_84
private theorem h81_84 : Mixed 53174 53197 := mixed_join (b:=53189) h81_82 h82_84
private theorem h78_84 : Mixed 53171 53197 := mixed_join (b:=53174) h78_81 h81_84
private theorem h72_84 : Mixed 53147 53197 := mixed_join (b:=53171) h72_78 h78_84
private theorem h84_85 : Mixed 53197 53198 := r53197
private theorem h85_86 : Mixed 53198 53201 := g53197
private theorem h86_87 : Mixed 53201 53202 := r53201
private theorem h85_87 : Mixed 53198 53202 := mixed_join (b:=53201) h85_86 h86_87
private theorem h84_87 : Mixed 53197 53202 := mixed_join (b:=53198) h84_85 h85_87
private theorem h87_88 : Mixed 53202 53231 := g53201
private theorem h88_89 : Mixed 53231 53232 := r53231
private theorem h89_90 : Mixed 53232 53233 := g53231
private theorem h88_90 : Mixed 53231 53233 := mixed_join (b:=53232) h88_89 h89_90
private theorem h87_90 : Mixed 53202 53233 := mixed_join (b:=53231) h87_88 h88_90
private theorem h84_90 : Mixed 53197 53233 := mixed_join (b:=53202) h84_87 h87_90
private theorem h90_91 : Mixed 53233 53234 := r53233
private theorem h91_92 : Mixed 53234 53239 := g53233
private theorem h92_93 : Mixed 53239 53240 := r53239
private theorem h91_93 : Mixed 53234 53240 := mixed_join (b:=53239) h91_92 h92_93
private theorem h90_93 : Mixed 53233 53240 := mixed_join (b:=53234) h90_91 h91_93
private theorem h93_94 : Mixed 53240 53267 := g53239
private theorem h94_95 : Mixed 53267 53268 := r53267
private theorem h95_96 : Mixed 53268 53269 := g53267
private theorem h94_96 : Mixed 53267 53269 := mixed_join (b:=53268) h94_95 h95_96
private theorem h93_96 : Mixed 53240 53269 := mixed_join (b:=53267) h93_94 h94_96
private theorem h90_96 : Mixed 53233 53269 := mixed_join (b:=53240) h90_93 h93_96
private theorem h84_96 : Mixed 53197 53269 := mixed_join (b:=53233) h84_90 h90_96
private theorem h72_96 : Mixed 53147 53269 := mixed_join (b:=53197) h72_84 h84_96
private theorem h48_96 : Mixed 53017 53269 := mixed_join (b:=53147) h48_72 h72_96
private theorem h0_96 : Mixed 52757 53269 := mixed_join (b:=53017) h0_48 h48_96
public theorem rows : Mixed 52757 53269 := h0_96
end ButheNumeric.Rect.RectGroup114
