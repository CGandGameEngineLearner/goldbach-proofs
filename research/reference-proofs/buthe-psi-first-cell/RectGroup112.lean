module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup112
private theorem s51691x0_1 : Sum (candidate 51691) 1 181 379 := checked (by decide +kernel)
private theorem p51691x0_1 : Sum (page 51691) 0 32 17793 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51691x1_2 : Sum (page 51691) 32 32 (-14325) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51691x0_2 : Sum (page 51691) 0 64 3468 := join (a:=0) (n:=32) (m:=32) (z:=17793) (w:=(-14325)) p51691x0_1 p51691x1_2
private theorem p51691x2_3 : Sum (page 51691) 64 32 (-18235) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51691x3_4 : Sum (page 51691) 96 8 8959 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51691x2_4 : Sum (page 51691) 64 40 (-9276) := join (a:=64) (n:=32) (m:=8) (z:=(-18235)) (w:=8959) p51691x2_3 p51691x3_4
private theorem p51691x0_4 : Sum (page 51691) 0 104 (-5808) := join (a:=0) (n:=64) (m:=40) (z:=3468) (w:=(-9276)) p51691x0_2 p51691x2_4
private theorem r51691 : Mixed 51691 51692 := rect_one (certify (K:=181) (blocks:=104) (s:=379) (t:=(-5808)) (by decide +kernel) s51691x0_1 p51691x0_4 (by decide +kernel))
private theorem g51691 : Mixed 51692 51713 := from_sparse (skip_interval (n:=21) (w:=0x65018080e040e80836084a8081a04018082210028080604) (by decide +kernel))
private theorem s51713x0_1 : Sum (candidate 51713) 1 181 369 := checked (by decide +kernel)
private theorem p51713x0_1 : Sum (page 51713) 0 32 17781 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51713x1_2 : Sum (page 51713) 32 32 (-14321) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51713x0_2 : Sum (page 51713) 0 64 3460 := join (a:=0) (n:=32) (m:=32) (z:=17781) (w:=(-14321)) p51713x0_1 p51713x1_2
private theorem p51713x2_3 : Sum (page 51713) 64 32 (-18234) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51713x3_4 : Sum (page 51713) 96 8 8976 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51713x2_4 : Sum (page 51713) 64 40 (-9258) := join (a:=64) (n:=32) (m:=8) (z:=(-18234)) (w:=8976) p51713x2_3 p51713x3_4
private theorem p51713x0_4 : Sum (page 51713) 0 104 (-5798) := join (a:=0) (n:=64) (m:=40) (z:=3460) (w:=(-9258)) p51713x0_2 p51713x2_4
private theorem r51713 : Mixed 51713 51714 := rect_one (certify (K:=181) (blocks:=104) (s:=369) (t:=(-5798)) (by decide +kernel) s51713x0_1 p51713x0_4 (by decide +kernel))
private theorem g51713 : Mixed 51714 51719 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s51719x0_1 : Sum (candidate 51719) 1 181 364 := checked (by decide +kernel)
private theorem p51719x0_1 : Sum (page 51719) 0 32 17847 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51719x1_2 : Sum (page 51719) 32 32 (-14393) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51719x0_2 : Sum (page 51719) 0 64 3454 := join (a:=0) (n:=32) (m:=32) (z:=17847) (w:=(-14393)) p51719x0_1 p51719x1_2
private theorem p51719x2_3 : Sum (page 51719) 64 32 (-18212) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51719x3_4 : Sum (page 51719) 96 8 8965 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51719x2_4 : Sum (page 51719) 64 40 (-9247) := join (a:=64) (n:=32) (m:=8) (z:=(-18212)) (w:=8965) p51719x2_3 p51719x3_4
private theorem p51719x0_4 : Sum (page 51719) 0 104 (-5793) := join (a:=0) (n:=64) (m:=40) (z:=3454) (w:=(-9247)) p51719x0_2 p51719x2_4
private theorem r51719 : Mixed 51719 51720 := rect_one (certify (K:=181) (blocks:=104) (s:=364) (t:=(-5793)) (by decide +kernel) s51719x0_1 p51719x0_4 (by decide +kernel))
private theorem g51719 : Mixed 51720 51721 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s51721x0_1 : Sum (candidate 51721) 1 181 349 := checked (by decide +kernel)
private theorem p51721x0_1 : Sum (page 51721) 0 32 17837 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51721x1_2 : Sum (page 51721) 32 32 (-14380) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51721x0_2 : Sum (page 51721) 0 64 3457 := join (a:=0) (n:=32) (m:=32) (z:=17837) (w:=(-14380)) p51721x0_1 p51721x1_2
private theorem p51721x2_3 : Sum (page 51721) 64 32 (-18204) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51721x3_4 : Sum (page 51721) 96 8 8969 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51721x2_4 : Sum (page 51721) 64 40 (-9235) := join (a:=64) (n:=32) (m:=8) (z:=(-18204)) (w:=8969) p51721x2_3 p51721x3_4
private theorem p51721x0_4 : Sum (page 51721) 0 104 (-5778) := join (a:=0) (n:=64) (m:=40) (z:=3457) (w:=(-9235)) p51721x0_2 p51721x2_4
private theorem r51721 : Mixed 51721 51722 := rect_one (certify (K:=181) (blocks:=104) (s:=349) (t:=(-5778)) (by decide +kernel) s51721x0_1 p51721x0_4 (by decide +kernel))
private theorem g51721 : Mixed 51722 51749 := from_sparse (skip_interval (n:=27) (w:=0x100602028807602048103e02038200602058116602018401a020c8101202) (by decide +kernel))
private theorem s51749x0_1 : Sum (candidate 51749) 1 181 413 := checked (by decide +kernel)
private theorem p51749x0_1 : Sum (page 51749) 0 32 17788 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51749x1_2 : Sum (page 51749) 32 32 (-14357) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51749x0_2 : Sum (page 51749) 0 64 3431 := join (a:=0) (n:=32) (m:=32) (z:=17788) (w:=(-14357)) p51749x0_1 p51749x1_2
private theorem p51749x2_3 : Sum (page 51749) 64 32 (-18251) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51749x3_4 : Sum (page 51749) 96 8 8978 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51749x2_4 : Sum (page 51749) 64 40 (-9273) := join (a:=64) (n:=32) (m:=8) (z:=(-18251)) (w:=8978) p51749x2_3 p51749x3_4
private theorem p51749x0_4 : Sum (page 51749) 0 104 (-5842) := join (a:=0) (n:=64) (m:=40) (z:=3431) (w:=(-9273)) p51749x0_2 p51749x2_4
private theorem r51749 : Mixed 51749 51750 := rect_one (certify (K:=181) (blocks:=104) (s:=413) (t:=(-5842)) (by decide +kernel) s51749x0_1 p51749x0_4 (by decide +kernel))
private theorem g51749 : Mixed 51750 51767 := from_sparse (skip_interval (n:=17) (w:=0x2018104a025f8408e02248100a02018200e02) (by decide +kernel))
private theorem s51767x0_1 : Sum (candidate 51767) 1 181 444 := checked (by decide +kernel)
private theorem p51767x0_1 : Sum (page 51767) 0 32 17800 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51767x1_2 : Sum (page 51767) 32 32 (-14323) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51767x0_2 : Sum (page 51767) 0 64 3477 := join (a:=0) (n:=32) (m:=32) (z:=17800) (w:=(-14323)) p51767x0_1 p51767x1_2
private theorem p51767x2_3 : Sum (page 51767) 64 32 (-18306) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51767x3_4 : Sum (page 51767) 96 8 8956 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51767x2_4 : Sum (page 51767) 64 40 (-9350) := join (a:=64) (n:=32) (m:=8) (z:=(-18306)) (w:=8956) p51767x2_3 p51767x3_4
private theorem p51767x0_4 : Sum (page 51767) 0 104 (-5873) := join (a:=0) (n:=64) (m:=40) (z:=3477) (w:=(-9350)) p51767x0_2 p51767x2_4
private theorem r51767 : Mixed 51767 51768 := rect_one (certify (K:=181) (blocks:=104) (s:=444) (t:=(-5873)) (by decide +kernel) s51767x0_1 p51767x0_4 (by decide +kernel))
private theorem g51767 : Mixed 51768 51769 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s51769x0_1 : Sum (candidate 51769) 1 181 430 := checked (by decide +kernel)
private theorem p51769x0_1 : Sum (page 51769) 0 32 17828 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51769x1_2 : Sum (page 51769) 32 32 (-14340) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51769x0_2 : Sum (page 51769) 0 64 3488 := join (a:=0) (n:=32) (m:=32) (z:=17828) (w:=(-14340)) p51769x0_1 p51769x1_2
private theorem p51769x2_3 : Sum (page 51769) 64 32 (-18292) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51769x3_4 : Sum (page 51769) 96 8 8945 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51769x2_4 : Sum (page 51769) 64 40 (-9347) := join (a:=64) (n:=32) (m:=8) (z:=(-18292)) (w:=8945) p51769x2_3 p51769x3_4
private theorem p51769x0_4 : Sum (page 51769) 0 104 (-5859) := join (a:=0) (n:=64) (m:=40) (z:=3488) (w:=(-9347)) p51769x0_2 p51769x2_4
private theorem r51769 : Mixed 51769 51770 := rect_one (certify (K:=181) (blocks:=104) (s:=430) (t:=(-5859)) (by decide +kernel) s51769x0_1 p51769x0_4 (by decide +kernel))
private theorem g51769 : Mixed 51770 51787 := from_sparse (skip_interval (n:=17) (w:=0x20282006021a8100e020490032020b8100602) (by decide +kernel))
private theorem s51787x0_1 : Sum (candidate 51787) 1 183 418 := checked (by decide +kernel)
private theorem p51787x0_1 : Sum (page 51787) 0 32 17750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51787x1_2 : Sum (page 51787) 32 32 (-14301) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51787x0_2 : Sum (page 51787) 0 64 3449 := join (a:=0) (n:=32) (m:=32) (z:=17750) (w:=(-14301)) p51787x0_1 p51787x1_2
private theorem p51787x2_3 : Sum (page 51787) 64 32 (-18295) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51787x3_4 : Sum (page 51787) 96 7 10586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51787x2_4 : Sum (page 51787) 64 39 (-7709) := join (a:=64) (n:=32) (m:=7) (z:=(-18295)) (w:=10586) p51787x2_3 p51787x3_4
private theorem p51787x0_4 : Sum (page 51787) 0 103 (-4260) := join (a:=0) (n:=64) (m:=39) (z:=3449) (w:=(-7709)) p51787x0_2 p51787x2_4
private theorem r51787 : Mixed 51787 51788 := rect_one (certify (K:=183) (blocks:=103) (s:=418) (t:=(-4260)) (by decide +kernel) s51787x0_1 p51787x0_4 (by decide +kernel))
private theorem g51787 : Mixed 51788 51797 := from_sparse (skip_interval (n:=9) (w:=0x4048092e10218080604) (by decide +kernel))
private theorem s51797x0_1 : Sum (candidate 51797) 1 183 419 := checked (by decide +kernel)
private theorem p51797x0_1 : Sum (page 51797) 0 32 17827 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51797x1_2 : Sum (page 51797) 32 32 (-14321) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51797x0_2 : Sum (page 51797) 0 64 3506 := join (a:=0) (n:=32) (m:=32) (z:=17827) (w:=(-14321)) p51797x0_1 p51797x1_2
private theorem p51797x2_3 : Sum (page 51797) 64 32 (-18351) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51797x3_4 : Sum (page 51797) 96 7 10584 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51797x2_4 : Sum (page 51797) 64 39 (-7767) := join (a:=64) (n:=32) (m:=7) (z:=(-18351)) (w:=10584) p51797x2_3 p51797x3_4
private theorem p51797x0_4 : Sum (page 51797) 0 103 (-4261) := join (a:=0) (n:=64) (m:=39) (z:=3506) (w:=(-7767)) p51797x0_2 p51797x2_4
private theorem r51797 : Mixed 51797 51798 := rect_one (certify (K:=183) (blocks:=103) (s:=419) (t:=(-4261)) (by decide +kernel) s51797x0_1 p51797x0_4 (by decide +kernel))
private theorem g51797 : Mixed 51798 51803 := from_sparse (skip_interval (n:=5) (w:=0x2018201602) (by decide +kernel))
private theorem s51803x0_1 : Sum (candidate 51803) 1 183 450 := checked (by decide +kernel)
private theorem p51803x0_1 : Sum (page 51803) 0 32 17777 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51803x1_2 : Sum (page 51803) 32 32 (-14308) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51803x0_2 : Sum (page 51803) 0 64 3469 := join (a:=0) (n:=32) (m:=32) (z:=17777) (w:=(-14308)) p51803x0_1 p51803x1_2
private theorem p51803x2_3 : Sum (page 51803) 64 32 (-18348) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51803x3_4 : Sum (page 51803) 96 7 10587 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51803x2_4 : Sum (page 51803) 64 39 (-7761) := join (a:=64) (n:=32) (m:=7) (z:=(-18348)) (w:=10587) p51803x2_3 p51803x3_4
private theorem p51803x0_4 : Sum (page 51803) 0 103 (-4292) := join (a:=0) (n:=64) (m:=39) (z:=3469) (w:=(-7761)) p51803x0_2 p51803x2_4
private theorem r51803 : Mixed 51803 51804 := rect_one (certify (K:=183) (blocks:=103) (s:=450) (t:=(-4292)) (by decide +kernel) s51803x0_1 p51803x0_4 (by decide +kernel))
private theorem g51803 : Mixed 51804 51817 := from_sparse (skip_interval (n:=13) (w:=0x802808360462808ce20018080a04) (by decide +kernel))
private theorem s51817x0_1 : Sum (candidate 51817) 1 182 523 := checked (by decide +kernel)
private theorem p51817x0_1 : Sum (page 51817) 0 32 17742 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51817x1_2 : Sum (page 51817) 32 32 (-14341) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51817x0_2 : Sum (page 51817) 0 64 3401 := join (a:=0) (n:=32) (m:=32) (z:=17742) (w:=(-14341)) p51817x0_1 p51817x1_2
private theorem p51817x2_3 : Sum (page 51817) 64 32 (-18327) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51817x3_4 : Sum (page 51817) 96 7 10582 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51817x2_4 : Sum (page 51817) 64 39 (-7745) := join (a:=64) (n:=32) (m:=7) (z:=(-18327)) (w:=10582) p51817x2_3 p51817x3_4
private theorem p51817x0_4 : Sum (page 51817) 0 103 (-4344) := join (a:=0) (n:=64) (m:=39) (z:=3401) (w:=(-7745)) p51817x0_2 p51817x2_4
private theorem r51817 : Mixed 51817 51818 := rect_one (certify (K:=182) (blocks:=103) (s:=523) (t:=(-4344)) (by decide +kernel) s51817x0_1 p51817x0_4 (by decide +kernel))
private theorem g51817 : Mixed 51818 51827 := from_sparse (skip_interval (n:=9) (w:=0x2018403a02038100602) (by decide +kernel))
private theorem s51827x0_1 : Sum (candidate 51827) 1 182 479 := checked (by decide +kernel)
private theorem p51827x0_1 : Sum (page 51827) 0 32 17757 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51827x1_2 : Sum (page 51827) 32 32 (-14310) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51827x0_2 : Sum (page 51827) 0 64 3447 := join (a:=0) (n:=32) (m:=32) (z:=17757) (w:=(-14310)) p51827x0_1 p51827x1_2
private theorem p51827x2_3 : Sum (page 51827) 64 32 (-18318) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51827x3_4 : Sum (page 51827) 96 7 10571 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51827x2_4 : Sum (page 51827) 64 39 (-7747) := join (a:=64) (n:=32) (m:=7) (z:=(-18318)) (w:=10571) p51827x2_3 p51827x3_4
private theorem p51827x0_4 : Sum (page 51827) 0 103 (-4300) := join (a:=0) (n:=64) (m:=39) (z:=3447) (w:=(-7747)) p51827x0_2 p51827x2_4
private theorem r51827 : Mixed 51827 51828 := rect_one (certify (K:=182) (blocks:=103) (s:=479) (t:=(-4300)) (by decide +kernel) s51827x0_1 p51827x0_4 (by decide +kernel))
private theorem g51827 : Mixed 51828 51829 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s51829x0_1 : Sum (candidate 51829) 1 182 494 := checked (by decide +kernel)
private theorem p51829x0_1 : Sum (page 51829) 0 32 17766 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51829x1_2 : Sum (page 51829) 32 32 (-14320) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51829x0_2 : Sum (page 51829) 0 64 3446 := join (a:=0) (n:=32) (m:=32) (z:=17766) (w:=(-14320)) p51829x0_1 p51829x1_2
private theorem p51829x2_3 : Sum (page 51829) 64 32 (-18325) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51829x3_4 : Sum (page 51829) 96 7 10564 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51829x2_4 : Sum (page 51829) 64 39 (-7761) := join (a:=64) (n:=32) (m:=7) (z:=(-18325)) (w:=10564) p51829x2_3 p51829x3_4
private theorem p51829x0_4 : Sum (page 51829) 0 103 (-4315) := join (a:=0) (n:=64) (m:=39) (z:=3446) (w:=(-7761)) p51829x0_2 p51829x2_4
private theorem r51829 : Mixed 51829 51830 := rect_one (certify (K:=182) (blocks:=103) (s:=494) (t:=(-4315)) (by decide +kernel) s51829x0_1 p51829x0_4 (by decide +kernel))
private theorem g51829 : Mixed 51830 51839 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02088201202) (by decide +kernel))
private theorem s51839x0_1 : Sum (candidate 51839) 1 182 485 := checked (by decide +kernel)
private theorem p51839x0_1 : Sum (page 51839) 0 32 17756 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51839x1_2 : Sum (page 51839) 32 32 (-14297) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51839x0_2 : Sum (page 51839) 0 64 3459 := join (a:=0) (n:=32) (m:=32) (z:=17756) (w:=(-14297)) p51839x0_1 p51839x1_2
private theorem p51839x2_3 : Sum (page 51839) 64 32 (-18348) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51839x3_4 : Sum (page 51839) 96 7 10583 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51839x2_4 : Sum (page 51839) 64 39 (-7765) := join (a:=64) (n:=32) (m:=7) (z:=(-18348)) (w:=10583) p51839x2_3 p51839x3_4
private theorem p51839x0_4 : Sum (page 51839) 0 103 (-4306) := join (a:=0) (n:=64) (m:=39) (z:=3459) (w:=(-7765)) p51839x0_2 p51839x2_4
private theorem r51839 : Mixed 51839 51840 := rect_one (certify (K:=182) (blocks:=103) (s:=485) (t:=(-4306)) (by decide +kernel) s51839x0_1 p51839x0_4 (by decide +kernel))
private theorem g51839 : Mixed 51840 51853 := from_sparse (skip_interval (n:=13) (w:=0x4098081208458080a04018085e80) (by decide +kernel))
private theorem s51853x0_1 : Sum (candidate 51853) 1 182 499 := checked (by decide +kernel)
private theorem p51853x0_1 : Sum (page 51853) 0 32 17757 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51853x1_2 : Sum (page 51853) 32 32 (-14367) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51853x0_2 : Sum (page 51853) 0 64 3390 := join (a:=0) (n:=32) (m:=32) (z:=17757) (w:=(-14367)) p51853x0_1 p51853x1_2
private theorem p51853x2_3 : Sum (page 51853) 64 32 (-18308) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51853x3_4 : Sum (page 51853) 96 7 10598 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51853x2_4 : Sum (page 51853) 64 39 (-7710) := join (a:=64) (n:=32) (m:=7) (z:=(-18308)) (w:=10598) p51853x2_3 p51853x3_4
private theorem p51853x0_4 : Sum (page 51853) 0 103 (-4320) := join (a:=0) (n:=64) (m:=39) (z:=3390) (w:=(-7710)) p51853x0_2 p51853x2_4
private theorem r51853 : Mixed 51853 51854 := rect_one (certify (K:=182) (blocks:=103) (s:=499) (t:=(-4320)) (by decide +kernel) s51853x0_1 p51853x0_4 (by decide +kernel))
private theorem g51853 : Mixed 51854 51859 := from_sparse (skip_interval (n:=5) (w:=0x2068400602) (by decide +kernel))
private theorem s51859x0_1 : Sum (candidate 51859) 1 182 483 := checked (by decide +kernel)
private theorem p51859x0_1 : Sum (page 51859) 0 32 17756 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51859x1_2 : Sum (page 51859) 32 32 (-14353) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51859x0_2 : Sum (page 51859) 0 64 3403 := join (a:=0) (n:=32) (m:=32) (z:=17756) (w:=(-14353)) p51859x0_1 p51859x1_2
private theorem p51859x2_3 : Sum (page 51859) 64 32 (-18309) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51859x3_4 : Sum (page 51859) 96 7 10602 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51859x2_4 : Sum (page 51859) 64 39 (-7707) := join (a:=64) (n:=32) (m:=7) (z:=(-18309)) (w:=10602) p51859x2_3 p51859x3_4
private theorem p51859x0_4 : Sum (page 51859) 0 103 (-4304) := join (a:=0) (n:=64) (m:=39) (z:=3403) (w:=(-7707)) p51859x0_2 p51859x2_4
private theorem r51859 : Mixed 51859 51860 := rect_one (certify (K:=182) (blocks:=103) (s:=483) (t:=(-4304)) (by decide +kernel) s51859x0_1 p51859x0_4 (by decide +kernel))
private theorem g51859 : Mixed 51860 51869 := from_sparse (skip_interval (n:=9) (w:=0x40d8080a08038080604) (by decide +kernel))
private theorem s51869x0_1 : Sum (candidate 51869) 1 182 358 := checked (by decide +kernel)
private theorem p51869x0_1 : Sum (page 51869) 0 32 17735 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51869x1_2 : Sum (page 51869) 32 32 (-14293) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51869x0_2 : Sum (page 51869) 0 64 3442 := join (a:=0) (n:=32) (m:=32) (z:=17735) (w:=(-14293)) p51869x0_1 p51869x1_2
private theorem p51869x2_3 : Sum (page 51869) 64 32 (-18234) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51869x3_4 : Sum (page 51869) 96 7 10613 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51869x2_4 : Sum (page 51869) 64 39 (-7621) := join (a:=64) (n:=32) (m:=7) (z:=(-18234)) (w:=10613) p51869x2_3 p51869x3_4
private theorem p51869x0_4 : Sum (page 51869) 0 103 (-4179) := join (a:=0) (n:=64) (m:=39) (z:=3442) (w:=(-7621)) p51869x0_2 p51869x2_4
private theorem r51869 : Mixed 51869 51870 := rect_one (certify (K:=182) (blocks:=103) (s:=358) (t:=(-4179)) (by decide +kernel) s51869x0_1 p51869x0_4 (by decide +kernel))
private theorem g51869 : Mixed 51870 51871 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s51871x0_1 : Sum (candidate 51871) 1 182 376 := checked (by decide +kernel)
private theorem p51871x0_1 : Sum (page 51871) 0 32 17720 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51871x1_2 : Sum (page 51871) 32 32 (-14313) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51871x0_2 : Sum (page 51871) 0 64 3407 := join (a:=0) (n:=32) (m:=32) (z:=17720) (w:=(-14313)) p51871x0_1 p51871x1_2
private theorem p51871x2_3 : Sum (page 51871) 64 32 (-18216) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51871x3_4 : Sum (page 51871) 96 7 10612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51871x2_4 : Sum (page 51871) 64 39 (-7604) := join (a:=64) (n:=32) (m:=7) (z:=(-18216)) (w:=10612) p51871x2_3 p51871x3_4
private theorem p51871x0_4 : Sum (page 51871) 0 103 (-4197) := join (a:=0) (n:=64) (m:=39) (z:=3407) (w:=(-7604)) p51871x0_2 p51871x2_4
private theorem r51871 : Mixed 51871 51872 := rect_one (certify (K:=182) (blocks:=103) (s:=376) (t:=(-4197)) (by decide +kernel) s51871x0_1 p51871x0_4 (by decide +kernel))
private theorem g51871 : Mixed 51872 51893 := from_sparse (skip_interval (n:=21) (w:=0x4018082610058081204548083a08018080e04298080620) (by decide +kernel))
private theorem s51893x0_1 : Sum (candidate 51893) 1 182 384 := checked (by decide +kernel)
private theorem p51893x0_1 : Sum (page 51893) 0 32 17731 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51893x1_2 : Sum (page 51893) 32 32 (-14318) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51893x0_2 : Sum (page 51893) 0 64 3413 := join (a:=0) (n:=32) (m:=32) (z:=17731) (w:=(-14318)) p51893x0_1 p51893x1_2
private theorem p51893x2_3 : Sum (page 51893) 64 32 (-18228) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51893x3_4 : Sum (page 51893) 96 7 10610 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51893x2_4 : Sum (page 51893) 64 39 (-7618) := join (a:=64) (n:=32) (m:=7) (z:=(-18228)) (w:=10610) p51893x2_3 p51893x3_4
private theorem p51893x0_4 : Sum (page 51893) 0 103 (-4205) := join (a:=0) (n:=64) (m:=39) (z:=3413) (w:=(-7618)) p51893x0_2 p51893x2_4
private theorem r51893 : Mixed 51893 51894 := rect_one (certify (K:=182) (blocks:=103) (s:=384) (t:=(-4205)) (by decide +kernel) s51893x0_1 p51893x0_4 (by decide +kernel))
private theorem g51893 : Mixed 51894 51899 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s51899x0_1 : Sum (candidate 51899) 1 182 349 := checked (by decide +kernel)
private theorem p51899x0_1 : Sum (page 51899) 0 32 17742 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51899x1_2 : Sum (page 51899) 32 32 (-14291) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51899x0_2 : Sum (page 51899) 0 64 3451 := join (a:=0) (n:=32) (m:=32) (z:=17742) (w:=(-14291)) p51899x0_1 p51899x1_2
private theorem p51899x2_3 : Sum (page 51899) 64 32 (-18221) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51899x3_4 : Sum (page 51899) 96 7 10600 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51899x2_4 : Sum (page 51899) 64 39 (-7621) := join (a:=64) (n:=32) (m:=7) (z:=(-18221)) (w:=10600) p51899x2_3 p51899x3_4
private theorem p51899x0_4 : Sum (page 51899) 0 103 (-4170) := join (a:=0) (n:=64) (m:=39) (z:=3451) (w:=(-7621)) p51899x0_2 p51899x2_4
private theorem r51899 : Mixed 51899 51900 := rect_one (certify (K:=182) (blocks:=103) (s:=349) (t:=(-4170)) (by decide +kernel) s51899x0_1 p51899x0_4 (by decide +kernel))
private theorem g51899 : Mixed 51900 51907 := from_sparse (skip_interval (n:=7) (w:=0x80a40048082204) (by decide +kernel))
private theorem s51907x0_1 : Sum (candidate 51907) 1 182 257 := checked (by decide +kernel)
private theorem p51907x0_1 : Sum (page 51907) 0 32 17767 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51907x1_2 : Sum (page 51907) 32 32 (-14253) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51907x0_2 : Sum (page 51907) 0 64 3514 := join (a:=0) (n:=32) (m:=32) (z:=17767) (w:=(-14253)) p51907x0_1 p51907x1_2
private theorem p51907x2_3 : Sum (page 51907) 64 32 (-18184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51907x3_4 : Sum (page 51907) 96 7 10592 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51907x2_4 : Sum (page 51907) 64 39 (-7592) := join (a:=64) (n:=32) (m:=7) (z:=(-18184)) (w:=10592) p51907x2_3 p51907x3_4
private theorem p51907x0_4 : Sum (page 51907) 0 103 (-4078) := join (a:=0) (n:=64) (m:=39) (z:=3514) (w:=(-7592)) p51907x0_2 p51907x2_4
private theorem r51907 : Mixed 51907 51908 := rect_one (certify (K:=182) (blocks:=103) (s:=257) (t:=(-4078)) (by decide +kernel) s51907x0_1 p51907x0_4 (by decide +kernel))
private theorem g51907 : Mixed 51908 51913 := from_sparse (skip_interval (n:=5) (w:=0x80b8080604) (by decide +kernel))
private theorem s51913x0_1 : Sum (candidate 51913) 1 182 302 := checked (by decide +kernel)
private theorem p51913x0_1 : Sum (page 51913) 0 32 17750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51913x1_2 : Sum (page 51913) 32 32 (-14278) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51913x0_2 : Sum (page 51913) 0 64 3472 := join (a:=0) (n:=32) (m:=32) (z:=17750) (w:=(-14278)) p51913x0_1 p51913x1_2
private theorem p51913x2_3 : Sum (page 51913) 64 32 (-18187) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51913x3_4 : Sum (page 51913) 96 7 10592 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51913x2_4 : Sum (page 51913) 64 39 (-7595) := join (a:=64) (n:=32) (m:=7) (z:=(-18187)) (w:=10592) p51913x2_3 p51913x3_4
private theorem p51913x0_4 : Sum (page 51913) 0 103 (-4123) := join (a:=0) (n:=64) (m:=39) (z:=3472) (w:=(-7595)) p51913x0_2 p51913x2_4
private theorem r51913 : Mixed 51913 51914 := rect_one (certify (K:=182) (blocks:=103) (s:=302) (t:=(-4123)) (by decide +kernel) s51913x0_1 p51913x0_4 (by decide +kernel))
private theorem g51913 : Mixed 51914 51929 := from_sparse (skip_interval (n:=15) (w:=0x2006020c8111202288400e02608100602) (by decide +kernel))
private theorem s51929x0_1 : Sum (candidate 51929) 1 182 324 := checked (by decide +kernel)
private theorem p51929x0_1 : Sum (page 51929) 0 32 17713 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51929x1_2 : Sum (page 51929) 32 32 (-14271) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51929x0_2 : Sum (page 51929) 0 64 3442 := join (a:=0) (n:=32) (m:=32) (z:=17713) (w:=(-14271)) p51929x0_1 p51929x1_2
private theorem p51929x2_3 : Sum (page 51929) 64 32 (-18176) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51929x3_4 : Sum (page 51929) 96 7 10589 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51929x2_4 : Sum (page 51929) 64 39 (-7587) := join (a:=64) (n:=32) (m:=7) (z:=(-18176)) (w:=10589) p51929x2_3 p51929x3_4
private theorem p51929x0_4 : Sum (page 51929) 0 103 (-4145) := join (a:=0) (n:=64) (m:=39) (z:=3442) (w:=(-7587)) p51929x0_2 p51929x2_4
private theorem r51929 : Mixed 51929 51930 := rect_one (certify (K:=182) (blocks:=103) (s:=324) (t:=(-4145)) (by decide +kernel) s51929x0_1 p51929x0_4 (by decide +kernel))
private theorem g51929 : Mixed 51930 51941 := from_sparse (skip_interval (n:=11) (w:=0x101202538800a02018101602) (by decide +kernel))
private theorem s51941x0_1 : Sum (candidate 51941) 1 182 325 := checked (by decide +kernel)
private theorem p51941x0_1 : Sum (page 51941) 0 32 17711 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51941x1_2 : Sum (page 51941) 32 32 (-14280) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51941x0_2 : Sum (page 51941) 0 64 3431 := join (a:=0) (n:=32) (m:=32) (z:=17711) (w:=(-14280)) p51941x0_1 p51941x1_2
private theorem p51941x2_3 : Sum (page 51941) 64 32 (-18166) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51941x3_4 : Sum (page 51941) 96 7 10589 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51941x2_4 : Sum (page 51941) 64 39 (-7577) := join (a:=64) (n:=32) (m:=7) (z:=(-18166)) (w:=10589) p51941x2_3 p51941x3_4
private theorem p51941x0_4 : Sum (page 51941) 0 103 (-4146) := join (a:=0) (n:=64) (m:=39) (z:=3431) (w:=(-7577)) p51941x0_2 p51941x2_4
private theorem r51941 : Mixed 51941 51942 := rect_one (certify (K:=182) (blocks:=103) (s:=325) (t:=(-4146)) (by decide +kernel) s51941x0_1 p51941x0_4 (by decide +kernel))
private theorem g51941 : Mixed 51942 51949 := from_sparse (skip_interval (n:=7) (w:=0x100e0201820fe02) (by decide +kernel))
private theorem s51949x0_1 : Sum (candidate 51949) 1 182 293 := checked (by decide +kernel)
private theorem p51949x0_1 : Sum (page 51949) 0 32 17707 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51949x1_2 : Sum (page 51949) 32 32 (-14254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51949x0_2 : Sum (page 51949) 0 64 3453 := join (a:=0) (n:=32) (m:=32) (z:=17707) (w:=(-14254)) p51949x0_1 p51949x1_2
private theorem p51949x2_3 : Sum (page 51949) 64 32 (-18152) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51949x3_4 : Sum (page 51949) 96 7 10585 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51949x2_4 : Sum (page 51949) 64 39 (-7567) := join (a:=64) (n:=32) (m:=7) (z:=(-18152)) (w:=10585) p51949x2_3 p51949x3_4
private theorem p51949x0_4 : Sum (page 51949) 0 103 (-4114) := join (a:=0) (n:=64) (m:=39) (z:=3453) (w:=(-7567)) p51949x0_2 p51949x2_4
private theorem r51949 : Mixed 51949 51950 := rect_one (certify (K:=182) (blocks:=103) (s:=293) (t:=(-4114)) (by decide +kernel) s51949x0_1 p51949x0_4 (by decide +kernel))
private theorem g51949 : Mixed 51950 51971 := from_sparse (skip_interval (n:=21) (w:=0x201b2d3a0202810060203821be02048100a02058400602) (by decide +kernel))
private theorem s51971x0_1 : Sum (candidate 51971) 1 182 291 := checked (by decide +kernel)
private theorem p51971x0_1 : Sum (page 51971) 0 32 17713 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51971x1_2 : Sum (page 51971) 32 32 (-14233) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51971x0_2 : Sum (page 51971) 0 64 3480 := join (a:=0) (n:=32) (m:=32) (z:=17713) (w:=(-14233)) p51971x0_1 p51971x1_2
private theorem p51971x2_3 : Sum (page 51971) 64 32 (-18156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51971x3_4 : Sum (page 51971) 96 7 10564 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51971x2_4 : Sum (page 51971) 64 39 (-7592) := join (a:=64) (n:=32) (m:=7) (z:=(-18156)) (w:=10564) p51971x2_3 p51971x3_4
private theorem p51971x0_4 : Sum (page 51971) 0 103 (-4112) := join (a:=0) (n:=64) (m:=39) (z:=3480) (w:=(-7592)) p51971x0_2 p51971x2_4
private theorem r51971 : Mixed 51971 51972 := rect_one (certify (K:=182) (blocks:=103) (s:=291) (t:=(-4112)) (by decide +kernel) s51971x0_1 p51971x0_4 (by decide +kernel))
private theorem g51971 : Mixed 51972 51973 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s51973x0_1 : Sum (candidate 51973) 1 182 302 := checked (by decide +kernel)
private theorem p51973x0_1 : Sum (page 51973) 0 32 17695 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51973x1_2 : Sum (page 51973) 32 32 (-14248) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51973x0_2 : Sum (page 51973) 0 64 3447 := join (a:=0) (n:=32) (m:=32) (z:=17695) (w:=(-14248)) p51973x0_1 p51973x1_2
private theorem p51973x2_3 : Sum (page 51973) 64 32 (-18143) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51973x3_4 : Sum (page 51973) 96 7 10573 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51973x2_4 : Sum (page 51973) 64 39 (-7570) := join (a:=64) (n:=32) (m:=7) (z:=(-18143)) (w:=10573) p51973x2_3 p51973x3_4
private theorem p51973x0_4 : Sum (page 51973) 0 103 (-4123) := join (a:=0) (n:=64) (m:=39) (z:=3447) (w:=(-7570)) p51973x0_2 p51973x2_4
private theorem r51973 : Mixed 51973 51974 := rect_one (certify (K:=182) (blocks:=103) (s:=302) (t:=(-4123)) (by decide +kernel) s51973x0_1 p51973x0_4 (by decide +kernel))
private theorem g51973 : Mixed 51974 51977 := from_sparse (skip_interval (n:=3) (w:=0x203602) (by decide +kernel))
private theorem s51977x0_1 : Sum (candidate 51977) 1 182 286 := checked (by decide +kernel)
private theorem p51977x0_1 : Sum (page 51977) 0 32 17718 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51977x1_2 : Sum (page 51977) 32 32 (-14257) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51977x0_2 : Sum (page 51977) 0 64 3461 := join (a:=0) (n:=32) (m:=32) (z:=17718) (w:=(-14257)) p51977x0_1 p51977x1_2
private theorem p51977x2_3 : Sum (page 51977) 64 32 (-18133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51977x3_4 : Sum (page 51977) 96 7 10565 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51977x2_4 : Sum (page 51977) 64 39 (-7568) := join (a:=64) (n:=32) (m:=7) (z:=(-18133)) (w:=10565) p51977x2_3 p51977x3_4
private theorem p51977x0_4 : Sum (page 51977) 0 103 (-4107) := join (a:=0) (n:=64) (m:=39) (z:=3461) (w:=(-7568)) p51977x0_2 p51977x2_4
private theorem r51977 : Mixed 51977 51978 := rect_one (certify (K:=182) (blocks:=103) (s:=286) (t:=(-4107)) (by decide +kernel) s51977x0_1 p51977x0_4 (by decide +kernel))
private theorem g51977 : Mixed 51978 51991 := from_sparse (skip_interval (n:=13) (w:=0x218810060202841c602018107602) (by decide +kernel))
private theorem s51991x0_1 : Sum (candidate 51991) 1 182 353 := checked (by decide +kernel)
private theorem p51991x0_1 : Sum (page 51991) 0 32 17712 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51991x1_2 : Sum (page 51991) 32 32 (-14321) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51991x0_2 : Sum (page 51991) 0 64 3391 := join (a:=0) (n:=32) (m:=32) (z:=17712) (w:=(-14321)) p51991x0_1 p51991x1_2
private theorem p51991x2_3 : Sum (page 51991) 64 32 (-18128) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51991x3_4 : Sum (page 51991) 96 7 10563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51991x2_4 : Sum (page 51991) 64 39 (-7565) := join (a:=64) (n:=32) (m:=7) (z:=(-18128)) (w:=10563) p51991x2_3 p51991x3_4
private theorem p51991x0_4 : Sum (page 51991) 0 103 (-4174) := join (a:=0) (n:=64) (m:=39) (z:=3391) (w:=(-7565)) p51991x0_2 p51991x2_4
private theorem r51991 : Mixed 51991 51992 := rect_one (certify (K:=182) (blocks:=103) (s:=353) (t:=(-4174)) (by decide +kernel) s51991x0_1 p51991x0_4 (by decide +kernel))
private theorem g51991 : Mixed 51992 52009 := from_sparse (skip_interval (n:=17) (w:=0x8418080604038092a20018081604028081208) (by decide +kernel))
private theorem s52009x0_1 : Sum (candidate 52009) 1 182 430 := checked (by decide +kernel)
private theorem p52009x0_1 : Sum (page 52009) 0 32 17707 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52009x1_2 : Sum (page 52009) 32 32 (-14342) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52009x0_2 : Sum (page 52009) 0 64 3365 := join (a:=0) (n:=32) (m:=32) (z:=17707) (w:=(-14342)) p52009x0_1 p52009x1_2
private theorem p52009x2_3 : Sum (page 52009) 64 32 (-18168) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52009x3_4 : Sum (page 52009) 96 7 10552 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52009x2_4 : Sum (page 52009) 64 39 (-7616) := join (a:=64) (n:=32) (m:=7) (z:=(-18168)) (w:=10552) p52009x2_3 p52009x3_4
private theorem p52009x0_4 : Sum (page 52009) 0 103 (-4251) := join (a:=0) (n:=64) (m:=39) (z:=3365) (w:=(-7616)) p52009x0_2 p52009x2_4
private theorem r52009 : Mixed 52009 52010 := rect_one (certify (K:=182) (blocks:=103) (s:=430) (t:=(-4251)) (by decide +kernel) s52009x0_1 p52009x0_4 (by decide +kernel))
private theorem g52009 : Mixed 52010 52021 := from_sparse (skip_interval (n:=11) (w:=0x101602018400a02068101202) (by decide +kernel))
private theorem s52021x0_1 : Sum (candidate 52021) 1 182 450 := checked (by decide +kernel)
private theorem p52021x0_1 : Sum (page 52021) 0 32 17688 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52021x1_2 : Sum (page 52021) 32 32 (-14279) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52021x0_2 : Sum (page 52021) 0 64 3409 := join (a:=0) (n:=32) (m:=32) (z:=17688) (w:=(-14279)) p52021x0_1 p52021x1_2
private theorem p52021x2_3 : Sum (page 52021) 64 32 (-18227) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52021x3_4 : Sum (page 52021) 96 7 10547 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52021x2_4 : Sum (page 52021) 64 39 (-7680) := join (a:=64) (n:=32) (m:=7) (z:=(-18227)) (w:=10547) p52021x2_3 p52021x3_4
private theorem p52021x0_4 : Sum (page 52021) 0 103 (-4271) := join (a:=0) (n:=64) (m:=39) (z:=3409) (w:=(-7680)) p52021x0_2 p52021x2_4
private theorem r52021 : Mixed 52021 52022 := rect_one (certify (K:=182) (blocks:=103) (s:=450) (t:=(-4271)) (by decide +kernel) s52021x0_1 p52021x0_4 (by decide +kernel))
private theorem g52021 : Mixed 52022 52027 := from_sparse (skip_interval (n:=5) (w:=0x20c8200602) (by decide +kernel))
private theorem s52027x0_1 : Sum (candidate 52027) 1 182 418 := checked (by decide +kernel)
private theorem p52027x0_1 : Sum (page 52027) 0 32 17673 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52027x1_2 : Sum (page 52027) 32 32 (-14260) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52027x0_2 : Sum (page 52027) 0 64 3413 := join (a:=0) (n:=32) (m:=32) (z:=17673) (w:=(-14260)) p52027x0_1 p52027x1_2
private theorem p52027x2_3 : Sum (page 52027) 64 32 (-18201) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52027x3_4 : Sum (page 52027) 96 7 10549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52027x2_4 : Sum (page 52027) 64 39 (-7652) := join (a:=64) (n:=32) (m:=7) (z:=(-18201)) (w:=10549) p52027x2_3 p52027x3_4
private theorem p52027x0_4 : Sum (page 52027) 0 103 (-4239) := join (a:=0) (n:=64) (m:=39) (z:=3413) (w:=(-7652)) p52027x0_2 p52027x2_4
private theorem r52027 : Mixed 52027 52028 := rect_one (certify (K:=182) (blocks:=103) (s:=418) (t:=(-4239)) (by decide +kernel) s52027x0_1 p52027x0_4 (by decide +kernel))
private theorem g52027 : Mixed 52028 52051 := from_sparse (skip_interval (n:=23) (w:=0x82e10048080a04238080608068082204018087a40038083604) (by decide +kernel))
private theorem s52051x0_1 : Sum (candidate 52051) 1 182 459 := checked (by decide +kernel)
private theorem p52051x0_1 : Sum (page 52051) 0 32 17686 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52051x1_2 : Sum (page 52051) 32 32 (-14252) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52051x0_2 : Sum (page 52051) 0 64 3434 := join (a:=0) (n:=32) (m:=32) (z:=17686) (w:=(-14252)) p52051x0_1 p52051x1_2
private theorem p52051x2_3 : Sum (page 52051) 64 32 (-18244) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52051x3_4 : Sum (page 52051) 96 7 10530 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52051x2_4 : Sum (page 52051) 64 39 (-7714) := join (a:=64) (n:=32) (m:=7) (z:=(-18244)) (w:=10530) p52051x2_3 p52051x3_4
private theorem p52051x0_4 : Sum (page 52051) 0 103 (-4280) := join (a:=0) (n:=64) (m:=39) (z:=3434) (w:=(-7714)) p52051x0_2 p52051x2_4
private theorem r52051 : Mixed 52051 52052 := rect_one (certify (K:=182) (blocks:=103) (s:=459) (t:=(-4280)) (by decide +kernel) s52051x0_1 p52051x0_4 (by decide +kernel))
private theorem g52051 : Mixed 52052 52057 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s52057x0_1 : Sum (candidate 52057) 1 182 508 := checked (by decide +kernel)
private theorem p52057x0_1 : Sum (page 52057) 0 32 17640 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52057x1_2 : Sum (page 52057) 32 32 (-14252) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52057x0_2 : Sum (page 52057) 0 64 3388 := join (a:=0) (n:=32) (m:=32) (z:=17640) (w:=(-14252)) p52057x0_1 p52057x1_2
private theorem p52057x2_3 : Sum (page 52057) 64 32 (-18255) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52057x3_4 : Sum (page 52057) 96 7 10538 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52057x2_4 : Sum (page 52057) 64 39 (-7717) := join (a:=64) (n:=32) (m:=7) (z:=(-18255)) (w:=10538) p52057x2_3 p52057x3_4
private theorem p52057x0_4 : Sum (page 52057) 0 103 (-4329) := join (a:=0) (n:=64) (m:=39) (z:=3388) (w:=(-7717)) p52057x0_2 p52057x2_4
private theorem r52057 : Mixed 52057 52058 := rect_one (certify (K:=182) (blocks:=103) (s:=508) (t:=(-4329)) (by decide +kernel) s52057x0_1 p52057x0_4 (by decide +kernel))
private theorem g52057 : Mixed 52058 52067 := from_sparse (skip_interval (n:=9) (w:=0x2048801602278100602) (by decide +kernel))
private theorem s52067x0_1 : Sum (candidate 52067) 1 182 441 := checked (by decide +kernel)
private theorem p52067x0_1 : Sum (page 52067) 0 32 17708 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52067x1_2 : Sum (page 52067) 32 32 (-14238) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52067x0_2 : Sum (page 52067) 0 64 3470 := join (a:=0) (n:=32) (m:=32) (z:=17708) (w:=(-14238)) p52067x0_1 p52067x1_2
private theorem p52067x2_3 : Sum (page 52067) 64 32 (-18256) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52067x3_4 : Sum (page 52067) 96 7 10524 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52067x2_4 : Sum (page 52067) 64 39 (-7732) := join (a:=64) (n:=32) (m:=7) (z:=(-18256)) (w:=10524) p52067x2_3 p52067x3_4
private theorem p52067x0_4 : Sum (page 52067) 0 103 (-4262) := join (a:=0) (n:=64) (m:=39) (z:=3470) (w:=(-7732)) p52067x0_2 p52067x2_4
private theorem r52067 : Mixed 52067 52068 := rect_one (certify (K:=182) (blocks:=103) (s:=441) (t:=(-4262)) (by decide +kernel) s52067x0_1 p52067x0_4 (by decide +kernel))
private theorem g52067 : Mixed 52068 52069 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s52069x0_1 : Sum (candidate 52069) 1 182 451 := checked (by decide +kernel)
private theorem p52069x0_1 : Sum (page 52069) 0 32 17714 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52069x1_2 : Sum (page 52069) 32 32 (-14246) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52069x0_2 : Sum (page 52069) 0 64 3468 := join (a:=0) (n:=32) (m:=32) (z:=17714) (w:=(-14246)) p52069x0_1 p52069x1_2
private theorem p52069x2_3 : Sum (page 52069) 64 32 (-18260) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52069x3_4 : Sum (page 52069) 96 7 10520 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52069x2_4 : Sum (page 52069) 64 39 (-7740) := join (a:=64) (n:=32) (m:=7) (z:=(-18260)) (w:=10520) p52069x2_3 p52069x3_4
private theorem p52069x0_4 : Sum (page 52069) 0 103 (-4272) := join (a:=0) (n:=64) (m:=39) (z:=3468) (w:=(-7740)) p52069x0_2 p52069x2_4
private theorem r52069 : Mixed 52069 52070 := rect_one (certify (K:=182) (blocks:=103) (s:=451) (t:=(-4272)) (by decide +kernel) s52069x0_1 p52069x0_4 (by decide +kernel))
private theorem g52069 : Mixed 52070 52081 := from_sparse (skip_interval (n:=11) (w:=0x402602018103202038200602) (by decide +kernel))
private theorem s52081x0_1 : Sum (candidate 52081) 1 182 402 := checked (by decide +kernel)
private theorem p52081x0_1 : Sum (page 52081) 0 32 17721 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52081x1_2 : Sum (page 52081) 32 32 (-14226) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52081x0_2 : Sum (page 52081) 0 64 3495 := join (a:=0) (n:=32) (m:=32) (z:=17721) (w:=(-14226)) p52081x0_1 p52081x1_2
private theorem p52081x2_3 : Sum (page 52081) 64 32 (-18254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52081x3_4 : Sum (page 52081) 96 7 10536 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52081x2_4 : Sum (page 52081) 64 39 (-7718) := join (a:=64) (n:=32) (m:=7) (z:=(-18254)) (w:=10536) p52081x2_3 p52081x3_4
private theorem p52081x0_4 : Sum (page 52081) 0 103 (-4223) := join (a:=0) (n:=64) (m:=39) (z:=3495) (w:=(-7718)) p52081x0_2 p52081x2_4
private theorem r52081 : Mixed 52081 52082 := rect_one (certify (K:=182) (blocks:=103) (s:=402) (t:=(-4223)) (by decide +kernel) s52081x0_1 p52081x0_4 (by decide +kernel))
private theorem g52081 : Mixed 52082 52103 := from_sparse (skip_interval (n:=21) (w:=0x2048106a021da000602388101a0201820620202810a202) (by decide +kernel))
private theorem s52103x0_1 : Sum (candidate 52103) 1 181 493 := checked (by decide +kernel)
private theorem p52103x0_1 : Sum (page 52103) 0 32 17625 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52103x1_2 : Sum (page 52103) 32 32 (-14228) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52103x0_2 : Sum (page 52103) 0 64 3397 := join (a:=0) (n:=32) (m:=32) (z:=17625) (w:=(-14228)) p52103x0_1 p52103x1_2
private theorem p52103x2_3 : Sum (page 52103) 64 32 (-18196) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52103x3_4 : Sum (page 52103) 96 7 10506 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52103x2_4 : Sum (page 52103) 64 39 (-7690) := join (a:=64) (n:=32) (m:=7) (z:=(-18196)) (w:=10506) p52103x2_3 p52103x3_4
private theorem p52103x0_4 : Sum (page 52103) 0 103 (-4293) := join (a:=0) (n:=64) (m:=39) (z:=3397) (w:=(-7690)) p52103x0_2 p52103x2_4
private theorem r52103 : Mixed 52103 52104 := rect_one (certify (K:=181) (blocks:=103) (s:=493) (t:=(-4293)) (by decide +kernel) s52103x0_1 p52103x0_4 (by decide +kernel))
private theorem g52103 : Mixed 52104 52121 := from_sparse (skip_interval (n:=17) (w:=0x8048081a040280806100f808d604018080a08) (by decide +kernel))
private theorem s52121x0_1 : Sum (candidate 52121) 1 181 416 := checked (by decide +kernel)
private theorem p52121x0_1 : Sum (page 52121) 0 32 17643 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52121x1_2 : Sum (page 52121) 32 32 (-14196) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52121x0_2 : Sum (page 52121) 0 64 3447 := join (a:=0) (n:=32) (m:=32) (z:=17643) (w:=(-14196)) p52121x0_1 p52121x1_2
private theorem p52121x2_3 : Sum (page 52121) 64 32 (-18192) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52121x3_4 : Sum (page 52121) 96 7 10529 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52121x2_4 : Sum (page 52121) 64 39 (-7663) := join (a:=64) (n:=32) (m:=7) (z:=(-18192)) (w:=10529) p52121x2_3 p52121x3_4
private theorem p52121x0_4 : Sum (page 52121) 0 103 (-4216) := join (a:=0) (n:=64) (m:=39) (z:=3447) (w:=(-7663)) p52121x0_2 p52121x2_4
private theorem r52121 : Mixed 52121 52122 := rect_one (certify (K:=181) (blocks:=103) (s:=416) (t:=(-4216)) (by decide +kernel) s52121x0_1 p52121x0_4 (by decide +kernel))
private theorem g52121 : Mixed 52122 52127 := from_sparse (skip_interval (n:=5) (w:=0x2018105e02) (by decide +kernel))
private theorem s52127x0_1 : Sum (candidate 52127) 1 181 372 := checked (by decide +kernel)
private theorem p52127x0_1 : Sum (page 52127) 0 32 17678 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52127x1_2 : Sum (page 52127) 32 32 (-14239) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52127x0_2 : Sum (page 52127) 0 64 3439 := join (a:=0) (n:=32) (m:=32) (z:=17678) (w:=(-14239)) p52127x0_1 p52127x1_2
private theorem p52127x2_3 : Sum (page 52127) 64 32 (-18157) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52127x3_4 : Sum (page 52127) 96 7 10546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52127x2_4 : Sum (page 52127) 64 39 (-7611) := join (a:=64) (n:=32) (m:=7) (z:=(-18157)) (w:=10546) p52127x2_3 p52127x3_4
private theorem p52127x0_4 : Sum (page 52127) 0 103 (-4172) := join (a:=0) (n:=64) (m:=39) (z:=3439) (w:=(-7611)) p52127x0_2 p52127x2_4
private theorem r52127 : Mixed 52127 52128 := rect_one (certify (K:=181) (blocks:=103) (s:=372) (t:=(-4172)) (by decide +kernel) s52127x0_1 p52127x0_4 (by decide +kernel))
private theorem g52127 : Mixed 52128 52147 := from_sparse (skip_interval (n:=19) (w:=0x80a10018082e04088083608028084a04018080e20) (by decide +kernel))
private theorem s52147x0_1 : Sum (candidate 52147) 1 181 377 := checked (by decide +kernel)
private theorem p52147x0_1 : Sum (page 52147) 0 32 17691 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52147x1_2 : Sum (page 52147) 32 32 (-14308) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52147x0_2 : Sum (page 52147) 0 64 3383 := join (a:=0) (n:=32) (m:=32) (z:=17691) (w:=(-14308)) p52147x0_1 p52147x1_2
private theorem p52147x2_3 : Sum (page 52147) 64 32 (-18115) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52147x3_4 : Sum (page 52147) 96 7 10555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52147x2_4 : Sum (page 52147) 64 39 (-7560) := join (a:=64) (n:=32) (m:=7) (z:=(-18115)) (w:=10555) p52147x2_3 p52147x3_4
private theorem p52147x0_4 : Sum (page 52147) 0 103 (-4177) := join (a:=0) (n:=64) (m:=39) (z:=3383) (w:=(-7560)) p52147x0_2 p52147x2_4
private theorem r52147 : Mixed 52147 52148 := rect_one (certify (K:=181) (blocks:=103) (s:=377) (t:=(-4177)) (by decide +kernel) s52147x0_1 p52147x0_4 (by decide +kernel))
private theorem g52147 : Mixed 52148 52153 := from_sparse (skip_interval (n:=5) (w:=0x83c8080604) (by decide +kernel))
private theorem s52153x0_1 : Sum (candidate 52153) 1 181 334 := checked (by decide +kernel)
private theorem p52153x0_1 : Sum (page 52153) 0 32 17697 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52153x1_2 : Sum (page 52153) 32 32 (-14259) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52153x0_2 : Sum (page 52153) 0 64 3438 := join (a:=0) (n:=32) (m:=32) (z:=17697) (w:=(-14259)) p52153x0_1 p52153x1_2
private theorem p52153x2_3 : Sum (page 52153) 64 32 (-18131) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52153x3_4 : Sum (page 52153) 96 7 10559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52153x2_4 : Sum (page 52153) 64 39 (-7572) := join (a:=64) (n:=32) (m:=7) (z:=(-18131)) (w:=10559) p52153x2_3 p52153x3_4
private theorem p52153x0_4 : Sum (page 52153) 0 103 (-4134) := join (a:=0) (n:=64) (m:=39) (z:=3438) (w:=(-7572)) p52153x0_2 p52153x2_4
private theorem r52153 : Mixed 52153 52154 := rect_one (certify (K:=181) (blocks:=103) (s:=334) (t:=(-4134)) (by decide +kernel) s52153x0_1 p52153x0_4 (by decide +kernel))
private theorem g52153 : Mixed 52154 52163 := from_sparse (skip_interval (n:=9) (w:=0x2019005602038101202) (by decide +kernel))
private theorem s52163x0_1 : Sum (candidate 52163) 1 181 297 := checked (by decide +kernel)
private theorem p52163x0_1 : Sum (page 52163) 0 32 17625 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52163x1_2 : Sum (page 52163) 32 32 (-14176) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52163x0_2 : Sum (page 52163) 0 64 3449 := join (a:=0) (n:=32) (m:=32) (z:=17625) (w:=(-14176)) p52163x0_1 p52163x1_2
private theorem p52163x2_3 : Sum (page 52163) 64 32 (-18086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52163x3_4 : Sum (page 52163) 96 7 10540 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52163x2_4 : Sum (page 52163) 64 39 (-7546) := join (a:=64) (n:=32) (m:=7) (z:=(-18086)) (w:=10540) p52163x2_3 p52163x3_4
private theorem p52163x0_4 : Sum (page 52163) 0 103 (-4097) := join (a:=0) (n:=64) (m:=39) (z:=3449) (w:=(-7546)) p52163x0_2 p52163x2_4
private theorem r52163 : Mixed 52163 52164 := rect_one (certify (K:=181) (blocks:=103) (s:=297) (t:=(-4097)) (by decide +kernel) s52163x0_1 p52163x0_4 (by decide +kernel))
private theorem g52163 : Mixed 52164 52177 := from_sparse (skip_interval (n:=13) (w:=0x100c8081204038081a08018080a04) (by decide +kernel))
private theorem s52177x0_1 : Sum (candidate 52177) 1 181 310 := checked (by decide +kernel)
private theorem p52177x0_1 : Sum (page 52177) 0 32 17612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52177x1_2 : Sum (page 52177) 32 32 (-14235) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52177x0_2 : Sum (page 52177) 0 64 3377 := join (a:=0) (n:=32) (m:=32) (z:=17612) (w:=(-14235)) p52177x0_1 p52177x1_2
private theorem p52177x2_3 : Sum (page 52177) 64 32 (-18021) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52177x3_4 : Sum (page 52177) 96 7 10534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52177x2_4 : Sum (page 52177) 64 39 (-7487) := join (a:=64) (n:=32) (m:=7) (z:=(-18021)) (w:=10534) p52177x2_3 p52177x3_4
private theorem p52177x0_4 : Sum (page 52177) 0 103 (-4110) := join (a:=0) (n:=64) (m:=39) (z:=3377) (w:=(-7487)) p52177x0_2 p52177x2_4
private theorem r52177 : Mixed 52177 52178 := rect_one (certify (K:=181) (blocks:=103) (s:=310) (t:=(-4110)) (by decide +kernel) s52177x0_1 p52177x0_4 (by decide +kernel))
private theorem g52177 : Mixed 52178 52181 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s52181x0_1 : Sum (candidate 52181) 1 181 317 := checked (by decide +kernel)
private theorem p52181x0_1 : Sum (page 52181) 0 32 17623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52181x1_2 : Sum (page 52181) 32 32 (-14254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52181x0_2 : Sum (page 52181) 0 64 3369 := join (a:=0) (n:=32) (m:=32) (z:=17623) (w:=(-14254)) p52181x0_1 p52181x1_2
private theorem p52181x2_3 : Sum (page 52181) 64 32 (-18019) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52181x3_4 : Sum (page 52181) 96 7 10533 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52181x2_4 : Sum (page 52181) 64 39 (-7486) := join (a:=64) (n:=32) (m:=7) (z:=(-18019)) (w:=10533) p52181x2_3 p52181x3_4
private theorem p52181x0_4 : Sum (page 52181) 0 103 (-4117) := join (a:=0) (n:=64) (m:=39) (z:=3369) (w:=(-7486)) p52181x0_2 p52181x2_4
private theorem r52181 : Mixed 52181 52182 := rect_one (certify (K:=181) (blocks:=103) (s:=317) (t:=(-4117)) (by decide +kernel) s52181x0_1 p52181x0_4 (by decide +kernel))
private theorem g52181 : Mixed 52182 52183 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s52183x0_1 : Sum (candidate 52183) 1 181 321 := checked (by decide +kernel)
private theorem p52183x0_1 : Sum (page 52183) 0 32 17654 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52183x1_2 : Sum (page 52183) 32 32 (-14265) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52183x0_2 : Sum (page 52183) 0 64 3389 := join (a:=0) (n:=32) (m:=32) (z:=17654) (w:=(-14265)) p52183x0_1 p52183x1_2
private theorem p52183x2_3 : Sum (page 52183) 64 32 (-18042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52183x3_4 : Sum (page 52183) 96 7 10532 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52183x2_4 : Sum (page 52183) 64 39 (-7510) := join (a:=64) (n:=32) (m:=7) (z:=(-18042)) (w:=10532) p52183x2_3 p52183x3_4
private theorem p52183x0_4 : Sum (page 52183) 0 103 (-4121) := join (a:=0) (n:=64) (m:=39) (z:=3389) (w:=(-7510)) p52183x0_2 p52183x2_4
private theorem r52183 : Mixed 52183 52184 := rect_one (certify (K:=181) (blocks:=103) (s:=321) (t:=(-4121)) (by decide +kernel) s52183x0_1 p52183x0_4 (by decide +kernel))
private theorem g52183 : Mixed 52184 52189 := from_sparse (skip_interval (n:=5) (w:=0x40b8080608) (by decide +kernel))
private theorem s52189x0_1 : Sum (candidate 52189) 1 181 315 := checked (by decide +kernel)
private theorem p52189x0_1 : Sum (page 52189) 0 32 17647 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52189x1_2 : Sum (page 52189) 32 32 (-14255) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52189x0_2 : Sum (page 52189) 0 64 3392 := join (a:=0) (n:=32) (m:=32) (z:=17647) (w:=(-14255)) p52189x0_1 p52189x1_2
private theorem p52189x2_3 : Sum (page 52189) 64 32 (-18040) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52189x3_4 : Sum (page 52189) 96 7 10533 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52189x2_4 : Sum (page 52189) 64 39 (-7507) := join (a:=64) (n:=32) (m:=7) (z:=(-18040)) (w:=10533) p52189x2_3 p52189x3_4
private theorem p52189x0_4 : Sum (page 52189) 0 103 (-4115) := join (a:=0) (n:=64) (m:=39) (z:=3392) (w:=(-7507)) p52189x0_2 p52189x2_4
private theorem r52189 : Mixed 52189 52190 := rect_one (certify (K:=181) (blocks:=103) (s:=315) (t:=(-4115)) (by decide +kernel) s52189x0_1 p52189x0_4 (by decide +kernel))
private theorem g52189 : Mixed 52190 52201 := from_sparse (skip_interval (n:=11) (w:=0x200e02018100a02098803602) (by decide +kernel))
private theorem s52201x0_1 : Sum (candidate 52201) 1 181 317 := checked (by decide +kernel)
private theorem p52201x0_1 : Sum (page 52201) 0 32 17663 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52201x1_2 : Sum (page 52201) 32 32 (-14243) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52201x0_2 : Sum (page 52201) 0 64 3420 := join (a:=0) (n:=32) (m:=32) (z:=17663) (w:=(-14243)) p52201x0_1 p52201x1_2
private theorem p52201x2_3 : Sum (page 52201) 64 32 (-18066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52201x3_4 : Sum (page 52201) 96 7 10529 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p52201x2_4 : Sum (page 52201) 64 39 (-7537) := join (a:=64) (n:=32) (m:=7) (z:=(-18066)) (w:=10529) p52201x2_3 p52201x3_4
private theorem p52201x0_4 : Sum (page 52201) 0 103 (-4117) := join (a:=0) (n:=64) (m:=39) (z:=3420) (w:=(-7537)) p52201x0_2 p52201x2_4
private theorem r52201 : Mixed 52201 52202 := rect_one (certify (K:=181) (blocks:=103) (s:=317) (t:=(-4117)) (by decide +kernel) s52201x0_1 p52201x0_4 (by decide +kernel))
private theorem g52201 : Mixed 52202 52223 := from_sparse (skip_interval (n:=21) (w:=0x2018109e0205820060203810da02048402202028100602) (by decide +kernel))
private theorem h0_1 : Mixed 51691 51692 := r51691
private theorem h1_2 : Mixed 51692 51713 := g51691
private theorem h2_3 : Mixed 51713 51714 := r51713
private theorem h1_3 : Mixed 51692 51714 := mixed_join (b:=51713) h1_2 h2_3
private theorem h0_3 : Mixed 51691 51714 := mixed_join (b:=51692) h0_1 h1_3
private theorem h3_4 : Mixed 51714 51719 := g51713
private theorem h4_5 : Mixed 51719 51720 := r51719
private theorem h5_6 : Mixed 51720 51721 := g51719
private theorem h4_6 : Mixed 51719 51721 := mixed_join (b:=51720) h4_5 h5_6
private theorem h3_6 : Mixed 51714 51721 := mixed_join (b:=51719) h3_4 h4_6
private theorem h0_6 : Mixed 51691 51721 := mixed_join (b:=51714) h0_3 h3_6
private theorem h6_7 : Mixed 51721 51722 := r51721
private theorem h7_8 : Mixed 51722 51749 := g51721
private theorem h8_9 : Mixed 51749 51750 := r51749
private theorem h7_9 : Mixed 51722 51750 := mixed_join (b:=51749) h7_8 h8_9
private theorem h6_9 : Mixed 51721 51750 := mixed_join (b:=51722) h6_7 h7_9
private theorem h9_10 : Mixed 51750 51767 := g51749
private theorem h10_11 : Mixed 51767 51768 := r51767
private theorem h11_12 : Mixed 51768 51769 := g51767
private theorem h10_12 : Mixed 51767 51769 := mixed_join (b:=51768) h10_11 h11_12
private theorem h9_12 : Mixed 51750 51769 := mixed_join (b:=51767) h9_10 h10_12
private theorem h6_12 : Mixed 51721 51769 := mixed_join (b:=51750) h6_9 h9_12
private theorem h0_12 : Mixed 51691 51769 := mixed_join (b:=51721) h0_6 h6_12
private theorem h12_13 : Mixed 51769 51770 := r51769
private theorem h13_14 : Mixed 51770 51787 := g51769
private theorem h14_15 : Mixed 51787 51788 := r51787
private theorem h13_15 : Mixed 51770 51788 := mixed_join (b:=51787) h13_14 h14_15
private theorem h12_15 : Mixed 51769 51788 := mixed_join (b:=51770) h12_13 h13_15
private theorem h15_16 : Mixed 51788 51797 := g51787
private theorem h16_17 : Mixed 51797 51798 := r51797
private theorem h17_18 : Mixed 51798 51803 := g51797
private theorem h16_18 : Mixed 51797 51803 := mixed_join (b:=51798) h16_17 h17_18
private theorem h15_18 : Mixed 51788 51803 := mixed_join (b:=51797) h15_16 h16_18
private theorem h12_18 : Mixed 51769 51803 := mixed_join (b:=51788) h12_15 h15_18
private theorem h18_19 : Mixed 51803 51804 := r51803
private theorem h19_20 : Mixed 51804 51817 := g51803
private theorem h20_21 : Mixed 51817 51818 := r51817
private theorem h19_21 : Mixed 51804 51818 := mixed_join (b:=51817) h19_20 h20_21
private theorem h18_21 : Mixed 51803 51818 := mixed_join (b:=51804) h18_19 h19_21
private theorem h21_22 : Mixed 51818 51827 := g51817
private theorem h22_23 : Mixed 51827 51828 := r51827
private theorem h23_24 : Mixed 51828 51829 := g51827
private theorem h22_24 : Mixed 51827 51829 := mixed_join (b:=51828) h22_23 h23_24
private theorem h21_24 : Mixed 51818 51829 := mixed_join (b:=51827) h21_22 h22_24
private theorem h18_24 : Mixed 51803 51829 := mixed_join (b:=51818) h18_21 h21_24
private theorem h12_24 : Mixed 51769 51829 := mixed_join (b:=51803) h12_18 h18_24
private theorem h0_24 : Mixed 51691 51829 := mixed_join (b:=51769) h0_12 h12_24
private theorem h24_25 : Mixed 51829 51830 := r51829
private theorem h25_26 : Mixed 51830 51839 := g51829
private theorem h26_27 : Mixed 51839 51840 := r51839
private theorem h25_27 : Mixed 51830 51840 := mixed_join (b:=51839) h25_26 h26_27
private theorem h24_27 : Mixed 51829 51840 := mixed_join (b:=51830) h24_25 h25_27
private theorem h27_28 : Mixed 51840 51853 := g51839
private theorem h28_29 : Mixed 51853 51854 := r51853
private theorem h29_30 : Mixed 51854 51859 := g51853
private theorem h28_30 : Mixed 51853 51859 := mixed_join (b:=51854) h28_29 h29_30
private theorem h27_30 : Mixed 51840 51859 := mixed_join (b:=51853) h27_28 h28_30
private theorem h24_30 : Mixed 51829 51859 := mixed_join (b:=51840) h24_27 h27_30
private theorem h30_31 : Mixed 51859 51860 := r51859
private theorem h31_32 : Mixed 51860 51869 := g51859
private theorem h32_33 : Mixed 51869 51870 := r51869
private theorem h31_33 : Mixed 51860 51870 := mixed_join (b:=51869) h31_32 h32_33
private theorem h30_33 : Mixed 51859 51870 := mixed_join (b:=51860) h30_31 h31_33
private theorem h33_34 : Mixed 51870 51871 := g51869
private theorem h34_35 : Mixed 51871 51872 := r51871
private theorem h35_36 : Mixed 51872 51893 := g51871
private theorem h34_36 : Mixed 51871 51893 := mixed_join (b:=51872) h34_35 h35_36
private theorem h33_36 : Mixed 51870 51893 := mixed_join (b:=51871) h33_34 h34_36
private theorem h30_36 : Mixed 51859 51893 := mixed_join (b:=51870) h30_33 h33_36
private theorem h24_36 : Mixed 51829 51893 := mixed_join (b:=51859) h24_30 h30_36
private theorem h36_37 : Mixed 51893 51894 := r51893
private theorem h37_38 : Mixed 51894 51899 := g51893
private theorem h38_39 : Mixed 51899 51900 := r51899
private theorem h37_39 : Mixed 51894 51900 := mixed_join (b:=51899) h37_38 h38_39
private theorem h36_39 : Mixed 51893 51900 := mixed_join (b:=51894) h36_37 h37_39
private theorem h39_40 : Mixed 51900 51907 := g51899
private theorem h40_41 : Mixed 51907 51908 := r51907
private theorem h41_42 : Mixed 51908 51913 := g51907
private theorem h40_42 : Mixed 51907 51913 := mixed_join (b:=51908) h40_41 h41_42
private theorem h39_42 : Mixed 51900 51913 := mixed_join (b:=51907) h39_40 h40_42
private theorem h36_42 : Mixed 51893 51913 := mixed_join (b:=51900) h36_39 h39_42
private theorem h42_43 : Mixed 51913 51914 := r51913
private theorem h43_44 : Mixed 51914 51929 := g51913
private theorem h44_45 : Mixed 51929 51930 := r51929
private theorem h43_45 : Mixed 51914 51930 := mixed_join (b:=51929) h43_44 h44_45
private theorem h42_45 : Mixed 51913 51930 := mixed_join (b:=51914) h42_43 h43_45
private theorem h45_46 : Mixed 51930 51941 := g51929
private theorem h46_47 : Mixed 51941 51942 := r51941
private theorem h47_48 : Mixed 51942 51949 := g51941
private theorem h46_48 : Mixed 51941 51949 := mixed_join (b:=51942) h46_47 h47_48
private theorem h45_48 : Mixed 51930 51949 := mixed_join (b:=51941) h45_46 h46_48
private theorem h42_48 : Mixed 51913 51949 := mixed_join (b:=51930) h42_45 h45_48
private theorem h36_48 : Mixed 51893 51949 := mixed_join (b:=51913) h36_42 h42_48
private theorem h24_48 : Mixed 51829 51949 := mixed_join (b:=51893) h24_36 h36_48
private theorem h0_48 : Mixed 51691 51949 := mixed_join (b:=51829) h0_24 h24_48
private theorem h48_49 : Mixed 51949 51950 := r51949
private theorem h49_50 : Mixed 51950 51971 := g51949
private theorem h50_51 : Mixed 51971 51972 := r51971
private theorem h49_51 : Mixed 51950 51972 := mixed_join (b:=51971) h49_50 h50_51
private theorem h48_51 : Mixed 51949 51972 := mixed_join (b:=51950) h48_49 h49_51
private theorem h51_52 : Mixed 51972 51973 := g51971
private theorem h52_53 : Mixed 51973 51974 := r51973
private theorem h53_54 : Mixed 51974 51977 := g51973
private theorem h52_54 : Mixed 51973 51977 := mixed_join (b:=51974) h52_53 h53_54
private theorem h51_54 : Mixed 51972 51977 := mixed_join (b:=51973) h51_52 h52_54
private theorem h48_54 : Mixed 51949 51977 := mixed_join (b:=51972) h48_51 h51_54
private theorem h54_55 : Mixed 51977 51978 := r51977
private theorem h55_56 : Mixed 51978 51991 := g51977
private theorem h56_57 : Mixed 51991 51992 := r51991
private theorem h55_57 : Mixed 51978 51992 := mixed_join (b:=51991) h55_56 h56_57
private theorem h54_57 : Mixed 51977 51992 := mixed_join (b:=51978) h54_55 h55_57
private theorem h57_58 : Mixed 51992 52009 := g51991
private theorem h58_59 : Mixed 52009 52010 := r52009
private theorem h59_60 : Mixed 52010 52021 := g52009
private theorem h58_60 : Mixed 52009 52021 := mixed_join (b:=52010) h58_59 h59_60
private theorem h57_60 : Mixed 51992 52021 := mixed_join (b:=52009) h57_58 h58_60
private theorem h54_60 : Mixed 51977 52021 := mixed_join (b:=51992) h54_57 h57_60
private theorem h48_60 : Mixed 51949 52021 := mixed_join (b:=51977) h48_54 h54_60
private theorem h60_61 : Mixed 52021 52022 := r52021
private theorem h61_62 : Mixed 52022 52027 := g52021
private theorem h62_63 : Mixed 52027 52028 := r52027
private theorem h61_63 : Mixed 52022 52028 := mixed_join (b:=52027) h61_62 h62_63
private theorem h60_63 : Mixed 52021 52028 := mixed_join (b:=52022) h60_61 h61_63
private theorem h63_64 : Mixed 52028 52051 := g52027
private theorem h64_65 : Mixed 52051 52052 := r52051
private theorem h65_66 : Mixed 52052 52057 := g52051
private theorem h64_66 : Mixed 52051 52057 := mixed_join (b:=52052) h64_65 h65_66
private theorem h63_66 : Mixed 52028 52057 := mixed_join (b:=52051) h63_64 h64_66
private theorem h60_66 : Mixed 52021 52057 := mixed_join (b:=52028) h60_63 h63_66
private theorem h66_67 : Mixed 52057 52058 := r52057
private theorem h67_68 : Mixed 52058 52067 := g52057
private theorem h68_69 : Mixed 52067 52068 := r52067
private theorem h67_69 : Mixed 52058 52068 := mixed_join (b:=52067) h67_68 h68_69
private theorem h66_69 : Mixed 52057 52068 := mixed_join (b:=52058) h66_67 h67_69
private theorem h69_70 : Mixed 52068 52069 := g52067
private theorem h70_71 : Mixed 52069 52070 := r52069
private theorem h71_72 : Mixed 52070 52081 := g52069
private theorem h70_72 : Mixed 52069 52081 := mixed_join (b:=52070) h70_71 h71_72
private theorem h69_72 : Mixed 52068 52081 := mixed_join (b:=52069) h69_70 h70_72
private theorem h66_72 : Mixed 52057 52081 := mixed_join (b:=52068) h66_69 h69_72
private theorem h60_72 : Mixed 52021 52081 := mixed_join (b:=52057) h60_66 h66_72
private theorem h48_72 : Mixed 51949 52081 := mixed_join (b:=52021) h48_60 h60_72
private theorem h72_73 : Mixed 52081 52082 := r52081
private theorem h73_74 : Mixed 52082 52103 := g52081
private theorem h74_75 : Mixed 52103 52104 := r52103
private theorem h73_75 : Mixed 52082 52104 := mixed_join (b:=52103) h73_74 h74_75
private theorem h72_75 : Mixed 52081 52104 := mixed_join (b:=52082) h72_73 h73_75
private theorem h75_76 : Mixed 52104 52121 := g52103
private theorem h76_77 : Mixed 52121 52122 := r52121
private theorem h77_78 : Mixed 52122 52127 := g52121
private theorem h76_78 : Mixed 52121 52127 := mixed_join (b:=52122) h76_77 h77_78
private theorem h75_78 : Mixed 52104 52127 := mixed_join (b:=52121) h75_76 h76_78
private theorem h72_78 : Mixed 52081 52127 := mixed_join (b:=52104) h72_75 h75_78
private theorem h78_79 : Mixed 52127 52128 := r52127
private theorem h79_80 : Mixed 52128 52147 := g52127
private theorem h80_81 : Mixed 52147 52148 := r52147
private theorem h79_81 : Mixed 52128 52148 := mixed_join (b:=52147) h79_80 h80_81
private theorem h78_81 : Mixed 52127 52148 := mixed_join (b:=52128) h78_79 h79_81
private theorem h81_82 : Mixed 52148 52153 := g52147
private theorem h82_83 : Mixed 52153 52154 := r52153
private theorem h83_84 : Mixed 52154 52163 := g52153
private theorem h82_84 : Mixed 52153 52163 := mixed_join (b:=52154) h82_83 h83_84
private theorem h81_84 : Mixed 52148 52163 := mixed_join (b:=52153) h81_82 h82_84
private theorem h78_84 : Mixed 52127 52163 := mixed_join (b:=52148) h78_81 h81_84
private theorem h72_84 : Mixed 52081 52163 := mixed_join (b:=52127) h72_78 h78_84
private theorem h84_85 : Mixed 52163 52164 := r52163
private theorem h85_86 : Mixed 52164 52177 := g52163
private theorem h86_87 : Mixed 52177 52178 := r52177
private theorem h85_87 : Mixed 52164 52178 := mixed_join (b:=52177) h85_86 h86_87
private theorem h84_87 : Mixed 52163 52178 := mixed_join (b:=52164) h84_85 h85_87
private theorem h87_88 : Mixed 52178 52181 := g52177
private theorem h88_89 : Mixed 52181 52182 := r52181
private theorem h89_90 : Mixed 52182 52183 := g52181
private theorem h88_90 : Mixed 52181 52183 := mixed_join (b:=52182) h88_89 h89_90
private theorem h87_90 : Mixed 52178 52183 := mixed_join (b:=52181) h87_88 h88_90
private theorem h84_90 : Mixed 52163 52183 := mixed_join (b:=52178) h84_87 h87_90
private theorem h90_91 : Mixed 52183 52184 := r52183
private theorem h91_92 : Mixed 52184 52189 := g52183
private theorem h92_93 : Mixed 52189 52190 := r52189
private theorem h91_93 : Mixed 52184 52190 := mixed_join (b:=52189) h91_92 h92_93
private theorem h90_93 : Mixed 52183 52190 := mixed_join (b:=52184) h90_91 h91_93
private theorem h93_94 : Mixed 52190 52201 := g52189
private theorem h94_95 : Mixed 52201 52202 := r52201
private theorem h95_96 : Mixed 52202 52223 := g52201
private theorem h94_96 : Mixed 52201 52223 := mixed_join (b:=52202) h94_95 h95_96
private theorem h93_96 : Mixed 52190 52223 := mixed_join (b:=52201) h93_94 h94_96
private theorem h90_96 : Mixed 52183 52223 := mixed_join (b:=52190) h90_93 h93_96
private theorem h84_96 : Mixed 52163 52223 := mixed_join (b:=52183) h84_90 h90_96
private theorem h72_96 : Mixed 52081 52223 := mixed_join (b:=52163) h72_84 h84_96
private theorem h48_96 : Mixed 51949 52223 := mixed_join (b:=52081) h48_72 h72_96
private theorem h0_96 : Mixed 51691 52223 := mixed_join (b:=51949) h0_48 h48_96
public theorem rows : Mixed 51691 52223 := h0_96
end ButheNumeric.Rect.RectGroup112
