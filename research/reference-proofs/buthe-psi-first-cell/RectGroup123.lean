module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup123
private theorem s57349x0_1 : Sum (candidate 57349) 1 173 78 := checked (by decide +kernel)
private theorem p57349x0_1 : Sum (page 57349) 0 32 16042 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57349x1_2 : Sum (page 57349) 32 32 (-12924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57349x0_2 : Sum (page 57349) 0 64 3118 := join (a:=0) (n:=32) (m:=32) (z:=16042) (w:=(-12924)) p57349x0_1 p57349x1_2
private theorem p57349x2_3 : Sum (page 57349) 64 32 (-16435) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57349x3_4 : Sum (page 57349) 96 2 9780 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57349x2_4 : Sum (page 57349) 64 34 (-6655) := join (a:=64) (n:=32) (m:=2) (z:=(-16435)) (w:=9780) p57349x2_3 p57349x3_4
private theorem p57349x0_4 : Sum (page 57349) 0 98 (-3537) := join (a:=0) (n:=64) (m:=34) (z:=3118) (w:=(-6655)) p57349x0_2 p57349x2_4
private theorem r57349 : Mixed 57349 57350 := rect_one (certify (K:=173) (blocks:=98) (s:=78) (t:=(-3537)) (by decide +kernel) s57349x0_1 p57349x0_4 (by decide +kernel))
private theorem g57349 : Mixed 57350 57367 := from_sparse (skip_interval (n:=17) (w:=0x2028100602098405202048100a02298200602) (by decide +kernel))
private theorem s57367x0_1 : Sum (candidate 57367) 1 173 59 := checked (by decide +kernel)
private theorem p57367x0_1 : Sum (page 57367) 0 32 16068 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57367x1_2 : Sum (page 57367) 32 32 (-12921) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57367x0_2 : Sum (page 57367) 0 64 3147 := join (a:=0) (n:=32) (m:=32) (z:=16068) (w:=(-12921)) p57367x0_1 p57367x1_2
private theorem p57367x2_3 : Sum (page 57367) 64 32 (-16435) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57367x3_4 : Sum (page 57367) 96 2 9770 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57367x2_4 : Sum (page 57367) 64 34 (-6665) := join (a:=64) (n:=32) (m:=2) (z:=(-16435)) (w:=9770) p57367x2_3 p57367x3_4
private theorem p57367x0_4 : Sum (page 57367) 0 98 (-3518) := join (a:=0) (n:=64) (m:=34) (z:=3147) (w:=(-6665)) p57367x0_2 p57367x2_4
private theorem r57367 : Mixed 57367 57368 := rect_one (certify (K:=173) (blocks:=98) (s:=59) (t:=(-3518)) (by decide +kernel) s57367x0_1 p57367x0_4 (by decide +kernel))
private theorem g57367 : Mixed 57368 57373 := from_sparse (skip_interval (n:=5) (w:=0x4338080608) (by decide +kernel))
private theorem s57373x0_1 : Sum (candidate 57373) 1 173 94 := checked (by decide +kernel)
private theorem p57373x0_1 : Sum (page 57373) 0 32 16016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57373x1_2 : Sum (page 57373) 32 32 (-12923) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57373x0_2 : Sum (page 57373) 0 64 3093 := join (a:=0) (n:=32) (m:=32) (z:=16016) (w:=(-12923)) p57373x0_1 p57373x1_2
private theorem p57373x2_3 : Sum (page 57373) 64 32 (-16420) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57373x3_4 : Sum (page 57373) 96 2 9774 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57373x2_4 : Sum (page 57373) 64 34 (-6646) := join (a:=64) (n:=32) (m:=2) (z:=(-16420)) (w:=9774) p57373x2_3 p57373x3_4
private theorem p57373x0_4 : Sum (page 57373) 0 98 (-3553) := join (a:=0) (n:=64) (m:=34) (z:=3093) (w:=(-6646)) p57373x0_2 p57373x2_4
private theorem r57373 : Mixed 57373 57374 := rect_one (certify (K:=173) (blocks:=98) (s:=94) (t:=(-3553)) (by decide +kernel) s57373x0_1 p57373x0_4 (by decide +kernel))
private theorem g57373 : Mixed 57374 57383 := from_sparse (skip_interval (n:=9) (w:=0x20181062025a8803602) (by decide +kernel))
private theorem s57383x0_1 : Sum (candidate 57383) 1 173 89 := checked (by decide +kernel)
private theorem p57383x0_1 : Sum (page 57383) 0 32 15990 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57383x1_2 : Sum (page 57383) 32 32 (-12919) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57383x0_2 : Sum (page 57383) 0 64 3071 := join (a:=0) (n:=32) (m:=32) (z:=15990) (w:=(-12919)) p57383x0_1 p57383x1_2
private theorem p57383x2_3 : Sum (page 57383) 64 32 (-16393) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57383x3_4 : Sum (page 57383) 96 2 9774 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57383x2_4 : Sum (page 57383) 64 34 (-6619) := join (a:=64) (n:=32) (m:=2) (z:=(-16393)) (w:=9774) p57383x2_3 p57383x3_4
private theorem p57383x0_4 : Sum (page 57383) 0 98 (-3548) := join (a:=0) (n:=64) (m:=34) (z:=3071) (w:=(-6619)) p57383x0_2 p57383x2_4
private theorem r57383 : Mixed 57383 57384 := rect_one (certify (K:=173) (blocks:=98) (s:=89) (t:=(-3548)) (by decide +kernel) s57383x0_1 p57383x0_4 (by decide +kernel))
private theorem g57383 : Mixed 57384 57389 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s57389x0_1 : Sum (candidate 57389) 1 173 45 := checked (by decide +kernel)
private theorem p57389x0_1 : Sum (page 57389) 0 32 16042 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57389x1_2 : Sum (page 57389) 32 32 (-12884) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57389x0_2 : Sum (page 57389) 0 64 3158 := join (a:=0) (n:=32) (m:=32) (z:=16042) (w:=(-12884)) p57389x0_1 p57389x1_2
private theorem p57389x2_3 : Sum (page 57389) 64 32 (-16436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57389x3_4 : Sum (page 57389) 96 2 9774 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57389x2_4 : Sum (page 57389) 64 34 (-6662) := join (a:=64) (n:=32) (m:=2) (z:=(-16436)) (w:=9774) p57389x2_3 p57389x3_4
private theorem p57389x0_4 : Sum (page 57389) 0 98 (-3504) := join (a:=0) (n:=64) (m:=34) (z:=3158) (w:=(-6662)) p57389x0_2 p57389x2_4
private theorem r57389 : Mixed 57389 57390 := rect_one (certify (K:=173) (blocks:=98) (s:=45) (t:=(-3504)) (by decide +kernel) s57389x0_1 p57389x0_4 (by decide +kernel))
private theorem g57389 : Mixed 57390 57397 := from_sparse (skip_interval (n:=7) (w:=0x100a02048403a02) (by decide +kernel))
private theorem s57397x0_1 : Sum (candidate 57397) 1 173 105 := checked (by decide +kernel)
private theorem p57397x0_1 : Sum (page 57397) 0 32 16004 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57397x1_2 : Sum (page 57397) 32 32 (-12907) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57397x0_2 : Sum (page 57397) 0 64 3097 := join (a:=0) (n:=32) (m:=32) (z:=16004) (w:=(-12907)) p57397x0_1 p57397x1_2
private theorem p57397x2_3 : Sum (page 57397) 64 32 (-16429) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57397x3_4 : Sum (page 57397) 96 2 9768 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57397x2_4 : Sum (page 57397) 64 34 (-6661) := join (a:=64) (n:=32) (m:=2) (z:=(-16429)) (w:=9768) p57397x2_3 p57397x3_4
private theorem p57397x0_4 : Sum (page 57397) 0 98 (-3564) := join (a:=0) (n:=64) (m:=34) (z:=3097) (w:=(-6661)) p57397x0_2 p57397x2_4
private theorem r57397 : Mixed 57397 57398 := rect_one (certify (K:=173) (blocks:=98) (s:=105) (t:=(-3564)) (by decide +kernel) s57397x0_1 p57397x0_4 (by decide +kernel))
private theorem g57397 : Mixed 57398 57413 := from_sparse (skip_interval (n:=15) (w:=0x101202059000e020181112021e8200602) (by decide +kernel))
private theorem s57413x0_1 : Sum (candidate 57413) 1 173 144 := checked (by decide +kernel)
private theorem p57413x0_1 : Sum (page 57413) 0 32 16074 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57413x1_2 : Sum (page 57413) 32 32 (-12983) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57413x0_2 : Sum (page 57413) 0 64 3091 := join (a:=0) (n:=32) (m:=32) (z:=16074) (w:=(-12983)) p57413x0_1 p57413x1_2
private theorem p57413x2_3 : Sum (page 57413) 64 32 (-16461) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57413x3_4 : Sum (page 57413) 96 2 9767 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57413x2_4 : Sum (page 57413) 64 34 (-6694) := join (a:=64) (n:=32) (m:=2) (z:=(-16461)) (w:=9767) p57413x2_3 p57413x3_4
private theorem p57413x0_4 : Sum (page 57413) 0 98 (-3603) := join (a:=0) (n:=64) (m:=34) (z:=3091) (w:=(-6694)) p57413x0_2 p57413x2_4
private theorem r57413 : Mixed 57413 57414 := rect_one (certify (K:=173) (blocks:=98) (s:=144) (t:=(-3603)) (by decide +kernel) s57413x0_1 p57413x0_4 (by decide +kernel))
private theorem g57413 : Mixed 57414 57427 := from_sparse (skip_interval (n:=13) (w:=0x20c8400602038108602018200a02) (by decide +kernel))
private theorem s57427x0_1 : Sum (candidate 57427) 1 173 170 := checked (by decide +kernel)
private theorem p57427x0_1 : Sum (page 57427) 0 32 16044 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57427x1_2 : Sum (page 57427) 32 32 (-12943) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57427x0_2 : Sum (page 57427) 0 64 3101 := join (a:=0) (n:=32) (m:=32) (z:=16044) (w:=(-12943)) p57427x0_1 p57427x1_2
private theorem p57427x2_3 : Sum (page 57427) 64 32 (-16493) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57427x3_4 : Sum (page 57427) 96 2 9763 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57427x2_4 : Sum (page 57427) 64 34 (-6730) := join (a:=64) (n:=32) (m:=2) (z:=(-16493)) (w:=9763) p57427x2_3 p57427x3_4
private theorem p57427x0_4 : Sum (page 57427) 0 98 (-3629) := join (a:=0) (n:=64) (m:=34) (z:=3101) (w:=(-6730)) p57427x0_2 p57427x2_4
private theorem r57427 : Mixed 57427 57428 := rect_one (certify (K:=173) (blocks:=98) (s:=170) (t:=(-3629)) (by decide +kernel) s57427x0_1 p57427x0_4 (by decide +kernel))
private theorem g57427 : Mixed 57428 57457 := from_sparse (skip_interval (n:=29) (w:=0x10028080604248080e08048080a04088080620238082604018089e0805808a204) (by decide +kernel))
private theorem s57457x0_1 : Sum (candidate 57457) 1 173 148 := checked (by decide +kernel)
private theorem p57457x0_1 : Sum (page 57457) 0 32 15993 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57457x1_2 : Sum (page 57457) 32 32 (-12928) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57457x0_2 : Sum (page 57457) 0 64 3065 := join (a:=0) (n:=32) (m:=32) (z:=15993) (w:=(-12928)) p57457x0_1 p57457x1_2
private theorem p57457x2_3 : Sum (page 57457) 64 32 (-16422) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57457x3_4 : Sum (page 57457) 96 2 9750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57457x2_4 : Sum (page 57457) 64 34 (-6672) := join (a:=64) (n:=32) (m:=2) (z:=(-16422)) (w:=9750) p57457x2_3 p57457x3_4
private theorem p57457x0_4 : Sum (page 57457) 0 98 (-3607) := join (a:=0) (n:=64) (m:=34) (z:=3065) (w:=(-6672)) p57457x0_2 p57457x2_4
private theorem r57457 : Mixed 57457 57458 := rect_one (certify (K:=173) (blocks:=98) (s:=148) (t:=(-3607)) (by decide +kernel) s57457x0_1 p57457x0_4 (by decide +kernel))
private theorem g57457 : Mixed 57458 57467 := from_sparse (skip_interval (n:=9) (w:=0x2048200e02128100602) (by decide +kernel))
private theorem s57467x0_1 : Sum (candidate 57467) 1 173 203 := checked (by decide +kernel)
private theorem p57467x0_1 : Sum (page 57467) 0 32 16008 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57467x1_2 : Sum (page 57467) 32 32 (-12957) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57467x0_2 : Sum (page 57467) 0 64 3051 := join (a:=0) (n:=32) (m:=32) (z:=16008) (w:=(-12957)) p57467x0_1 p57467x1_2
private theorem p57467x2_3 : Sum (page 57467) 64 32 (-16464) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57467x3_4 : Sum (page 57467) 96 2 9751 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57467x2_4 : Sum (page 57467) 64 34 (-6713) := join (a:=64) (n:=32) (m:=2) (z:=(-16464)) (w:=9751) p57467x2_3 p57467x3_4
private theorem p57467x0_4 : Sum (page 57467) 0 98 (-3662) := join (a:=0) (n:=64) (m:=34) (z:=3051) (w:=(-6713)) p57467x0_2 p57467x2_4
private theorem r57467 : Mixed 57467 57468 := rect_one (certify (K:=173) (blocks:=98) (s:=203) (t:=(-3662)) (by decide +kernel) s57467x0_1 p57467x0_4 (by decide +kernel))
private theorem g57467 : Mixed 57468 57487 := from_sparse (skip_interval (n:=19) (w:=0x80a040d8085e087280806040c8081a8001808ca04) (by decide +kernel))
private theorem s57487x0_1 : Sum (candidate 57487) 1 173 173 := checked (by decide +kernel)
private theorem p57487x0_1 : Sum (page 57487) 0 32 16007 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57487x1_2 : Sum (page 57487) 32 32 (-12921) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57487x0_2 : Sum (page 57487) 0 64 3086 := join (a:=0) (n:=32) (m:=32) (z:=16007) (w:=(-12921)) p57487x0_1 p57487x1_2
private theorem p57487x2_3 : Sum (page 57487) 64 32 (-16465) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57487x3_4 : Sum (page 57487) 96 2 9747 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57487x2_4 : Sum (page 57487) 64 34 (-6718) := join (a:=64) (n:=32) (m:=2) (z:=(-16465)) (w:=9747) p57487x2_3 p57487x3_4
private theorem p57487x0_4 : Sum (page 57487) 0 98 (-3632) := join (a:=0) (n:=64) (m:=34) (z:=3086) (w:=(-6718)) p57487x0_2 p57487x2_4
private theorem r57487 : Mixed 57487 57488 := rect_one (certify (K:=173) (blocks:=98) (s:=173) (t:=(-3632)) (by decide +kernel) s57487x0_1 p57487x0_4 (by decide +kernel))
private theorem g57487 : Mixed 57488 57493 := from_sparse (skip_interval (n:=5) (w:=0x4038080610) (by decide +kernel))
private theorem s57493x0_1 : Sum (candidate 57493) 1 173 183 := checked (by decide +kernel)
private theorem p57493x0_1 : Sum (page 57493) 0 32 16019 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57493x1_2 : Sum (page 57493) 32 32 (-12918) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57493x0_2 : Sum (page 57493) 0 64 3101 := join (a:=0) (n:=32) (m:=32) (z:=16019) (w:=(-12918)) p57493x0_1 p57493x1_2
private theorem p57493x2_3 : Sum (page 57493) 64 32 (-16493) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57493x3_4 : Sum (page 57493) 96 2 9750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57493x2_4 : Sum (page 57493) 64 34 (-6743) := join (a:=64) (n:=32) (m:=2) (z:=(-16493)) (w:=9750) p57493x2_3 p57493x3_4
private theorem p57493x0_4 : Sum (page 57493) 0 98 (-3642) := join (a:=0) (n:=64) (m:=34) (z:=3101) (w:=(-6743)) p57493x0_2 p57493x2_4
private theorem r57493 : Mixed 57493 57494 := rect_one (certify (K:=173) (blocks:=98) (s:=183) (t:=(-3642)) (by decide +kernel) s57493x0_1 p57493x0_4 (by decide +kernel))
private theorem g57493 : Mixed 57494 57503 := from_sparse (skip_interval (n:=9) (w:=0x2048101a02058200602) (by decide +kernel))
private theorem s57503x0_1 : Sum (candidate 57503) 1 173 200 := checked (by decide +kernel)
private theorem p57503x0_1 : Sum (page 57503) 0 32 16032 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57503x1_2 : Sum (page 57503) 32 32 (-12896) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57503x0_2 : Sum (page 57503) 0 64 3136 := join (a:=0) (n:=32) (m:=32) (z:=16032) (w:=(-12896)) p57503x0_1 p57503x1_2
private theorem p57503x2_3 : Sum (page 57503) 64 32 (-16534) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57503x3_4 : Sum (page 57503) 96 2 9739 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57503x2_4 : Sum (page 57503) 64 34 (-6795) := join (a:=64) (n:=32) (m:=2) (z:=(-16534)) (w:=9739) p57503x2_3 p57503x3_4
private theorem p57503x0_4 : Sum (page 57503) 0 98 (-3659) := join (a:=0) (n:=64) (m:=34) (z:=3136) (w:=(-6795)) p57503x0_2 p57503x2_4
private theorem r57503 : Mixed 57503 57504 := rect_one (certify (K:=173) (blocks:=98) (s:=200) (t:=(-3659)) (by decide +kernel) s57503x0_1 p57503x0_4 (by decide +kernel))
private theorem g57503 : Mixed 57504 57527 := from_sparse (skip_interval (n:=23) (w:=0x806040b808c21004808e204028080608638090604018080a20) (by decide +kernel))
private theorem s57527x0_1 : Sum (candidate 57527) 1 173 183 := checked (by decide +kernel)
private theorem p57527x0_1 : Sum (page 57527) 0 32 15954 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57527x1_2 : Sum (page 57527) 32 32 (-12836) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57527x0_2 : Sum (page 57527) 0 64 3118 := join (a:=0) (n:=32) (m:=32) (z:=15954) (w:=(-12836)) p57527x0_1 p57527x1_2
private theorem p57527x2_3 : Sum (page 57527) 64 32 (-16494) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57527x3_4 : Sum (page 57527) 96 2 9734 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57527x2_4 : Sum (page 57527) 64 34 (-6760) := join (a:=64) (n:=32) (m:=2) (z:=(-16494)) (w:=9734) p57527x2_3 p57527x3_4
private theorem p57527x0_4 : Sum (page 57527) 0 98 (-3642) := join (a:=0) (n:=64) (m:=34) (z:=3118) (w:=(-6760)) p57527x0_2 p57527x2_4
private theorem r57527 : Mixed 57527 57528 := rect_one (certify (K:=173) (blocks:=98) (s:=183) (t:=(-3642)) (by decide +kernel) s57527x0_1 p57527x0_4 (by decide +kernel))
private theorem g57527 : Mixed 57528 57529 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s57529x0_1 : Sum (candidate 57529) 1 173 169 := checked (by decide +kernel)
private theorem p57529x0_1 : Sum (page 57529) 0 32 15964 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57529x1_2 : Sum (page 57529) 32 32 (-12820) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57529x0_2 : Sum (page 57529) 0 64 3144 := join (a:=0) (n:=32) (m:=32) (z:=15964) (w:=(-12820)) p57529x0_1 p57529x1_2
private theorem p57529x2_3 : Sum (page 57529) 64 32 (-16500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57529x3_4 : Sum (page 57529) 96 2 9728 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57529x2_4 : Sum (page 57529) 64 34 (-6772) := join (a:=64) (n:=32) (m:=2) (z:=(-16500)) (w:=9728) p57529x2_3 p57529x3_4
private theorem p57529x0_4 : Sum (page 57529) 0 98 (-3628) := join (a:=0) (n:=64) (m:=34) (z:=3144) (w:=(-6772)) p57529x0_2 p57529x2_4
private theorem r57529 : Mixed 57529 57530 := rect_one (certify (K:=173) (blocks:=98) (s:=169) (t:=(-3628)) (by decide +kernel) s57529x0_1 p57529x0_4 (by decide +kernel))
private theorem g57529 : Mixed 57530 57557 := from_sparse (skip_interval (n:=27) (w:=0x101202218401a02018100e020282006020581146020d9000a02038100602) (by decide +kernel))
private theorem s57557x0_1 : Sum (candidate 57557) 1 173 232 := checked (by decide +kernel)
private theorem p57557x0_1 : Sum (page 57557) 0 32 16004 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57557x1_2 : Sum (page 57557) 32 32 (-12925) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57557x0_2 : Sum (page 57557) 0 64 3079 := join (a:=0) (n:=32) (m:=32) (z:=16004) (w:=(-12925)) p57557x0_1 p57557x1_2
private theorem p57557x2_3 : Sum (page 57557) 64 32 (-16488) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57557x3_4 : Sum (page 57557) 96 2 9718 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57557x2_4 : Sum (page 57557) 64 34 (-6770) := join (a:=64) (n:=32) (m:=2) (z:=(-16488)) (w:=9718) p57557x2_3 p57557x3_4
private theorem p57557x0_4 : Sum (page 57557) 0 98 (-3691) := join (a:=0) (n:=64) (m:=34) (z:=3079) (w:=(-6770)) p57557x0_2 p57557x2_4
private theorem r57557 : Mixed 57557 57558 := rect_one (certify (K:=173) (blocks:=98) (s:=232) (t:=(-3691)) (by decide +kernel) s57557x0_1 p57557x0_4 (by decide +kernel))
private theorem g57557 : Mixed 57558 57559 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s57559x0_1 : Sum (candidate 57559) 1 173 235 := checked (by decide +kernel)
private theorem p57559x0_1 : Sum (page 57559) 0 32 16003 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57559x1_2 : Sum (page 57559) 32 32 (-12942) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57559x0_2 : Sum (page 57559) 0 64 3061 := join (a:=0) (n:=32) (m:=32) (z:=16003) (w:=(-12942)) p57559x0_1 p57559x1_2
private theorem p57559x2_3 : Sum (page 57559) 64 32 (-16473) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57559x3_4 : Sum (page 57559) 96 2 9718 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57559x2_4 : Sum (page 57559) 64 34 (-6755) := join (a:=64) (n:=32) (m:=2) (z:=(-16473)) (w:=9718) p57559x2_3 p57559x3_4
private theorem p57559x0_4 : Sum (page 57559) 0 98 (-3694) := join (a:=0) (n:=64) (m:=34) (z:=3061) (w:=(-6755)) p57559x0_2 p57559x2_4
private theorem r57559 : Mixed 57559 57560 := rect_one (certify (K:=173) (blocks:=98) (s:=235) (t:=(-3694)) (by decide +kernel) s57559x0_1 p57559x0_4 (by decide +kernel))
private theorem g57559 : Mixed 57560 57571 := from_sparse (skip_interval (n:=11) (w:=0x82e20018080a04058080608) (by decide +kernel))
private theorem s57571x0_1 : Sum (candidate 57571) 1 173 203 := checked (by decide +kernel)
private theorem p57571x0_1 : Sum (page 57571) 0 32 15954 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57571x1_2 : Sum (page 57571) 32 32 (-12863) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57571x0_2 : Sum (page 57571) 0 64 3091 := join (a:=0) (n:=32) (m:=32) (z:=15954) (w:=(-12863)) p57571x0_1 p57571x1_2
private theorem p57571x2_3 : Sum (page 57571) 64 32 (-16480) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57571x3_4 : Sum (page 57571) 96 2 9727 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57571x2_4 : Sum (page 57571) 64 34 (-6753) := join (a:=64) (n:=32) (m:=2) (z:=(-16480)) (w:=9727) p57571x2_3 p57571x3_4
private theorem p57571x0_4 : Sum (page 57571) 0 98 (-3662) := join (a:=0) (n:=64) (m:=34) (z:=3091) (w:=(-6753)) p57571x0_2 p57571x2_4
private theorem r57571 : Mixed 57571 57572 := rect_one (certify (K:=173) (blocks:=98) (s:=203) (t:=(-3662)) (by decide +kernel) s57571x0_1 p57571x0_4 (by decide +kernel))
private theorem g57571 : Mixed 57572 57587 := from_sparse (skip_interval (n:=15) (w:=0x806102c8088e04018081a080c8081204) (by decide +kernel))
private theorem s57587x0_1 : Sum (candidate 57587) 1 173 179 := checked (by decide +kernel)
private theorem p57587x0_1 : Sum (page 57587) 0 32 16006 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57587x1_2 : Sum (page 57587) 32 32 (-12968) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57587x0_2 : Sum (page 57587) 0 64 3038 := join (a:=0) (n:=32) (m:=32) (z:=16006) (w:=(-12968)) p57587x0_1 p57587x1_2
private theorem p57587x2_3 : Sum (page 57587) 64 32 (-16404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57587x3_4 : Sum (page 57587) 96 2 9728 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57587x2_4 : Sum (page 57587) 64 34 (-6676) := join (a:=64) (n:=32) (m:=2) (z:=(-16404)) (w:=9728) p57587x2_3 p57587x3_4
private theorem p57587x0_4 : Sum (page 57587) 0 98 (-3638) := join (a:=0) (n:=64) (m:=34) (z:=3038) (w:=(-6676)) p57587x0_2 p57587x2_4
private theorem r57587 : Mixed 57587 57588 := rect_one (certify (K:=173) (blocks:=98) (s:=179) (t:=(-3638)) (by decide +kernel) s57587x0_1 p57587x0_4 (by decide +kernel))
private theorem g57587 : Mixed 57588 57593 := from_sparse (skip_interval (n:=5) (w:=0x8278080e04) (by decide +kernel))
private theorem s57593x0_1 : Sum (candidate 57593) 1 173 133 := checked (by decide +kernel)
private theorem p57593x0_1 : Sum (page 57593) 0 32 15970 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57593x1_2 : Sum (page 57593) 32 32 (-12909) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57593x0_2 : Sum (page 57593) 0 64 3061 := join (a:=0) (n:=32) (m:=32) (z:=15970) (w:=(-12909)) p57593x0_1 p57593x1_2
private theorem p57593x2_3 : Sum (page 57593) 64 32 (-16376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57593x3_4 : Sum (page 57593) 96 2 9723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57593x2_4 : Sum (page 57593) 64 34 (-6653) := join (a:=64) (n:=32) (m:=2) (z:=(-16376)) (w:=9723) p57593x2_3 p57593x3_4
private theorem p57593x0_4 : Sum (page 57593) 0 98 (-3592) := join (a:=0) (n:=64) (m:=34) (z:=3061) (w:=(-6653)) p57593x0_2 p57593x2_4
private theorem r57593 : Mixed 57593 57594 := rect_one (certify (K:=173) (blocks:=98) (s:=133) (t:=(-3592)) (by decide +kernel) s57593x0_1 p57593x0_4 (by decide +kernel))
private theorem g57593 : Mixed 57594 57601 := from_sparse (skip_interval (n:=7) (w:=0x385de02018100a02) (by decide +kernel))
private theorem s57601x0_1 : Sum (candidate 57601) 1 172 168 := checked (by decide +kernel)
private theorem p57601x0_1 : Sum (page 57601) 0 32 15982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57601x1_2 : Sum (page 57601) 32 32 (-12961) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57601x0_2 : Sum (page 57601) 0 64 3021 := join (a:=0) (n:=32) (m:=32) (z:=15982) (w:=(-12961)) p57601x0_1 p57601x1_2
private theorem p57601x2_3 : Sum (page 57601) 64 32 (-16350) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57601x3_4 : Sum (page 57601) 96 2 9722 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57601x2_4 : Sum (page 57601) 64 34 (-6628) := join (a:=64) (n:=32) (m:=2) (z:=(-16350)) (w:=9722) p57601x2_3 p57601x3_4
private theorem p57601x0_4 : Sum (page 57601) 0 98 (-3607) := join (a:=0) (n:=64) (m:=34) (z:=3021) (w:=(-6628)) p57601x0_2 p57601x2_4
private theorem r57601 : Mixed 57601 57602 := rect_one (certify (K:=172) (blocks:=98) (s:=168) (t:=(-3607)) (by decide +kernel) s57601x0_1 p57601x0_4 (by decide +kernel))
private theorem g57601 : Mixed 57602 57637 := from_sparse (skip_interval (n:=35) (w:=0x100a02018800e020581012023e8203a02018113a02038400602088106a02048201602028100602) (by decide +kernel))
private theorem s57637x0_1 : Sum (candidate 57637) 1 172 70 := checked (by decide +kernel)
private theorem p57637x0_1 : Sum (page 57637) 0 32 15973 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57637x1_2 : Sum (page 57637) 32 32 (-12838) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57637x0_2 : Sum (page 57637) 0 64 3135 := join (a:=0) (n:=32) (m:=32) (z:=15973) (w:=(-12838)) p57637x0_1 p57637x1_2
private theorem p57637x2_3 : Sum (page 57637) 64 32 (-16373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57637x3_4 : Sum (page 57637) 96 2 9729 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57637x2_4 : Sum (page 57637) 64 34 (-6644) := join (a:=64) (n:=32) (m:=2) (z:=(-16373)) (w:=9729) p57637x2_3 p57637x3_4
private theorem p57637x0_4 : Sum (page 57637) 0 98 (-3509) := join (a:=0) (n:=64) (m:=34) (z:=3135) (w:=(-6644)) p57637x0_2 p57637x2_4
private theorem r57637 : Mixed 57637 57638 := rect_one (certify (K:=172) (blocks:=98) (s:=70) (t:=(-3509)) (by decide +kernel) s57637x0_1 p57637x0_4 (by decide +kernel))
private theorem g57637 : Mixed 57638 57641 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s57641x0_1 : Sum (candidate 57641) 1 172 25 := checked (by decide +kernel)
private theorem p57641x0_1 : Sum (page 57641) 0 32 15985 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57641x1_2 : Sum (page 57641) 32 32 (-12821) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57641x0_2 : Sum (page 57641) 0 64 3164 := join (a:=0) (n:=32) (m:=32) (z:=15985) (w:=(-12821)) p57641x0_1 p57641x1_2
private theorem p57641x2_3 : Sum (page 57641) 64 32 (-16366) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57641x3_4 : Sum (page 57641) 96 2 9738 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57641x2_4 : Sum (page 57641) 64 34 (-6628) := join (a:=64) (n:=32) (m:=2) (z:=(-16366)) (w:=9738) p57641x2_3 p57641x3_4
private theorem p57641x0_4 : Sum (page 57641) 0 98 (-3464) := join (a:=0) (n:=64) (m:=34) (z:=3164) (w:=(-6628)) p57641x0_2 p57641x2_4
private theorem r57641 : Mixed 57641 57642 := rect_one (certify (K:=172) (blocks:=98) (s:=25) (t:=(-3464)) (by decide +kernel) s57641x0_1 p57641x0_4 (by decide +kernel))
private theorem g57641 : Mixed 57642 57649 := from_sparse (skip_interval (n:=7) (w:=0x4022020d8107602) (by decide +kernel))
private theorem s57649x0_1 : Sum (candidate 57649) 1 172 34 := checked (by decide +kernel)
private theorem p57649x0_1 : Sum (page 57649) 0 32 15970 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57649x1_2 : Sum (page 57649) 32 32 (-12820) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57649x0_2 : Sum (page 57649) 0 64 3150 := join (a:=0) (n:=32) (m:=32) (z:=15970) (w:=(-12820)) p57649x0_1 p57649x1_2
private theorem p57649x2_3 : Sum (page 57649) 64 32 (-16362) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57649x3_4 : Sum (page 57649) 96 2 9739 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57649x2_4 : Sum (page 57649) 64 34 (-6623) := join (a:=64) (n:=32) (m:=2) (z:=(-16362)) (w:=9739) p57649x2_3 p57649x3_4
private theorem p57649x0_4 : Sum (page 57649) 0 98 (-3473) := join (a:=0) (n:=64) (m:=34) (z:=3150) (w:=(-6623)) p57649x0_2 p57649x2_4
private theorem r57649 : Mixed 57649 57650 := rect_one (certify (K:=172) (blocks:=98) (s:=34) (t:=(-3473)) (by decide +kernel) s57649x0_1 p57649x0_4 (by decide +kernel))
private theorem g57649 : Mixed 57650 57653 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s57653x0_1 : Sum (candidate 57653) 1 172 16 := checked (by decide +kernel)
private theorem p57653x0_1 : Sum (page 57653) 0 32 15976 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57653x1_2 : Sum (page 57653) 32 32 (-12787) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57653x0_2 : Sum (page 57653) 0 64 3189 := join (a:=0) (n:=32) (m:=32) (z:=15976) (w:=(-12787)) p57653x0_1 p57653x1_2
private theorem p57653x2_3 : Sum (page 57653) 64 32 (-16377) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57653x3_4 : Sum (page 57653) 96 2 9733 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57653x2_4 : Sum (page 57653) 64 34 (-6644) := join (a:=64) (n:=32) (m:=2) (z:=(-16377)) (w:=9733) p57653x2_3 p57653x3_4
private theorem p57653x0_4 : Sum (page 57653) 0 98 (-3455) := join (a:=0) (n:=64) (m:=34) (z:=3189) (w:=(-6644)) p57653x0_2 p57653x2_4
private theorem r57653 : Mixed 57653 57654 := rect_one (certify (K:=172) (blocks:=98) (s:=16) (t:=(-3455)) (by decide +kernel) s57653x0_1 p57653x0_4 (by decide +kernel))
private theorem g57653 : Mixed 57654 57667 := from_sparse (skip_interval (n:=13) (w:=0x2029001202368100e02018200a02) (by decide +kernel))
private theorem s57667x0_1 : Sum (candidate 57667) 1 172 44 := checked (by decide +kernel)
private theorem p57667x0_1 : Sum (page 57667) 0 32 15949 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57667x1_2 : Sum (page 57667) 32 32 (-12768) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57667x0_2 : Sum (page 57667) 0 64 3181 := join (a:=0) (n:=32) (m:=32) (z:=15949) (w:=(-12768)) p57667x0_1 p57667x1_2
private theorem p57667x2_3 : Sum (page 57667) 64 32 (-16388) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57667x3_4 : Sum (page 57667) 96 2 9724 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57667x2_4 : Sum (page 57667) 64 34 (-6664) := join (a:=64) (n:=32) (m:=2) (z:=(-16388)) (w:=9724) p57667x2_3 p57667x3_4
private theorem p57667x0_4 : Sum (page 57667) 0 98 (-3483) := join (a:=0) (n:=64) (m:=34) (z:=3181) (w:=(-6664)) p57667x0_2 p57667x2_4
private theorem r57667 : Mixed 57667 57668 := rect_one (certify (K:=172) (blocks:=98) (s:=44) (t:=(-3483)) (by decide +kernel) s57667x0_1 p57667x0_4 (by decide +kernel))
private theorem g57667 : Mixed 57668 57679 := from_sparse (skip_interval (n:=11) (w:=0x91204018086208328080604) (by decide +kernel))
private theorem s57679x0_1 : Sum (candidate 57679) 1 172 84 := checked (by decide +kernel)
private theorem p57679x0_1 : Sum (page 57679) 0 32 15948 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57679x1_2 : Sum (page 57679) 32 32 (-12814) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57679x0_2 : Sum (page 57679) 0 64 3134 := join (a:=0) (n:=32) (m:=32) (z:=15948) (w:=(-12814)) p57679x0_1 p57679x1_2
private theorem p57679x2_3 : Sum (page 57679) 64 32 (-16379) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57679x3_4 : Sum (page 57679) 96 2 9722 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57679x2_4 : Sum (page 57679) 64 34 (-6657) := join (a:=64) (n:=32) (m:=2) (z:=(-16379)) (w:=9722) p57679x2_3 p57679x3_4
private theorem p57679x0_4 : Sum (page 57679) 0 98 (-3523) := join (a:=0) (n:=64) (m:=34) (z:=3134) (w:=(-6657)) p57679x0_2 p57679x2_4
private theorem r57679 : Mixed 57679 57680 := rect_one (certify (K:=172) (blocks:=98) (s:=84) (t:=(-3523)) (by decide +kernel) s57679x0_1 p57679x0_4 (by decide +kernel))
private theorem g57679 : Mixed 57680 57689 := from_sparse (skip_interval (n:=9) (w:=0x8018080a04128081210) (by decide +kernel))
private theorem s57689x0_1 : Sum (candidate 57689) 1 172 95 := checked (by decide +kernel)
private theorem p57689x0_1 : Sum (page 57689) 0 32 15930 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57689x1_2 : Sum (page 57689) 32 32 (-12820) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57689x0_2 : Sum (page 57689) 0 64 3110 := join (a:=0) (n:=32) (m:=32) (z:=15930) (w:=(-12820)) p57689x0_1 p57689x1_2
private theorem p57689x2_3 : Sum (page 57689) 64 32 (-16358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57689x3_4 : Sum (page 57689) 96 2 9714 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57689x2_4 : Sum (page 57689) 64 34 (-6644) := join (a:=64) (n:=32) (m:=2) (z:=(-16358)) (w:=9714) p57689x2_3 p57689x3_4
private theorem p57689x0_4 : Sum (page 57689) 0 98 (-3534) := join (a:=0) (n:=64) (m:=34) (z:=3110) (w:=(-6644)) p57689x0_2 p57689x2_4
private theorem r57689 : Mixed 57689 57690 := rect_one (certify (K:=172) (blocks:=98) (s:=95) (t:=(-3534)) (by decide +kernel) s57689x0_1 p57689x0_4 (by decide +kernel))
private theorem g57689 : Mixed 57690 57697 := from_sparse (skip_interval (n:=7) (w:=0x800a02018103e02) (by decide +kernel))
private theorem s57697x0_1 : Sum (candidate 57697) 1 172 100 := checked (by decide +kernel)
private theorem p57697x0_1 : Sum (page 57697) 0 32 15929 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57697x1_2 : Sum (page 57697) 32 32 (-12838) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57697x0_2 : Sum (page 57697) 0 64 3091 := join (a:=0) (n:=32) (m:=32) (z:=15929) (w:=(-12838)) p57697x0_1 p57697x1_2
private theorem p57697x2_3 : Sum (page 57697) 64 32 (-16347) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57697x3_4 : Sum (page 57697) 96 2 9717 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57697x2_4 : Sum (page 57697) 64 34 (-6630) := join (a:=64) (n:=32) (m:=2) (z:=(-16347)) (w:=9717) p57697x2_3 p57697x3_4
private theorem p57697x0_4 : Sum (page 57697) 0 98 (-3539) := join (a:=0) (n:=64) (m:=34) (z:=3091) (w:=(-6630)) p57697x0_2 p57697x2_4
private theorem r57697 : Mixed 57697 57698 := rect_one (certify (K:=172) (blocks:=98) (s:=100) (t:=(-3539)) (by decide +kernel) s57697x0_1 p57697x0_4 (by decide +kernel))
private theorem g57697 : Mixed 57698 57709 := from_sparse (skip_interval (n:=11) (w:=0x101a02018202602038103602) (by decide +kernel))
private theorem s57709x0_1 : Sum (candidate 57709) 1 172 99 := checked (by decide +kernel)
private theorem p57709x0_1 : Sum (page 57709) 0 32 15954 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57709x1_2 : Sum (page 57709) 32 32 (-12875) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57709x0_2 : Sum (page 57709) 0 64 3079 := join (a:=0) (n:=32) (m:=32) (z:=15954) (w:=(-12875)) p57709x0_1 p57709x1_2
private theorem p57709x2_3 : Sum (page 57709) 64 32 (-16338) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57709x3_4 : Sum (page 57709) 96 2 9721 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57709x2_4 : Sum (page 57709) 64 34 (-6617) := join (a:=64) (n:=32) (m:=2) (z:=(-16338)) (w:=9721) p57709x2_3 p57709x3_4
private theorem p57709x0_4 : Sum (page 57709) 0 98 (-3538) := join (a:=0) (n:=64) (m:=34) (z:=3079) (w:=(-6617)) p57709x0_2 p57709x2_4
private theorem r57709 : Mixed 57709 57710 := rect_one (certify (K:=172) (blocks:=98) (s:=99) (t:=(-3538)) (by decide +kernel) s57709x0_1 p57709x0_4 (by decide +kernel))
private theorem g57709 : Mixed 57710 57713 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s57713x0_1 : Sum (candidate 57713) 1 172 91 := checked (by decide +kernel)
private theorem p57713x0_1 : Sum (page 57713) 0 32 15970 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57713x1_2 : Sum (page 57713) 32 32 (-12882) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57713x0_2 : Sum (page 57713) 0 64 3088 := join (a:=0) (n:=32) (m:=32) (z:=15970) (w:=(-12882)) p57713x0_1 p57713x1_2
private theorem p57713x2_3 : Sum (page 57713) 64 32 (-16340) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57713x3_4 : Sum (page 57713) 96 2 9722 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57713x2_4 : Sum (page 57713) 64 34 (-6618) := join (a:=64) (n:=32) (m:=2) (z:=(-16340)) (w:=9722) p57713x2_3 p57713x3_4
private theorem p57713x0_4 : Sum (page 57713) 0 98 (-3530) := join (a:=0) (n:=64) (m:=34) (z:=3088) (w:=(-6618)) p57713x0_2 p57713x2_4
private theorem r57713 : Mixed 57713 57714 := rect_one (certify (K:=172) (blocks:=98) (s:=91) (t:=(-3530)) (by decide +kernel) s57713x0_1 p57713x0_4 (by decide +kernel))
private theorem g57713 : Mixed 57714 57719 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s57719x0_1 : Sum (candidate 57719) 1 172 105 := checked (by decide +kernel)
private theorem p57719x0_1 : Sum (page 57719) 0 32 15976 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57719x1_2 : Sum (page 57719) 32 32 (-12903) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57719x0_2 : Sum (page 57719) 0 64 3073 := join (a:=0) (n:=32) (m:=32) (z:=15976) (w:=(-12903)) p57719x0_1 p57719x1_2
private theorem p57719x2_3 : Sum (page 57719) 64 32 (-16338) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57719x3_4 : Sum (page 57719) 96 2 9721 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57719x2_4 : Sum (page 57719) 64 34 (-6617) := join (a:=64) (n:=32) (m:=2) (z:=(-16338)) (w:=9721) p57719x2_3 p57719x3_4
private theorem p57719x0_4 : Sum (page 57719) 0 98 (-3544) := join (a:=0) (n:=64) (m:=34) (z:=3073) (w:=(-6617)) p57719x0_2 p57719x2_4
private theorem r57719 : Mixed 57719 57720 := rect_one (certify (K:=172) (blocks:=98) (s:=105) (t:=(-3544)) (by decide +kernel) s57719x0_1 p57719x0_4 (by decide +kernel))
private theorem g57719 : Mixed 57720 57727 := from_sparse (skip_interval (n:=7) (w:=0x83204018098a08) (by decide +kernel))
private theorem s57727x0_1 : Sum (candidate 57727) 1 172 192 := checked (by decide +kernel)
private theorem p57727x0_1 : Sum (page 57727) 0 32 15983 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57727x1_2 : Sum (page 57727) 32 32 (-12942) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57727x0_2 : Sum (page 57727) 0 64 3041 := join (a:=0) (n:=32) (m:=32) (z:=15983) (w:=(-12942)) p57727x0_1 p57727x1_2
private theorem p57727x2_3 : Sum (page 57727) 64 32 (-16382) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57727x3_4 : Sum (page 57727) 96 2 9710 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57727x2_4 : Sum (page 57727) 64 34 (-6672) := join (a:=64) (n:=32) (m:=2) (z:=(-16382)) (w:=9710) p57727x2_3 p57727x3_4
private theorem p57727x0_4 : Sum (page 57727) 0 98 (-3631) := join (a:=0) (n:=64) (m:=34) (z:=3041) (w:=(-6672)) p57727x0_2 p57727x2_4
private theorem r57727 : Mixed 57727 57728 := rect_one (certify (K:=172) (blocks:=98) (s:=192) (t:=(-3631)) (by decide +kernel) s57727x0_1 p57727x0_4 (by decide +kernel))
private theorem g57727 : Mixed 57728 57731 := from_sparse (skip_interval (n:=3) (w:=0x80680) (by decide +kernel))
private theorem s57731x0_1 : Sum (candidate 57731) 1 172 200 := checked (by decide +kernel)
private theorem p57731x0_1 : Sum (page 57731) 0 32 15968 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57731x1_2 : Sum (page 57731) 32 32 (-12923) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57731x0_2 : Sum (page 57731) 0 64 3045 := join (a:=0) (n:=32) (m:=32) (z:=15968) (w:=(-12923)) p57731x0_1 p57731x1_2
private theorem p57731x2_3 : Sum (page 57731) 64 32 (-16400) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57731x3_4 : Sum (page 57731) 96 2 9716 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57731x2_4 : Sum (page 57731) 64 34 (-6684) := join (a:=64) (n:=32) (m:=2) (z:=(-16400)) (w:=9716) p57731x2_3 p57731x3_4
private theorem p57731x0_4 : Sum (page 57731) 0 98 (-3639) := join (a:=0) (n:=64) (m:=34) (z:=3045) (w:=(-6684)) p57731x0_2 p57731x2_4
private theorem r57731 : Mixed 57731 57732 := rect_one (certify (K:=172) (blocks:=98) (s:=200) (t:=(-3639)) (by decide +kernel) s57731x0_1 p57731x0_4 (by decide +kernel))
private theorem g57731 : Mixed 57732 57737 := from_sparse (skip_interval (n:=5) (w:=0x8048081a04) (by decide +kernel))
private theorem s57737x0_1 : Sum (candidate 57737) 1 172 249 := checked (by decide +kernel)
private theorem p57737x0_1 : Sum (page 57737) 0 32 15939 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57737x1_2 : Sum (page 57737) 32 32 (-12916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57737x0_2 : Sum (page 57737) 0 64 3023 := join (a:=0) (n:=32) (m:=32) (z:=15939) (w:=(-12916)) p57737x0_1 p57737x1_2
private theorem p57737x2_3 : Sum (page 57737) 64 32 (-16422) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57737x3_4 : Sum (page 57737) 96 2 9711 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57737x2_4 : Sum (page 57737) 64 34 (-6711) := join (a:=64) (n:=32) (m:=2) (z:=(-16422)) (w:=9711) p57737x2_3 p57737x3_4
private theorem p57737x0_4 : Sum (page 57737) 0 98 (-3688) := join (a:=0) (n:=64) (m:=34) (z:=3023) (w:=(-6711)) p57737x0_2 p57737x2_4
private theorem r57737 : Mixed 57737 57738 := rect_one (certify (K:=172) (blocks:=98) (s:=249) (t:=(-3688)) (by decide +kernel) s57737x0_1 p57737x0_4 (by decide +kernel))
private theorem g57737 : Mixed 57738 57751 := from_sparse (skip_interval (n:=13) (w:=0x2088100602028400e02018101602) (by decide +kernel))
private theorem s57751x0_1 : Sum (candidate 57751) 1 172 214 := checked (by decide +kernel)
private theorem p57751x0_1 : Sum (page 57751) 0 32 15921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57751x1_2 : Sum (page 57751) 32 32 (-12892) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57751x0_2 : Sum (page 57751) 0 64 3029 := join (a:=0) (n:=32) (m:=32) (z:=15921) (w:=(-12892)) p57751x0_1 p57751x1_2
private theorem p57751x2_3 : Sum (page 57751) 64 32 (-16391) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57751x3_4 : Sum (page 57751) 96 2 9709 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57751x2_4 : Sum (page 57751) 64 34 (-6682) := join (a:=64) (n:=32) (m:=2) (z:=(-16391)) (w:=9709) p57751x2_3 p57751x3_4
private theorem p57751x0_4 : Sum (page 57751) 0 98 (-3653) := join (a:=0) (n:=64) (m:=34) (z:=3029) (w:=(-6682)) p57751x0_2 p57751x2_4
private theorem r57751 : Mixed 57751 57752 := rect_one (certify (K:=172) (blocks:=98) (s:=214) (t:=(-3653)) (by decide +kernel) s57751x0_1 p57751x0_4 (by decide +kernel))
private theorem g57751 : Mixed 57752 57773 := from_sparse (skip_interval (n:=21) (w:=0x40480852081e8080604178081620018080e0402808a208) (by decide +kernel))
private theorem s57773x0_1 : Sum (candidate 57773) 1 172 215 := checked (by decide +kernel)
private theorem p57773x0_1 : Sum (page 57773) 0 32 15927 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57773x1_2 : Sum (page 57773) 32 32 (-12883) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57773x0_2 : Sum (page 57773) 0 64 3044 := join (a:=0) (n:=32) (m:=32) (z:=15927) (w:=(-12883)) p57773x0_1 p57773x1_2
private theorem p57773x2_3 : Sum (page 57773) 64 32 (-16404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57773x3_4 : Sum (page 57773) 96 2 9706 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57773x2_4 : Sum (page 57773) 64 34 (-6698) := join (a:=64) (n:=32) (m:=2) (z:=(-16404)) (w:=9706) p57773x2_3 p57773x3_4
private theorem p57773x0_4 : Sum (page 57773) 0 98 (-3654) := join (a:=0) (n:=64) (m:=34) (z:=3044) (w:=(-6698)) p57773x0_2 p57773x2_4
private theorem r57773 : Mixed 57773 57774 := rect_one (certify (K:=172) (blocks:=98) (s:=215) (t:=(-3654)) (by decide +kernel) s57773x0_1 p57773x0_4 (by decide +kernel))
private theorem g57773 : Mixed 57774 57781 := from_sparse (skip_interval (n:=7) (w:=0x102602018403202) (by decide +kernel))
private theorem s57781x0_1 : Sum (candidate 57781) 1 172 193 := checked (by decide +kernel)
private theorem p57781x0_1 : Sum (page 57781) 0 32 15957 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57781x1_2 : Sum (page 57781) 32 32 (-12916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57781x0_2 : Sum (page 57781) 0 64 3041 := join (a:=0) (n:=32) (m:=32) (z:=15957) (w:=(-12916)) p57781x0_1 p57781x1_2
private theorem p57781x2_3 : Sum (page 57781) 64 32 (-16371) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57781x3_4 : Sum (page 57781) 96 2 9698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57781x2_4 : Sum (page 57781) 64 34 (-6673) := join (a:=64) (n:=32) (m:=2) (z:=(-16371)) (w:=9698) p57781x2_3 p57781x3_4
private theorem p57781x0_4 : Sum (page 57781) 0 98 (-3632) := join (a:=0) (n:=64) (m:=34) (z:=3041) (w:=(-6673)) p57781x0_2 p57781x2_4
private theorem r57781 : Mixed 57781 57782 := rect_one (certify (K:=172) (blocks:=98) (s:=193) (t:=(-3632)) (by decide +kernel) s57781x0_1 p57781x0_4 (by decide +kernel))
private theorem g57781 : Mixed 57782 57787 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s57787x0_1 : Sum (candidate 57787) 1 172 185 := checked (by decide +kernel)
private theorem p57787x0_1 : Sum (page 57787) 0 32 15924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57787x1_2 : Sum (page 57787) 32 32 (-12850) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57787x0_2 : Sum (page 57787) 0 64 3074 := join (a:=0) (n:=32) (m:=32) (z:=15924) (w:=(-12850)) p57787x0_1 p57787x1_2
private theorem p57787x2_3 : Sum (page 57787) 64 32 (-16398) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57787x3_4 : Sum (page 57787) 96 2 9700 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57787x2_4 : Sum (page 57787) 64 34 (-6698) := join (a:=64) (n:=32) (m:=2) (z:=(-16398)) (w:=9700) p57787x2_3 p57787x3_4
private theorem p57787x0_4 : Sum (page 57787) 0 98 (-3624) := join (a:=0) (n:=64) (m:=34) (z:=3074) (w:=(-6698)) p57787x0_2 p57787x2_4
private theorem r57787 : Mixed 57787 57788 := rect_one (certify (K:=172) (blocks:=98) (s:=185) (t:=(-3624)) (by decide +kernel) s57787x0_1 p57787x0_4 (by decide +kernel))
private theorem g57787 : Mixed 57788 57791 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s57791x0_1 : Sum (candidate 57791) 1 172 135 := checked (by decide +kernel)
private theorem p57791x0_1 : Sum (page 57791) 0 32 15918 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57791x1_2 : Sum (page 57791) 32 32 (-12811) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57791x0_2 : Sum (page 57791) 0 64 3107 := join (a:=0) (n:=32) (m:=32) (z:=15918) (w:=(-12811)) p57791x0_1 p57791x1_2
private theorem p57791x2_3 : Sum (page 57791) 64 32 (-16377) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57791x3_4 : Sum (page 57791) 96 2 9696 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57791x2_4 : Sum (page 57791) 64 34 (-6681) := join (a:=64) (n:=32) (m:=2) (z:=(-16377)) (w:=9696) p57791x2_3 p57791x3_4
private theorem p57791x0_4 : Sum (page 57791) 0 98 (-3574) := join (a:=0) (n:=64) (m:=34) (z:=3107) (w:=(-6681)) p57791x0_2 p57791x2_4
private theorem r57791 : Mixed 57791 57792 := rect_one (certify (K:=172) (blocks:=98) (s:=135) (t:=(-3574)) (by decide +kernel) s57791x0_1 p57791x0_4 (by decide +kernel))
private theorem g57791 : Mixed 57792 57793 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s57793x0_1 : Sum (candidate 57793) 1 172 144 := checked (by decide +kernel)
private theorem p57793x0_1 : Sum (page 57793) 0 32 15927 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57793x1_2 : Sum (page 57793) 32 32 (-12809) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57793x0_2 : Sum (page 57793) 0 64 3118 := join (a:=0) (n:=32) (m:=32) (z:=15927) (w:=(-12809)) p57793x0_1 p57793x1_2
private theorem p57793x2_3 : Sum (page 57793) 64 32 (-16398) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57793x3_4 : Sum (page 57793) 96 2 9697 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57793x2_4 : Sum (page 57793) 64 34 (-6701) := join (a:=64) (n:=32) (m:=2) (z:=(-16398)) (w:=9697) p57793x2_3 p57793x3_4
private theorem p57793x0_4 : Sum (page 57793) 0 98 (-3583) := join (a:=0) (n:=64) (m:=34) (z:=3118) (w:=(-6701)) p57793x0_2 p57793x2_4
private theorem r57793 : Mixed 57793 57794 := rect_one (certify (K:=172) (blocks:=98) (s:=144) (t:=(-3583)) (by decide +kernel) s57793x0_1 p57793x0_4 (by decide +kernel))
private theorem g57793 : Mixed 57794 57803 := from_sparse (skip_interval (n:=9) (w:=0x2018200e020e8100602) (by decide +kernel))
private theorem s57803x0_1 : Sum (candidate 57803) 1 172 142 := checked (by decide +kernel)
private theorem p57803x0_1 : Sum (page 57803) 0 32 15940 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57803x1_2 : Sum (page 57803) 32 32 (-12780) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57803x0_2 : Sum (page 57803) 0 64 3160 := join (a:=0) (n:=32) (m:=32) (z:=15940) (w:=(-12780)) p57803x0_1 p57803x1_2
private theorem p57803x2_3 : Sum (page 57803) 64 32 (-16431) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57803x3_4 : Sum (page 57803) 96 2 9690 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57803x2_4 : Sum (page 57803) 64 34 (-6741) := join (a:=64) (n:=32) (m:=2) (z:=(-16431)) (w:=9690) p57803x2_3 p57803x3_4
private theorem p57803x0_4 : Sum (page 57803) 0 98 (-3581) := join (a:=0) (n:=64) (m:=34) (z:=3160) (w:=(-6741)) p57803x0_2 p57803x2_4
private theorem r57803 : Mixed 57803 57804 := rect_one (certify (K:=172) (blocks:=98) (s:=142) (t:=(-3581)) (by decide +kernel) s57803x0_1 p57803x0_4 (by decide +kernel))
private theorem g57803 : Mixed 57804 57809 := from_sparse (skip_interval (n:=5) (w:=0x100d8080a04) (by decide +kernel))
private theorem s57809x0_1 : Sum (candidate 57809) 1 172 194 := checked (by decide +kernel)
private theorem p57809x0_1 : Sum (page 57809) 0 32 15950 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57809x1_2 : Sum (page 57809) 32 32 (-12805) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57809x0_2 : Sum (page 57809) 0 64 3145 := join (a:=0) (n:=32) (m:=32) (z:=15950) (w:=(-12805)) p57809x0_1 p57809x1_2
private theorem p57809x2_3 : Sum (page 57809) 64 32 (-16468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57809x3_4 : Sum (page 57809) 96 2 9690 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57809x2_4 : Sum (page 57809) 64 34 (-6778) := join (a:=64) (n:=32) (m:=2) (z:=(-16468)) (w:=9690) p57809x2_3 p57809x3_4
private theorem p57809x0_4 : Sum (page 57809) 0 98 (-3633) := join (a:=0) (n:=64) (m:=34) (z:=3145) (w:=(-6778)) p57809x0_2 p57809x2_4
private theorem r57809 : Mixed 57809 57810 := rect_one (certify (K:=172) (blocks:=98) (s:=194) (t:=(-3633)) (by decide +kernel) s57809x0_1 p57809x0_4 (by decide +kernel))
private theorem g57809 : Mixed 57810 57829 := from_sparse (skip_interval (n:=19) (w:=0x100e02048806a02218100602088200a02018101a02) (by decide +kernel))
private theorem s57829x0_1 : Sum (candidate 57829) 1 172 189 := checked (by decide +kernel)
private theorem p57829x0_1 : Sum (page 57829) 0 32 15887 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57829x1_2 : Sum (page 57829) 32 32 (-12746) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57829x0_2 : Sum (page 57829) 0 64 3141 := join (a:=0) (n:=32) (m:=32) (z:=15887) (w:=(-12746)) p57829x0_1 p57829x1_2
private theorem p57829x2_3 : Sum (page 57829) 64 32 (-16453) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57829x3_4 : Sum (page 57829) 96 2 9684 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57829x2_4 : Sum (page 57829) 64 34 (-6769) := join (a:=64) (n:=32) (m:=2) (z:=(-16453)) (w:=9684) p57829x2_3 p57829x3_4
private theorem p57829x0_4 : Sum (page 57829) 0 98 (-3628) := join (a:=0) (n:=64) (m:=34) (z:=3141) (w:=(-6769)) p57829x0_2 p57829x2_4
private theorem r57829 : Mixed 57829 57830 := rect_one (certify (K:=172) (blocks:=98) (s:=189) (t:=(-3628)) (by decide +kernel) s57829x0_1 p57829x0_4 (by decide +kernel))
private theorem g57829 : Mixed 57830 57839 := from_sparse (skip_interval (n:=9) (w:=0x2018100a024b8200602) (by decide +kernel))
private theorem s57839x0_1 : Sum (candidate 57839) 1 172 161 := checked (by decide +kernel)
private theorem p57839x0_1 : Sum (page 57839) 0 32 15939 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57839x1_2 : Sum (page 57839) 32 32 (-12817) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57839x0_2 : Sum (page 57839) 0 64 3122 := join (a:=0) (n:=32) (m:=32) (z:=15939) (w:=(-12817)) p57839x0_1 p57839x1_2
private theorem p57839x2_3 : Sum (page 57839) 64 32 (-16406) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57839x3_4 : Sum (page 57839) 96 2 9684 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57839x2_4 : Sum (page 57839) 64 34 (-6722) := join (a:=64) (n:=32) (m:=2) (z:=(-16406)) (w:=9684) p57839x2_3 p57839x3_4
private theorem p57839x0_4 : Sum (page 57839) 0 98 (-3600) := join (a:=0) (n:=64) (m:=34) (z:=3122) (w:=(-6722)) p57839x0_2 p57839x2_4
private theorem r57839 : Mixed 57839 57840 := rect_one (certify (K:=172) (blocks:=98) (s:=161) (t:=(-3600)) (by decide +kernel) s57839x0_1 p57839x0_4 (by decide +kernel))
private theorem g57839 : Mixed 57840 57847 := from_sparse (skip_interval (n:=7) (w:=0x80a04048080e10) (by decide +kernel))
private theorem s57847x0_1 : Sum (candidate 57847) 1 172 129 := checked (by decide +kernel)
private theorem p57847x0_1 : Sum (page 57847) 0 32 15948 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57847x1_2 : Sum (page 57847) 32 32 (-12826) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57847x0_2 : Sum (page 57847) 0 64 3122 := join (a:=0) (n:=32) (m:=32) (z:=15948) (w:=(-12826)) p57847x0_1 p57847x1_2
private theorem p57847x2_3 : Sum (page 57847) 64 32 (-16368) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57847x3_4 : Sum (page 57847) 96 2 9678 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57847x2_4 : Sum (page 57847) 64 34 (-6690) := join (a:=64) (n:=32) (m:=2) (z:=(-16368)) (w:=9678) p57847x2_3 p57847x3_4
private theorem p57847x0_4 : Sum (page 57847) 0 98 (-3568) := join (a:=0) (n:=64) (m:=34) (z:=3122) (w:=(-6690)) p57847x0_2 p57847x2_4
private theorem r57847 : Mixed 57847 57848 := rect_one (certify (K:=172) (blocks:=98) (s:=129) (t:=(-3568)) (by decide +kernel) s57847x0_1 p57847x0_4 (by decide +kernel))
private theorem g57847 : Mixed 57848 57853 := from_sparse (skip_interval (n:=5) (w:=0x4088080608) (by decide +kernel))
private theorem s57853x0_1 : Sum (candidate 57853) 1 172 150 := checked (by decide +kernel)
private theorem p57853x0_1 : Sum (page 57853) 0 32 15917 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57853x1_2 : Sum (page 57853) 32 32 (-12841) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57853x0_2 : Sum (page 57853) 0 64 3076 := join (a:=0) (n:=32) (m:=32) (z:=15917) (w:=(-12841)) p57853x0_1 p57853x1_2
private theorem p57853x2_3 : Sum (page 57853) 64 32 (-16347) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57853x3_4 : Sum (page 57853) 96 2 9682 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57853x2_4 : Sum (page 57853) 64 34 (-6665) := join (a:=64) (n:=32) (m:=2) (z:=(-16347)) (w:=9682) p57853x2_3 p57853x3_4
private theorem p57853x0_4 : Sum (page 57853) 0 98 (-3589) := join (a:=0) (n:=64) (m:=34) (z:=3076) (w:=(-6665)) p57853x0_2 p57853x2_4
private theorem r57853 : Mixed 57853 57854 := rect_one (certify (K:=172) (blocks:=98) (s:=150) (t:=(-3589)) (by decide +kernel) s57853x0_1 p57853x0_4 (by decide +kernel))
private theorem g57853 : Mixed 57854 57859 := from_sparse (skip_interval (n:=5) (w:=0x2179c40602) (by decide +kernel))
private theorem s57859x0_1 : Sum (candidate 57859) 1 172 140 := checked (by decide +kernel)
private theorem p57859x0_1 : Sum (page 57859) 0 32 15900 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57859x1_2 : Sum (page 57859) 32 32 (-12815) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57859x0_2 : Sum (page 57859) 0 64 3085 := join (a:=0) (n:=32) (m:=32) (z:=15900) (w:=(-12815)) p57859x0_1 p57859x1_2
private theorem p57859x2_3 : Sum (page 57859) 64 32 (-16339) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57859x3_4 : Sum (page 57859) 96 2 9675 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p57859x2_4 : Sum (page 57859) 64 34 (-6664) := join (a:=64) (n:=32) (m:=2) (z:=(-16339)) (w:=9675) p57859x2_3 p57859x3_4
private theorem p57859x0_4 : Sum (page 57859) 0 98 (-3579) := join (a:=0) (n:=64) (m:=34) (z:=3085) (w:=(-6664)) p57859x0_2 p57859x2_4
private theorem r57859 : Mixed 57859 57860 := rect_one (certify (K:=172) (blocks:=98) (s:=140) (t:=(-3579)) (by decide +kernel) s57859x0_1 p57859x0_4 (by decide +kernel))
private theorem g57859 : Mixed 57860 57881 := from_sparse (skip_interval (n:=21) (w:=0x8048083e043e8080610058086204018080a08068083604) (by decide +kernel))
private theorem h0_1 : Mixed 57349 57350 := r57349
private theorem h1_2 : Mixed 57350 57367 := g57349
private theorem h2_3 : Mixed 57367 57368 := r57367
private theorem h1_3 : Mixed 57350 57368 := mixed_join (b:=57367) h1_2 h2_3
private theorem h0_3 : Mixed 57349 57368 := mixed_join (b:=57350) h0_1 h1_3
private theorem h3_4 : Mixed 57368 57373 := g57367
private theorem h4_5 : Mixed 57373 57374 := r57373
private theorem h5_6 : Mixed 57374 57383 := g57373
private theorem h4_6 : Mixed 57373 57383 := mixed_join (b:=57374) h4_5 h5_6
private theorem h3_6 : Mixed 57368 57383 := mixed_join (b:=57373) h3_4 h4_6
private theorem h0_6 : Mixed 57349 57383 := mixed_join (b:=57368) h0_3 h3_6
private theorem h6_7 : Mixed 57383 57384 := r57383
private theorem h7_8 : Mixed 57384 57389 := g57383
private theorem h8_9 : Mixed 57389 57390 := r57389
private theorem h7_9 : Mixed 57384 57390 := mixed_join (b:=57389) h7_8 h8_9
private theorem h6_9 : Mixed 57383 57390 := mixed_join (b:=57384) h6_7 h7_9
private theorem h9_10 : Mixed 57390 57397 := g57389
private theorem h10_11 : Mixed 57397 57398 := r57397
private theorem h11_12 : Mixed 57398 57413 := g57397
private theorem h10_12 : Mixed 57397 57413 := mixed_join (b:=57398) h10_11 h11_12
private theorem h9_12 : Mixed 57390 57413 := mixed_join (b:=57397) h9_10 h10_12
private theorem h6_12 : Mixed 57383 57413 := mixed_join (b:=57390) h6_9 h9_12
private theorem h0_12 : Mixed 57349 57413 := mixed_join (b:=57383) h0_6 h6_12
private theorem h12_13 : Mixed 57413 57414 := r57413
private theorem h13_14 : Mixed 57414 57427 := g57413
private theorem h14_15 : Mixed 57427 57428 := r57427
private theorem h13_15 : Mixed 57414 57428 := mixed_join (b:=57427) h13_14 h14_15
private theorem h12_15 : Mixed 57413 57428 := mixed_join (b:=57414) h12_13 h13_15
private theorem h15_16 : Mixed 57428 57457 := g57427
private theorem h16_17 : Mixed 57457 57458 := r57457
private theorem h17_18 : Mixed 57458 57467 := g57457
private theorem h16_18 : Mixed 57457 57467 := mixed_join (b:=57458) h16_17 h17_18
private theorem h15_18 : Mixed 57428 57467 := mixed_join (b:=57457) h15_16 h16_18
private theorem h12_18 : Mixed 57413 57467 := mixed_join (b:=57428) h12_15 h15_18
private theorem h18_19 : Mixed 57467 57468 := r57467
private theorem h19_20 : Mixed 57468 57487 := g57467
private theorem h20_21 : Mixed 57487 57488 := r57487
private theorem h19_21 : Mixed 57468 57488 := mixed_join (b:=57487) h19_20 h20_21
private theorem h18_21 : Mixed 57467 57488 := mixed_join (b:=57468) h18_19 h19_21
private theorem h21_22 : Mixed 57488 57493 := g57487
private theorem h22_23 : Mixed 57493 57494 := r57493
private theorem h23_24 : Mixed 57494 57503 := g57493
private theorem h22_24 : Mixed 57493 57503 := mixed_join (b:=57494) h22_23 h23_24
private theorem h21_24 : Mixed 57488 57503 := mixed_join (b:=57493) h21_22 h22_24
private theorem h18_24 : Mixed 57467 57503 := mixed_join (b:=57488) h18_21 h21_24
private theorem h12_24 : Mixed 57413 57503 := mixed_join (b:=57467) h12_18 h18_24
private theorem h0_24 : Mixed 57349 57503 := mixed_join (b:=57413) h0_12 h12_24
private theorem h24_25 : Mixed 57503 57504 := r57503
private theorem h25_26 : Mixed 57504 57527 := g57503
private theorem h26_27 : Mixed 57527 57528 := r57527
private theorem h25_27 : Mixed 57504 57528 := mixed_join (b:=57527) h25_26 h26_27
private theorem h24_27 : Mixed 57503 57528 := mixed_join (b:=57504) h24_25 h25_27
private theorem h27_28 : Mixed 57528 57529 := g57527
private theorem h28_29 : Mixed 57529 57530 := r57529
private theorem h29_30 : Mixed 57530 57557 := g57529
private theorem h28_30 : Mixed 57529 57557 := mixed_join (b:=57530) h28_29 h29_30
private theorem h27_30 : Mixed 57528 57557 := mixed_join (b:=57529) h27_28 h28_30
private theorem h24_30 : Mixed 57503 57557 := mixed_join (b:=57528) h24_27 h27_30
private theorem h30_31 : Mixed 57557 57558 := r57557
private theorem h31_32 : Mixed 57558 57559 := g57557
private theorem h32_33 : Mixed 57559 57560 := r57559
private theorem h31_33 : Mixed 57558 57560 := mixed_join (b:=57559) h31_32 h32_33
private theorem h30_33 : Mixed 57557 57560 := mixed_join (b:=57558) h30_31 h31_33
private theorem h33_34 : Mixed 57560 57571 := g57559
private theorem h34_35 : Mixed 57571 57572 := r57571
private theorem h35_36 : Mixed 57572 57587 := g57571
private theorem h34_36 : Mixed 57571 57587 := mixed_join (b:=57572) h34_35 h35_36
private theorem h33_36 : Mixed 57560 57587 := mixed_join (b:=57571) h33_34 h34_36
private theorem h30_36 : Mixed 57557 57587 := mixed_join (b:=57560) h30_33 h33_36
private theorem h24_36 : Mixed 57503 57587 := mixed_join (b:=57557) h24_30 h30_36
private theorem h36_37 : Mixed 57587 57588 := r57587
private theorem h37_38 : Mixed 57588 57593 := g57587
private theorem h38_39 : Mixed 57593 57594 := r57593
private theorem h37_39 : Mixed 57588 57594 := mixed_join (b:=57593) h37_38 h38_39
private theorem h36_39 : Mixed 57587 57594 := mixed_join (b:=57588) h36_37 h37_39
private theorem h39_40 : Mixed 57594 57601 := g57593
private theorem h40_41 : Mixed 57601 57602 := r57601
private theorem h41_42 : Mixed 57602 57637 := g57601
private theorem h40_42 : Mixed 57601 57637 := mixed_join (b:=57602) h40_41 h41_42
private theorem h39_42 : Mixed 57594 57637 := mixed_join (b:=57601) h39_40 h40_42
private theorem h36_42 : Mixed 57587 57637 := mixed_join (b:=57594) h36_39 h39_42
private theorem h42_43 : Mixed 57637 57638 := r57637
private theorem h43_44 : Mixed 57638 57641 := g57637
private theorem h44_45 : Mixed 57641 57642 := r57641
private theorem h43_45 : Mixed 57638 57642 := mixed_join (b:=57641) h43_44 h44_45
private theorem h42_45 : Mixed 57637 57642 := mixed_join (b:=57638) h42_43 h43_45
private theorem h45_46 : Mixed 57642 57649 := g57641
private theorem h46_47 : Mixed 57649 57650 := r57649
private theorem h47_48 : Mixed 57650 57653 := g57649
private theorem h46_48 : Mixed 57649 57653 := mixed_join (b:=57650) h46_47 h47_48
private theorem h45_48 : Mixed 57642 57653 := mixed_join (b:=57649) h45_46 h46_48
private theorem h42_48 : Mixed 57637 57653 := mixed_join (b:=57642) h42_45 h45_48
private theorem h36_48 : Mixed 57587 57653 := mixed_join (b:=57637) h36_42 h42_48
private theorem h24_48 : Mixed 57503 57653 := mixed_join (b:=57587) h24_36 h36_48
private theorem h0_48 : Mixed 57349 57653 := mixed_join (b:=57503) h0_24 h24_48
private theorem h48_49 : Mixed 57653 57654 := r57653
private theorem h49_50 : Mixed 57654 57667 := g57653
private theorem h50_51 : Mixed 57667 57668 := r57667
private theorem h49_51 : Mixed 57654 57668 := mixed_join (b:=57667) h49_50 h50_51
private theorem h48_51 : Mixed 57653 57668 := mixed_join (b:=57654) h48_49 h49_51
private theorem h51_52 : Mixed 57668 57679 := g57667
private theorem h52_53 : Mixed 57679 57680 := r57679
private theorem h53_54 : Mixed 57680 57689 := g57679
private theorem h52_54 : Mixed 57679 57689 := mixed_join (b:=57680) h52_53 h53_54
private theorem h51_54 : Mixed 57668 57689 := mixed_join (b:=57679) h51_52 h52_54
private theorem h48_54 : Mixed 57653 57689 := mixed_join (b:=57668) h48_51 h51_54
private theorem h54_55 : Mixed 57689 57690 := r57689
private theorem h55_56 : Mixed 57690 57697 := g57689
private theorem h56_57 : Mixed 57697 57698 := r57697
private theorem h55_57 : Mixed 57690 57698 := mixed_join (b:=57697) h55_56 h56_57
private theorem h54_57 : Mixed 57689 57698 := mixed_join (b:=57690) h54_55 h55_57
private theorem h57_58 : Mixed 57698 57709 := g57697
private theorem h58_59 : Mixed 57709 57710 := r57709
private theorem h59_60 : Mixed 57710 57713 := g57709
private theorem h58_60 : Mixed 57709 57713 := mixed_join (b:=57710) h58_59 h59_60
private theorem h57_60 : Mixed 57698 57713 := mixed_join (b:=57709) h57_58 h58_60
private theorem h54_60 : Mixed 57689 57713 := mixed_join (b:=57698) h54_57 h57_60
private theorem h48_60 : Mixed 57653 57713 := mixed_join (b:=57689) h48_54 h54_60
private theorem h60_61 : Mixed 57713 57714 := r57713
private theorem h61_62 : Mixed 57714 57719 := g57713
private theorem h62_63 : Mixed 57719 57720 := r57719
private theorem h61_63 : Mixed 57714 57720 := mixed_join (b:=57719) h61_62 h62_63
private theorem h60_63 : Mixed 57713 57720 := mixed_join (b:=57714) h60_61 h61_63
private theorem h63_64 : Mixed 57720 57727 := g57719
private theorem h64_65 : Mixed 57727 57728 := r57727
private theorem h65_66 : Mixed 57728 57731 := g57727
private theorem h64_66 : Mixed 57727 57731 := mixed_join (b:=57728) h64_65 h65_66
private theorem h63_66 : Mixed 57720 57731 := mixed_join (b:=57727) h63_64 h64_66
private theorem h60_66 : Mixed 57713 57731 := mixed_join (b:=57720) h60_63 h63_66
private theorem h66_67 : Mixed 57731 57732 := r57731
private theorem h67_68 : Mixed 57732 57737 := g57731
private theorem h68_69 : Mixed 57737 57738 := r57737
private theorem h67_69 : Mixed 57732 57738 := mixed_join (b:=57737) h67_68 h68_69
private theorem h66_69 : Mixed 57731 57738 := mixed_join (b:=57732) h66_67 h67_69
private theorem h69_70 : Mixed 57738 57751 := g57737
private theorem h70_71 : Mixed 57751 57752 := r57751
private theorem h71_72 : Mixed 57752 57773 := g57751
private theorem h70_72 : Mixed 57751 57773 := mixed_join (b:=57752) h70_71 h71_72
private theorem h69_72 : Mixed 57738 57773 := mixed_join (b:=57751) h69_70 h70_72
private theorem h66_72 : Mixed 57731 57773 := mixed_join (b:=57738) h66_69 h69_72
private theorem h60_72 : Mixed 57713 57773 := mixed_join (b:=57731) h60_66 h66_72
private theorem h48_72 : Mixed 57653 57773 := mixed_join (b:=57713) h48_60 h60_72
private theorem h72_73 : Mixed 57773 57774 := r57773
private theorem h73_74 : Mixed 57774 57781 := g57773
private theorem h74_75 : Mixed 57781 57782 := r57781
private theorem h73_75 : Mixed 57774 57782 := mixed_join (b:=57781) h73_74 h74_75
private theorem h72_75 : Mixed 57773 57782 := mixed_join (b:=57774) h72_73 h73_75
private theorem h75_76 : Mixed 57782 57787 := g57781
private theorem h76_77 : Mixed 57787 57788 := r57787
private theorem h77_78 : Mixed 57788 57791 := g57787
private theorem h76_78 : Mixed 57787 57791 := mixed_join (b:=57788) h76_77 h77_78
private theorem h75_78 : Mixed 57782 57791 := mixed_join (b:=57787) h75_76 h76_78
private theorem h72_78 : Mixed 57773 57791 := mixed_join (b:=57782) h72_75 h75_78
private theorem h78_79 : Mixed 57791 57792 := r57791
private theorem h79_80 : Mixed 57792 57793 := g57791
private theorem h80_81 : Mixed 57793 57794 := r57793
private theorem h79_81 : Mixed 57792 57794 := mixed_join (b:=57793) h79_80 h80_81
private theorem h78_81 : Mixed 57791 57794 := mixed_join (b:=57792) h78_79 h79_81
private theorem h81_82 : Mixed 57794 57803 := g57793
private theorem h82_83 : Mixed 57803 57804 := r57803
private theorem h83_84 : Mixed 57804 57809 := g57803
private theorem h82_84 : Mixed 57803 57809 := mixed_join (b:=57804) h82_83 h83_84
private theorem h81_84 : Mixed 57794 57809 := mixed_join (b:=57803) h81_82 h82_84
private theorem h78_84 : Mixed 57791 57809 := mixed_join (b:=57794) h78_81 h81_84
private theorem h72_84 : Mixed 57773 57809 := mixed_join (b:=57791) h72_78 h78_84
private theorem h84_85 : Mixed 57809 57810 := r57809
private theorem h85_86 : Mixed 57810 57829 := g57809
private theorem h86_87 : Mixed 57829 57830 := r57829
private theorem h85_87 : Mixed 57810 57830 := mixed_join (b:=57829) h85_86 h86_87
private theorem h84_87 : Mixed 57809 57830 := mixed_join (b:=57810) h84_85 h85_87
private theorem h87_88 : Mixed 57830 57839 := g57829
private theorem h88_89 : Mixed 57839 57840 := r57839
private theorem h89_90 : Mixed 57840 57847 := g57839
private theorem h88_90 : Mixed 57839 57847 := mixed_join (b:=57840) h88_89 h89_90
private theorem h87_90 : Mixed 57830 57847 := mixed_join (b:=57839) h87_88 h88_90
private theorem h84_90 : Mixed 57809 57847 := mixed_join (b:=57830) h84_87 h87_90
private theorem h90_91 : Mixed 57847 57848 := r57847
private theorem h91_92 : Mixed 57848 57853 := g57847
private theorem h92_93 : Mixed 57853 57854 := r57853
private theorem h91_93 : Mixed 57848 57854 := mixed_join (b:=57853) h91_92 h92_93
private theorem h90_93 : Mixed 57847 57854 := mixed_join (b:=57848) h90_91 h91_93
private theorem h93_94 : Mixed 57854 57859 := g57853
private theorem h94_95 : Mixed 57859 57860 := r57859
private theorem h95_96 : Mixed 57860 57881 := g57859
private theorem h94_96 : Mixed 57859 57881 := mixed_join (b:=57860) h94_95 h95_96
private theorem h93_96 : Mixed 57854 57881 := mixed_join (b:=57859) h93_94 h94_96
private theorem h90_96 : Mixed 57847 57881 := mixed_join (b:=57854) h90_93 h93_96
private theorem h84_96 : Mixed 57809 57881 := mixed_join (b:=57847) h84_90 h90_96
private theorem h72_96 : Mixed 57773 57881 := mixed_join (b:=57809) h72_84 h84_96
private theorem h48_96 : Mixed 57653 57881 := mixed_join (b:=57773) h48_72 h72_96
private theorem h0_96 : Mixed 57349 57881 := mixed_join (b:=57653) h0_48 h48_96
public theorem rows : Mixed 57349 57881 := h0_96
end ButheNumeric.Rect.RectGroup123
