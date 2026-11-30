module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup105
private theorem s48157x0_1 : Sum (candidate 48157) 1 189 442 := checked (by decide +kernel)
private theorem p48157x0_1 : Sum (page 48157) 0 32 19121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48157x1_2 : Sum (page 48157) 32 32 (-15370) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48157x0_2 : Sum (page 48157) 0 64 3751 := join (a:=0) (n:=32) (m:=32) (z:=19121) (w:=(-15370)) p48157x0_1 p48157x1_2
private theorem p48157x2_3 : Sum (page 48157) 64 32 (-19658) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48157x3_4 : Sum (page 48157) 96 11 13954 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48157x2_4 : Sum (page 48157) 64 43 (-5704) := join (a:=64) (n:=32) (m:=11) (z:=(-19658)) (w:=13954) p48157x2_3 p48157x3_4
private theorem p48157x0_4 : Sum (page 48157) 0 107 (-1953) := join (a:=0) (n:=64) (m:=43) (z:=3751) (w:=(-5704)) p48157x0_2 p48157x2_4
private theorem r48157 : Mixed 48157 48158 := rect_one (certify (K:=189) (blocks:=107) (s:=442) (t:=(-1953)) (by decide +kernel) s48157x0_1 p48157x0_4 (by decide +kernel))
private theorem g48157 : Mixed 48158 48163 := from_sparse (skip_interval (n:=5) (w:=0x2088801202) (by decide +kernel))
private theorem s48163x0_1 : Sum (candidate 48163) 1 189 429 := checked (by decide +kernel)
private theorem p48163x0_1 : Sum (page 48163) 0 32 19140 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48163x1_2 : Sum (page 48163) 32 32 (-15352) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48163x0_2 : Sum (page 48163) 0 64 3788 := join (a:=0) (n:=32) (m:=32) (z:=19140) (w:=(-15352)) p48163x0_1 p48163x1_2
private theorem p48163x2_3 : Sum (page 48163) 64 32 (-19688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48163x3_4 : Sum (page 48163) 96 11 13960 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48163x2_4 : Sum (page 48163) 64 43 (-5728) := join (a:=64) (n:=32) (m:=11) (z:=(-19688)) (w:=13960) p48163x2_3 p48163x3_4
private theorem p48163x0_4 : Sum (page 48163) 0 107 (-1940) := join (a:=0) (n:=64) (m:=43) (z:=3788) (w:=(-5728)) p48163x0_2 p48163x2_4
private theorem r48163 : Mixed 48163 48164 := rect_one (certify (K:=189) (blocks:=107) (s:=429) (t:=(-1940)) (by decide +kernel) s48163x0_1 p48163x0_4 (by decide +kernel))
private theorem g48163 : Mixed 48164 48179 := from_sparse (skip_interval (n:=15) (w:=0x812100c8088604018081608188080604) (by decide +kernel))
private theorem s48179x0_1 : Sum (candidate 48179) 1 189 450 := checked (by decide +kernel)
private theorem p48179x0_1 : Sum (page 48179) 0 32 19122 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48179x1_2 : Sum (page 48179) 32 32 (-15326) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48179x0_2 : Sum (page 48179) 0 64 3796 := join (a:=0) (n:=32) (m:=32) (z:=19122) (w:=(-15326)) p48179x0_1 p48179x1_2
private theorem p48179x2_3 : Sum (page 48179) 64 32 (-19678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48179x3_4 : Sum (page 48179) 96 11 13921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48179x2_4 : Sum (page 48179) 64 43 (-5757) := join (a:=64) (n:=32) (m:=11) (z:=(-19678)) (w:=13921) p48179x2_3 p48179x3_4
private theorem p48179x0_4 : Sum (page 48179) 0 107 (-1961) := join (a:=0) (n:=64) (m:=43) (z:=3796) (w:=(-5757)) p48179x0_2 p48179x2_4
private theorem r48179 : Mixed 48179 48180 := rect_one (certify (K:=189) (blocks:=107) (s:=450) (t:=(-1961)) (by decide +kernel) s48179x0_1 p48179x0_4 (by decide +kernel))
private theorem g48179 : Mixed 48180 48187 := from_sparse (skip_interval (n:=7) (w:=0x80a08018080e04) (by decide +kernel))
private theorem s48187x0_1 : Sum (candidate 48187) 1 189 537 := checked (by decide +kernel)
private theorem p48187x0_1 : Sum (page 48187) 0 32 19099 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48187x1_2 : Sum (page 48187) 32 32 (-15362) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48187x0_2 : Sum (page 48187) 0 64 3737 := join (a:=0) (n:=32) (m:=32) (z:=19099) (w:=(-15362)) p48187x0_1 p48187x1_2
private theorem p48187x2_3 : Sum (page 48187) 64 32 (-19693) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48187x3_4 : Sum (page 48187) 96 11 13908 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48187x2_4 : Sum (page 48187) 64 43 (-5785) := join (a:=64) (n:=32) (m:=11) (z:=(-19693)) (w:=13908) p48187x2_3 p48187x3_4
private theorem p48187x0_4 : Sum (page 48187) 0 107 (-2048) := join (a:=0) (n:=64) (m:=43) (z:=3737) (w:=(-5785)) p48187x0_2 p48187x2_4
private theorem r48187 : Mixed 48187 48188 := rect_one (certify (K:=189) (blocks:=107) (s:=537) (t:=(-2048)) (by decide +kernel) s48187x0_1 p48187x0_4 (by decide +kernel))
private theorem g48187 : Mixed 48188 48193 := from_sparse (skip_interval (n:=5) (w:=0x40058080604) (by decide +kernel))
private theorem s48193x0_1 : Sum (candidate 48193) 1 189 560 := checked (by decide +kernel)
private theorem p48193x0_1 : Sum (page 48193) 0 32 19080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48193x1_2 : Sum (page 48193) 32 32 (-15376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48193x0_2 : Sum (page 48193) 0 64 3704 := join (a:=0) (n:=32) (m:=32) (z:=19080) (w:=(-15376)) p48193x0_1 p48193x1_2
private theorem p48193x2_3 : Sum (page 48193) 64 32 (-19683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48193x3_4 : Sum (page 48193) 96 11 13908 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48193x2_4 : Sum (page 48193) 64 43 (-5775) := join (a:=64) (n:=32) (m:=11) (z:=(-19683)) (w:=13908) p48193x2_3 p48193x3_4
private theorem p48193x0_4 : Sum (page 48193) 0 107 (-2071) := join (a:=0) (n:=64) (m:=43) (z:=3704) (w:=(-5775)) p48193x0_2 p48193x2_4
private theorem r48193 : Mixed 48193 48194 := rect_one (certify (K:=189) (blocks:=107) (s:=560) (t:=(-2071)) (by decide +kernel) s48193x0_1 p48193x0_4 (by decide +kernel))
private theorem g48193 : Mixed 48194 48197 := from_sparse (skip_interval (n:=3) (w:=0x10a202) (by decide +kernel))
private theorem s48197x0_1 : Sum (candidate 48197) 1 189 573 := checked (by decide +kernel)
private theorem p48197x0_1 : Sum (page 48197) 0 32 19086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48197x1_2 : Sum (page 48197) 32 32 (-15424) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48197x0_2 : Sum (page 48197) 0 64 3662 := join (a:=0) (n:=32) (m:=32) (z:=19086) (w:=(-15424)) p48197x0_1 p48197x1_2
private theorem p48197x2_3 : Sum (page 48197) 64 32 (-19649) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48197x3_4 : Sum (page 48197) 96 11 13903 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48197x2_4 : Sum (page 48197) 64 43 (-5746) := join (a:=64) (n:=32) (m:=11) (z:=(-19649)) (w:=13903) p48197x2_3 p48197x3_4
private theorem p48197x0_4 : Sum (page 48197) 0 107 (-2084) := join (a:=0) (n:=64) (m:=43) (z:=3662) (w:=(-5746)) p48197x0_2 p48197x2_4
private theorem r48197 : Mixed 48197 48198 := rect_one (certify (K:=189) (blocks:=107) (s:=573) (t:=(-2084)) (by decide +kernel) s48197x0_1 p48197x0_4 (by decide +kernel))
private theorem g48197 : Mixed 48198 48221 := from_sparse (skip_interval (n:=23) (w:=0x100602068200a02048104a02038400602028102602018213a02) (by decide +kernel))
private theorem s48221x0_1 : Sum (candidate 48221) 1 189 521 := checked (by decide +kernel)
private theorem p48221x0_1 : Sum (page 48221) 0 32 19061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48221x1_2 : Sum (page 48221) 32 32 (-15433) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48221x0_2 : Sum (page 48221) 0 64 3628 := join (a:=0) (n:=32) (m:=32) (z:=19061) (w:=(-15433)) p48221x0_1 p48221x1_2
private theorem p48221x2_3 : Sum (page 48221) 64 32 (-19553) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48221x3_4 : Sum (page 48221) 96 11 13893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48221x2_4 : Sum (page 48221) 64 43 (-5660) := join (a:=64) (n:=32) (m:=11) (z:=(-19553)) (w:=13893) p48221x2_3 p48221x3_4
private theorem p48221x0_4 : Sum (page 48221) 0 107 (-2032) := join (a:=0) (n:=64) (m:=43) (z:=3628) (w:=(-5660)) p48221x0_2 p48221x2_4
private theorem r48221 : Mixed 48221 48222 := rect_one (certify (K:=189) (blocks:=107) (s:=521) (t:=(-2032)) (by decide +kernel) s48221x0_1 p48221x0_4 (by decide +kernel))
private theorem g48221 : Mixed 48222 48239 := from_sparse (skip_interval (n:=17) (w:=0x2018100a02458201202088103a02018800e02) (by decide +kernel))
private theorem s48239x0_1 : Sum (candidate 48239) 1 189 510 := checked (by decide +kernel)
private theorem p48239x0_1 : Sum (page 48239) 0 32 19070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48239x1_2 : Sum (page 48239) 32 32 (-15384) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48239x0_2 : Sum (page 48239) 0 64 3686 := join (a:=0) (n:=32) (m:=32) (z:=19070) (w:=(-15384)) p48239x0_1 p48239x1_2
private theorem p48239x2_3 : Sum (page 48239) 64 32 (-19579) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48239x3_4 : Sum (page 48239) 96 11 13872 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48239x2_4 : Sum (page 48239) 64 43 (-5707) := join (a:=64) (n:=32) (m:=11) (z:=(-19579)) (w:=13872) p48239x2_3 p48239x3_4
private theorem p48239x0_4 : Sum (page 48239) 0 107 (-2021) := join (a:=0) (n:=64) (m:=43) (z:=3686) (w:=(-5707)) p48239x0_2 p48239x2_4
private theorem r48239 : Mixed 48239 48240 := rect_one (certify (K:=189) (blocks:=107) (s:=510) (t:=(-2021)) (by decide +kernel) s48239x0_1 p48239x0_4 (by decide +kernel))
private theorem g48239 : Mixed 48240 48247 := from_sparse (skip_interval (n:=7) (w:=0x80a04018082610) (by decide +kernel))
private theorem s48247x0_1 : Sum (candidate 48247) 1 189 517 := checked (by decide +kernel)
private theorem p48247x0_1 : Sum (page 48247) 0 32 19094 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48247x1_2 : Sum (page 48247) 32 32 (-15412) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48247x0_2 : Sum (page 48247) 0 64 3682 := join (a:=0) (n:=32) (m:=32) (z:=19094) (w:=(-15412)) p48247x0_1 p48247x1_2
private theorem p48247x2_3 : Sum (page 48247) 64 32 (-19603) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48247x3_4 : Sum (page 48247) 96 11 13893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48247x2_4 : Sum (page 48247) 64 43 (-5710) := join (a:=64) (n:=32) (m:=11) (z:=(-19603)) (w:=13893) p48247x2_3 p48247x3_4
private theorem p48247x0_4 : Sum (page 48247) 0 107 (-2028) := join (a:=0) (n:=64) (m:=43) (z:=3682) (w:=(-5710)) p48247x0_2 p48247x2_4
private theorem r48247 : Mixed 48247 48248 := rect_one (certify (K:=189) (blocks:=107) (s:=517) (t:=(-2028)) (by decide +kernel) s48247x0_1 p48247x0_4 (by decide +kernel))
private theorem g48247 : Mixed 48248 48259 := from_sparse (skip_interval (n:=11) (w:=0x81680018089204038083608) (by decide +kernel))
private theorem s48259x0_1 : Sum (candidate 48259) 1 189 565 := checked (by decide +kernel)
private theorem p48259x0_1 : Sum (page 48259) 0 32 19080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48259x1_2 : Sum (page 48259) 32 32 (-15414) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48259x0_2 : Sum (page 48259) 0 64 3666 := join (a:=0) (n:=32) (m:=32) (z:=19080) (w:=(-15414)) p48259x0_1 p48259x1_2
private theorem p48259x2_3 : Sum (page 48259) 64 32 (-19654) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48259x3_4 : Sum (page 48259) 96 11 13912 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48259x2_4 : Sum (page 48259) 64 43 (-5742) := join (a:=64) (n:=32) (m:=11) (z:=(-19654)) (w:=13912) p48259x2_3 p48259x3_4
private theorem p48259x0_4 : Sum (page 48259) 0 107 (-2076) := join (a:=0) (n:=64) (m:=43) (z:=3666) (w:=(-5742)) p48259x0_2 p48259x2_4
private theorem r48259 : Mixed 48259 48260 := rect_one (certify (K:=189) (blocks:=107) (s:=565) (t:=(-2076)) (by decide +kernel) s48259x0_1 p48259x0_4 (by decide +kernel))
private theorem g48259 : Mixed 48260 48271 := from_sparse (skip_interval (n:=11) (w:=0x81a04048080a08538080604) (by decide +kernel))
private theorem s48271x0_1 : Sum (candidate 48271) 1 189 516 := checked (by decide +kernel)
private theorem p48271x0_1 : Sum (page 48271) 0 32 19107 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48271x1_2 : Sum (page 48271) 32 32 (-15408) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48271x0_2 : Sum (page 48271) 0 64 3699 := join (a:=0) (n:=32) (m:=32) (z:=19107) (w:=(-15408)) p48271x0_1 p48271x1_2
private theorem p48271x2_3 : Sum (page 48271) 64 32 (-19644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48271x3_4 : Sum (page 48271) 96 11 13918 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48271x2_4 : Sum (page 48271) 64 43 (-5726) := join (a:=64) (n:=32) (m:=11) (z:=(-19644)) (w:=13918) p48271x2_3 p48271x3_4
private theorem p48271x0_4 : Sum (page 48271) 0 107 (-2027) := join (a:=0) (n:=64) (m:=43) (z:=3699) (w:=(-5726)) p48271x0_2 p48271x2_4
private theorem r48271 : Mixed 48271 48272 := rect_one (certify (K:=189) (blocks:=107) (s:=516) (t:=(-2027)) (by decide +kernel) s48271x0_1 p48271x0_4 (by decide +kernel))
private theorem g48271 : Mixed 48272 48281 := from_sparse (skip_interval (n:=9) (w:=0x8018082e040c8080610) (by decide +kernel))
private theorem s48281x0_1 : Sum (candidate 48281) 1 189 516 := checked (by decide +kernel)
private theorem p48281x0_1 : Sum (page 48281) 0 32 19009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48281x1_2 : Sum (page 48281) 32 32 (-15300) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48281x0_2 : Sum (page 48281) 0 64 3709 := join (a:=0) (n:=32) (m:=32) (z:=19009) (w:=(-15300)) p48281x0_1 p48281x1_2
private theorem p48281x2_3 : Sum (page 48281) 64 32 (-19649) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48281x3_4 : Sum (page 48281) 96 11 13913 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48281x2_4 : Sum (page 48281) 64 43 (-5736) := join (a:=64) (n:=32) (m:=11) (z:=(-19649)) (w:=13913) p48281x2_3 p48281x3_4
private theorem p48281x0_4 : Sum (page 48281) 0 107 (-2027) := join (a:=0) (n:=64) (m:=43) (z:=3709) (w:=(-5736)) p48281x0_2 p48281x2_4
private theorem r48281 : Mixed 48281 48282 := rect_one (certify (K:=189) (blocks:=107) (s:=516) (t:=(-2027)) (by decide +kernel) s48281x0_1 p48281x0_4 (by decide +kernel))
private theorem g48281 : Mixed 48282 48299 := from_sparse (skip_interval (n:=17) (w:=0x2018200a0203810060215880da02048106a02) (by decide +kernel))
private theorem s48299x0_1 : Sum (candidate 48299) 1 188 437 := checked (by decide +kernel)
private theorem p48299x0_1 : Sum (page 48299) 0 32 19078 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48299x1_2 : Sum (page 48299) 32 32 (-15331) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48299x0_2 : Sum (page 48299) 0 64 3747 := join (a:=0) (n:=32) (m:=32) (z:=19078) (w:=(-15331)) p48299x0_1 p48299x1_2
private theorem p48299x2_3 : Sum (page 48299) 64 32 (-19601) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48299x3_4 : Sum (page 48299) 96 11 13914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48299x2_4 : Sum (page 48299) 64 43 (-5687) := join (a:=64) (n:=32) (m:=11) (z:=(-19601)) (w:=13914) p48299x2_3 p48299x3_4
private theorem p48299x0_4 : Sum (page 48299) 0 107 (-1940) := join (a:=0) (n:=64) (m:=43) (z:=3747) (w:=(-5687)) p48299x0_2 p48299x2_4
private theorem r48299 : Mixed 48299 48300 := rect_one (certify (K:=188) (blocks:=107) (s:=437) (t:=(-1940)) (by decide +kernel) s48299x0_1 p48299x0_4 (by decide +kernel))
private theorem g48299 : Mixed 48300 48311 := from_sparse (skip_interval (n:=11) (w:=0x80604038080a100d8081604) (by decide +kernel))
private theorem s48311x0_1 : Sum (candidate 48311) 1 188 445 := checked (by decide +kernel)
private theorem p48311x0_1 : Sum (page 48311) 0 32 19070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48311x1_2 : Sum (page 48311) 32 32 (-15366) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48311x0_2 : Sum (page 48311) 0 64 3704 := join (a:=0) (n:=32) (m:=32) (z:=19070) (w:=(-15366)) p48311x0_1 p48311x1_2
private theorem p48311x2_3 : Sum (page 48311) 64 32 (-19568) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48311x3_4 : Sum (page 48311) 96 11 13916 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48311x2_4 : Sum (page 48311) 64 43 (-5652) := join (a:=64) (n:=32) (m:=11) (z:=(-19568)) (w:=13916) p48311x2_3 p48311x3_4
private theorem p48311x0_4 : Sum (page 48311) 0 107 (-1948) := join (a:=0) (n:=64) (m:=43) (z:=3704) (w:=(-5652)) p48311x0_2 p48311x2_4
private theorem r48311 : Mixed 48311 48312 := rect_one (certify (K:=188) (blocks:=107) (s:=445) (t:=(-1948)) (by decide +kernel) s48311x0_1 p48311x0_4 (by decide +kernel))
private theorem g48311 : Mixed 48312 48313 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s48313x0_1 : Sum (candidate 48313) 1 188 444 := checked (by decide +kernel)
private theorem p48313x0_1 : Sum (page 48313) 0 32 19082 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48313x1_2 : Sum (page 48313) 32 32 (-15377) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48313x0_2 : Sum (page 48313) 0 64 3705 := join (a:=0) (n:=32) (m:=32) (z:=19082) (w:=(-15377)) p48313x0_1 p48313x1_2
private theorem p48313x2_3 : Sum (page 48313) 64 32 (-19573) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48313x3_4 : Sum (page 48313) 96 11 13921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48313x2_4 : Sum (page 48313) 64 43 (-5652) := join (a:=64) (n:=32) (m:=11) (z:=(-19573)) (w:=13921) p48313x2_3 p48313x3_4
private theorem p48313x0_4 : Sum (page 48313) 0 107 (-1947) := join (a:=0) (n:=64) (m:=43) (z:=3705) (w:=(-5652)) p48313x0_2 p48313x2_4
private theorem r48313 : Mixed 48313 48314 := rect_one (certify (K:=188) (blocks:=107) (s:=444) (t:=(-1947)) (by decide +kernel) s48313x0_1 p48313x0_4 (by decide +kernel))
private theorem g48313 : Mixed 48314 48337 := from_sparse (skip_interval (n:=23) (w:=0x400a020181022020f82006020c810160204901a602098100602) (by decide +kernel))
private theorem s48337x0_1 : Sum (candidate 48337) 1 188 426 := checked (by decide +kernel)
private theorem p48337x0_1 : Sum (page 48337) 0 32 19055 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48337x1_2 : Sum (page 48337) 32 32 (-15313) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48337x0_2 : Sum (page 48337) 0 64 3742 := join (a:=0) (n:=32) (m:=32) (z:=19055) (w:=(-15313)) p48337x0_1 p48337x1_2
private theorem p48337x2_3 : Sum (page 48337) 64 32 (-19595) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48337x3_4 : Sum (page 48337) 96 11 13924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48337x2_4 : Sum (page 48337) 64 43 (-5671) := join (a:=64) (n:=32) (m:=11) (z:=(-19595)) (w:=13924) p48337x2_3 p48337x3_4
private theorem p48337x0_4 : Sum (page 48337) 0 107 (-1929) := join (a:=0) (n:=64) (m:=43) (z:=3742) (w:=(-5671)) p48337x0_2 p48337x2_4
private theorem r48337 : Mixed 48337 48338 := rect_one (certify (K:=188) (blocks:=107) (s:=426) (t:=(-1929)) (by decide +kernel) s48337x0_1 p48337x0_4 (by decide +kernel))
private theorem g48337 : Mixed 48338 48341 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s48341x0_1 : Sum (candidate 48341) 1 188 477 := checked (by decide +kernel)
private theorem p48341x0_1 : Sum (page 48341) 0 32 19028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48341x1_2 : Sum (page 48341) 32 32 (-15347) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48341x0_2 : Sum (page 48341) 0 64 3681 := join (a:=0) (n:=32) (m:=32) (z:=19028) (w:=(-15347)) p48341x0_1 p48341x1_2
private theorem p48341x2_3 : Sum (page 48341) 64 32 (-19574) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48341x3_4 : Sum (page 48341) 96 11 13913 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48341x2_4 : Sum (page 48341) 64 43 (-5661) := join (a:=64) (n:=32) (m:=11) (z:=(-19574)) (w:=13913) p48341x2_3 p48341x3_4
private theorem p48341x0_4 : Sum (page 48341) 0 107 (-1980) := join (a:=0) (n:=64) (m:=43) (z:=3681) (w:=(-5661)) p48341x0_2 p48341x2_4
private theorem r48341 : Mixed 48341 48342 := rect_one (certify (K:=188) (blocks:=107) (s:=477) (t:=(-1980)) (by decide +kernel) s48341x0_1 p48341x0_4 (by decide +kernel))
private theorem g48341 : Mixed 48342 48353 := from_sparse (skip_interval (n:=11) (w:=0x800602038101a02018203a02) (by decide +kernel))
private theorem s48353x0_1 : Sum (candidate 48353) 1 188 490 := checked (by decide +kernel)
private theorem p48353x0_1 : Sum (page 48353) 0 32 19061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48353x1_2 : Sum (page 48353) 32 32 (-15423) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48353x0_2 : Sum (page 48353) 0 64 3638 := join (a:=0) (n:=32) (m:=32) (z:=19061) (w:=(-15423)) p48353x0_1 p48353x1_2
private theorem p48353x2_3 : Sum (page 48353) 64 32 (-19546) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48353x3_4 : Sum (page 48353) 96 11 13915 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48353x2_4 : Sum (page 48353) 64 43 (-5631) := join (a:=64) (n:=32) (m:=11) (z:=(-19546)) (w:=13915) p48353x2_3 p48353x3_4
private theorem p48353x0_4 : Sum (page 48353) 0 107 (-1993) := join (a:=0) (n:=64) (m:=43) (z:=3638) (w:=(-5631)) p48353x0_2 p48353x2_4
private theorem r48353 : Mixed 48353 48354 := rect_one (certify (K:=188) (blocks:=107) (s:=490) (t:=(-1993)) (by decide +kernel) s48353x0_1 p48353x0_4 (by decide +kernel))
private theorem g48353 : Mixed 48354 48371 := from_sparse (skip_interval (n:=17) (w:=0x2018401602028100602448204a02638100a02) (by decide +kernel))
private theorem s48371x0_1 : Sum (candidate 48371) 1 188 536 := checked (by decide +kernel)
private theorem p48371x0_1 : Sum (page 48371) 0 32 19038 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48371x1_2 : Sum (page 48371) 32 32 (-15411) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48371x0_2 : Sum (page 48371) 0 64 3627 := join (a:=0) (n:=32) (m:=32) (z:=19038) (w:=(-15411)) p48371x0_1 p48371x1_2
private theorem p48371x2_3 : Sum (page 48371) 64 32 (-19581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48371x3_4 : Sum (page 48371) 96 11 13915 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48371x2_4 : Sum (page 48371) 64 43 (-5666) := join (a:=64) (n:=32) (m:=11) (z:=(-19581)) (w:=13915) p48371x2_3 p48371x3_4
private theorem p48371x0_4 : Sum (page 48371) 0 107 (-2039) := join (a:=0) (n:=64) (m:=43) (z:=3627) (w:=(-5666)) p48371x0_2 p48371x2_4
private theorem r48371 : Mixed 48371 48372 := rect_one (certify (K:=188) (blocks:=107) (s:=536) (t:=(-2039)) (by decide +kernel) s48371x0_1 p48371x0_4 (by decide +kernel))
private theorem g48371 : Mixed 48372 48383 := from_sparse (skip_interval (n:=11) (w:=0x80604328080e08048081a04) (by decide +kernel))
private theorem s48383x0_1 : Sum (candidate 48383) 1 188 475 := checked (by decide +kernel)
private theorem p48383x0_1 : Sum (page 48383) 0 32 19043 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48383x1_2 : Sum (page 48383) 32 32 (-15356) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48383x0_2 : Sum (page 48383) 0 64 3687 := join (a:=0) (n:=32) (m:=32) (z:=19043) (w:=(-15356)) p48383x0_1 p48383x1_2
private theorem p48383x2_3 : Sum (page 48383) 64 32 (-19577) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48383x3_4 : Sum (page 48383) 96 11 13912 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48383x2_4 : Sum (page 48383) 64 43 (-5665) := join (a:=64) (n:=32) (m:=11) (z:=(-19577)) (w:=13912) p48383x2_3 p48383x3_4
private theorem p48383x0_4 : Sum (page 48383) 0 107 (-1978) := join (a:=0) (n:=64) (m:=43) (z:=3687) (w:=(-5665)) p48383x0_2 p48383x2_4
private theorem r48383 : Mixed 48383 48384 := rect_one (certify (K:=188) (blocks:=107) (s:=475) (t:=(-1978)) (by decide +kernel) s48383x0_1 p48383x0_4 (by decide +kernel))
private theorem g48383 : Mixed 48384 48397 := from_sparse (skip_interval (n:=13) (w:=0x4028081208038081604018080abd) (by decide +kernel))
private theorem s48397x0_1 : Sum (candidate 48397) 1 188 465 := checked (by decide +kernel)
private theorem p48397x0_1 : Sum (page 48397) 0 32 19004 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48397x1_2 : Sum (page 48397) 32 32 (-15312) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48397x0_2 : Sum (page 48397) 0 64 3692 := join (a:=0) (n:=32) (m:=32) (z:=19004) (w:=(-15312)) p48397x0_1 p48397x1_2
private theorem p48397x2_3 : Sum (page 48397) 64 32 (-19545) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48397x3_4 : Sum (page 48397) 96 11 13885 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48397x2_4 : Sum (page 48397) 64 43 (-5660) := join (a:=64) (n:=32) (m:=11) (z:=(-19545)) (w:=13885) p48397x2_3 p48397x3_4
private theorem p48397x0_4 : Sum (page 48397) 0 107 (-1968) := join (a:=0) (n:=64) (m:=43) (z:=3692) (w:=(-5660)) p48397x0_2 p48397x2_4
private theorem r48397 : Mixed 48397 48398 := rect_one (certify (K:=188) (blocks:=107) (s:=465) (t:=(-1968)) (by decide +kernel) s48397x0_1 p48397x0_4 (by decide +kernel))
private theorem g48397 : Mixed 48398 48407 := from_sparse (skip_interval (n:=9) (w:=0x201810c2020e8400602) (by decide +kernel))
private theorem s48407x0_1 : Sum (candidate 48407) 1 188 424 := checked (by decide +kernel)
private theorem p48407x0_1 : Sum (page 48407) 0 32 19027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48407x1_2 : Sum (page 48407) 32 32 (-15364) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48407x0_2 : Sum (page 48407) 0 64 3663 := join (a:=0) (n:=32) (m:=32) (z:=19027) (w:=(-15364)) p48407x0_1 p48407x1_2
private theorem p48407x2_3 : Sum (page 48407) 64 32 (-19483) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48407x3_4 : Sum (page 48407) 96 11 13893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48407x2_4 : Sum (page 48407) 64 43 (-5590) := join (a:=64) (n:=32) (m:=11) (z:=(-19483)) (w:=13893) p48407x2_3 p48407x3_4
private theorem p48407x0_4 : Sum (page 48407) 0 107 (-1927) := join (a:=0) (n:=64) (m:=43) (z:=3663) (w:=(-5590)) p48407x0_2 p48407x2_4
private theorem r48407 : Mixed 48407 48408 := rect_one (certify (K:=188) (blocks:=107) (s:=424) (t:=(-1927)) (by decide +kernel) s48407x0_1 p48407x0_4 (by decide +kernel))
private theorem g48407 : Mixed 48408 48409 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s48409x0_1 : Sum (candidate 48409) 1 188 411 := checked (by decide +kernel)
private theorem p48409x0_1 : Sum (page 48409) 0 32 19030 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48409x1_2 : Sum (page 48409) 32 32 (-15351) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48409x0_2 : Sum (page 48409) 0 64 3679 := join (a:=0) (n:=32) (m:=32) (z:=19030) (w:=(-15351)) p48409x0_1 p48409x1_2
private theorem p48409x2_3 : Sum (page 48409) 64 32 (-19486) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48409x3_4 : Sum (page 48409) 96 11 13893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48409x2_4 : Sum (page 48409) 64 43 (-5593) := join (a:=64) (n:=32) (m:=11) (z:=(-19486)) (w:=13893) p48409x2_3 p48409x3_4
private theorem p48409x0_4 : Sum (page 48409) 0 107 (-1914) := join (a:=0) (n:=64) (m:=43) (z:=3679) (w:=(-5593)) p48409x0_2 p48409x2_4
private theorem r48409 : Mixed 48409 48410 := rect_one (certify (K:=188) (blocks:=107) (s:=411) (t:=(-1914)) (by decide +kernel) s48409x0_1 p48409x0_4 (by decide +kernel))
private theorem g48409 : Mixed 48410 48413 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s48413x0_1 : Sum (candidate 48413) 1 188 376 := checked (by decide +kernel)
private theorem p48413x0_1 : Sum (page 48413) 0 32 19031 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48413x1_2 : Sum (page 48413) 32 32 (-15313) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48413x0_2 : Sum (page 48413) 0 64 3718 := join (a:=0) (n:=32) (m:=32) (z:=19031) (w:=(-15313)) p48413x0_1 p48413x1_2
private theorem p48413x2_3 : Sum (page 48413) 64 32 (-19484) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48413x3_4 : Sum (page 48413) 96 11 13887 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48413x2_4 : Sum (page 48413) 64 43 (-5597) := join (a:=64) (n:=32) (m:=11) (z:=(-19484)) (w:=13887) p48413x2_3 p48413x3_4
private theorem p48413x0_4 : Sum (page 48413) 0 107 (-1879) := join (a:=0) (n:=64) (m:=43) (z:=3718) (w:=(-5597)) p48413x0_2 p48413x2_4
private theorem r48413 : Mixed 48413 48414 := rect_one (certify (K:=188) (blocks:=107) (s:=376) (t:=(-1879)) (by decide +kernel) s48413x0_1 p48413x0_4 (by decide +kernel))
private theorem g48413 : Mixed 48414 48437 := from_sparse (skip_interval (n:=23) (w:=0x100602038402602048109e020c8200602148100e02018800a02) (by decide +kernel))
private theorem s48437x0_1 : Sum (candidate 48437) 1 188 512 := checked (by decide +kernel)
private theorem p48437x0_1 : Sum (page 48437) 0 32 18960 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48437x1_2 : Sum (page 48437) 32 32 (-15252) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48437x0_2 : Sum (page 48437) 0 64 3708 := join (a:=0) (n:=32) (m:=32) (z:=18960) (w:=(-15252)) p48437x0_1 p48437x1_2
private theorem p48437x2_3 : Sum (page 48437) 64 32 (-19550) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48437x3_4 : Sum (page 48437) 96 11 13827 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48437x2_4 : Sum (page 48437) 64 43 (-5723) := join (a:=64) (n:=32) (m:=11) (z:=(-19550)) (w:=13827) p48437x2_3 p48437x3_4
private theorem p48437x0_4 : Sum (page 48437) 0 107 (-2015) := join (a:=0) (n:=64) (m:=43) (z:=3708) (w:=(-5723)) p48437x0_2 p48437x2_4
private theorem r48437 : Mixed 48437 48438 := rect_one (certify (K:=188) (blocks:=107) (s:=512) (t:=(-2015)) (by decide +kernel) s48437x0_1 p48437x0_4 (by decide +kernel))
private theorem g48437 : Mixed 48438 48449 := from_sparse (skip_interval (n:=11) (w:=0x1001202028118202018207602) (by decide +kernel))
private theorem s48449x0_1 : Sum (candidate 48449) 1 188 539 := checked (by decide +kernel)
private theorem p48449x0_1 : Sum (page 48449) 0 32 19020 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48449x1_2 : Sum (page 48449) 32 32 (-15313) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48449x0_2 : Sum (page 48449) 0 64 3707 := join (a:=0) (n:=32) (m:=32) (z:=19020) (w:=(-15313)) p48449x0_1 p48449x1_2
private theorem p48449x2_3 : Sum (page 48449) 64 32 (-19580) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48449x3_4 : Sum (page 48449) 96 11 13831 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48449x2_4 : Sum (page 48449) 64 43 (-5749) := join (a:=64) (n:=32) (m:=11) (z:=(-19580)) (w:=13831) p48449x2_3 p48449x3_4
private theorem p48449x0_4 : Sum (page 48449) 0 107 (-2042) := join (a:=0) (n:=64) (m:=43) (z:=3707) (w:=(-5749)) p48449x0_2 p48449x2_4
private theorem r48449 : Mixed 48449 48450 := rect_one (certify (K:=188) (blocks:=107) (s:=539) (t:=(-2042)) (by decide +kernel) s48449x0_1 p48449x0_4 (by decide +kernel))
private theorem g48449 : Mixed 48450 48463 := from_sparse (skip_interval (n:=13) (w:=0x2188100602178200a02018101a02) (by decide +kernel))
private theorem s48463x0_1 : Sum (candidate 48463) 1 188 554 := checked (by decide +kernel)
private theorem p48463x0_1 : Sum (page 48463) 0 32 18975 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48463x1_2 : Sum (page 48463) 32 32 (-15279) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48463x0_2 : Sum (page 48463) 0 64 3696 := join (a:=0) (n:=32) (m:=32) (z:=18975) (w:=(-15279)) p48463x0_1 p48463x1_2
private theorem p48463x2_3 : Sum (page 48463) 64 32 (-19564) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48463x3_4 : Sum (page 48463) 96 11 13811 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48463x2_4 : Sum (page 48463) 64 43 (-5753) := join (a:=64) (n:=32) (m:=11) (z:=(-19564)) (w:=13811) p48463x2_3 p48463x3_4
private theorem p48463x0_4 : Sum (page 48463) 0 107 (-2057) := join (a:=0) (n:=64) (m:=43) (z:=3696) (w:=(-5753)) p48463x0_2 p48463x2_4
private theorem r48463 : Mixed 48463 48464 := rect_one (certify (K:=188) (blocks:=107) (s:=554) (t:=(-2057)) (by decide +kernel) s48463x0_1 p48463x0_4 (by decide +kernel))
private theorem g48463 : Mixed 48464 48473 := from_sparse (skip_interval (n:=9) (w:=0x8018082604088083610) (by decide +kernel))
private theorem s48473x0_1 : Sum (candidate 48473) 1 188 506 := checked (by decide +kernel)
private theorem p48473x0_1 : Sum (page 48473) 0 32 19021 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48473x1_2 : Sum (page 48473) 32 32 (-15348) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48473x0_2 : Sum (page 48473) 0 64 3673 := join (a:=0) (n:=32) (m:=32) (z:=19021) (w:=(-15348)) p48473x0_1 p48473x1_2
private theorem p48473x2_3 : Sum (page 48473) 64 32 (-19494) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48473x3_4 : Sum (page 48473) 96 11 13812 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48473x2_4 : Sum (page 48473) 64 43 (-5682) := join (a:=64) (n:=32) (m:=11) (z:=(-19494)) (w:=13812) p48473x2_3 p48473x3_4
private theorem p48473x0_4 : Sum (page 48473) 0 107 (-2009) := join (a:=0) (n:=64) (m:=43) (z:=3673) (w:=(-5682)) p48473x0_2 p48473x2_4
private theorem r48473 : Mixed 48473 48474 := rect_one (certify (K:=188) (blocks:=107) (s:=506) (t:=(-2009)) (by decide +kernel) s48473x0_1 p48473x0_4 (by decide +kernel))
private theorem g48473 : Mixed 48474 48479 := from_sparse (skip_interval (n:=5) (w:=0x2018103202) (by decide +kernel))
private theorem s48479x0_1 : Sum (candidate 48479) 1 188 539 := checked (by decide +kernel)
private theorem p48479x0_1 : Sum (page 48479) 0 32 19005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48479x1_2 : Sum (page 48479) 32 32 (-15336) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48479x0_2 : Sum (page 48479) 0 64 3669 := join (a:=0) (n:=32) (m:=32) (z:=19005) (w:=(-15336)) p48479x0_1 p48479x1_2
private theorem p48479x2_3 : Sum (page 48479) 64 32 (-19522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48479x3_4 : Sum (page 48479) 96 11 13811 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48479x2_4 : Sum (page 48479) 64 43 (-5711) := join (a:=64) (n:=32) (m:=11) (z:=(-19522)) (w:=13811) p48479x2_3 p48479x3_4
private theorem p48479x0_4 : Sum (page 48479) 0 107 (-2042) := join (a:=0) (n:=64) (m:=43) (z:=3669) (w:=(-5711)) p48479x0_2 p48479x2_4
private theorem r48479 : Mixed 48479 48480 := rect_one (certify (K:=188) (blocks:=107) (s:=539) (t:=(-2042)) (by decide +kernel) s48479x0_1 p48479x0_4 (by decide +kernel))
private theorem g48479 : Mixed 48480 48481 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s48481x0_1 : Sum (candidate 48481) 1 188 587 := checked (by decide +kernel)
private theorem p48481x0_1 : Sum (page 48481) 0 32 18999 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48481x1_2 : Sum (page 48481) 32 32 (-15359) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48481x0_2 : Sum (page 48481) 0 64 3640 := join (a:=0) (n:=32) (m:=32) (z:=18999) (w:=(-15359)) p48481x0_1 p48481x1_2
private theorem p48481x2_3 : Sum (page 48481) 64 32 (-19537) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48481x3_4 : Sum (page 48481) 96 11 13807 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48481x2_4 : Sum (page 48481) 64 43 (-5730) := join (a:=64) (n:=32) (m:=11) (z:=(-19537)) (w:=13807) p48481x2_3 p48481x3_4
private theorem p48481x0_4 : Sum (page 48481) 0 107 (-2090) := join (a:=0) (n:=64) (m:=43) (z:=3640) (w:=(-5730)) p48481x0_2 p48481x2_4
private theorem r48481 : Mixed 48481 48482 := rect_one (certify (K:=188) (blocks:=107) (s:=587) (t:=(-2090)) (by decide +kernel) s48481x0_1 p48481x0_4 (by decide +kernel))
private theorem g48481 : Mixed 48482 48487 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s48487x0_1 : Sum (candidate 48487) 1 188 553 := checked (by decide +kernel)
private theorem p48487x0_1 : Sum (page 48487) 0 32 18997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48487x1_2 : Sum (page 48487) 32 32 (-15362) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48487x0_2 : Sum (page 48487) 0 64 3635 := join (a:=0) (n:=32) (m:=32) (z:=18997) (w:=(-15362)) p48487x0_1 p48487x1_2
private theorem p48487x2_3 : Sum (page 48487) 64 32 (-19523) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48487x3_4 : Sum (page 48487) 96 11 13832 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48487x2_4 : Sum (page 48487) 64 43 (-5691) := join (a:=64) (n:=32) (m:=11) (z:=(-19523)) (w:=13832) p48487x2_3 p48487x3_4
private theorem p48487x0_4 : Sum (page 48487) 0 107 (-2056) := join (a:=0) (n:=64) (m:=43) (z:=3635) (w:=(-5691)) p48487x0_2 p48487x2_4
private theorem r48487 : Mixed 48487 48488 := rect_one (certify (K:=188) (blocks:=107) (s:=553) (t:=(-2056)) (by decide +kernel) s48487x0_1 p48487x0_4 (by decide +kernel))
private theorem g48487 : Mixed 48488 48491 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s48491x0_1 : Sum (candidate 48491) 1 188 590 := checked (by decide +kernel)
private theorem p48491x0_1 : Sum (page 48491) 0 32 18955 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48491x1_2 : Sum (page 48491) 32 32 (-15336) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48491x0_2 : Sum (page 48491) 0 64 3619 := join (a:=0) (n:=32) (m:=32) (z:=18955) (w:=(-15336)) p48491x0_1 p48491x1_2
private theorem p48491x2_3 : Sum (page 48491) 64 32 (-19540) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48491x3_4 : Sum (page 48491) 96 11 13828 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48491x2_4 : Sum (page 48491) 64 43 (-5712) := join (a:=64) (n:=32) (m:=11) (z:=(-19540)) (w:=13828) p48491x2_3 p48491x3_4
private theorem p48491x0_4 : Sum (page 48491) 0 107 (-2093) := join (a:=0) (n:=64) (m:=43) (z:=3619) (w:=(-5712)) p48491x0_2 p48491x2_4
private theorem r48491 : Mixed 48491 48492 := rect_one (certify (K:=188) (blocks:=107) (s:=590) (t:=(-2093)) (by decide +kernel) s48491x0_1 p48491x0_4 (by decide +kernel))
private theorem g48491 : Mixed 48492 48497 := from_sparse (skip_interval (n:=5) (w:=0x10018088e04) (by decide +kernel))
private theorem s48497x0_1 : Sum (candidate 48497) 1 188 576 := checked (by decide +kernel)
private theorem p48497x0_1 : Sum (page 48497) 0 32 18976 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48497x1_2 : Sum (page 48497) 32 32 (-15358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48497x0_2 : Sum (page 48497) 0 64 3618 := join (a:=0) (n:=32) (m:=32) (z:=18976) (w:=(-15358)) p48497x0_1 p48497x1_2
private theorem p48497x2_3 : Sum (page 48497) 64 32 (-19534) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48497x3_4 : Sum (page 48497) 96 11 13837 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48497x2_4 : Sum (page 48497) 64 43 (-5697) := join (a:=64) (n:=32) (m:=11) (z:=(-19534)) (w:=13837) p48497x2_3 p48497x3_4
private theorem p48497x0_4 : Sum (page 48497) 0 107 (-2079) := join (a:=0) (n:=64) (m:=43) (z:=3618) (w:=(-5697)) p48497x0_2 p48497x2_4
private theorem r48497 : Mixed 48497 48498 := rect_one (certify (K:=188) (blocks:=107) (s:=576) (t:=(-2079)) (by decide +kernel) s48497x0_1 p48497x0_4 (by decide +kernel))
private theorem g48497 : Mixed 48498 48523 := from_sparse (skip_interval (n:=25) (w:=0x23c820a202038100a0201a011602598100602028200e02048101602) (by decide +kernel))
private theorem s48523x0_1 : Sum (candidate 48523) 1 188 516 := checked (by decide +kernel)
private theorem p48523x0_1 : Sum (page 48523) 0 32 18967 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48523x1_2 : Sum (page 48523) 32 32 (-15297) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48523x0_2 : Sum (page 48523) 0 64 3670 := join (a:=0) (n:=32) (m:=32) (z:=18967) (w:=(-15297)) p48523x0_1 p48523x1_2
private theorem p48523x2_3 : Sum (page 48523) 64 32 (-19524) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48523x3_4 : Sum (page 48523) 96 11 13835 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48523x2_4 : Sum (page 48523) 64 43 (-5689) := join (a:=64) (n:=32) (m:=11) (z:=(-19524)) (w:=13835) p48523x2_3 p48523x3_4
private theorem p48523x0_4 : Sum (page 48523) 0 107 (-2019) := join (a:=0) (n:=64) (m:=43) (z:=3670) (w:=(-5689)) p48523x0_2 p48523x2_4
private theorem r48523 : Mixed 48523 48524 := rect_one (certify (K:=188) (blocks:=107) (s:=516) (t:=(-2019)) (by decide +kernel) s48523x0_1 p48523x0_4 (by decide +kernel))
private theorem g48523 : Mixed 48524 48527 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s48527x0_1 : Sum (candidate 48527) 1 188 480 := checked (by decide +kernel)
private theorem p48527x0_1 : Sum (page 48527) 0 32 19003 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48527x1_2 : Sum (page 48527) 32 32 (-15333) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48527x0_2 : Sum (page 48527) 0 64 3670 := join (a:=0) (n:=32) (m:=32) (z:=19003) (w:=(-15333)) p48527x0_1 p48527x1_2
private theorem p48527x2_3 : Sum (page 48527) 64 32 (-19491) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48527x3_4 : Sum (page 48527) 96 11 13838 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48527x2_4 : Sum (page 48527) 64 43 (-5653) := join (a:=64) (n:=32) (m:=11) (z:=(-19491)) (w:=13838) p48527x2_3 p48527x3_4
private theorem p48527x0_4 : Sum (page 48527) 0 107 (-1983) := join (a:=0) (n:=64) (m:=43) (z:=3670) (w:=(-5653)) p48527x0_2 p48527x2_4
private theorem r48527 : Mixed 48527 48528 := rect_one (certify (K:=188) (blocks:=107) (s:=480) (t:=(-1983)) (by decide +kernel) s48527x0_1 p48527x0_4 (by decide +kernel))
private theorem g48527 : Mixed 48528 48533 := from_sparse (skip_interval (n:=5) (w:=0x4018081a10) (by decide +kernel))
private theorem s48533x0_1 : Sum (candidate 48533) 1 188 463 := checked (by decide +kernel)
private theorem p48533x0_1 : Sum (page 48533) 0 32 19016 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48533x1_2 : Sum (page 48533) 32 32 (-15307) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48533x0_2 : Sum (page 48533) 0 64 3709 := join (a:=0) (n:=32) (m:=32) (z:=19016) (w:=(-15307)) p48533x0_1 p48533x1_2
private theorem p48533x2_3 : Sum (page 48533) 64 32 (-19511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48533x3_4 : Sum (page 48533) 96 11 13836 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48533x2_4 : Sum (page 48533) 64 43 (-5675) := join (a:=64) (n:=32) (m:=11) (z:=(-19511)) (w:=13836) p48533x2_3 p48533x3_4
private theorem p48533x0_4 : Sum (page 48533) 0 107 (-1966) := join (a:=0) (n:=64) (m:=43) (z:=3709) (w:=(-5675)) p48533x0_2 p48533x2_4
private theorem r48533 : Mixed 48533 48534 := rect_one (certify (K:=188) (blocks:=107) (s:=463) (t:=(-1966)) (by decide +kernel) s48533x0_1 p48533x0_4 (by decide +kernel))
private theorem g48533 : Mixed 48534 48539 := from_sparse (skip_interval (n:=5) (w:=0x2048200a02) (by decide +kernel))
private theorem s48539x0_1 : Sum (candidate 48539) 1 188 465 := checked (by decide +kernel)
private theorem p48539x0_1 : Sum (page 48539) 0 32 19010 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48539x1_2 : Sum (page 48539) 32 32 (-15273) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48539x0_2 : Sum (page 48539) 0 64 3737 := join (a:=0) (n:=32) (m:=32) (z:=19010) (w:=(-15273)) p48539x0_1 p48539x1_2
private theorem p48539x2_3 : Sum (page 48539) 64 32 (-19540) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48539x3_4 : Sum (page 48539) 96 11 13835 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48539x2_4 : Sum (page 48539) 64 43 (-5705) := join (a:=64) (n:=32) (m:=11) (z:=(-19540)) (w:=13835) p48539x2_3 p48539x3_4
private theorem p48539x0_4 : Sum (page 48539) 0 107 (-1968) := join (a:=0) (n:=64) (m:=43) (z:=3737) (w:=(-5705)) p48539x0_2 p48539x2_4
private theorem r48539 : Mixed 48539 48540 := rect_one (certify (K:=188) (blocks:=107) (s:=465) (t:=(-1968)) (by decide +kernel) s48539x0_1 p48539x0_4 (by decide +kernel))
private theorem g48539 : Mixed 48540 48541 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s48541x0_1 : Sum (candidate 48541) 1 188 447 := checked (by decide +kernel)
private theorem p48541x0_1 : Sum (page 48541) 0 32 19021 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48541x1_2 : Sum (page 48541) 32 32 (-15282) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48541x0_2 : Sum (page 48541) 0 64 3739 := join (a:=0) (n:=32) (m:=32) (z:=19021) (w:=(-15282)) p48541x0_1 p48541x1_2
private theorem p48541x2_3 : Sum (page 48541) 64 32 (-19531) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48541x3_4 : Sum (page 48541) 96 11 13842 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48541x2_4 : Sum (page 48541) 64 43 (-5689) := join (a:=64) (n:=32) (m:=11) (z:=(-19531)) (w:=13842) p48541x2_3 p48541x3_4
private theorem p48541x0_4 : Sum (page 48541) 0 107 (-1950) := join (a:=0) (n:=64) (m:=43) (z:=3739) (w:=(-5689)) p48541x0_2 p48541x2_4
private theorem r48541 : Mixed 48541 48542 := rect_one (certify (K:=188) (blocks:=107) (s:=447) (t:=(-1950)) (by decide +kernel) s48541x0_1 p48541x0_4 (by decide +kernel))
private theorem g48541 : Mixed 48542 48563 := from_sparse (skip_interval (n:=21) (w:=0x20184062021d81012020b8205e02018105602028800602) (by decide +kernel))
private theorem s48563x0_1 : Sum (candidate 48563) 1 187 449 := checked (by decide +kernel)
private theorem p48563x0_1 : Sum (page 48563) 0 32 18932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48563x1_2 : Sum (page 48563) 32 32 (-15257) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48563x0_2 : Sum (page 48563) 0 64 3675 := join (a:=0) (n:=32) (m:=32) (z:=18932) (w:=(-15257)) p48563x0_1 p48563x1_2
private theorem p48563x2_3 : Sum (page 48563) 64 32 (-19468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48563x3_4 : Sum (page 48563) 96 11 13849 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48563x2_4 : Sum (page 48563) 64 43 (-5619) := join (a:=64) (n:=32) (m:=11) (z:=(-19468)) (w:=13849) p48563x2_3 p48563x3_4
private theorem p48563x0_4 : Sum (page 48563) 0 107 (-1944) := join (a:=0) (n:=64) (m:=43) (z:=3675) (w:=(-5619)) p48563x0_2 p48563x2_4
private theorem r48563 : Mixed 48563 48564 := rect_one (certify (K:=187) (blocks:=107) (s:=449) (t:=(-1944)) (by decide +kernel) s48563x0_1 p48563x0_4 (by decide +kernel))
private theorem g48563 : Mixed 48564 48571 := from_sparse (skip_interval (n:=7) (w:=0x82208018080a04) (by decide +kernel))
private theorem s48571x0_1 : Sum (candidate 48571) 1 187 455 := checked (by decide +kernel)
private theorem p48571x0_1 : Sum (page 48571) 0 32 18945 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48571x1_2 : Sum (page 48571) 32 32 (-15270) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48571x0_2 : Sum (page 48571) 0 64 3675 := join (a:=0) (n:=32) (m:=32) (z:=18945) (w:=(-15270)) p48571x0_1 p48571x1_2
private theorem p48571x2_3 : Sum (page 48571) 64 32 (-19466) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48571x3_4 : Sum (page 48571) 96 11 13841 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48571x2_4 : Sum (page 48571) 64 43 (-5625) := join (a:=64) (n:=32) (m:=11) (z:=(-19466)) (w:=13841) p48571x2_3 p48571x3_4
private theorem p48571x0_4 : Sum (page 48571) 0 107 (-1950) := join (a:=0) (n:=64) (m:=43) (z:=3675) (w:=(-5625)) p48571x0_2 p48571x2_4
private theorem r48571 : Mixed 48571 48572 := rect_one (certify (K:=187) (blocks:=107) (s:=455) (t:=(-1950)) (by decide +kernel) s48571x0_1 p48571x0_4 (by decide +kernel))
private theorem g48571 : Mixed 48572 48589 := from_sparse (skip_interval (n:=17) (w:=0x4038080608098081a04018083e400c8083604) (by decide +kernel))
private theorem s48589x0_1 : Sum (candidate 48589) 1 187 479 := checked (by decide +kernel)
private theorem p48589x0_1 : Sum (page 48589) 0 32 18957 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48589x1_2 : Sum (page 48589) 32 32 (-15276) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48589x0_2 : Sum (page 48589) 0 64 3681 := join (a:=0) (n:=32) (m:=32) (z:=18957) (w:=(-15276)) p48589x0_1 p48589x1_2
private theorem p48589x2_3 : Sum (page 48589) 64 32 (-19484) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48589x3_4 : Sum (page 48589) 96 11 13829 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48589x2_4 : Sum (page 48589) 64 43 (-5655) := join (a:=64) (n:=32) (m:=11) (z:=(-19484)) (w:=13829) p48589x2_3 p48589x3_4
private theorem p48589x0_4 : Sum (page 48589) 0 107 (-1974) := join (a:=0) (n:=64) (m:=43) (z:=3681) (w:=(-5655)) p48589x0_2 p48589x2_4
private theorem r48589 : Mixed 48589 48590 := rect_one (certify (K:=187) (blocks:=107) (s:=479) (t:=(-1974)) (by decide +kernel) s48589x0_1 p48589x0_4 (by decide +kernel))
private theorem g48589 : Mixed 48590 48593 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s48593x0_1 : Sum (candidate 48593) 1 187 508 := checked (by decide +kernel)
private theorem p48593x0_1 : Sum (page 48593) 0 32 18951 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48593x1_2 : Sum (page 48593) 32 32 (-15284) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48593x0_2 : Sum (page 48593) 0 64 3667 := join (a:=0) (n:=32) (m:=32) (z:=18951) (w:=(-15284)) p48593x0_1 p48593x1_2
private theorem p48593x2_3 : Sum (page 48593) 64 32 (-19493) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48593x3_4 : Sum (page 48593) 96 11 13823 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48593x2_4 : Sum (page 48593) 64 43 (-5670) := join (a:=64) (n:=32) (m:=11) (z:=(-19493)) (w:=13823) p48593x2_3 p48593x3_4
private theorem p48593x0_4 : Sum (page 48593) 0 107 (-2003) := join (a:=0) (n:=64) (m:=43) (z:=3667) (w:=(-5670)) p48593x0_2 p48593x2_4
private theorem r48593 : Mixed 48593 48594 := rect_one (certify (K:=187) (blocks:=107) (s:=508) (t:=(-2003)) (by decide +kernel) s48593x0_1 p48593x0_4 (by decide +kernel))
private theorem g48593 : Mixed 48594 48611 := from_sparse (skip_interval (n:=17) (w:=0x2048801a02028100602038202e02018100a02) (by decide +kernel))
private theorem s48611x0_1 : Sum (candidate 48611) 1 187 478 := checked (by decide +kernel)
private theorem p48611x0_1 : Sum (page 48611) 0 32 18966 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48611x1_2 : Sum (page 48611) 32 32 (-15284) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48611x0_2 : Sum (page 48611) 0 64 3682 := join (a:=0) (n:=32) (m:=32) (z:=18966) (w:=(-15284)) p48611x0_1 p48611x1_2
private theorem p48611x2_3 : Sum (page 48611) 64 32 (-19503) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48611x3_4 : Sum (page 48611) 96 11 13848 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48611x2_4 : Sum (page 48611) 64 43 (-5655) := join (a:=64) (n:=32) (m:=11) (z:=(-19503)) (w:=13848) p48611x2_3 p48611x3_4
private theorem p48611x0_4 : Sum (page 48611) 0 107 (-1973) := join (a:=0) (n:=64) (m:=43) (z:=3682) (w:=(-5655)) p48611x0_2 p48611x2_4
private theorem r48611 : Mixed 48611 48612 := rect_one (certify (K:=187) (blocks:=107) (s:=478) (t:=(-1973)) (by decide +kernel) s48611x0_1 p48611x0_4 (by decide +kernel))
private theorem g48611 : Mixed 48612 48619 := from_sparse (skip_interval (n:=7) (w:=0x87a08018095a04) (by decide +kernel))
private theorem s48619x0_1 : Sum (candidate 48619) 1 187 507 := checked (by decide +kernel)
private theorem p48619x0_1 : Sum (page 48619) 0 32 18897 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48619x1_2 : Sum (page 48619) 32 32 (-15259) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48619x0_2 : Sum (page 48619) 0 64 3638 := join (a:=0) (n:=32) (m:=32) (z:=18897) (w:=(-15259)) p48619x0_1 p48619x1_2
private theorem p48619x2_3 : Sum (page 48619) 64 32 (-19475) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48619x3_4 : Sum (page 48619) 96 11 13835 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48619x2_4 : Sum (page 48619) 64 43 (-5640) := join (a:=64) (n:=32) (m:=11) (z:=(-19475)) (w:=13835) p48619x2_3 p48619x3_4
private theorem p48619x0_4 : Sum (page 48619) 0 107 (-2002) := join (a:=0) (n:=64) (m:=43) (z:=3638) (w:=(-5640)) p48619x0_2 p48619x2_4
private theorem r48619 : Mixed 48619 48620 := rect_one (certify (K:=187) (blocks:=107) (s:=507) (t:=(-2002)) (by decide +kernel) s48619x0_1 p48619x0_4 (by decide +kernel))
private theorem g48619 : Mixed 48620 48623 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s48623x0_1 : Sum (candidate 48623) 1 187 483 := checked (by decide +kernel)
private theorem p48623x0_1 : Sum (page 48623) 0 32 18915 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48623x1_2 : Sum (page 48623) 32 32 (-15275) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48623x0_2 : Sum (page 48623) 0 64 3640 := join (a:=0) (n:=32) (m:=32) (z:=18915) (w:=(-15275)) p48623x0_1 p48623x1_2
private theorem p48623x2_3 : Sum (page 48623) 64 32 (-19452) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48623x3_4 : Sum (page 48623) 96 11 13834 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48623x2_4 : Sum (page 48623) 64 43 (-5618) := join (a:=64) (n:=32) (m:=11) (z:=(-19452)) (w:=13834) p48623x2_3 p48623x3_4
private theorem p48623x0_4 : Sum (page 48623) 0 107 (-1978) := join (a:=0) (n:=64) (m:=43) (z:=3640) (w:=(-5618)) p48623x0_2 p48623x2_4
private theorem r48623 : Mixed 48623 48624 := rect_one (certify (K:=187) (blocks:=107) (s:=483) (t:=(-1978)) (by decide +kernel) s48623x0_1 p48623x0_4 (by decide +kernel))
private theorem g48623 : Mixed 48624 48647 := from_sparse (skip_interval (n:=23) (w:=0x8120403808fe5f018082204028080608058080e040d808fa10) (by decide +kernel))
private theorem s48647x0_1 : Sum (candidate 48647) 1 187 447 := checked (by decide +kernel)
private theorem p48647x0_1 : Sum (page 48647) 0 32 18920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48647x1_2 : Sum (page 48647) 32 32 (-15245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48647x0_2 : Sum (page 48647) 0 64 3675 := join (a:=0) (n:=32) (m:=32) (z:=18920) (w:=(-15245)) p48647x0_1 p48647x1_2
private theorem p48647x2_3 : Sum (page 48647) 64 32 (-19435) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48647x3_4 : Sum (page 48647) 96 11 13818 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48647x2_4 : Sum (page 48647) 64 43 (-5617) := join (a:=64) (n:=32) (m:=11) (z:=(-19435)) (w:=13818) p48647x2_3 p48647x3_4
private theorem p48647x0_4 : Sum (page 48647) 0 107 (-1942) := join (a:=0) (n:=64) (m:=43) (z:=3675) (w:=(-5617)) p48647x0_2 p48647x2_4
private theorem r48647 : Mixed 48647 48648 := rect_one (certify (K:=187) (blocks:=107) (s:=447) (t:=(-1942)) (by decide +kernel) s48647x0_1 p48647x0_4 (by decide +kernel))
private theorem g48647 : Mixed 48648 48649 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s48649x0_1 : Sum (candidate 48649) 1 187 462 := checked (by decide +kernel)
private theorem p48649x0_1 : Sum (page 48649) 0 32 18930 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48649x1_2 : Sum (page 48649) 32 32 (-15251) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48649x0_2 : Sum (page 48649) 0 64 3679 := join (a:=0) (n:=32) (m:=32) (z:=18930) (w:=(-15251)) p48649x0_1 p48649x1_2
private theorem p48649x2_3 : Sum (page 48649) 64 32 (-19453) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48649x3_4 : Sum (page 48649) 96 11 13817 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48649x2_4 : Sum (page 48649) 64 43 (-5636) := join (a:=64) (n:=32) (m:=11) (z:=(-19453)) (w:=13817) p48649x2_3 p48649x3_4
private theorem p48649x0_4 : Sum (page 48649) 0 107 (-1957) := join (a:=0) (n:=64) (m:=43) (z:=3679) (w:=(-5636)) p48649x0_2 p48649x2_4
private theorem r48649 : Mixed 48649 48650 := rect_one (certify (K:=187) (blocks:=107) (s:=462) (t:=(-1957)) (by decide +kernel) s48649x0_1 p48649x0_4 (by decide +kernel))
private theorem g48649 : Mixed 48650 48661 := from_sparse (skip_interval (n:=11) (w:=0x101a02018400a02058100602) (by decide +kernel))
private theorem s48661x0_1 : Sum (candidate 48661) 1 187 459 := checked (by decide +kernel)
private theorem p48661x0_1 : Sum (page 48661) 0 32 18970 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48661x1_2 : Sum (page 48661) 32 32 (-15275) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48661x0_2 : Sum (page 48661) 0 64 3695 := join (a:=0) (n:=32) (m:=32) (z:=18970) (w:=(-15275)) p48661x0_1 p48661x1_2
private theorem p48661x2_3 : Sum (page 48661) 64 32 (-19449) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48661x3_4 : Sum (page 48661) 96 11 13800 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48661x2_4 : Sum (page 48661) 64 43 (-5649) := join (a:=64) (n:=32) (m:=11) (z:=(-19449)) (w:=13800) p48661x2_3 p48661x3_4
private theorem p48661x0_4 : Sum (page 48661) 0 107 (-1954) := join (a:=0) (n:=64) (m:=43) (z:=3695) (w:=(-5649)) p48661x0_2 p48661x2_4
private theorem r48661 : Mixed 48661 48662 := rect_one (certify (K:=187) (blocks:=107) (s:=459) (t:=(-1954)) (by decide +kernel) s48661x0_1 p48661x0_4 (by decide +kernel))
private theorem g48661 : Mixed 48662 48673 := from_sparse (skip_interval (n:=11) (w:=0x800e02018105202028201202) (by decide +kernel))
private theorem h0_1 : Mixed 48157 48158 := r48157
private theorem h1_2 : Mixed 48158 48163 := g48157
private theorem h2_3 : Mixed 48163 48164 := r48163
private theorem h1_3 : Mixed 48158 48164 := mixed_join (b:=48163) h1_2 h2_3
private theorem h0_3 : Mixed 48157 48164 := mixed_join (b:=48158) h0_1 h1_3
private theorem h3_4 : Mixed 48164 48179 := g48163
private theorem h4_5 : Mixed 48179 48180 := r48179
private theorem h5_6 : Mixed 48180 48187 := g48179
private theorem h4_6 : Mixed 48179 48187 := mixed_join (b:=48180) h4_5 h5_6
private theorem h3_6 : Mixed 48164 48187 := mixed_join (b:=48179) h3_4 h4_6
private theorem h0_6 : Mixed 48157 48187 := mixed_join (b:=48164) h0_3 h3_6
private theorem h6_7 : Mixed 48187 48188 := r48187
private theorem h7_8 : Mixed 48188 48193 := g48187
private theorem h8_9 : Mixed 48193 48194 := r48193
private theorem h7_9 : Mixed 48188 48194 := mixed_join (b:=48193) h7_8 h8_9
private theorem h6_9 : Mixed 48187 48194 := mixed_join (b:=48188) h6_7 h7_9
private theorem h9_10 : Mixed 48194 48197 := g48193
private theorem h10_11 : Mixed 48197 48198 := r48197
private theorem h11_12 : Mixed 48198 48221 := g48197
private theorem h10_12 : Mixed 48197 48221 := mixed_join (b:=48198) h10_11 h11_12
private theorem h9_12 : Mixed 48194 48221 := mixed_join (b:=48197) h9_10 h10_12
private theorem h6_12 : Mixed 48187 48221 := mixed_join (b:=48194) h6_9 h9_12
private theorem h0_12 : Mixed 48157 48221 := mixed_join (b:=48187) h0_6 h6_12
private theorem h12_13 : Mixed 48221 48222 := r48221
private theorem h13_14 : Mixed 48222 48239 := g48221
private theorem h14_15 : Mixed 48239 48240 := r48239
private theorem h13_15 : Mixed 48222 48240 := mixed_join (b:=48239) h13_14 h14_15
private theorem h12_15 : Mixed 48221 48240 := mixed_join (b:=48222) h12_13 h13_15
private theorem h15_16 : Mixed 48240 48247 := g48239
private theorem h16_17 : Mixed 48247 48248 := r48247
private theorem h17_18 : Mixed 48248 48259 := g48247
private theorem h16_18 : Mixed 48247 48259 := mixed_join (b:=48248) h16_17 h17_18
private theorem h15_18 : Mixed 48240 48259 := mixed_join (b:=48247) h15_16 h16_18
private theorem h12_18 : Mixed 48221 48259 := mixed_join (b:=48240) h12_15 h15_18
private theorem h18_19 : Mixed 48259 48260 := r48259
private theorem h19_20 : Mixed 48260 48271 := g48259
private theorem h20_21 : Mixed 48271 48272 := r48271
private theorem h19_21 : Mixed 48260 48272 := mixed_join (b:=48271) h19_20 h20_21
private theorem h18_21 : Mixed 48259 48272 := mixed_join (b:=48260) h18_19 h19_21
private theorem h21_22 : Mixed 48272 48281 := g48271
private theorem h22_23 : Mixed 48281 48282 := r48281
private theorem h23_24 : Mixed 48282 48299 := g48281
private theorem h22_24 : Mixed 48281 48299 := mixed_join (b:=48282) h22_23 h23_24
private theorem h21_24 : Mixed 48272 48299 := mixed_join (b:=48281) h21_22 h22_24
private theorem h18_24 : Mixed 48259 48299 := mixed_join (b:=48272) h18_21 h21_24
private theorem h12_24 : Mixed 48221 48299 := mixed_join (b:=48259) h12_18 h18_24
private theorem h0_24 : Mixed 48157 48299 := mixed_join (b:=48221) h0_12 h12_24
private theorem h24_25 : Mixed 48299 48300 := r48299
private theorem h25_26 : Mixed 48300 48311 := g48299
private theorem h26_27 : Mixed 48311 48312 := r48311
private theorem h25_27 : Mixed 48300 48312 := mixed_join (b:=48311) h25_26 h26_27
private theorem h24_27 : Mixed 48299 48312 := mixed_join (b:=48300) h24_25 h25_27
private theorem h27_28 : Mixed 48312 48313 := g48311
private theorem h28_29 : Mixed 48313 48314 := r48313
private theorem h29_30 : Mixed 48314 48337 := g48313
private theorem h28_30 : Mixed 48313 48337 := mixed_join (b:=48314) h28_29 h29_30
private theorem h27_30 : Mixed 48312 48337 := mixed_join (b:=48313) h27_28 h28_30
private theorem h24_30 : Mixed 48299 48337 := mixed_join (b:=48312) h24_27 h27_30
private theorem h30_31 : Mixed 48337 48338 := r48337
private theorem h31_32 : Mixed 48338 48341 := g48337
private theorem h32_33 : Mixed 48341 48342 := r48341
private theorem h31_33 : Mixed 48338 48342 := mixed_join (b:=48341) h31_32 h32_33
private theorem h30_33 : Mixed 48337 48342 := mixed_join (b:=48338) h30_31 h31_33
private theorem h33_34 : Mixed 48342 48353 := g48341
private theorem h34_35 : Mixed 48353 48354 := r48353
private theorem h35_36 : Mixed 48354 48371 := g48353
private theorem h34_36 : Mixed 48353 48371 := mixed_join (b:=48354) h34_35 h35_36
private theorem h33_36 : Mixed 48342 48371 := mixed_join (b:=48353) h33_34 h34_36
private theorem h30_36 : Mixed 48337 48371 := mixed_join (b:=48342) h30_33 h33_36
private theorem h24_36 : Mixed 48299 48371 := mixed_join (b:=48337) h24_30 h30_36
private theorem h36_37 : Mixed 48371 48372 := r48371
private theorem h37_38 : Mixed 48372 48383 := g48371
private theorem h38_39 : Mixed 48383 48384 := r48383
private theorem h37_39 : Mixed 48372 48384 := mixed_join (b:=48383) h37_38 h38_39
private theorem h36_39 : Mixed 48371 48384 := mixed_join (b:=48372) h36_37 h37_39
private theorem h39_40 : Mixed 48384 48397 := g48383
private theorem h40_41 : Mixed 48397 48398 := r48397
private theorem h41_42 : Mixed 48398 48407 := g48397
private theorem h40_42 : Mixed 48397 48407 := mixed_join (b:=48398) h40_41 h41_42
private theorem h39_42 : Mixed 48384 48407 := mixed_join (b:=48397) h39_40 h40_42
private theorem h36_42 : Mixed 48371 48407 := mixed_join (b:=48384) h36_39 h39_42
private theorem h42_43 : Mixed 48407 48408 := r48407
private theorem h43_44 : Mixed 48408 48409 := g48407
private theorem h44_45 : Mixed 48409 48410 := r48409
private theorem h43_45 : Mixed 48408 48410 := mixed_join (b:=48409) h43_44 h44_45
private theorem h42_45 : Mixed 48407 48410 := mixed_join (b:=48408) h42_43 h43_45
private theorem h45_46 : Mixed 48410 48413 := g48409
private theorem h46_47 : Mixed 48413 48414 := r48413
private theorem h47_48 : Mixed 48414 48437 := g48413
private theorem h46_48 : Mixed 48413 48437 := mixed_join (b:=48414) h46_47 h47_48
private theorem h45_48 : Mixed 48410 48437 := mixed_join (b:=48413) h45_46 h46_48
private theorem h42_48 : Mixed 48407 48437 := mixed_join (b:=48410) h42_45 h45_48
private theorem h36_48 : Mixed 48371 48437 := mixed_join (b:=48407) h36_42 h42_48
private theorem h24_48 : Mixed 48299 48437 := mixed_join (b:=48371) h24_36 h36_48
private theorem h0_48 : Mixed 48157 48437 := mixed_join (b:=48299) h0_24 h24_48
private theorem h48_49 : Mixed 48437 48438 := r48437
private theorem h49_50 : Mixed 48438 48449 := g48437
private theorem h50_51 : Mixed 48449 48450 := r48449
private theorem h49_51 : Mixed 48438 48450 := mixed_join (b:=48449) h49_50 h50_51
private theorem h48_51 : Mixed 48437 48450 := mixed_join (b:=48438) h48_49 h49_51
private theorem h51_52 : Mixed 48450 48463 := g48449
private theorem h52_53 : Mixed 48463 48464 := r48463
private theorem h53_54 : Mixed 48464 48473 := g48463
private theorem h52_54 : Mixed 48463 48473 := mixed_join (b:=48464) h52_53 h53_54
private theorem h51_54 : Mixed 48450 48473 := mixed_join (b:=48463) h51_52 h52_54
private theorem h48_54 : Mixed 48437 48473 := mixed_join (b:=48450) h48_51 h51_54
private theorem h54_55 : Mixed 48473 48474 := r48473
private theorem h55_56 : Mixed 48474 48479 := g48473
private theorem h56_57 : Mixed 48479 48480 := r48479
private theorem h55_57 : Mixed 48474 48480 := mixed_join (b:=48479) h55_56 h56_57
private theorem h54_57 : Mixed 48473 48480 := mixed_join (b:=48474) h54_55 h55_57
private theorem h57_58 : Mixed 48480 48481 := g48479
private theorem h58_59 : Mixed 48481 48482 := r48481
private theorem h59_60 : Mixed 48482 48487 := g48481
private theorem h58_60 : Mixed 48481 48487 := mixed_join (b:=48482) h58_59 h59_60
private theorem h57_60 : Mixed 48480 48487 := mixed_join (b:=48481) h57_58 h58_60
private theorem h54_60 : Mixed 48473 48487 := mixed_join (b:=48480) h54_57 h57_60
private theorem h48_60 : Mixed 48437 48487 := mixed_join (b:=48473) h48_54 h54_60
private theorem h60_61 : Mixed 48487 48488 := r48487
private theorem h61_62 : Mixed 48488 48491 := g48487
private theorem h62_63 : Mixed 48491 48492 := r48491
private theorem h61_63 : Mixed 48488 48492 := mixed_join (b:=48491) h61_62 h62_63
private theorem h60_63 : Mixed 48487 48492 := mixed_join (b:=48488) h60_61 h61_63
private theorem h63_64 : Mixed 48492 48497 := g48491
private theorem h64_65 : Mixed 48497 48498 := r48497
private theorem h65_66 : Mixed 48498 48523 := g48497
private theorem h64_66 : Mixed 48497 48523 := mixed_join (b:=48498) h64_65 h65_66
private theorem h63_66 : Mixed 48492 48523 := mixed_join (b:=48497) h63_64 h64_66
private theorem h60_66 : Mixed 48487 48523 := mixed_join (b:=48492) h60_63 h63_66
private theorem h66_67 : Mixed 48523 48524 := r48523
private theorem h67_68 : Mixed 48524 48527 := g48523
private theorem h68_69 : Mixed 48527 48528 := r48527
private theorem h67_69 : Mixed 48524 48528 := mixed_join (b:=48527) h67_68 h68_69
private theorem h66_69 : Mixed 48523 48528 := mixed_join (b:=48524) h66_67 h67_69
private theorem h69_70 : Mixed 48528 48533 := g48527
private theorem h70_71 : Mixed 48533 48534 := r48533
private theorem h71_72 : Mixed 48534 48539 := g48533
private theorem h70_72 : Mixed 48533 48539 := mixed_join (b:=48534) h70_71 h71_72
private theorem h69_72 : Mixed 48528 48539 := mixed_join (b:=48533) h69_70 h70_72
private theorem h66_72 : Mixed 48523 48539 := mixed_join (b:=48528) h66_69 h69_72
private theorem h60_72 : Mixed 48487 48539 := mixed_join (b:=48523) h60_66 h66_72
private theorem h48_72 : Mixed 48437 48539 := mixed_join (b:=48487) h48_60 h60_72
private theorem h72_73 : Mixed 48539 48540 := r48539
private theorem h73_74 : Mixed 48540 48541 := g48539
private theorem h74_75 : Mixed 48541 48542 := r48541
private theorem h73_75 : Mixed 48540 48542 := mixed_join (b:=48541) h73_74 h74_75
private theorem h72_75 : Mixed 48539 48542 := mixed_join (b:=48540) h72_73 h73_75
private theorem h75_76 : Mixed 48542 48563 := g48541
private theorem h76_77 : Mixed 48563 48564 := r48563
private theorem h77_78 : Mixed 48564 48571 := g48563
private theorem h76_78 : Mixed 48563 48571 := mixed_join (b:=48564) h76_77 h77_78
private theorem h75_78 : Mixed 48542 48571 := mixed_join (b:=48563) h75_76 h76_78
private theorem h72_78 : Mixed 48539 48571 := mixed_join (b:=48542) h72_75 h75_78
private theorem h78_79 : Mixed 48571 48572 := r48571
private theorem h79_80 : Mixed 48572 48589 := g48571
private theorem h80_81 : Mixed 48589 48590 := r48589
private theorem h79_81 : Mixed 48572 48590 := mixed_join (b:=48589) h79_80 h80_81
private theorem h78_81 : Mixed 48571 48590 := mixed_join (b:=48572) h78_79 h79_81
private theorem h81_82 : Mixed 48590 48593 := g48589
private theorem h82_83 : Mixed 48593 48594 := r48593
private theorem h83_84 : Mixed 48594 48611 := g48593
private theorem h82_84 : Mixed 48593 48611 := mixed_join (b:=48594) h82_83 h83_84
private theorem h81_84 : Mixed 48590 48611 := mixed_join (b:=48593) h81_82 h82_84
private theorem h78_84 : Mixed 48571 48611 := mixed_join (b:=48590) h78_81 h81_84
private theorem h72_84 : Mixed 48539 48611 := mixed_join (b:=48571) h72_78 h78_84
private theorem h84_85 : Mixed 48611 48612 := r48611
private theorem h85_86 : Mixed 48612 48619 := g48611
private theorem h86_87 : Mixed 48619 48620 := r48619
private theorem h85_87 : Mixed 48612 48620 := mixed_join (b:=48619) h85_86 h86_87
private theorem h84_87 : Mixed 48611 48620 := mixed_join (b:=48612) h84_85 h85_87
private theorem h87_88 : Mixed 48620 48623 := g48619
private theorem h88_89 : Mixed 48623 48624 := r48623
private theorem h89_90 : Mixed 48624 48647 := g48623
private theorem h88_90 : Mixed 48623 48647 := mixed_join (b:=48624) h88_89 h89_90
private theorem h87_90 : Mixed 48620 48647 := mixed_join (b:=48623) h87_88 h88_90
private theorem h84_90 : Mixed 48611 48647 := mixed_join (b:=48620) h84_87 h87_90
private theorem h90_91 : Mixed 48647 48648 := r48647
private theorem h91_92 : Mixed 48648 48649 := g48647
private theorem h92_93 : Mixed 48649 48650 := r48649
private theorem h91_93 : Mixed 48648 48650 := mixed_join (b:=48649) h91_92 h92_93
private theorem h90_93 : Mixed 48647 48650 := mixed_join (b:=48648) h90_91 h91_93
private theorem h93_94 : Mixed 48650 48661 := g48649
private theorem h94_95 : Mixed 48661 48662 := r48661
private theorem h95_96 : Mixed 48662 48673 := g48661
private theorem h94_96 : Mixed 48661 48673 := mixed_join (b:=48662) h94_95 h95_96
private theorem h93_96 : Mixed 48650 48673 := mixed_join (b:=48661) h93_94 h94_96
private theorem h90_96 : Mixed 48647 48673 := mixed_join (b:=48650) h90_93 h93_96
private theorem h84_96 : Mixed 48611 48673 := mixed_join (b:=48647) h84_90 h90_96
private theorem h72_96 : Mixed 48539 48673 := mixed_join (b:=48611) h72_84 h84_96
private theorem h48_96 : Mixed 48437 48673 := mixed_join (b:=48539) h48_72 h72_96
private theorem h0_96 : Mixed 48157 48673 := mixed_join (b:=48437) h0_48 h48_96
public theorem rows : Mixed 48157 48673 := h0_96
end ButheNumeric.Rect.RectGroup105
