module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup110
private theorem s50683x0_1 : Sum (candidate 50683) 1 183 518 := checked (by decide +kernel)
private theorem p50683x0_1 : Sum (page 50683) 0 32 18167 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50683x1_2 : Sum (page 50683) 32 32 (-14664) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50683x0_2 : Sum (page 50683) 0 64 3503 := join (a:=0) (n:=32) (m:=32) (z:=18167) (w:=(-14664)) p50683x0_1 p50683x1_2
private theorem p50683x2_3 : Sum (page 50683) 64 32 (-18680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50683x3_4 : Sum (page 50683) 96 9 13562 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50683x2_4 : Sum (page 50683) 64 41 (-5118) := join (a:=64) (n:=32) (m:=9) (z:=(-18680)) (w:=13562) p50683x2_3 p50683x3_4
private theorem p50683x0_4 : Sum (page 50683) 0 105 (-1615) := join (a:=0) (n:=64) (m:=41) (z:=3503) (w:=(-5118)) p50683x0_2 p50683x2_4
private theorem r50683 : Mixed 50683 50684 := rect_one (certify (K:=183) (blocks:=105) (s:=518) (t:=(-1615)) (by decide +kernel) s50683x0_1 p50683x0_4 (by decide +kernel))
private theorem g50683 : Mixed 50684 50707 := from_sparse (skip_interval (n:=23) (w:=0x80a10018080e043c8081208028094604018095a63038080604) (by decide +kernel))
private theorem s50707x0_1 : Sum (candidate 50707) 1 183 408 := checked (by decide +kernel)
private theorem p50707x0_1 : Sum (page 50707) 0 32 18199 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50707x1_2 : Sum (page 50707) 32 32 (-14683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50707x0_2 : Sum (page 50707) 0 64 3516 := join (a:=0) (n:=32) (m:=32) (z:=18199) (w:=(-14683)) p50707x0_1 p50707x1_2
private theorem p50707x2_3 : Sum (page 50707) 64 32 (-18584) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50707x3_4 : Sum (page 50707) 96 9 13563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50707x2_4 : Sum (page 50707) 64 41 (-5021) := join (a:=64) (n:=32) (m:=9) (z:=(-18584)) (w:=13563) p50707x2_3 p50707x3_4
private theorem p50707x0_4 : Sum (page 50707) 0 105 (-1505) := join (a:=0) (n:=64) (m:=41) (z:=3516) (w:=(-5021)) p50707x0_2 p50707x2_4
private theorem r50707 : Mixed 50707 50708 := rect_one (certify (K:=183) (blocks:=105) (s:=408) (t:=(-1505)) (by decide +kernel) s50707x0_1 p50707x0_4 (by decide +kernel))
private theorem g50707 : Mixed 50708 50723 := from_sparse (skip_interval (n:=15) (w:=0x80620218085204048081a08088080604) (by decide +kernel))
private theorem s50723x0_1 : Sum (candidate 50723) 1 183 341 := checked (by decide +kernel)
private theorem p50723x0_1 : Sum (page 50723) 0 32 18150 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50723x1_2 : Sum (page 50723) 32 32 (-14611) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50723x0_2 : Sum (page 50723) 0 64 3539 := join (a:=0) (n:=32) (m:=32) (z:=18150) (w:=(-14611)) p50723x0_1 p50723x1_2
private theorem p50723x2_3 : Sum (page 50723) 64 32 (-18522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50723x3_4 : Sum (page 50723) 96 9 13545 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50723x2_4 : Sum (page 50723) 64 41 (-4977) := join (a:=64) (n:=32) (m:=9) (z:=(-18522)) (w:=13545) p50723x2_3 p50723x3_4
private theorem p50723x0_4 : Sum (page 50723) 0 105 (-1438) := join (a:=0) (n:=64) (m:=41) (z:=3539) (w:=(-4977)) p50723x0_2 p50723x2_4
private theorem r50723 : Mixed 50723 50724 := rect_one (certify (K:=183) (blocks:=105) (s:=341) (t:=(-1438)) (by decide +kernel) s50723x0_1 p50723x0_4 (by decide +kernel))
private theorem g50723 : Mixed 50724 50741 := from_sparse (skip_interval (n:=17) (w:=0x401808e210028083604308080e08018083204) (by decide +kernel))
private theorem s50741x0_1 : Sum (candidate 50741) 1 183 389 := checked (by decide +kernel)
private theorem p50741x0_1 : Sum (page 50741) 0 32 18063 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50741x1_2 : Sum (page 50741) 32 32 (-14549) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50741x0_2 : Sum (page 50741) 0 64 3514 := join (a:=0) (n:=32) (m:=32) (z:=18063) (w:=(-14549)) p50741x0_1 p50741x1_2
private theorem p50741x2_3 : Sum (page 50741) 64 32 (-18526) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50741x3_4 : Sum (page 50741) 96 9 13526 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50741x2_4 : Sum (page 50741) 64 41 (-5000) := join (a:=64) (n:=32) (m:=9) (z:=(-18526)) (w:=13526) p50741x2_3 p50741x3_4
private theorem p50741x0_4 : Sum (page 50741) 0 105 (-1486) := join (a:=0) (n:=64) (m:=41) (z:=3514) (w:=(-5000)) p50741x0_2 p50741x2_4
private theorem r50741 : Mixed 50741 50742 := rect_one (certify (K:=183) (blocks:=105) (s:=389) (t:=(-1486)) (by decide +kernel) s50741x0_1 p50741x0_4 (by decide +kernel))
private theorem g50741 : Mixed 50742 50753 := from_sparse (skip_interval (n:=11) (w:=0x1001202098103e02018200e02) (by decide +kernel))
private theorem s50753x0_1 : Sum (candidate 50753) 1 183 408 := checked (by decide +kernel)
private theorem p50753x0_1 : Sum (page 50753) 0 32 18162 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50753x1_2 : Sum (page 50753) 32 32 (-14634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50753x0_2 : Sum (page 50753) 0 64 3528 := join (a:=0) (n:=32) (m:=32) (z:=18162) (w:=(-14634)) p50753x0_1 p50753x1_2
private theorem p50753x2_3 : Sum (page 50753) 64 32 (-18547) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50753x3_4 : Sum (page 50753) 96 9 13514 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50753x2_4 : Sum (page 50753) 64 41 (-5033) := join (a:=64) (n:=32) (m:=9) (z:=(-18547)) (w:=13514) p50753x2_3 p50753x3_4
private theorem p50753x0_4 : Sum (page 50753) 0 105 (-1505) := join (a:=0) (n:=64) (m:=41) (z:=3528) (w:=(-5033)) p50753x0_2 p50753x2_4
private theorem r50753 : Mixed 50753 50754 := rect_one (certify (K:=183) (blocks:=105) (s:=408) (t:=(-1505)) (by decide +kernel) s50753x0_1 p50753x0_4 (by decide +kernel))
private theorem g50753 : Mixed 50754 50767 := from_sparse (skip_interval (n:=13) (w:=0x20281006020b8218202018100a02) (by decide +kernel))
private theorem s50767x0_1 : Sum (candidate 50767) 1 183 440 := checked (by decide +kernel)
private theorem p50767x0_1 : Sum (page 50767) 0 32 18194 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50767x1_2 : Sum (page 50767) 32 32 (-14632) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50767x0_2 : Sum (page 50767) 0 64 3562 := join (a:=0) (n:=32) (m:=32) (z:=18194) (w:=(-14632)) p50767x0_1 p50767x1_2
private theorem p50767x2_3 : Sum (page 50767) 64 32 (-18631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50767x3_4 : Sum (page 50767) 96 9 13532 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50767x2_4 : Sum (page 50767) 64 41 (-5099) := join (a:=64) (n:=32) (m:=9) (z:=(-18631)) (w:=13532) p50767x2_3 p50767x3_4
private theorem p50767x0_4 : Sum (page 50767) 0 105 (-1537) := join (a:=0) (n:=64) (m:=41) (z:=3562) (w:=(-5099)) p50767x0_2 p50767x2_4
private theorem r50767 : Mixed 50767 50768 := rect_one (certify (K:=183) (blocks:=105) (s:=440) (t:=(-1537)) (by decide +kernel) s50767x0_1 p50767x0_4 (by decide +kernel))
private theorem g50767 : Mixed 50768 50773 := from_sparse (skip_interval (n:=5) (w:=0x4038081210) (by decide +kernel))
private theorem s50773x0_1 : Sum (candidate 50773) 1 184 407 := checked (by decide +kernel)
private theorem p50773x0_1 : Sum (page 50773) 0 32 18157 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50773x1_2 : Sum (page 50773) 32 32 (-14591) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50773x0_2 : Sum (page 50773) 0 64 3566 := join (a:=0) (n:=32) (m:=32) (z:=18157) (w:=(-14591)) p50773x0_1 p50773x1_2
private theorem p50773x2_3 : Sum (page 50773) 64 32 (-18621) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50773x3_4 : Sum (page 50773) 96 8 9129 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50773x2_4 : Sum (page 50773) 64 40 (-9492) := join (a:=64) (n:=32) (m:=8) (z:=(-18621)) (w:=9129) p50773x2_3 p50773x3_4
private theorem p50773x0_4 : Sum (page 50773) 0 104 (-5926) := join (a:=0) (n:=64) (m:=40) (z:=3566) (w:=(-9492)) p50773x0_2 p50773x2_4
private theorem r50773 : Mixed 50773 50774 := rect_one (certify (K:=184) (blocks:=104) (s:=407) (t:=(-5926)) (by decide +kernel) s50773x0_1 p50773x0_4 (by decide +kernel))
private theorem g50773 : Mixed 50774 50777 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s50777x0_1 : Sum (candidate 50777) 1 184 460 := checked (by decide +kernel)
private theorem p50777x0_1 : Sum (page 50777) 0 32 18136 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50777x1_2 : Sum (page 50777) 32 32 (-14583) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50777x0_2 : Sum (page 50777) 0 64 3553 := join (a:=0) (n:=32) (m:=32) (z:=18136) (w:=(-14583)) p50777x0_1 p50777x1_2
private theorem p50777x2_3 : Sum (page 50777) 64 32 (-18664) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50777x3_4 : Sum (page 50777) 96 8 9132 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50777x2_4 : Sum (page 50777) 64 40 (-9532) := join (a:=64) (n:=32) (m:=8) (z:=(-18664)) (w:=9132) p50777x2_3 p50777x3_4
private theorem p50777x0_4 : Sum (page 50777) 0 104 (-5979) := join (a:=0) (n:=64) (m:=40) (z:=3553) (w:=(-9532)) p50777x0_2 p50777x2_4
private theorem r50777 : Mixed 50777 50778 := rect_one (certify (K:=184) (blocks:=104) (s:=460) (t:=(-5979)) (by decide +kernel) s50777x0_1 p50777x0_4 (by decide +kernel))
private theorem g50777 : Mixed 50778 50789 := from_sparse (skip_interval (n:=11) (w:=0x11a202028805602018102202) (by decide +kernel))
private theorem s50789x0_1 : Sum (candidate 50789) 1 184 517 := checked (by decide +kernel)
private theorem p50789x0_1 : Sum (page 50789) 0 32 18107 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50789x1_2 : Sum (page 50789) 32 32 (-14598) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50789x0_2 : Sum (page 50789) 0 64 3509 := join (a:=0) (n:=32) (m:=32) (z:=18107) (w:=(-14598)) p50789x0_1 p50789x1_2
private theorem p50789x2_3 : Sum (page 50789) 64 32 (-18703) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50789x3_4 : Sum (page 50789) 96 8 9158 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50789x2_4 : Sum (page 50789) 64 40 (-9545) := join (a:=64) (n:=32) (m:=8) (z:=(-18703)) (w:=9158) p50789x2_3 p50789x3_4
private theorem p50789x0_4 : Sum (page 50789) 0 104 (-6036) := join (a:=0) (n:=64) (m:=40) (z:=3509) (w:=(-9545)) p50789x0_2 p50789x2_4
private theorem r50789 : Mixed 50789 50790 := rect_one (certify (K:=184) (blocks:=104) (s:=517) (t:=(-6036)) (by decide +kernel) s50789x0_1 p50789x0_4 (by decide +kernel))
private theorem g50789 : Mixed 50790 50821 := from_sparse (skip_interval (n:=31) (w:=0x10b20201a000a02188100602058202e0204810ca02128400602278100a02018201a02) (by decide +kernel))
private theorem s50821x0_1 : Sum (candidate 50821) 1 184 487 := checked (by decide +kernel)
private theorem p50821x0_1 : Sum (page 50821) 0 32 18103 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50821x1_2 : Sum (page 50821) 32 32 (-14616) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50821x0_2 : Sum (page 50821) 0 64 3487 := join (a:=0) (n:=32) (m:=32) (z:=18103) (w:=(-14616)) p50821x0_1 p50821x1_2
private theorem p50821x2_3 : Sum (page 50821) 64 32 (-18673) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50821x3_4 : Sum (page 50821) 96 8 9180 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50821x2_4 : Sum (page 50821) 64 40 (-9493) := join (a:=64) (n:=32) (m:=8) (z:=(-18673)) (w:=9180) p50821x2_3 p50821x3_4
private theorem p50821x0_4 : Sum (page 50821) 0 104 (-6006) := join (a:=0) (n:=64) (m:=40) (z:=3487) (w:=(-9493)) p50821x0_2 p50821x2_4
private theorem r50821 : Mixed 50821 50822 := rect_one (certify (K:=184) (blocks:=104) (s:=487) (t:=(-6006)) (by decide +kernel) s50821x0_1 p50821x0_4 (by decide +kernel))
private theorem g50821 : Mixed 50822 50833 := from_sparse (skip_interval (n:=11) (w:=0x401602018100e020c8201202) (by decide +kernel))
private theorem s50833x0_1 : Sum (candidate 50833) 1 184 508 := checked (by decide +kernel)
private theorem p50833x0_1 : Sum (page 50833) 0 32 18132 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50833x1_2 : Sum (page 50833) 32 32 (-14612) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50833x0_2 : Sum (page 50833) 0 64 3520 := join (a:=0) (n:=32) (m:=32) (z:=18132) (w:=(-14612)) p50833x0_1 p50833x1_2
private theorem p50833x2_3 : Sum (page 50833) 64 32 (-18722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50833x3_4 : Sum (page 50833) 96 8 9175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50833x2_4 : Sum (page 50833) 64 40 (-9547) := join (a:=64) (n:=32) (m:=8) (z:=(-18722)) (w:=9175) p50833x2_3 p50833x3_4
private theorem p50833x0_4 : Sum (page 50833) 0 104 (-6027) := join (a:=0) (n:=64) (m:=40) (z:=3520) (w:=(-9547)) p50833x0_2 p50833x2_4
private theorem r50833 : Mixed 50833 50834 := rect_one (certify (K:=184) (blocks:=104) (s:=508) (t:=(-6027)) (by decide +kernel) s50833x0_1 p50833x0_4 (by decide +kernel))
private theorem g50833 : Mixed 50834 50839 := from_sparse (skip_interval (n:=5) (w:=0x20e8100602) (by decide +kernel))
private theorem s50839x0_1 : Sum (candidate 50839) 1 184 505 := checked (by decide +kernel)
private theorem p50839x0_1 : Sum (page 50839) 0 32 18137 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50839x1_2 : Sum (page 50839) 32 32 (-14634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50839x0_2 : Sum (page 50839) 0 64 3503 := join (a:=0) (n:=32) (m:=32) (z:=18137) (w:=(-14634)) p50839x0_1 p50839x1_2
private theorem p50839x2_3 : Sum (page 50839) 64 32 (-18698) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50839x3_4 : Sum (page 50839) 96 8 9171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50839x2_4 : Sum (page 50839) 64 40 (-9527) := join (a:=64) (n:=32) (m:=8) (z:=(-18698)) (w:=9171) p50839x2_3 p50839x3_4
private theorem p50839x0_4 : Sum (page 50839) 0 104 (-6024) := join (a:=0) (n:=64) (m:=40) (z:=3503) (w:=(-9527)) p50839x0_2 p50839x2_4
private theorem r50839 : Mixed 50839 50840 := rect_one (certify (K:=184) (blocks:=104) (s:=505) (t:=(-6024)) (by decide +kernel) s50839x0_1 p50839x0_4 (by decide +kernel))
private theorem g50839 : Mixed 50840 50849 := from_sparse (skip_interval (n:=9) (w:=0x20018080a04068083608) (by decide +kernel))
private theorem s50849x0_1 : Sum (candidate 50849) 1 184 542 := checked (by decide +kernel)
private theorem p50849x0_1 : Sum (page 50849) 0 32 18130 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50849x1_2 : Sum (page 50849) 32 32 (-14622) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50849x0_2 : Sum (page 50849) 0 64 3508 := join (a:=0) (n:=32) (m:=32) (z:=18130) (w:=(-14622)) p50849x0_1 p50849x1_2
private theorem p50849x2_3 : Sum (page 50849) 64 32 (-18719) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50849x3_4 : Sum (page 50849) 96 8 9150 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50849x2_4 : Sum (page 50849) 64 40 (-9569) := join (a:=64) (n:=32) (m:=8) (z:=(-18719)) (w:=9150) p50849x2_3 p50849x3_4
private theorem p50849x0_4 : Sum (page 50849) 0 104 (-6061) := join (a:=0) (n:=64) (m:=40) (z:=3508) (w:=(-9569)) p50849x0_2 p50849x2_4
private theorem r50849 : Mixed 50849 50850 := rect_one (certify (K:=184) (blocks:=104) (s:=542) (t:=(-6061)) (by decide +kernel) s50849x0_1 p50849x0_4 (by decide +kernel))
private theorem g50849 : Mixed 50850 50857 := from_sparse (skip_interval (n:=7) (w:=0x200a0201811a602) (by decide +kernel))
private theorem s50857x0_1 : Sum (candidate 50857) 1 184 578 := checked (by decide +kernel)
private theorem p50857x0_1 : Sum (page 50857) 0 32 18114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50857x1_2 : Sum (page 50857) 32 32 (-14636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50857x0_2 : Sum (page 50857) 0 64 3478 := join (a:=0) (n:=32) (m:=32) (z:=18114) (w:=(-14636)) p50857x0_1 p50857x1_2
private theorem p50857x2_3 : Sum (page 50857) 64 32 (-18712) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50857x3_4 : Sum (page 50857) 96 8 9137 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50857x2_4 : Sum (page 50857) 64 40 (-9575) := join (a:=64) (n:=32) (m:=8) (z:=(-18712)) (w:=9137) p50857x2_3 p50857x3_4
private theorem p50857x0_4 : Sum (page 50857) 0 104 (-6097) := join (a:=0) (n:=64) (m:=40) (z:=3478) (w:=(-9575)) p50857x0_2 p50857x2_4
private theorem r50857 : Mixed 50857 50858 := rect_one (certify (K:=184) (blocks:=104) (s:=578) (t:=(-6097)) (by decide +kernel) s50857x0_1 p50857x0_4 (by decide +kernel))
private theorem g50857 : Mixed 50858 50867 := from_sparse (skip_interval (n:=9) (w:=0x20184026025a8101202) (by decide +kernel))
private theorem s50867x0_1 : Sum (candidate 50867) 1 184 583 := checked (by decide +kernel)
private theorem p50867x0_1 : Sum (page 50867) 0 32 18085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50867x1_2 : Sum (page 50867) 32 32 (-14634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50867x0_2 : Sum (page 50867) 0 64 3451 := join (a:=0) (n:=32) (m:=32) (z:=18085) (w:=(-14634)) p50867x0_1 p50867x1_2
private theorem p50867x2_3 : Sum (page 50867) 64 32 (-18690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50867x3_4 : Sum (page 50867) 96 8 9137 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50867x2_4 : Sum (page 50867) 64 40 (-9553) := join (a:=64) (n:=32) (m:=8) (z:=(-18690)) (w:=9137) p50867x2_3 p50867x3_4
private theorem p50867x0_4 : Sum (page 50867) 0 104 (-6102) := join (a:=0) (n:=64) (m:=40) (z:=3451) (w:=(-9553)) p50867x0_2 p50867x2_4
private theorem r50867 : Mixed 50867 50868 := rect_one (certify (K:=184) (blocks:=104) (s:=583) (t:=(-6102)) (by decide +kernel) s50867x0_1 p50867x0_4 (by decide +kernel))
private theorem g50867 : Mixed 50868 50873 := from_sparse (skip_interval (n:=5) (w:=0x8018080e04) (by decide +kernel))
private theorem s50873x0_1 : Sum (candidate 50873) 1 184 526 := checked (by decide +kernel)
private theorem p50873x0_1 : Sum (page 50873) 0 32 18123 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50873x1_2 : Sum (page 50873) 32 32 (-14608) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50873x0_2 : Sum (page 50873) 0 64 3515 := join (a:=0) (n:=32) (m:=32) (z:=18123) (w:=(-14608)) p50873x0_1 p50873x1_2
private theorem p50873x2_3 : Sum (page 50873) 64 32 (-18688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50873x3_4 : Sum (page 50873) 96 8 9128 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50873x2_4 : Sum (page 50873) 64 40 (-9560) := join (a:=64) (n:=32) (m:=8) (z:=(-18688)) (w:=9128) p50873x2_3 p50873x3_4
private theorem p50873x0_4 : Sum (page 50873) 0 104 (-6045) := join (a:=0) (n:=64) (m:=40) (z:=3515) (w:=(-9560)) p50873x0_2 p50873x2_4
private theorem r50873 : Mixed 50873 50874 := rect_one (certify (K:=184) (blocks:=104) (s:=526) (t:=(-6045)) (by decide +kernel) s50873x0_1 p50873x0_4 (by decide +kernel))
private theorem g50873 : Mixed 50874 50891 := from_sparse (skip_interval (n:=17) (w:=0x2018212e0202810060208900a60204810fa02) (by decide +kernel))
private theorem s50891x0_1 : Sum (candidate 50891) 1 184 462 := checked (by decide +kernel)
private theorem p50891x0_1 : Sum (page 50891) 0 32 18086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50891x1_2 : Sum (page 50891) 32 32 (-14547) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50891x0_2 : Sum (page 50891) 0 64 3539 := join (a:=0) (n:=32) (m:=32) (z:=18086) (w:=(-14547)) p50891x0_1 p50891x1_2
private theorem p50891x2_3 : Sum (page 50891) 64 32 (-18650) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50891x3_4 : Sum (page 50891) 96 8 9130 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50891x2_4 : Sum (page 50891) 64 40 (-9520) := join (a:=64) (n:=32) (m:=8) (z:=(-18650)) (w:=9130) p50891x2_3 p50891x3_4
private theorem p50891x0_4 : Sum (page 50891) 0 104 (-5981) := join (a:=0) (n:=64) (m:=40) (z:=3539) (w:=(-9520)) p50891x0_2 p50891x2_4
private theorem r50891 : Mixed 50891 50892 := rect_one (certify (K:=184) (blocks:=104) (s:=462) (t:=(-5981)) (by decide +kernel) s50891x0_1 p50891x0_4 (by decide +kernel))
private theorem g50891 : Mixed 50892 50893 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s50893x0_1 : Sum (candidate 50893) 1 184 456 := checked (by decide +kernel)
private theorem p50893x0_1 : Sum (page 50893) 0 32 18070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50893x1_2 : Sum (page 50893) 32 32 (-14526) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50893x0_2 : Sum (page 50893) 0 64 3544 := join (a:=0) (n:=32) (m:=32) (z:=18070) (w:=(-14526)) p50893x0_1 p50893x1_2
private theorem p50893x2_3 : Sum (page 50893) 64 32 (-18638) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50893x3_4 : Sum (page 50893) 96 8 9119 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50893x2_4 : Sum (page 50893) 64 40 (-9519) := join (a:=64) (n:=32) (m:=8) (z:=(-18638)) (w:=9119) p50893x2_3 p50893x3_4
private theorem p50893x0_4 : Sum (page 50893) 0 104 (-5975) := join (a:=0) (n:=64) (m:=40) (z:=3544) (w:=(-9519)) p50893x0_2 p50893x2_4
private theorem r50893 : Mixed 50893 50894 := rect_one (certify (K:=184) (blocks:=104) (s:=456) (t:=(-5975)) (by decide +kernel) s50893x0_1 p50893x0_4 (by decide +kernel))
private theorem g50893 : Mixed 50894 50909 := from_sparse (skip_interval (n:=15) (w:=0x10060202820da02018102e02038403602) (by decide +kernel))
private theorem s50909x0_1 : Sum (candidate 50909) 1 184 377 := checked (by decide +kernel)
private theorem p50909x0_1 : Sum (page 50909) 0 32 18092 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50909x1_2 : Sum (page 50909) 32 32 (-14511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50909x0_2 : Sum (page 50909) 0 64 3581 := join (a:=0) (n:=32) (m:=32) (z:=18092) (w:=(-14511)) p50909x0_1 p50909x1_2
private theorem p50909x2_3 : Sum (page 50909) 64 32 (-18575) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50909x3_4 : Sum (page 50909) 96 8 9098 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50909x2_4 : Sum (page 50909) 64 40 (-9477) := join (a:=64) (n:=32) (m:=8) (z:=(-18575)) (w:=9098) p50909x2_3 p50909x3_4
private theorem p50909x0_4 : Sum (page 50909) 0 104 (-5896) := join (a:=0) (n:=64) (m:=40) (z:=3581) (w:=(-9477)) p50909x0_2 p50909x2_4
private theorem r50909 : Mixed 50909 50910 := rect_one (certify (K:=184) (blocks:=104) (s:=377) (t:=(-5896)) (by decide +kernel) s50909x0_1 p50909x0_4 (by decide +kernel))
private theorem g50909 : Mixed 50910 50923 := from_sparse (skip_interval (n:=13) (w:=0x20682006021d8100a02048806202) (by decide +kernel))
private theorem s50923x0_1 : Sum (candidate 50923) 1 184 408 := checked (by decide +kernel)
private theorem p50923x0_1 : Sum (page 50923) 0 32 18143 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50923x1_2 : Sum (page 50923) 32 32 (-14646) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50923x0_2 : Sum (page 50923) 0 64 3497 := join (a:=0) (n:=32) (m:=32) (z:=18143) (w:=(-14646)) p50923x0_1 p50923x1_2
private theorem p50923x2_3 : Sum (page 50923) 64 32 (-18520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50923x3_4 : Sum (page 50923) 96 8 9096 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50923x2_4 : Sum (page 50923) 64 40 (-9424) := join (a:=64) (n:=32) (m:=8) (z:=(-18520)) (w:=9096) p50923x2_3 p50923x3_4
private theorem p50923x0_4 : Sum (page 50923) 0 104 (-5927) := join (a:=0) (n:=64) (m:=40) (z:=3497) (w:=(-9424)) p50923x0_2 p50923x2_4
private theorem r50923 : Mixed 50923 50924 := rect_one (certify (K:=184) (blocks:=104) (s:=408) (t:=(-5927)) (by decide +kernel) s50923x0_1 p50923x0_4 (by decide +kernel))
private theorem g50923 : Mixed 50924 50929 := from_sparse (skip_interval (n:=5) (w:=0x103f8080604) (by decide +kernel))
private theorem s50929x0_1 : Sum (candidate 50929) 1 184 367 := checked (by decide +kernel)
private theorem p50929x0_1 : Sum (page 50929) 0 32 18127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50929x1_2 : Sum (page 50929) 32 32 (-14624) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50929x0_2 : Sum (page 50929) 0 64 3503 := join (a:=0) (n:=32) (m:=32) (z:=18127) (w:=(-14624)) p50929x0_1 p50929x1_2
private theorem p50929x2_3 : Sum (page 50929) 64 32 (-18480) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50929x3_4 : Sum (page 50929) 96 8 9091 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50929x2_4 : Sum (page 50929) 64 40 (-9389) := join (a:=64) (n:=32) (m:=8) (z:=(-18480)) (w:=9091) p50929x2_3 p50929x3_4
private theorem p50929x0_4 : Sum (page 50929) 0 104 (-5886) := join (a:=0) (n:=64) (m:=40) (z:=3503) (w:=(-9389)) p50929x0_2 p50929x2_4
private theorem r50929 : Mixed 50929 50930 := rect_one (certify (K:=184) (blocks:=104) (s:=367) (t:=(-5886)) (by decide +kernel) s50929x0_1 p50929x0_4 (by decide +kernel))
private theorem g50929 : Mixed 50930 50951 := from_sparse (skip_interval (n:=21) (w:=0x2288101a0202b1c06023c8100e02018200a021a8101202) (by decide +kernel))
private theorem s50951x0_1 : Sum (candidate 50951) 1 184 322 := checked (by decide +kernel)
private theorem p50951x0_1 : Sum (page 50951) 0 32 18042 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50951x1_2 : Sum (page 50951) 32 32 (-14553) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50951x0_2 : Sum (page 50951) 0 64 3489 := join (a:=0) (n:=32) (m:=32) (z:=18042) (w:=(-14553)) p50951x0_1 p50951x1_2
private theorem p50951x2_3 : Sum (page 50951) 64 32 (-18439) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50951x3_4 : Sum (page 50951) 96 8 9109 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50951x2_4 : Sum (page 50951) 64 40 (-9330) := join (a:=64) (n:=32) (m:=8) (z:=(-18439)) (w:=9109) p50951x2_3 p50951x3_4
private theorem p50951x0_4 : Sum (page 50951) 0 104 (-5841) := join (a:=0) (n:=64) (m:=40) (z:=3489) (w:=(-9330)) p50951x0_2 p50951x2_4
private theorem r50951 : Mixed 50951 50952 := rect_one (certify (K:=184) (blocks:=104) (s:=322) (t:=(-5841)) (by decide +kernel) s50951x0_1 p50951x0_4 (by decide +kernel))
private theorem g50951 : Mixed 50952 50957 := from_sparse (skip_interval (n:=5) (w:=0x4018080e08) (by decide +kernel))
private theorem s50957x0_1 : Sum (candidate 50957) 1 184 289 := checked (by decide +kernel)
private theorem p50957x0_1 : Sum (page 50957) 0 32 18044 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50957x1_2 : Sum (page 50957) 32 32 (-14540) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50957x0_2 : Sum (page 50957) 0 64 3504 := join (a:=0) (n:=32) (m:=32) (z:=18044) (w:=(-14540)) p50957x0_1 p50957x1_2
private theorem p50957x2_3 : Sum (page 50957) 64 32 (-18438) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50957x3_4 : Sum (page 50957) 96 8 9126 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50957x2_4 : Sum (page 50957) 64 40 (-9312) := join (a:=64) (n:=32) (m:=8) (z:=(-18438)) (w:=9126) p50957x2_3 p50957x3_4
private theorem p50957x0_4 : Sum (page 50957) 0 104 (-5808) := join (a:=0) (n:=64) (m:=40) (z:=3504) (w:=(-9312)) p50957x0_2 p50957x2_4
private theorem r50957 : Mixed 50957 50958 := rect_one (certify (K:=184) (blocks:=104) (s:=289) (t:=(-5808)) (by decide +kernel) s50957x0_1 p50957x0_4 (by decide +kernel))
private theorem g50957 : Mixed 50958 50969 := from_sparse (skip_interval (n:=11) (w:=0x201202028101602018410602) (by decide +kernel))
private theorem s50969x0_1 : Sum (candidate 50969) 1 184 347 := checked (by decide +kernel)
private theorem p50969x0_1 : Sum (page 50969) 0 32 18051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50969x1_2 : Sum (page 50969) 32 32 (-14596) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50969x0_2 : Sum (page 50969) 0 64 3455 := join (a:=0) (n:=32) (m:=32) (z:=18051) (w:=(-14596)) p50969x0_1 p50969x1_2
private theorem p50969x2_3 : Sum (page 50969) 64 32 (-18427) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50969x3_4 : Sum (page 50969) 96 8 9106 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50969x2_4 : Sum (page 50969) 64 40 (-9321) := join (a:=64) (n:=32) (m:=8) (z:=(-18427)) (w:=9106) p50969x2_3 p50969x3_4
private theorem p50969x0_4 : Sum (page 50969) 0 104 (-5866) := join (a:=0) (n:=64) (m:=40) (z:=3455) (w:=(-9321)) p50969x0_2 p50969x2_4
private theorem r50969 : Mixed 50969 50970 := rect_one (certify (K:=184) (blocks:=104) (s:=347) (t:=(-5866)) (by decide +kernel) s50969x0_1 p50969x0_4 (by decide +kernel))
private theorem g50969 : Mixed 50970 50971 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s50971x0_1 : Sum (candidate 50971) 1 184 322 := checked (by decide +kernel)
private theorem p50971x0_1 : Sum (page 50971) 0 32 18060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50971x1_2 : Sum (page 50971) 32 32 (-14569) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50971x0_2 : Sum (page 50971) 0 64 3491 := join (a:=0) (n:=32) (m:=32) (z:=18060) (w:=(-14569)) p50971x0_1 p50971x1_2
private theorem p50971x2_3 : Sum (page 50971) 64 32 (-18434) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50971x3_4 : Sum (page 50971) 96 8 9102 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50971x2_4 : Sum (page 50971) 64 40 (-9332) := join (a:=64) (n:=32) (m:=8) (z:=(-18434)) (w:=9102) p50971x2_3 p50971x3_4
private theorem p50971x0_4 : Sum (page 50971) 0 104 (-5841) := join (a:=0) (n:=64) (m:=40) (z:=3491) (w:=(-9332)) p50971x0_2 p50971x2_4
private theorem r50971 : Mixed 50971 50972 := rect_one (certify (K:=184) (blocks:=104) (s:=322) (t:=(-5841)) (by decide +kernel) s50971x0_1 p50971x0_4 (by decide +kernel))
private theorem g50971 : Mixed 50972 50989 := from_sparse (skip_interval (n:=17) (w:=0x4218081208088080e040180826200c8080604) (by decide +kernel))
private theorem s50989x0_1 : Sum (candidate 50989) 1 184 401 := checked (by decide +kernel)
private theorem p50989x0_1 : Sum (page 50989) 0 32 18032 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50989x1_2 : Sum (page 50989) 32 32 (-14560) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50989x0_2 : Sum (page 50989) 0 64 3472 := join (a:=0) (n:=32) (m:=32) (z:=18032) (w:=(-14560)) p50989x0_1 p50989x1_2
private theorem p50989x2_3 : Sum (page 50989) 64 32 (-18478) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50989x3_4 : Sum (page 50989) 96 8 9086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50989x2_4 : Sum (page 50989) 64 40 (-9392) := join (a:=64) (n:=32) (m:=8) (z:=(-18478)) (w:=9086) p50989x2_3 p50989x3_4
private theorem p50989x0_4 : Sum (page 50989) 0 104 (-5920) := join (a:=0) (n:=64) (m:=40) (z:=3472) (w:=(-9392)) p50989x0_2 p50989x2_4
private theorem r50989 : Mixed 50989 50990 := rect_one (certify (K:=184) (blocks:=104) (s:=401) (t:=(-5920)) (by decide +kernel) s50989x0_1 p50989x0_4 (by decide +kernel))
private theorem g50989 : Mixed 50990 50993 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s50993x0_1 : Sum (candidate 50993) 1 184 386 := checked (by decide +kernel)
private theorem p50993x0_1 : Sum (page 50993) 0 32 18029 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50993x1_2 : Sum (page 50993) 32 32 (-14520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50993x0_2 : Sum (page 50993) 0 64 3509 := join (a:=0) (n:=32) (m:=32) (z:=18029) (w:=(-14520)) p50993x0_1 p50993x1_2
private theorem p50993x2_3 : Sum (page 50993) 64 32 (-18500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50993x3_4 : Sum (page 50993) 96 8 9086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p50993x2_4 : Sum (page 50993) 64 40 (-9414) := join (a:=64) (n:=32) (m:=8) (z:=(-18500)) (w:=9086) p50993x2_3 p50993x3_4
private theorem p50993x0_4 : Sum (page 50993) 0 104 (-5905) := join (a:=0) (n:=64) (m:=40) (z:=3509) (w:=(-9414)) p50993x0_2 p50993x2_4
private theorem r50993 : Mixed 50993 50994 := rect_one (certify (K:=184) (blocks:=104) (s:=386) (t:=(-5905)) (by decide +kernel) s50993x0_1 p50993x0_4 (by decide +kernel))
private theorem g50993 : Mixed 50994 51001 := from_sparse (skip_interval (n:=7) (w:=0x201a02018100a02) (by decide +kernel))
private theorem s51001x0_1 : Sum (candidate 51001) 1 184 415 := checked (by decide +kernel)
private theorem p51001x0_1 : Sum (page 51001) 0 32 18106 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51001x1_2 : Sum (page 51001) 32 32 (-14541) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51001x0_2 : Sum (page 51001) 0 64 3565 := join (a:=0) (n:=32) (m:=32) (z:=18106) (w:=(-14541)) p51001x0_1 p51001x1_2
private theorem p51001x2_3 : Sum (page 51001) 64 32 (-18581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51001x3_4 : Sum (page 51001) 96 8 9082 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51001x2_4 : Sum (page 51001) 64 40 (-9499) := join (a:=64) (n:=32) (m:=8) (z:=(-18581)) (w:=9082) p51001x2_3 p51001x3_4
private theorem p51001x0_4 : Sum (page 51001) 0 104 (-5934) := join (a:=0) (n:=64) (m:=40) (z:=3565) (w:=(-9499)) p51001x0_2 p51001x2_4
private theorem r51001 : Mixed 51001 51002 := rect_one (certify (K:=184) (blocks:=104) (s:=415) (t:=(-5934)) (by decide +kernel) s51001x0_1 p51001x0_4 (by decide +kernel))
private theorem g51001 : Mixed 51002 51031 := from_sparse (skip_interval (n:=29) (w:=0x20581006020c8400e02048114602088200602458103a02019001602028103602) (by decide +kernel))
private theorem s51031x0_1 : Sum (candidate 51031) 1 184 527 := checked (by decide +kernel)
private theorem p51031x0_1 : Sum (page 51031) 0 32 18005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51031x1_2 : Sum (page 51031) 32 32 (-14513) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51031x0_2 : Sum (page 51031) 0 64 3492 := join (a:=0) (n:=32) (m:=32) (z:=18005) (w:=(-14513)) p51031x0_1 p51031x1_2
private theorem p51031x2_3 : Sum (page 51031) 64 32 (-18629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51031x3_4 : Sum (page 51031) 96 8 9091 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51031x2_4 : Sum (page 51031) 64 40 (-9538) := join (a:=64) (n:=32) (m:=8) (z:=(-18629)) (w:=9091) p51031x2_3 p51031x3_4
private theorem p51031x0_4 : Sum (page 51031) 0 104 (-6046) := join (a:=0) (n:=64) (m:=40) (z:=3492) (w:=(-9538)) p51031x0_2 p51031x2_4
private theorem r51031 : Mixed 51031 51032 := rect_one (certify (K:=184) (blocks:=104) (s:=527) (t:=(-6046)) (by decide +kernel) s51031x0_1 p51031x0_4 (by decide +kernel))
private theorem g51031 : Mixed 51032 51043 := from_sparse (skip_interval (n:=11) (w:=0x85620048080e04028080608) (by decide +kernel))
private theorem s51043x0_1 : Sum (candidate 51043) 1 183 595 := checked (by decide +kernel)
private theorem p51043x0_1 : Sum (page 51043) 0 32 17964 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51043x1_2 : Sum (page 51043) 32 32 (-14498) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51043x0_2 : Sum (page 51043) 0 64 3466 := join (a:=0) (n:=32) (m:=32) (z:=17964) (w:=(-14498)) p51043x0_1 p51043x1_2
private theorem p51043x2_3 : Sum (page 51043) 64 32 (-18634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51043x3_4 : Sum (page 51043) 96 8 9084 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51043x2_4 : Sum (page 51043) 64 40 (-9550) := join (a:=64) (n:=32) (m:=8) (z:=(-18634)) (w:=9084) p51043x2_3 p51043x3_4
private theorem p51043x0_4 : Sum (page 51043) 0 104 (-6084) := join (a:=0) (n:=64) (m:=40) (z:=3466) (w:=(-9550)) p51043x0_2 p51043x2_4
private theorem r51043 : Mixed 51043 51044 := rect_one (certify (K:=183) (blocks:=104) (s:=595) (t:=(-6084)) (by decide +kernel) s51043x0_1 p51043x0_4 (by decide +kernel))
private theorem g51043 : Mixed 51044 51047 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s51047x0_1 : Sum (candidate 51047) 1 183 607 := checked (by decide +kernel)
private theorem p51047x0_1 : Sum (page 51047) 0 32 17986 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51047x1_2 : Sum (page 51047) 32 32 (-14516) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51047x0_2 : Sum (page 51047) 0 64 3470 := join (a:=0) (n:=32) (m:=32) (z:=17986) (w:=(-14516)) p51047x0_1 p51047x1_2
private theorem p51047x2_3 : Sum (page 51047) 64 32 (-18658) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51047x3_4 : Sum (page 51047) 96 8 9092 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51047x2_4 : Sum (page 51047) 64 40 (-9566) := join (a:=64) (n:=32) (m:=8) (z:=(-18658)) (w:=9092) p51047x2_3 p51047x3_4
private theorem p51047x0_4 : Sum (page 51047) 0 104 (-6096) := join (a:=0) (n:=64) (m:=40) (z:=3470) (w:=(-9566)) p51047x0_2 p51047x2_4
private theorem r51047 : Mixed 51047 51048 := rect_one (certify (K:=183) (blocks:=104) (s:=607) (t:=(-6096)) (by decide +kernel) s51047x0_1 p51047x0_4 (by decide +kernel))
private theorem g51047 : Mixed 51048 51059 := from_sparse (skip_interval (n:=11) (w:=0x83610028082604018088e08) (by decide +kernel))
private theorem s51059x0_1 : Sum (candidate 51059) 1 183 534 := checked (by decide +kernel)
private theorem p51059x0_1 : Sum (page 51059) 0 32 18012 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51059x1_2 : Sum (page 51059) 32 32 (-14522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51059x0_2 : Sum (page 51059) 0 64 3490 := join (a:=0) (n:=32) (m:=32) (z:=18012) (w:=(-14522)) p51059x0_1 p51059x1_2
private theorem p51059x2_3 : Sum (page 51059) 64 32 (-18610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51059x3_4 : Sum (page 51059) 96 8 9097 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51059x2_4 : Sum (page 51059) 64 40 (-9513) := join (a:=64) (n:=32) (m:=8) (z:=(-18610)) (w:=9097) p51059x2_3 p51059x3_4
private theorem p51059x0_4 : Sum (page 51059) 0 104 (-6023) := join (a:=0) (n:=64) (m:=40) (z:=3490) (w:=(-9513)) p51059x0_2 p51059x2_4
private theorem r51059 : Mixed 51059 51060 := rect_one (certify (K:=183) (blocks:=104) (s:=534) (t:=(-6023)) (by decide +kernel) s51059x0_1 p51059x0_4 (by decide +kernel))
private theorem g51059 : Mixed 51060 51061 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s51061x0_1 : Sum (candidate 51061) 1 183 530 := checked (by decide +kernel)
private theorem p51061x0_1 : Sum (page 51061) 0 32 18036 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51061x1_2 : Sum (page 51061) 32 32 (-14547) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51061x0_2 : Sum (page 51061) 0 64 3489 := join (a:=0) (n:=32) (m:=32) (z:=18036) (w:=(-14547)) p51061x0_1 p51061x1_2
private theorem p51061x2_3 : Sum (page 51061) 64 32 (-18618) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51061x3_4 : Sum (page 51061) 96 8 9110 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51061x2_4 : Sum (page 51061) 64 40 (-9508) := join (a:=64) (n:=32) (m:=8) (z:=(-18618)) (w:=9110) p51061x2_3 p51061x3_4
private theorem p51061x0_4 : Sum (page 51061) 0 104 (-6019) := join (a:=0) (n:=64) (m:=40) (z:=3489) (w:=(-9508)) p51061x0_2 p51061x2_4
private theorem r51061 : Mixed 51061 51062 := rect_one (certify (K:=183) (blocks:=104) (s:=530) (t:=(-6019)) (by decide +kernel) s51061x0_1 p51061x0_4 (by decide +kernel))
private theorem g51061 : Mixed 51062 51071 := from_sparse (skip_interval (n:=9) (w:=0x201811be02028200602) (by decide +kernel))
private theorem s51071x0_1 : Sum (candidate 51071) 1 183 546 := checked (by decide +kernel)
private theorem p51071x0_1 : Sum (page 51071) 0 32 18053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51071x1_2 : Sum (page 51071) 32 32 (-14600) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51071x0_2 : Sum (page 51071) 0 64 3453 := join (a:=0) (n:=32) (m:=32) (z:=18053) (w:=(-14600)) p51071x0_1 p51071x1_2
private theorem p51071x2_3 : Sum (page 51071) 64 32 (-18609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51071x3_4 : Sum (page 51071) 96 8 9121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51071x2_4 : Sum (page 51071) 64 40 (-9488) := join (a:=64) (n:=32) (m:=8) (z:=(-18609)) (w:=9121) p51071x2_3 p51071x3_4
private theorem p51071x0_4 : Sum (page 51071) 0 104 (-6035) := join (a:=0) (n:=64) (m:=40) (z:=3453) (w:=(-9488)) p51071x0_2 p51071x2_4
private theorem r51071 : Mixed 51071 51072 := rect_one (certify (K:=183) (blocks:=104) (s:=546) (t:=(-6035)) (by decide +kernel) s51071x0_1 p51071x0_4 (by decide +kernel))
private theorem g51071 : Mixed 51072 51109 := from_sparse (skip_interval (n:=37) (w:=0x44a8080620068091204018084a08028081204098085e10018080a040b8080608038081a04048081680) (by decide +kernel))
private theorem s51109x0_1 : Sum (candidate 51109) 1 183 456 := checked (by decide +kernel)
private theorem p51109x0_1 : Sum (page 51109) 0 32 17973 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51109x1_2 : Sum (page 51109) 32 32 (-14486) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51109x0_2 : Sum (page 51109) 0 64 3487 := join (a:=0) (n:=32) (m:=32) (z:=17973) (w:=(-14486)) p51109x0_1 p51109x1_2
private theorem p51109x2_3 : Sum (page 51109) 64 32 (-18544) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51109x3_4 : Sum (page 51109) 96 8 9112 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51109x2_4 : Sum (page 51109) 64 40 (-9432) := join (a:=64) (n:=32) (m:=8) (z:=(-18544)) (w:=9112) p51109x2_3 p51109x3_4
private theorem p51109x0_4 : Sum (page 51109) 0 104 (-5945) := join (a:=0) (n:=64) (m:=40) (z:=3487) (w:=(-9432)) p51109x0_2 p51109x2_4
private theorem r51109 : Mixed 51109 51110 := rect_one (certify (K:=183) (blocks:=104) (s:=456) (t:=(-5945)) (by decide +kernel) s51109x0_1 p51109x0_4 (by decide +kernel))
private theorem g51109 : Mixed 51110 51131 := from_sparse (skip_interval (n:=21) (w:=0x2048203a023e8100602038402202018100a0227820a202) (by decide +kernel))
private theorem s51131x0_1 : Sum (candidate 51131) 1 183 421 := checked (by decide +kernel)
private theorem p51131x0_1 : Sum (page 51131) 0 32 17967 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51131x1_2 : Sum (page 51131) 32 32 (-14468) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51131x0_2 : Sum (page 51131) 0 64 3499 := join (a:=0) (n:=32) (m:=32) (z:=17967) (w:=(-14468)) p51131x0_1 p51131x1_2
private theorem p51131x2_3 : Sum (page 51131) 64 32 (-18490) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51131x3_4 : Sum (page 51131) 96 8 9081 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51131x2_4 : Sum (page 51131) 64 40 (-9409) := join (a:=64) (n:=32) (m:=8) (z:=(-18490)) (w:=9081) p51131x2_3 p51131x3_4
private theorem p51131x0_4 : Sum (page 51131) 0 104 (-5910) := join (a:=0) (n:=64) (m:=40) (z:=3499) (w:=(-9409)) p51131x0_2 p51131x2_4
private theorem r51131 : Mixed 51131 51132 := rect_one (certify (K:=183) (blocks:=104) (s:=421) (t:=(-5910)) (by decide +kernel) s51131x0_1 p51131x0_4 (by decide +kernel))
private theorem g51131 : Mixed 51132 51133 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s51133x0_1 : Sum (candidate 51133) 1 183 416 := checked (by decide +kernel)
private theorem p51133x0_1 : Sum (page 51133) 0 32 18006 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51133x1_2 : Sum (page 51133) 32 32 (-14500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51133x0_2 : Sum (page 51133) 0 64 3506 := join (a:=0) (n:=32) (m:=32) (z:=18006) (w:=(-14500)) p51133x0_1 p51133x1_2
private theorem p51133x2_3 : Sum (page 51133) 64 32 (-18500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51133x3_4 : Sum (page 51133) 96 8 9089 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51133x2_4 : Sum (page 51133) 64 40 (-9411) := join (a:=64) (n:=32) (m:=8) (z:=(-18500)) (w:=9089) p51133x2_3 p51133x3_4
private theorem p51133x0_4 : Sum (page 51133) 0 104 (-5905) := join (a:=0) (n:=64) (m:=40) (z:=3506) (w:=(-9411)) p51133x0_2 p51133x2_4
private theorem r51133 : Mixed 51133 51134 := rect_one (certify (K:=183) (blocks:=104) (s:=416) (t:=(-5905)) (by decide +kernel) s51133x0_1 p51133x0_4 (by decide +kernel))
private theorem g51133 : Mixed 51134 51137 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s51137x0_1 : Sum (candidate 51137) 1 183 394 := checked (by decide +kernel)
private theorem p51137x0_1 : Sum (page 51137) 0 32 18037 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51137x1_2 : Sum (page 51137) 32 32 (-14493) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51137x0_2 : Sum (page 51137) 0 64 3544 := join (a:=0) (n:=32) (m:=32) (z:=18037) (w:=(-14493)) p51137x0_1 p51137x1_2
private theorem p51137x2_3 : Sum (page 51137) 64 32 (-18507) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51137x3_4 : Sum (page 51137) 96 8 9080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51137x2_4 : Sum (page 51137) 64 40 (-9427) := join (a:=64) (n:=32) (m:=8) (z:=(-18507)) (w:=9080) p51137x2_3 p51137x3_4
private theorem p51137x0_4 : Sum (page 51137) 0 104 (-5883) := join (a:=0) (n:=64) (m:=40) (z:=3544) (w:=(-9427)) p51137x0_2 p51137x2_4
private theorem r51137 : Mixed 51137 51138 := rect_one (certify (K:=183) (blocks:=104) (s:=394) (t:=(-5883)) (by decide +kernel) s51137x0_1 p51137x0_4 (by decide +kernel))
private theorem g51137 : Mixed 51138 51151 := from_sparse (skip_interval (n:=13) (w:=0x2038101202028218e02018101602) (by decide +kernel))
private theorem s51151x0_1 : Sum (candidate 51151) 1 183 343 := checked (by decide +kernel)
private theorem p51151x0_1 : Sum (page 51151) 0 32 17987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51151x1_2 : Sum (page 51151) 32 32 (-14481) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51151x0_2 : Sum (page 51151) 0 64 3506 := join (a:=0) (n:=32) (m:=32) (z:=17987) (w:=(-14481)) p51151x0_1 p51151x1_2
private theorem p51151x2_3 : Sum (page 51151) 64 32 (-18418) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51151x3_4 : Sum (page 51151) 96 8 9080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51151x2_4 : Sum (page 51151) 64 40 (-9338) := join (a:=64) (n:=32) (m:=8) (z:=(-18418)) (w:=9080) p51151x2_3 p51151x3_4
private theorem p51151x0_4 : Sum (page 51151) 0 104 (-5832) := join (a:=0) (n:=64) (m:=40) (z:=3506) (w:=(-9338)) p51151x0_2 p51151x2_4
private theorem r51151 : Mixed 51151 51152 := rect_one (certify (K:=183) (blocks:=104) (s:=343) (t:=(-5832)) (by decide +kernel) s51151x0_1 p51151x0_4 (by decide +kernel))
private theorem g51151 : Mixed 51152 51157 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem s51157x0_1 : Sum (candidate 51157) 1 183 367 := checked (by decide +kernel)
private theorem p51157x0_1 : Sum (page 51157) 0 32 17997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51157x1_2 : Sum (page 51157) 32 32 (-14482) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51157x0_2 : Sum (page 51157) 0 64 3515 := join (a:=0) (n:=32) (m:=32) (z:=17997) (w:=(-14482)) p51157x0_1 p51157x1_2
private theorem p51157x2_3 : Sum (page 51157) 64 32 (-18447) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51157x3_4 : Sum (page 51157) 96 8 9076 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51157x2_4 : Sum (page 51157) 64 40 (-9371) := join (a:=64) (n:=32) (m:=8) (z:=(-18447)) (w:=9076) p51157x2_3 p51157x3_4
private theorem p51157x0_4 : Sum (page 51157) 0 104 (-5856) := join (a:=0) (n:=64) (m:=40) (z:=3515) (w:=(-9371)) p51157x0_2 p51157x2_4
private theorem r51157 : Mixed 51157 51158 := rect_one (certify (K:=183) (blocks:=104) (s:=367) (t:=(-5856)) (by decide +kernel) s51157x0_1 p51157x0_4 (by decide +kernel))
private theorem g51157 : Mixed 51158 51169 := from_sparse (skip_interval (n:=11) (w:=0x8026020d8100e02058200602) (by decide +kernel))
private theorem s51169x0_1 : Sum (candidate 51169) 1 183 355 := checked (by decide +kernel)
private theorem p51169x0_1 : Sum (page 51169) 0 32 18000 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51169x1_2 : Sum (page 51169) 32 32 (-14553) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51169x0_2 : Sum (page 51169) 0 64 3447 := join (a:=0) (n:=32) (m:=32) (z:=18000) (w:=(-14553)) p51169x0_1 p51169x1_2
private theorem p51169x2_3 : Sum (page 51169) 64 32 (-18370) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51169x3_4 : Sum (page 51169) 96 8 9079 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51169x2_4 : Sum (page 51169) 64 40 (-9291) := join (a:=64) (n:=32) (m:=8) (z:=(-18370)) (w:=9079) p51169x2_3 p51169x3_4
private theorem p51169x0_4 : Sum (page 51169) 0 104 (-5844) := join (a:=0) (n:=64) (m:=40) (z:=3447) (w:=(-9291)) p51169x0_2 p51169x2_4
private theorem r51169 : Mixed 51169 51170 := rect_one (certify (K:=183) (blocks:=104) (s:=355) (t:=(-5844)) (by decide +kernel) s51169x0_1 p51169x0_4 (by decide +kernel))
private theorem g51169 : Mixed 51170 51193 := from_sparse (skip_interval (n:=23) (w:=0x200e02018102202028401202068107a02018203202248100602) (by decide +kernel))
private theorem s51193x0_1 : Sum (candidate 51193) 1 183 414 := checked (by decide +kernel)
private theorem p51193x0_1 : Sum (page 51193) 0 32 17953 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51193x1_2 : Sum (page 51193) 32 32 (-14520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51193x0_2 : Sum (page 51193) 0 64 3433 := join (a:=0) (n:=32) (m:=32) (z:=17953) (w:=(-14520)) p51193x0_1 p51193x1_2
private theorem p51193x2_3 : Sum (page 51193) 64 32 (-18387) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51193x3_4 : Sum (page 51193) 96 8 9051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51193x2_4 : Sum (page 51193) 64 40 (-9336) := join (a:=64) (n:=32) (m:=8) (z:=(-18387)) (w:=9051) p51193x2_3 p51193x3_4
private theorem p51193x0_4 : Sum (page 51193) 0 104 (-5903) := join (a:=0) (n:=64) (m:=40) (z:=3433) (w:=(-9336)) p51193x0_2 p51193x2_4
private theorem r51193 : Mixed 51193 51194 := rect_one (certify (K:=183) (blocks:=104) (s:=414) (t:=(-5903)) (by decide +kernel) s51193x0_1 p51193x0_4 (by decide +kernel))
private theorem g51193 : Mixed 51194 51197 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s51197x0_1 : Sum (candidate 51197) 1 183 410 := checked (by decide +kernel)
private theorem p51197x0_1 : Sum (page 51197) 0 32 17955 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51197x1_2 : Sum (page 51197) 32 32 (-14500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51197x0_2 : Sum (page 51197) 0 64 3455 := join (a:=0) (n:=32) (m:=32) (z:=17955) (w:=(-14500)) p51197x0_1 p51197x1_2
private theorem p51197x2_3 : Sum (page 51197) 64 32 (-18413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51197x3_4 : Sum (page 51197) 96 8 9059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51197x2_4 : Sum (page 51197) 64 40 (-9354) := join (a:=64) (n:=32) (m:=8) (z:=(-18413)) (w:=9059) p51197x2_3 p51197x3_4
private theorem p51197x0_4 : Sum (page 51197) 0 104 (-5899) := join (a:=0) (n:=64) (m:=40) (z:=3455) (w:=(-9354)) p51197x0_2 p51197x2_4
private theorem r51197 : Mixed 51197 51198 := rect_one (certify (K:=183) (blocks:=104) (s:=410) (t:=(-5899)) (by decide +kernel) s51197x0_1 p51197x0_4 (by decide +kernel))
private theorem g51197 : Mixed 51198 51199 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s51199x0_1 : Sum (candidate 51199) 1 183 425 := checked (by decide +kernel)
private theorem p51199x0_1 : Sum (page 51199) 0 32 17927 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51199x1_2 : Sum (page 51199) 32 32 (-14466) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51199x0_2 : Sum (page 51199) 0 64 3461 := join (a:=0) (n:=32) (m:=32) (z:=17927) (w:=(-14466)) p51199x0_1 p51199x1_2
private theorem p51199x2_3 : Sum (page 51199) 64 32 (-18422) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51199x3_4 : Sum (page 51199) 96 8 9047 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51199x2_4 : Sum (page 51199) 64 40 (-9375) := join (a:=64) (n:=32) (m:=8) (z:=(-18422)) (w:=9047) p51199x2_3 p51199x3_4
private theorem p51199x0_4 : Sum (page 51199) 0 104 (-5914) := join (a:=0) (n:=64) (m:=40) (z:=3461) (w:=(-9375)) p51199x0_2 p51199x2_4
private theorem r51199 : Mixed 51199 51200 := rect_one (certify (K:=183) (blocks:=104) (s:=425) (t:=(-5914)) (by decide +kernel) s51199x0_1 p51199x0_4 (by decide +kernel))
private theorem g51199 : Mixed 51200 51203 := from_sparse (skip_interval (n:=3) (w:=0x81219) (by decide +kernel))
private theorem s51203x0_1 : Sum (candidate 51203) 1 183 444 := checked (by decide +kernel)
private theorem p51203x0_1 : Sum (page 51203) 0 32 17920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51203x1_2 : Sum (page 51203) 32 32 (-14521) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51203x0_2 : Sum (page 51203) 0 64 3399 := join (a:=0) (n:=32) (m:=32) (z:=17920) (w:=(-14521)) p51203x0_1 p51203x1_2
private theorem p51203x2_3 : Sum (page 51203) 64 32 (-18394) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51203x3_4 : Sum (page 51203) 96 8 9062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51203x2_4 : Sum (page 51203) 64 40 (-9332) := join (a:=64) (n:=32) (m:=8) (z:=(-18394)) (w:=9062) p51203x2_3 p51203x3_4
private theorem p51203x0_4 : Sum (page 51203) 0 104 (-5933) := join (a:=0) (n:=64) (m:=40) (z:=3399) (w:=(-9332)) p51203x0_2 p51203x2_4
private theorem r51203 : Mixed 51203 51204 := rect_one (certify (K:=183) (blocks:=104) (s:=444) (t:=(-5933)) (by decide +kernel) s51203x0_1 p51203x0_4 (by decide +kernel))
private theorem g51203 : Mixed 51204 51217 := from_sparse (skip_interval (n:=13) (w:=0x10028080604298085208018080a04) (by decide +kernel))
private theorem s51217x0_1 : Sum (candidate 51217) 1 183 406 := checked (by decide +kernel)
private theorem p51217x0_1 : Sum (page 51217) 0 32 17958 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51217x1_2 : Sum (page 51217) 32 32 (-14483) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51217x0_2 : Sum (page 51217) 0 64 3475 := join (a:=0) (n:=32) (m:=32) (z:=17958) (w:=(-14483)) p51217x0_1 p51217x1_2
private theorem p51217x2_3 : Sum (page 51217) 64 32 (-18443) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51217x3_4 : Sum (page 51217) 96 8 9073 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51217x2_4 : Sum (page 51217) 64 40 (-9370) := join (a:=64) (n:=32) (m:=8) (z:=(-18443)) (w:=9073) p51217x2_3 p51217x3_4
private theorem p51217x0_4 : Sum (page 51217) 0 104 (-5895) := join (a:=0) (n:=64) (m:=40) (z:=3475) (w:=(-9370)) p51217x0_2 p51217x2_4
private theorem r51217 : Mixed 51217 51218 := rect_one (certify (K:=183) (blocks:=104) (s:=406) (t:=(-5895)) (by decide +kernel) s51217x0_1 p51217x0_4 (by decide +kernel))
private theorem g51217 : Mixed 51218 51229 := from_sparse (skip_interval (n:=11) (w:=0x101602018216a02088103602) (by decide +kernel))
private theorem s51229x0_1 : Sum (candidate 51229) 1 183 388 := checked (by decide +kernel)
private theorem p51229x0_1 : Sum (page 51229) 0 32 17975 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51229x1_2 : Sum (page 51229) 32 32 (-14466) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51229x0_2 : Sum (page 51229) 0 64 3509 := join (a:=0) (n:=32) (m:=32) (z:=17975) (w:=(-14466)) p51229x0_1 p51229x1_2
private theorem p51229x2_3 : Sum (page 51229) 64 32 (-18446) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51229x3_4 : Sum (page 51229) 96 8 9060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51229x2_4 : Sum (page 51229) 64 40 (-9386) := join (a:=64) (n:=32) (m:=8) (z:=(-18446)) (w:=9060) p51229x2_3 p51229x3_4
private theorem p51229x0_4 : Sum (page 51229) 0 104 (-5877) := join (a:=0) (n:=64) (m:=40) (z:=3509) (w:=(-9386)) p51229x0_2 p51229x2_4
private theorem r51229 : Mixed 51229 51230 := rect_one (certify (K:=183) (blocks:=104) (s:=388) (t:=(-5877)) (by decide +kernel) s51229x0_1 p51229x0_4 (by decide +kernel))
private theorem g51229 : Mixed 51230 51239 := from_sparse (skip_interval (n:=9) (w:=0x2048100a02038800602) (by decide +kernel))
private theorem s51239x0_1 : Sum (candidate 51239) 1 183 364 := checked (by decide +kernel)
private theorem p51239x0_1 : Sum (page 51239) 0 32 18056 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51239x1_2 : Sum (page 51239) 32 32 (-14488) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51239x0_2 : Sum (page 51239) 0 64 3568 := join (a:=0) (n:=32) (m:=32) (z:=18056) (w:=(-14488)) p51239x0_1 p51239x1_2
private theorem p51239x2_3 : Sum (page 51239) 64 32 (-18469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51239x3_4 : Sum (page 51239) 96 8 9048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p51239x2_4 : Sum (page 51239) 64 40 (-9421) := join (a:=64) (n:=32) (m:=8) (z:=(-18469)) (w:=9048) p51239x2_3 p51239x3_4
private theorem p51239x0_4 : Sum (page 51239) 0 104 (-5853) := join (a:=0) (n:=64) (m:=40) (z:=3568) (w:=(-9421)) p51239x0_2 p51239x2_4
private theorem r51239 : Mixed 51239 51240 := rect_one (certify (K:=183) (blocks:=104) (s:=364) (t:=(-5853)) (by decide +kernel) s51239x0_1 p51239x0_4 (by decide +kernel))
private theorem g51239 : Mixed 51240 51241 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem h0_1 : Mixed 50683 50684 := r50683
private theorem h1_2 : Mixed 50684 50707 := g50683
private theorem h2_3 : Mixed 50707 50708 := r50707
private theorem h1_3 : Mixed 50684 50708 := mixed_join (b:=50707) h1_2 h2_3
private theorem h0_3 : Mixed 50683 50708 := mixed_join (b:=50684) h0_1 h1_3
private theorem h3_4 : Mixed 50708 50723 := g50707
private theorem h4_5 : Mixed 50723 50724 := r50723
private theorem h5_6 : Mixed 50724 50741 := g50723
private theorem h4_6 : Mixed 50723 50741 := mixed_join (b:=50724) h4_5 h5_6
private theorem h3_6 : Mixed 50708 50741 := mixed_join (b:=50723) h3_4 h4_6
private theorem h0_6 : Mixed 50683 50741 := mixed_join (b:=50708) h0_3 h3_6
private theorem h6_7 : Mixed 50741 50742 := r50741
private theorem h7_8 : Mixed 50742 50753 := g50741
private theorem h8_9 : Mixed 50753 50754 := r50753
private theorem h7_9 : Mixed 50742 50754 := mixed_join (b:=50753) h7_8 h8_9
private theorem h6_9 : Mixed 50741 50754 := mixed_join (b:=50742) h6_7 h7_9
private theorem h9_10 : Mixed 50754 50767 := g50753
private theorem h10_11 : Mixed 50767 50768 := r50767
private theorem h11_12 : Mixed 50768 50773 := g50767
private theorem h10_12 : Mixed 50767 50773 := mixed_join (b:=50768) h10_11 h11_12
private theorem h9_12 : Mixed 50754 50773 := mixed_join (b:=50767) h9_10 h10_12
private theorem h6_12 : Mixed 50741 50773 := mixed_join (b:=50754) h6_9 h9_12
private theorem h0_12 : Mixed 50683 50773 := mixed_join (b:=50741) h0_6 h6_12
private theorem h12_13 : Mixed 50773 50774 := r50773
private theorem h13_14 : Mixed 50774 50777 := g50773
private theorem h14_15 : Mixed 50777 50778 := r50777
private theorem h13_15 : Mixed 50774 50778 := mixed_join (b:=50777) h13_14 h14_15
private theorem h12_15 : Mixed 50773 50778 := mixed_join (b:=50774) h12_13 h13_15
private theorem h15_16 : Mixed 50778 50789 := g50777
private theorem h16_17 : Mixed 50789 50790 := r50789
private theorem h17_18 : Mixed 50790 50821 := g50789
private theorem h16_18 : Mixed 50789 50821 := mixed_join (b:=50790) h16_17 h17_18
private theorem h15_18 : Mixed 50778 50821 := mixed_join (b:=50789) h15_16 h16_18
private theorem h12_18 : Mixed 50773 50821 := mixed_join (b:=50778) h12_15 h15_18
private theorem h18_19 : Mixed 50821 50822 := r50821
private theorem h19_20 : Mixed 50822 50833 := g50821
private theorem h20_21 : Mixed 50833 50834 := r50833
private theorem h19_21 : Mixed 50822 50834 := mixed_join (b:=50833) h19_20 h20_21
private theorem h18_21 : Mixed 50821 50834 := mixed_join (b:=50822) h18_19 h19_21
private theorem h21_22 : Mixed 50834 50839 := g50833
private theorem h22_23 : Mixed 50839 50840 := r50839
private theorem h23_24 : Mixed 50840 50849 := g50839
private theorem h22_24 : Mixed 50839 50849 := mixed_join (b:=50840) h22_23 h23_24
private theorem h21_24 : Mixed 50834 50849 := mixed_join (b:=50839) h21_22 h22_24
private theorem h18_24 : Mixed 50821 50849 := mixed_join (b:=50834) h18_21 h21_24
private theorem h12_24 : Mixed 50773 50849 := mixed_join (b:=50821) h12_18 h18_24
private theorem h0_24 : Mixed 50683 50849 := mixed_join (b:=50773) h0_12 h12_24
private theorem h24_25 : Mixed 50849 50850 := r50849
private theorem h25_26 : Mixed 50850 50857 := g50849
private theorem h26_27 : Mixed 50857 50858 := r50857
private theorem h25_27 : Mixed 50850 50858 := mixed_join (b:=50857) h25_26 h26_27
private theorem h24_27 : Mixed 50849 50858 := mixed_join (b:=50850) h24_25 h25_27
private theorem h27_28 : Mixed 50858 50867 := g50857
private theorem h28_29 : Mixed 50867 50868 := r50867
private theorem h29_30 : Mixed 50868 50873 := g50867
private theorem h28_30 : Mixed 50867 50873 := mixed_join (b:=50868) h28_29 h29_30
private theorem h27_30 : Mixed 50858 50873 := mixed_join (b:=50867) h27_28 h28_30
private theorem h24_30 : Mixed 50849 50873 := mixed_join (b:=50858) h24_27 h27_30
private theorem h30_31 : Mixed 50873 50874 := r50873
private theorem h31_32 : Mixed 50874 50891 := g50873
private theorem h32_33 : Mixed 50891 50892 := r50891
private theorem h31_33 : Mixed 50874 50892 := mixed_join (b:=50891) h31_32 h32_33
private theorem h30_33 : Mixed 50873 50892 := mixed_join (b:=50874) h30_31 h31_33
private theorem h33_34 : Mixed 50892 50893 := g50891
private theorem h34_35 : Mixed 50893 50894 := r50893
private theorem h35_36 : Mixed 50894 50909 := g50893
private theorem h34_36 : Mixed 50893 50909 := mixed_join (b:=50894) h34_35 h35_36
private theorem h33_36 : Mixed 50892 50909 := mixed_join (b:=50893) h33_34 h34_36
private theorem h30_36 : Mixed 50873 50909 := mixed_join (b:=50892) h30_33 h33_36
private theorem h24_36 : Mixed 50849 50909 := mixed_join (b:=50873) h24_30 h30_36
private theorem h36_37 : Mixed 50909 50910 := r50909
private theorem h37_38 : Mixed 50910 50923 := g50909
private theorem h38_39 : Mixed 50923 50924 := r50923
private theorem h37_39 : Mixed 50910 50924 := mixed_join (b:=50923) h37_38 h38_39
private theorem h36_39 : Mixed 50909 50924 := mixed_join (b:=50910) h36_37 h37_39
private theorem h39_40 : Mixed 50924 50929 := g50923
private theorem h40_41 : Mixed 50929 50930 := r50929
private theorem h41_42 : Mixed 50930 50951 := g50929
private theorem h40_42 : Mixed 50929 50951 := mixed_join (b:=50930) h40_41 h41_42
private theorem h39_42 : Mixed 50924 50951 := mixed_join (b:=50929) h39_40 h40_42
private theorem h36_42 : Mixed 50909 50951 := mixed_join (b:=50924) h36_39 h39_42
private theorem h42_43 : Mixed 50951 50952 := r50951
private theorem h43_44 : Mixed 50952 50957 := g50951
private theorem h44_45 : Mixed 50957 50958 := r50957
private theorem h43_45 : Mixed 50952 50958 := mixed_join (b:=50957) h43_44 h44_45
private theorem h42_45 : Mixed 50951 50958 := mixed_join (b:=50952) h42_43 h43_45
private theorem h45_46 : Mixed 50958 50969 := g50957
private theorem h46_47 : Mixed 50969 50970 := r50969
private theorem h47_48 : Mixed 50970 50971 := g50969
private theorem h46_48 : Mixed 50969 50971 := mixed_join (b:=50970) h46_47 h47_48
private theorem h45_48 : Mixed 50958 50971 := mixed_join (b:=50969) h45_46 h46_48
private theorem h42_48 : Mixed 50951 50971 := mixed_join (b:=50958) h42_45 h45_48
private theorem h36_48 : Mixed 50909 50971 := mixed_join (b:=50951) h36_42 h42_48
private theorem h24_48 : Mixed 50849 50971 := mixed_join (b:=50909) h24_36 h36_48
private theorem h0_48 : Mixed 50683 50971 := mixed_join (b:=50849) h0_24 h24_48
private theorem h48_49 : Mixed 50971 50972 := r50971
private theorem h49_50 : Mixed 50972 50989 := g50971
private theorem h50_51 : Mixed 50989 50990 := r50989
private theorem h49_51 : Mixed 50972 50990 := mixed_join (b:=50989) h49_50 h50_51
private theorem h48_51 : Mixed 50971 50990 := mixed_join (b:=50972) h48_49 h49_51
private theorem h51_52 : Mixed 50990 50993 := g50989
private theorem h52_53 : Mixed 50993 50994 := r50993
private theorem h53_54 : Mixed 50994 51001 := g50993
private theorem h52_54 : Mixed 50993 51001 := mixed_join (b:=50994) h52_53 h53_54
private theorem h51_54 : Mixed 50990 51001 := mixed_join (b:=50993) h51_52 h52_54
private theorem h48_54 : Mixed 50971 51001 := mixed_join (b:=50990) h48_51 h51_54
private theorem h54_55 : Mixed 51001 51002 := r51001
private theorem h55_56 : Mixed 51002 51031 := g51001
private theorem h56_57 : Mixed 51031 51032 := r51031
private theorem h55_57 : Mixed 51002 51032 := mixed_join (b:=51031) h55_56 h56_57
private theorem h54_57 : Mixed 51001 51032 := mixed_join (b:=51002) h54_55 h55_57
private theorem h57_58 : Mixed 51032 51043 := g51031
private theorem h58_59 : Mixed 51043 51044 := r51043
private theorem h59_60 : Mixed 51044 51047 := g51043
private theorem h58_60 : Mixed 51043 51047 := mixed_join (b:=51044) h58_59 h59_60
private theorem h57_60 : Mixed 51032 51047 := mixed_join (b:=51043) h57_58 h58_60
private theorem h54_60 : Mixed 51001 51047 := mixed_join (b:=51032) h54_57 h57_60
private theorem h48_60 : Mixed 50971 51047 := mixed_join (b:=51001) h48_54 h54_60
private theorem h60_61 : Mixed 51047 51048 := r51047
private theorem h61_62 : Mixed 51048 51059 := g51047
private theorem h62_63 : Mixed 51059 51060 := r51059
private theorem h61_63 : Mixed 51048 51060 := mixed_join (b:=51059) h61_62 h62_63
private theorem h60_63 : Mixed 51047 51060 := mixed_join (b:=51048) h60_61 h61_63
private theorem h63_64 : Mixed 51060 51061 := g51059
private theorem h64_65 : Mixed 51061 51062 := r51061
private theorem h65_66 : Mixed 51062 51071 := g51061
private theorem h64_66 : Mixed 51061 51071 := mixed_join (b:=51062) h64_65 h65_66
private theorem h63_66 : Mixed 51060 51071 := mixed_join (b:=51061) h63_64 h64_66
private theorem h60_66 : Mixed 51047 51071 := mixed_join (b:=51060) h60_63 h63_66
private theorem h66_67 : Mixed 51071 51072 := r51071
private theorem h67_68 : Mixed 51072 51109 := g51071
private theorem h68_69 : Mixed 51109 51110 := r51109
private theorem h67_69 : Mixed 51072 51110 := mixed_join (b:=51109) h67_68 h68_69
private theorem h66_69 : Mixed 51071 51110 := mixed_join (b:=51072) h66_67 h67_69
private theorem h69_70 : Mixed 51110 51131 := g51109
private theorem h70_71 : Mixed 51131 51132 := r51131
private theorem h71_72 : Mixed 51132 51133 := g51131
private theorem h70_72 : Mixed 51131 51133 := mixed_join (b:=51132) h70_71 h71_72
private theorem h69_72 : Mixed 51110 51133 := mixed_join (b:=51131) h69_70 h70_72
private theorem h66_72 : Mixed 51071 51133 := mixed_join (b:=51110) h66_69 h69_72
private theorem h60_72 : Mixed 51047 51133 := mixed_join (b:=51071) h60_66 h66_72
private theorem h48_72 : Mixed 50971 51133 := mixed_join (b:=51047) h48_60 h60_72
private theorem h72_73 : Mixed 51133 51134 := r51133
private theorem h73_74 : Mixed 51134 51137 := g51133
private theorem h74_75 : Mixed 51137 51138 := r51137
private theorem h73_75 : Mixed 51134 51138 := mixed_join (b:=51137) h73_74 h74_75
private theorem h72_75 : Mixed 51133 51138 := mixed_join (b:=51134) h72_73 h73_75
private theorem h75_76 : Mixed 51138 51151 := g51137
private theorem h76_77 : Mixed 51151 51152 := r51151
private theorem h77_78 : Mixed 51152 51157 := g51151
private theorem h76_78 : Mixed 51151 51157 := mixed_join (b:=51152) h76_77 h77_78
private theorem h75_78 : Mixed 51138 51157 := mixed_join (b:=51151) h75_76 h76_78
private theorem h72_78 : Mixed 51133 51157 := mixed_join (b:=51138) h72_75 h75_78
private theorem h78_79 : Mixed 51157 51158 := r51157
private theorem h79_80 : Mixed 51158 51169 := g51157
private theorem h80_81 : Mixed 51169 51170 := r51169
private theorem h79_81 : Mixed 51158 51170 := mixed_join (b:=51169) h79_80 h80_81
private theorem h78_81 : Mixed 51157 51170 := mixed_join (b:=51158) h78_79 h79_81
private theorem h81_82 : Mixed 51170 51193 := g51169
private theorem h82_83 : Mixed 51193 51194 := r51193
private theorem h83_84 : Mixed 51194 51197 := g51193
private theorem h82_84 : Mixed 51193 51197 := mixed_join (b:=51194) h82_83 h83_84
private theorem h81_84 : Mixed 51170 51197 := mixed_join (b:=51193) h81_82 h82_84
private theorem h78_84 : Mixed 51157 51197 := mixed_join (b:=51170) h78_81 h81_84
private theorem h72_84 : Mixed 51133 51197 := mixed_join (b:=51157) h72_78 h78_84
private theorem h84_85 : Mixed 51197 51198 := r51197
private theorem h85_86 : Mixed 51198 51199 := g51197
private theorem h86_87 : Mixed 51199 51200 := r51199
private theorem h85_87 : Mixed 51198 51200 := mixed_join (b:=51199) h85_86 h86_87
private theorem h84_87 : Mixed 51197 51200 := mixed_join (b:=51198) h84_85 h85_87
private theorem h87_88 : Mixed 51200 51203 := g51199
private theorem h88_89 : Mixed 51203 51204 := r51203
private theorem h89_90 : Mixed 51204 51217 := g51203
private theorem h88_90 : Mixed 51203 51217 := mixed_join (b:=51204) h88_89 h89_90
private theorem h87_90 : Mixed 51200 51217 := mixed_join (b:=51203) h87_88 h88_90
private theorem h84_90 : Mixed 51197 51217 := mixed_join (b:=51200) h84_87 h87_90
private theorem h90_91 : Mixed 51217 51218 := r51217
private theorem h91_92 : Mixed 51218 51229 := g51217
private theorem h92_93 : Mixed 51229 51230 := r51229
private theorem h91_93 : Mixed 51218 51230 := mixed_join (b:=51229) h91_92 h92_93
private theorem h90_93 : Mixed 51217 51230 := mixed_join (b:=51218) h90_91 h91_93
private theorem h93_94 : Mixed 51230 51239 := g51229
private theorem h94_95 : Mixed 51239 51240 := r51239
private theorem h95_96 : Mixed 51240 51241 := g51239
private theorem h94_96 : Mixed 51239 51241 := mixed_join (b:=51240) h94_95 h95_96
private theorem h93_96 : Mixed 51230 51241 := mixed_join (b:=51239) h93_94 h94_96
private theorem h90_96 : Mixed 51217 51241 := mixed_join (b:=51230) h90_93 h93_96
private theorem h84_96 : Mixed 51197 51241 := mixed_join (b:=51217) h84_90 h90_96
private theorem h72_96 : Mixed 51133 51241 := mixed_join (b:=51197) h72_84 h84_96
private theorem h48_96 : Mixed 50971 51241 := mixed_join (b:=51133) h48_72 h72_96
private theorem h0_96 : Mixed 50683 51241 := mixed_join (b:=50971) h0_48 h48_96
public theorem rows : Mixed 50683 51241 := h0_96
end ButheNumeric.Rect.RectGroup110
