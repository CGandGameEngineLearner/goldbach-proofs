module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup096
private theorem s43411x0_1 : Sum (candidate 43411) 1 192 (-509) := checked (by decide +kernel)
private theorem s43411x1_2 : Sum (candidate 43411) 193 7 683 := checked (by decide +kernel)
private theorem s43411x0_2 : Sum (candidate 43411) 1 199 174 := join (a:=1) (n:=192) (m:=7) (z:=(-509)) (w:=683) s43411x0_1 s43411x1_2
private theorem p43411x0_1 : Sum (page 43411) 0 32 21234 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43411x1_2 : Sum (page 43411) 32 32 (-17122) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43411x0_2 : Sum (page 43411) 0 64 4112 := join (a:=0) (n:=32) (m:=32) (z:=21234) (w:=(-17122)) p43411x0_1 p43411x1_2
private theorem p43411x2_3 : Sum (page 43411) 64 32 (-21924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43411x3_4 : Sum (page 43411) 96 17 38534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43411x2_4 : Sum (page 43411) 64 49 16610 := join (a:=64) (n:=32) (m:=17) (z:=(-21924)) (w:=38534) p43411x2_3 p43411x3_4
private theorem p43411x0_4 : Sum (page 43411) 0 113 20722 := join (a:=0) (n:=64) (m:=49) (z:=4112) (w:=16610) p43411x0_2 p43411x2_4
private theorem r43411 : Mixed 43411 43412 := rect_one (certify (K:=199) (blocks:=113) (s:=174) (t:=20722) (by decide +kernel) s43411x0_2 p43411x0_4 (by decide +kernel))
private theorem g43411 : Mixed 43412 43427 := from_sparse (skip_interval (n:=15) (w:=0x81220568080e04018081608028080604) (by decide +kernel))
private theorem s43427x0_1 : Sum (candidate 43427) 1 192 (-628) := checked (by decide +kernel)
private theorem s43427x1_2 : Sum (candidate 43427) 193 7 674 := checked (by decide +kernel)
private theorem s43427x0_2 : Sum (candidate 43427) 1 199 46 := join (a:=1) (n:=192) (m:=7) (z:=(-628)) (w:=674) s43427x0_1 s43427x1_2
private theorem p43427x0_1 : Sum (page 43427) 0 32 21203 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43427x1_2 : Sum (page 43427) 32 32 (-17062) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43427x0_2 : Sum (page 43427) 0 64 4141 := join (a:=0) (n:=32) (m:=32) (z:=21203) (w:=(-17062)) p43427x0_1 p43427x1_2
private theorem p43427x2_3 : Sum (page 43427) 64 32 (-21802) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43427x3_4 : Sum (page 43427) 96 17 38511 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43427x2_4 : Sum (page 43427) 64 49 16709 := join (a:=64) (n:=32) (m:=17) (z:=(-21802)) (w:=38511) p43427x2_3 p43427x3_4
private theorem p43427x0_4 : Sum (page 43427) 0 113 20850 := join (a:=0) (n:=64) (m:=49) (z:=4141) (w:=16709) p43427x0_2 p43427x2_4
private theorem r43427 : Mixed 43427 43428 := rect_one (certify (K:=199) (blocks:=113) (s:=46) (t:=20850) (by decide +kernel) s43427x0_2 p43427x0_4 (by decide +kernel))
private theorem g43427 : Mixed 43428 43441 := from_sparse (skip_interval (n:=13) (w:=0x103c8080604028095208018091204) (by decide +kernel))
private theorem s43441x0_1 : Sum (candidate 43441) 1 192 (-646) := checked (by decide +kernel)
private theorem s43441x1_2 : Sum (candidate 43441) 193 6 567 := checked (by decide +kernel)
private theorem s43441x0_2 : Sum (candidate 43441) 1 198 (-79) := join (a:=1) (n:=192) (m:=6) (z:=(-646)) (w:=567) s43441x0_1 s43441x1_2
private theorem p43441x0_1 : Sum (page 43441) 0 32 21170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43441x1_2 : Sum (page 43441) 32 32 (-17033) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43441x0_2 : Sum (page 43441) 0 64 4137 := join (a:=0) (n:=32) (m:=32) (z:=21170) (w:=(-17033)) p43441x0_1 p43441x1_2
private theorem p43441x2_3 : Sum (page 43441) 64 32 (-21736) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43441x3_4 : Sum (page 43441) 96 17 38469 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43441x2_4 : Sum (page 43441) 64 49 16733 := join (a:=64) (n:=32) (m:=17) (z:=(-21736)) (w:=38469) p43441x2_3 p43441x3_4
private theorem p43441x0_4 : Sum (page 43441) 0 113 20870 := join (a:=0) (n:=64) (m:=49) (z:=4137) (w:=16733) p43441x0_2 p43441x2_4
private theorem r43441 : Mixed 43441 43442 := rect_one (certify (K:=198) (blocks:=113) (s:=(-79)) (t:=20870) (by decide +kernel) s43441x0_2 p43441x0_4 (by decide +kernel))
private theorem g43441 : Mixed 43442 43451 := from_sparse (skip_interval (n:=9) (w:=0x2018202e02028103602) (by decide +kernel))
private theorem s43451x0_1 : Sum (candidate 43451) 1 192 (-625) := checked (by decide +kernel)
private theorem s43451x1_2 : Sum (candidate 43451) 193 6 576 := checked (by decide +kernel)
private theorem s43451x0_2 : Sum (candidate 43451) 1 198 (-49) := join (a:=1) (n:=192) (m:=6) (z:=(-625)) (w:=576) s43451x0_1 s43451x1_2
private theorem p43451x0_1 : Sum (page 43451) 0 32 21175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43451x1_2 : Sum (page 43451) 32 32 (-17109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43451x0_2 : Sum (page 43451) 0 64 4066 := join (a:=0) (n:=32) (m:=32) (z:=21175) (w:=(-17109)) p43451x0_1 p43451x1_2
private theorem p43451x2_3 : Sum (page 43451) 64 32 (-21683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43451x3_4 : Sum (page 43451) 96 17 38457 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43451x2_4 : Sum (page 43451) 64 49 16774 := join (a:=64) (n:=32) (m:=17) (z:=(-21683)) (w:=38457) p43451x2_3 p43451x3_4
private theorem p43451x0_4 : Sum (page 43451) 0 113 20840 := join (a:=0) (n:=64) (m:=49) (z:=4066) (w:=16774) p43451x0_2 p43451x2_4
private theorem r43451 : Mixed 43451 43452 := rect_one (certify (K:=198) (blocks:=113) (s:=(-49)) (t:=20840) (by decide +kernel) s43451x0_2 p43451x0_4 (by decide +kernel))
private theorem g43451 : Mixed 43452 43457 := from_sparse (skip_interval (n:=5) (w:=0x40018082604) (by decide +kernel))
private theorem s43457x0_1 : Sum (candidate 43457) 1 192 (-624) := checked (by decide +kernel)
private theorem s43457x1_2 : Sum (candidate 43457) 193 6 578 := checked (by decide +kernel)
private theorem s43457x0_2 : Sum (candidate 43457) 1 198 (-46) := join (a:=1) (n:=192) (m:=6) (z:=(-624)) (w:=578) s43457x0_1 s43457x1_2
private theorem p43457x0_1 : Sum (page 43457) 0 32 21223 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43457x1_2 : Sum (page 43457) 32 32 (-17131) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43457x0_2 : Sum (page 43457) 0 64 4092 := join (a:=0) (n:=32) (m:=32) (z:=21223) (w:=(-17131)) p43457x0_1 p43457x1_2
private theorem p43457x2_3 : Sum (page 43457) 64 32 (-21702) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43457x3_4 : Sum (page 43457) 96 17 38447 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43457x2_4 : Sum (page 43457) 64 49 16745 := join (a:=64) (n:=32) (m:=17) (z:=(-21702)) (w:=38447) p43457x2_3 p43457x3_4
private theorem p43457x0_4 : Sum (page 43457) 0 113 20837 := join (a:=0) (n:=64) (m:=49) (z:=4092) (w:=16745) p43457x0_2 p43457x2_4
private theorem r43457 : Mixed 43457 43458 := rect_one (certify (K:=198) (blocks:=113) (s:=(-46)) (t:=20837) (by decide +kernel) s43457x0_2 p43457x0_4 (by decide +kernel))
private theorem g43457 : Mixed 43458 43481 := from_sparse (skip_interval (n:=23) (w:=0x201202038103202018403a02088100602028206202048101a02) (by decide +kernel))
private theorem s43481x0_1 : Sum (candidate 43481) 1 192 (-551) := checked (by decide +kernel)
private theorem s43481x1_2 : Sum (candidate 43481) 193 6 585 := checked (by decide +kernel)
private theorem s43481x0_2 : Sum (candidate 43481) 1 198 34 := join (a:=1) (n:=192) (m:=6) (z:=(-551)) (w:=585) s43481x0_1 s43481x1_2
private theorem p43481x0_1 : Sum (page 43481) 0 32 21210 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43481x1_2 : Sum (page 43481) 32 32 (-17106) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43481x0_2 : Sum (page 43481) 0 64 4104 := join (a:=0) (n:=32) (m:=32) (z:=21210) (w:=(-17106)) p43481x0_1 p43481x1_2
private theorem p43481x2_3 : Sum (page 43481) 64 32 (-21741) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43481x3_4 : Sum (page 43481) 96 17 38394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43481x2_4 : Sum (page 43481) 64 49 16653 := join (a:=64) (n:=32) (m:=17) (z:=(-21741)) (w:=38394) p43481x2_3 p43481x3_4
private theorem p43481x0_4 : Sum (page 43481) 0 113 20757 := join (a:=0) (n:=64) (m:=49) (z:=4104) (w:=16653) p43481x0_2 p43481x2_4
private theorem r43481 : Mixed 43481 43482 := rect_one (certify (K:=198) (blocks:=113) (s:=34) (t:=20757) (by decide +kernel) s43481x0_2 p43481x0_4 (by decide +kernel))
private theorem g43481 : Mixed 43482 43487 := from_sparse (skip_interval (n:=5) (w:=0x2018101602) (by decide +kernel))
private theorem s43487x0_1 : Sum (candidate 43487) 1 192 (-579) := checked (by decide +kernel)
private theorem s43487x1_2 : Sum (candidate 43487) 193 6 582 := checked (by decide +kernel)
private theorem s43487x0_2 : Sum (candidate 43487) 1 198 3 := join (a:=1) (n:=192) (m:=6) (z:=(-579)) (w:=582) s43487x0_1 s43487x1_2
private theorem p43487x0_1 : Sum (page 43487) 0 32 21216 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43487x1_2 : Sum (page 43487) 32 32 (-17098) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43487x0_2 : Sum (page 43487) 0 64 4118 := join (a:=0) (n:=32) (m:=32) (z:=21216) (w:=(-17098)) p43487x0_1 p43487x1_2
private theorem p43487x2_3 : Sum (page 43487) 64 32 (-21721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43487x3_4 : Sum (page 43487) 96 17 38391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43487x2_4 : Sum (page 43487) 64 49 16670 := join (a:=64) (n:=32) (m:=17) (z:=(-21721)) (w:=38391) p43487x2_3 p43487x3_4
private theorem p43487x0_4 : Sum (page 43487) 0 113 20788 := join (a:=0) (n:=64) (m:=49) (z:=4118) (w:=16670) p43487x0_2 p43487x2_4
private theorem r43487 : Mixed 43487 43488 := rect_one (certify (K:=198) (blocks:=113) (s:=3) (t:=20788) (by decide +kernel) s43487x0_2 p43487x0_4 (by decide +kernel))
private theorem g43487 : Mixed 43488 43499 := from_sparse (skip_interval (n:=11) (w:=0x96608028082e04018093a20) (by decide +kernel))
private theorem s43499x0_1 : Sum (candidate 43499) 1 192 (-473) := checked (by decide +kernel)
private theorem s43499x1_2 : Sum (candidate 43499) 193 6 561 := checked (by decide +kernel)
private theorem s43499x0_2 : Sum (candidate 43499) 1 198 88 := join (a:=1) (n:=192) (m:=6) (z:=(-473)) (w:=561) s43499x0_1 s43499x1_2
private theorem p43499x0_1 : Sum (page 43499) 0 32 21155 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43499x1_2 : Sum (page 43499) 32 32 (-17067) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43499x0_2 : Sum (page 43499) 0 64 4088 := join (a:=0) (n:=32) (m:=32) (z:=21155) (w:=(-17067)) p43499x0_1 p43499x1_2
private theorem p43499x2_3 : Sum (page 43499) 64 32 (-21753) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43499x3_4 : Sum (page 43499) 96 17 38368 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43499x2_4 : Sum (page 43499) 64 49 16615 := join (a:=64) (n:=32) (m:=17) (z:=(-21753)) (w:=38368) p43499x2_3 p43499x3_4
private theorem p43499x0_4 : Sum (page 43499) 0 113 20703 := join (a:=0) (n:=64) (m:=49) (z:=4088) (w:=16615) p43499x0_2 p43499x2_4
private theorem r43499 : Mixed 43499 43500 := rect_one (certify (K:=198) (blocks:=113) (s:=88) (t:=20703) (by decide +kernel) s43499x0_2 p43499x0_4 (by decide +kernel))
private theorem g43499 : Mixed 43500 43517 := from_sparse (skip_interval (n:=17) (w:=0x4048086a08068080604458080a10018085204) (by decide +kernel))
private theorem s43517x0_1 : Sum (candidate 43517) 1 192 (-448) := checked (by decide +kernel)
private theorem s43517x1_2 : Sum (candidate 43517) 193 6 562 := checked (by decide +kernel)
private theorem s43517x0_2 : Sum (candidate 43517) 1 198 114 := join (a:=1) (n:=192) (m:=6) (z:=(-448)) (w:=562) s43517x0_1 s43517x1_2
private theorem p43517x0_1 : Sum (page 43517) 0 32 21125 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43517x1_2 : Sum (page 43517) 32 32 (-17049) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43517x0_2 : Sum (page 43517) 0 64 4076 := join (a:=0) (n:=32) (m:=32) (z:=21125) (w:=(-17049)) p43517x0_1 p43517x1_2
private theorem p43517x2_3 : Sum (page 43517) 64 32 (-21753) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43517x3_4 : Sum (page 43517) 96 17 38354 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43517x2_4 : Sum (page 43517) 64 49 16601 := join (a:=64) (n:=32) (m:=17) (z:=(-21753)) (w:=38354) p43517x2_3 p43517x3_4
private theorem p43517x0_4 : Sum (page 43517) 0 113 20677 := join (a:=0) (n:=64) (m:=49) (z:=4076) (w:=16601) p43517x0_2 p43517x2_4
private theorem r43517 : Mixed 43517 43518 := rect_one (certify (K:=198) (blocks:=113) (s:=114) (t:=20677) (by decide +kernel) s43517x0_2 p43517x0_4 (by decide +kernel))
private theorem g43517 : Mixed 43518 43541 := from_sparse (skip_interval (n:=23) (w:=0x100602068400a0204810ca020982006020c8108e02019540e02) (by decide +kernel))
private theorem s43541x0_1 : Sum (candidate 43541) 1 192 (-454) := checked (by decide +kernel)
private theorem s43541x1_2 : Sum (candidate 43541) 193 6 548 := checked (by decide +kernel)
private theorem s43541x0_2 : Sum (candidate 43541) 1 198 94 := join (a:=1) (n:=192) (m:=6) (z:=(-454)) (w:=548) s43541x0_1 s43541x1_2
private theorem p43541x0_1 : Sum (page 43541) 0 32 21164 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43541x1_2 : Sum (page 43541) 32 32 (-17019) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43541x0_2 : Sum (page 43541) 0 64 4145 := join (a:=0) (n:=32) (m:=32) (z:=21164) (w:=(-17019)) p43541x0_1 p43541x1_2
private theorem p43541x2_3 : Sum (page 43541) 64 32 (-21826) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43541x3_4 : Sum (page 43541) 96 17 38378 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43541x2_4 : Sum (page 43541) 64 49 16552 := join (a:=64) (n:=32) (m:=17) (z:=(-21826)) (w:=38378) p43541x2_3 p43541x3_4
private theorem p43541x0_4 : Sum (page 43541) 0 113 20697 := join (a:=0) (n:=64) (m:=49) (z:=4145) (w:=16552) p43541x0_2 p43541x2_4
private theorem r43541 : Mixed 43541 43542 := rect_one (certify (K:=198) (blocks:=113) (s:=94) (t:=20697) (by decide +kernel) s43541x0_2 p43541x0_4 (by decide +kernel))
private theorem g43541 : Mixed 43542 43543 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s43543x0_1 : Sum (candidate 43543) 1 192 (-443) := checked (by decide +kernel)
private theorem s43543x1_2 : Sum (candidate 43543) 193 6 540 := checked (by decide +kernel)
private theorem s43543x0_2 : Sum (candidate 43543) 1 198 97 := join (a:=1) (n:=192) (m:=6) (z:=(-443)) (w:=540) s43543x0_1 s43543x1_2
private theorem p43543x0_1 : Sum (page 43543) 0 32 21148 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43543x1_2 : Sum (page 43543) 32 32 (-17002) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43543x0_2 : Sum (page 43543) 0 64 4146 := join (a:=0) (n:=32) (m:=32) (z:=21148) (w:=(-17002)) p43543x0_1 p43543x1_2
private theorem p43543x2_3 : Sum (page 43543) 64 32 (-21815) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43543x3_4 : Sum (page 43543) 96 17 38363 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43543x2_4 : Sum (page 43543) 64 49 16548 := join (a:=64) (n:=32) (m:=17) (z:=(-21815)) (w:=38363) p43543x2_3 p43543x3_4
private theorem p43543x0_4 : Sum (page 43543) 0 113 20694 := join (a:=0) (n:=64) (m:=49) (z:=4146) (w:=16548) p43543x0_2 p43543x2_4
private theorem r43543 : Mixed 43543 43544 := rect_one (certify (K:=198) (blocks:=113) (s:=97) (t:=20694) (by decide +kernel) s43543x0_2 p43543x0_4 (by decide +kernel))
private theorem g43543 : Mixed 43544 43573 := from_sparse (skip_interval (n:=29) (w:=0x4058081210098080a0401808fe0815808060402808c2200d8081604038080608) (by decide +kernel))
private theorem s43573x0_1 : Sum (candidate 43573) 1 192 (-452) := checked (by decide +kernel)
private theorem s43573x1_2 : Sum (candidate 43573) 193 6 537 := checked (by decide +kernel)
private theorem s43573x0_2 : Sum (candidate 43573) 1 198 85 := join (a:=1) (n:=192) (m:=6) (z:=(-452)) (w:=537) s43573x0_1 s43573x1_2
private theorem p43573x0_1 : Sum (page 43573) 0 32 21062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43573x1_2 : Sum (page 43573) 32 32 (-17023) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43573x0_2 : Sum (page 43573) 0 64 4039 := join (a:=0) (n:=32) (m:=32) (z:=21062) (w:=(-17023)) p43573x0_1 p43573x1_2
private theorem p43573x2_3 : Sum (page 43573) 64 32 (-21721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43573x3_4 : Sum (page 43573) 96 17 38388 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43573x2_4 : Sum (page 43573) 64 49 16667 := join (a:=64) (n:=32) (m:=17) (z:=(-21721)) (w:=38388) p43573x2_3 p43573x3_4
private theorem p43573x0_4 : Sum (page 43573) 0 113 20706 := join (a:=0) (n:=64) (m:=49) (z:=4039) (w:=16667) p43573x0_2 p43573x2_4
private theorem r43573 : Mixed 43573 43574 := rect_one (certify (K:=198) (blocks:=113) (s:=85) (t:=20706) (by decide +kernel) s43573x0_2 p43573x0_4 (by decide +kernel))
private theorem g43573 : Mixed 43574 43577 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s43577x0_1 : Sum (candidate 43577) 1 192 (-462) := checked (by decide +kernel)
private theorem s43577x1_2 : Sum (candidate 43577) 193 6 538 := checked (by decide +kernel)
private theorem s43577x0_2 : Sum (candidate 43577) 1 198 76 := join (a:=1) (n:=192) (m:=6) (z:=(-462)) (w:=538) s43577x0_1 s43577x1_2
private theorem p43577x0_1 : Sum (page 43577) 0 32 21092 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43577x1_2 : Sum (page 43577) 32 32 (-17061) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43577x0_2 : Sum (page 43577) 0 64 4031 := join (a:=0) (n:=32) (m:=32) (z:=21092) (w:=(-17061)) p43577x0_1 p43577x1_2
private theorem p43577x2_3 : Sum (page 43577) 64 32 (-21732) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43577x3_4 : Sum (page 43577) 96 17 38416 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43577x2_4 : Sum (page 43577) 64 49 16684 := join (a:=64) (n:=32) (m:=17) (z:=(-21732)) (w:=38416) p43577x2_3 p43577x3_4
private theorem p43577x0_4 : Sum (page 43577) 0 113 20715 := join (a:=0) (n:=64) (m:=49) (z:=4031) (w:=16684) p43577x0_2 p43577x2_4
private theorem r43577 : Mixed 43577 43578 := rect_one (certify (K:=198) (blocks:=113) (s:=76) (t:=20715) (by decide +kernel) s43577x0_2 p43577x0_4 (by decide +kernel))
private theorem g43577 : Mixed 43578 43579 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s43579x0_1 : Sum (candidate 43579) 1 192 (-473) := checked (by decide +kernel)
private theorem s43579x1_2 : Sum (candidate 43579) 193 6 538 := checked (by decide +kernel)
private theorem s43579x0_2 : Sum (candidate 43579) 1 198 65 := join (a:=1) (n:=192) (m:=6) (z:=(-473)) (w:=538) s43579x0_1 s43579x1_2
private theorem p43579x0_1 : Sum (page 43579) 0 32 21114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43579x1_2 : Sum (page 43579) 32 32 (-17052) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43579x0_2 : Sum (page 43579) 0 64 4062 := join (a:=0) (n:=32) (m:=32) (z:=21114) (w:=(-17052)) p43579x0_1 p43579x1_2
private theorem p43579x2_3 : Sum (page 43579) 64 32 (-21752) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43579x3_4 : Sum (page 43579) 96 17 38416 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43579x2_4 : Sum (page 43579) 64 49 16664 := join (a:=64) (n:=32) (m:=17) (z:=(-21752)) (w:=38416) p43579x2_3 p43579x3_4
private theorem p43579x0_4 : Sum (page 43579) 0 113 20726 := join (a:=0) (n:=64) (m:=49) (z:=4062) (w:=16664) p43579x0_2 p43579x2_4
private theorem r43579 : Mixed 43579 43580 := rect_one (certify (K:=198) (blocks:=113) (s:=65) (t:=20726) (by decide +kernel) s43579x0_2 p43579x0_4 (by decide +kernel))
private theorem g43579 : Mixed 43580 43591 := from_sparse (skip_interval (n:=11) (w:=0x80e04048080a40148080604) (by decide +kernel))
private theorem s43591x0_1 : Sum (candidate 43591) 1 192 (-540) := checked (by decide +kernel)
private theorem s43591x1_2 : Sum (candidate 43591) 193 6 543 := checked (by decide +kernel)
private theorem s43591x0_2 : Sum (candidate 43591) 1 198 3 := join (a:=1) (n:=192) (m:=6) (z:=(-540)) (w:=543) s43591x0_1 s43591x1_2
private theorem p43591x0_1 : Sum (page 43591) 0 32 21170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43591x1_2 : Sum (page 43591) 32 32 (-17085) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43591x0_2 : Sum (page 43591) 0 64 4085 := join (a:=0) (n:=32) (m:=32) (z:=21170) (w:=(-17085)) p43591x0_1 p43591x1_2
private theorem p43591x2_3 : Sum (page 43591) 64 32 (-21710) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43591x3_4 : Sum (page 43591) 96 17 38413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43591x2_4 : Sum (page 43591) 64 49 16703 := join (a:=64) (n:=32) (m:=17) (z:=(-21710)) (w:=38413) p43591x2_3 p43591x3_4
private theorem p43591x0_4 : Sum (page 43591) 0 113 20788 := join (a:=0) (n:=64) (m:=49) (z:=4085) (w:=16703) p43591x0_2 p43591x2_4
private theorem r43591 : Mixed 43591 43592 := rect_one (certify (K:=198) (blocks:=113) (s:=3) (t:=20788) (by decide +kernel) s43591x0_2 p43591x0_4 (by decide +kernel))
private theorem g43591 : Mixed 43592 43597 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s43597x0_1 : Sum (candidate 43597) 1 192 (-565) := checked (by decide +kernel)
private theorem s43597x1_2 : Sum (candidate 43597) 193 6 564 := checked (by decide +kernel)
private theorem s43597x0_2 : Sum (candidate 43597) 1 198 (-1) := join (a:=1) (n:=192) (m:=6) (z:=(-565)) (w:=564) s43597x0_1 s43597x1_2
private theorem p43597x0_1 : Sum (page 43597) 0 32 21205 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43597x1_2 : Sum (page 43597) 32 32 (-17059) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43597x0_2 : Sum (page 43597) 0 64 4146 := join (a:=0) (n:=32) (m:=32) (z:=21205) (w:=(-17059)) p43597x0_1 p43597x1_2
private theorem p43597x2_3 : Sum (page 43597) 64 32 (-21718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43597x3_4 : Sum (page 43597) 96 17 38364 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43597x2_4 : Sum (page 43597) 64 49 16646 := join (a:=64) (n:=32) (m:=17) (z:=(-21718)) (w:=38364) p43597x2_3 p43597x3_4
private theorem p43597x0_4 : Sum (page 43597) 0 113 20792 := join (a:=0) (n:=64) (m:=49) (z:=4146) (w:=16646) p43597x0_2 p43597x2_4
private theorem r43597 : Mixed 43597 43598 := rect_one (certify (K:=198) (blocks:=113) (s:=(-1)) (t:=20792) (by decide +kernel) s43597x0_2 p43597x0_4 (by decide +kernel))
private theorem g43597 : Mixed 43598 43607 := from_sparse (skip_interval (n:=9) (w:=0x20d8100e021d8400602) (by decide +kernel))
private theorem s43607x0_1 : Sum (candidate 43607) 1 192 (-495) := checked (by decide +kernel)
private theorem s43607x1_2 : Sum (candidate 43607) 193 6 559 := checked (by decide +kernel)
private theorem s43607x0_2 : Sum (candidate 43607) 1 198 64 := join (a:=1) (n:=192) (m:=6) (z:=(-495)) (w:=559) s43607x0_1 s43607x1_2
private theorem p43607x0_1 : Sum (page 43607) 0 32 21025 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43607x1_2 : Sum (page 43607) 32 32 (-17007) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43607x0_2 : Sum (page 43607) 0 64 4018 := join (a:=0) (n:=32) (m:=32) (z:=21025) (w:=(-17007)) p43607x0_1 p43607x1_2
private theorem p43607x2_3 : Sum (page 43607) 64 32 (-21650) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43607x3_4 : Sum (page 43607) 96 17 38359 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43607x2_4 : Sum (page 43607) 64 49 16709 := join (a:=64) (n:=32) (m:=17) (z:=(-21650)) (w:=38359) p43607x2_3 p43607x3_4
private theorem p43607x0_4 : Sum (page 43607) 0 113 20727 := join (a:=0) (n:=64) (m:=49) (z:=4018) (w:=16709) p43607x0_2 p43607x2_4
private theorem r43607 : Mixed 43607 43608 := rect_one (certify (K:=198) (blocks:=113) (s:=64) (t:=20727) (by decide +kernel) s43607x0_2 p43607x0_4 (by decide +kernel))
private theorem g43607 : Mixed 43608 43609 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s43609x0_1 : Sum (candidate 43609) 1 192 (-531) := checked (by decide +kernel)
private theorem s43609x1_2 : Sum (candidate 43609) 193 6 558 := checked (by decide +kernel)
private theorem s43609x0_2 : Sum (candidate 43609) 1 198 27 := join (a:=1) (n:=192) (m:=6) (z:=(-531)) (w:=558) s43609x0_1 s43609x1_2
private theorem p43609x0_1 : Sum (page 43609) 0 32 21033 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43609x1_2 : Sum (page 43609) 32 32 (-17001) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43609x0_2 : Sum (page 43609) 0 64 4032 := join (a:=0) (n:=32) (m:=32) (z:=21033) (w:=(-17001)) p43609x0_1 p43609x1_2
private theorem p43609x2_3 : Sum (page 43609) 64 32 (-21631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43609x3_4 : Sum (page 43609) 96 17 38363 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43609x2_4 : Sum (page 43609) 64 49 16732 := join (a:=64) (n:=32) (m:=17) (z:=(-21631)) (w:=38363) p43609x2_3 p43609x3_4
private theorem p43609x0_4 : Sum (page 43609) 0 113 20764 := join (a:=0) (n:=64) (m:=49) (z:=4032) (w:=16732) p43609x0_2 p43609x2_4
private theorem r43609 : Mixed 43609 43610 := rect_one (certify (K:=198) (blocks:=113) (s:=27) (t:=20764) (by decide +kernel) s43609x0_2 p43609x0_4 (by decide +kernel))
private theorem g43609 : Mixed 43610 43613 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s43613x0_1 : Sum (candidate 43613) 1 192 (-508) := checked (by decide +kernel)
private theorem s43613x1_2 : Sum (candidate 43613) 193 6 555 := checked (by decide +kernel)
private theorem s43613x0_2 : Sum (candidate 43613) 1 198 47 := join (a:=1) (n:=192) (m:=6) (z:=(-508)) (w:=555) s43613x0_1 s43613x1_2
private theorem p43613x0_1 : Sum (page 43613) 0 32 21065 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43613x1_2 : Sum (page 43613) 32 32 (-17070) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43613x0_2 : Sum (page 43613) 0 64 3995 := join (a:=0) (n:=32) (m:=32) (z:=21065) (w:=(-17070)) p43613x0_1 p43613x1_2
private theorem p43613x2_3 : Sum (page 43613) 64 32 (-21629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43613x3_4 : Sum (page 43613) 96 17 38378 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43613x2_4 : Sum (page 43613) 64 49 16749 := join (a:=64) (n:=32) (m:=17) (z:=(-21629)) (w:=38378) p43613x2_3 p43613x3_4
private theorem p43613x0_4 : Sum (page 43613) 0 113 20744 := join (a:=0) (n:=64) (m:=49) (z:=3995) (w:=16749) p43613x0_2 p43613x2_4
private theorem r43613 : Mixed 43613 43614 := rect_one (certify (K:=198) (blocks:=113) (s:=47) (t:=20744) (by decide +kernel) s43613x0_2 p43613x0_4 (by decide +kernel))
private theorem g43613 : Mixed 43614 43627 := from_sparse (skip_interval (n:=13) (w:=0x23e82012025a8106a02018800a02) (by decide +kernel))
private theorem s43627x0_1 : Sum (candidate 43627) 1 192 (-518) := checked (by decide +kernel)
private theorem s43627x1_2 : Sum (candidate 43627) 193 6 564 := checked (by decide +kernel)
private theorem s43627x0_2 : Sum (candidate 43627) 1 198 46 := join (a:=1) (n:=192) (m:=6) (z:=(-518)) (w:=564) s43627x0_1 s43627x1_2
private theorem p43627x0_1 : Sum (page 43627) 0 32 21143 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43627x1_2 : Sum (page 43627) 32 32 (-17059) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43627x0_2 : Sum (page 43627) 0 64 4084 := join (a:=0) (n:=32) (m:=32) (z:=21143) (w:=(-17059)) p43627x0_1 p43627x1_2
private theorem p43627x2_3 : Sum (page 43627) 64 32 (-21685) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43627x3_4 : Sum (page 43627) 96 17 38346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43627x2_4 : Sum (page 43627) 64 49 16661 := join (a:=64) (n:=32) (m:=17) (z:=(-21685)) (w:=38346) p43627x2_3 p43627x3_4
private theorem p43627x0_4 : Sum (page 43627) 0 113 20745 := join (a:=0) (n:=64) (m:=49) (z:=4084) (w:=16661) p43627x0_2 p43627x2_4
private theorem r43627 : Mixed 43627 43628 := rect_one (certify (K:=198) (blocks:=113) (s:=46) (t:=20745) (by decide +kernel) s43627x0_2 p43627x0_4 (by decide +kernel))
private theorem g43627 : Mixed 43628 43633 := from_sparse (skip_interval (n:=5) (w:=0x10038080604) (by decide +kernel))
private theorem s43633x0_1 : Sum (candidate 43633) 1 192 (-573) := checked (by decide +kernel)
private theorem s43633x1_2 : Sum (candidate 43633) 193 6 573 := checked (by decide +kernel)
private theorem s43633x0_2 : Sum (candidate 43633) 1 198 0 := join (a:=1) (n:=192) (m:=6) (z:=(-573)) (w:=573) s43633x0_1 s43633x1_2
private theorem p43633x0_1 : Sum (page 43633) 0 32 21161 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43633x1_2 : Sum (page 43633) 32 32 (-17028) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43633x0_2 : Sum (page 43633) 0 64 4133 := join (a:=0) (n:=32) (m:=32) (z:=21161) (w:=(-17028)) p43633x0_1 p43633x1_2
private theorem p43633x2_3 : Sum (page 43633) 64 32 (-21672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43633x3_4 : Sum (page 43633) 96 17 38330 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43633x2_4 : Sum (page 43633) 64 49 16658 := join (a:=64) (n:=32) (m:=17) (z:=(-21672)) (w:=38330) p43633x2_3 p43633x3_4
private theorem p43633x0_4 : Sum (page 43633) 0 113 20791 := join (a:=0) (n:=64) (m:=49) (z:=4133) (w:=16658) p43633x0_2 p43633x2_4
private theorem r43633 : Mixed 43633 43634 := rect_one (certify (K:=198) (blocks:=113) (s:=0) (t:=20791) (by decide +kernel) s43633x0_2 p43633x0_4 (by decide +kernel))
private theorem g43633 : Mixed 43634 43649 := from_sparse (skip_interval (n:=15) (w:=0x2000602028102602048212e02058100602) (by decide +kernel))
private theorem s43649x0_1 : Sum (candidate 43649) 1 192 (-532) := checked (by decide +kernel)
private theorem s43649x1_2 : Sum (candidate 43649) 193 5 465 := checked (by decide +kernel)
private theorem s43649x0_2 : Sum (candidate 43649) 1 197 (-67) := join (a:=1) (n:=192) (m:=5) (z:=(-532)) (w:=465) s43649x0_1 s43649x1_2
private theorem p43649x0_1 : Sum (page 43649) 0 32 21073 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43649x1_2 : Sum (page 43649) 32 32 (-16958) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43649x0_2 : Sum (page 43649) 0 64 4115 := join (a:=0) (n:=32) (m:=32) (z:=21073) (w:=(-16958)) p43649x0_1 p43649x1_2
private theorem p43649x2_3 : Sum (page 43649) 64 32 (-21666) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43649x3_4 : Sum (page 43649) 96 17 38304 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43649x2_4 : Sum (page 43649) 64 49 16638 := join (a:=64) (n:=32) (m:=17) (z:=(-21666)) (w:=38304) p43649x2_3 p43649x3_4
private theorem p43649x0_4 : Sum (page 43649) 0 113 20753 := join (a:=0) (n:=64) (m:=49) (z:=4115) (w:=16638) p43649x0_2 p43649x2_4
private theorem r43649 : Mixed 43649 43650 := rect_one (certify (K:=197) (blocks:=113) (s:=(-67)) (t:=20753) (by decide +kernel) s43649x0_2 p43649x0_4 (by decide +kernel))
private theorem g43649 : Mixed 43650 43651 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s43651x0_1 : Sum (candidate 43651) 1 192 (-493) := checked (by decide +kernel)
private theorem s43651x1_2 : Sum (candidate 43651) 193 5 460 := checked (by decide +kernel)
private theorem s43651x0_2 : Sum (candidate 43651) 1 197 (-33) := join (a:=1) (n:=192) (m:=5) (z:=(-493)) (w:=460) s43651x0_1 s43651x1_2
private theorem p43651x0_1 : Sum (page 43651) 0 32 21052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43651x1_2 : Sum (page 43651) 32 32 (-16966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43651x0_2 : Sum (page 43651) 0 64 4086 := join (a:=0) (n:=32) (m:=32) (z:=21052) (w:=(-16966)) p43651x0_1 p43651x1_2
private theorem p43651x2_3 : Sum (page 43651) 64 32 (-21663) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43651x3_4 : Sum (page 43651) 96 17 38296 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43651x2_4 : Sum (page 43651) 64 49 16633 := join (a:=64) (n:=32) (m:=17) (z:=(-21663)) (w:=38296) p43651x2_3 p43651x3_4
private theorem p43651x0_4 : Sum (page 43651) 0 113 20719 := join (a:=0) (n:=64) (m:=49) (z:=4086) (w:=16633) p43651x0_2 p43651x2_4
private theorem r43651 : Mixed 43651 43652 := rect_one (certify (K:=197) (blocks:=113) (s:=(-33)) (t:=20719) (by decide +kernel) s43651x0_2 p43651x0_4 (by decide +kernel))
private theorem g43651 : Mixed 43652 43661 := from_sparse (skip_interval (n:=9) (w:=0x4288092a08028080604) (by decide +kernel))
private theorem s43661x0_1 : Sum (candidate 43661) 1 192 (-477) := checked (by decide +kernel)
private theorem s43661x1_2 : Sum (candidate 43661) 193 5 459 := checked (by decide +kernel)
private theorem s43661x0_2 : Sum (candidate 43661) 1 197 (-18) := join (a:=1) (n:=192) (m:=5) (z:=(-477)) (w:=459) s43661x0_1 s43661x1_2
private theorem p43661x0_1 : Sum (page 43661) 0 32 21080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43661x1_2 : Sum (page 43661) 32 32 (-16983) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43661x0_2 : Sum (page 43661) 0 64 4097 := join (a:=0) (n:=32) (m:=32) (z:=21080) (w:=(-16983)) p43661x0_1 p43661x1_2
private theorem p43661x2_3 : Sum (page 43661) 64 32 (-21669) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43661x3_4 : Sum (page 43661) 96 17 38276 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43661x2_4 : Sum (page 43661) 64 49 16607 := join (a:=64) (n:=32) (m:=17) (z:=(-21669)) (w:=38276) p43661x2_3 p43661x3_4
private theorem p43661x0_4 : Sum (page 43661) 0 113 20704 := join (a:=0) (n:=64) (m:=49) (z:=4097) (w:=16607) p43661x0_2 p43661x2_4
private theorem r43661 : Mixed 43661 43662 := rect_one (certify (K:=197) (blocks:=113) (s:=(-18)) (t:=20704) (by decide +kernel) s43661x0_2 p43661x0_4 (by decide +kernel))
private theorem g43661 : Mixed 43662 43669 := from_sparse (skip_interval (n:=7) (w:=0x101a02018405e02) (by decide +kernel))
private theorem s43669x0_1 : Sum (candidate 43669) 1 192 (-404) := checked (by decide +kernel)
private theorem s43669x1_2 : Sum (candidate 43669) 193 5 459 := checked (by decide +kernel)
private theorem s43669x0_2 : Sum (candidate 43669) 1 197 55 := join (a:=1) (n:=192) (m:=5) (z:=(-404)) (w:=459) s43669x0_1 s43669x1_2
private theorem p43669x0_1 : Sum (page 43669) 0 32 21080 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43669x1_2 : Sum (page 43669) 32 32 (-16966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43669x0_2 : Sum (page 43669) 0 64 4114 := join (a:=0) (n:=32) (m:=32) (z:=21080) (w:=(-16966)) p43669x0_1 p43669x1_2
private theorem p43669x2_3 : Sum (page 43669) 64 32 (-21723) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43669x3_4 : Sum (page 43669) 96 17 38240 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43669x2_4 : Sum (page 43669) 64 49 16517 := join (a:=64) (n:=32) (m:=17) (z:=(-21723)) (w:=38240) p43669x2_3 p43669x3_4
private theorem p43669x0_4 : Sum (page 43669) 0 113 20631 := join (a:=0) (n:=64) (m:=49) (z:=4114) (w:=16517) p43669x0_2 p43669x2_4
private theorem r43669 : Mixed 43669 43670 := rect_one (certify (K:=197) (blocks:=113) (s:=55) (t:=20631) (by decide +kernel) s43669x0_2 p43669x0_4 (by decide +kernel))
private theorem g43669 : Mixed 43670 43691 := from_sparse (skip_interval (n:=21) (w:=0x2018200e020281006023c8803e02048103202038200602) (by decide +kernel))
private theorem s43691x0_1 : Sum (candidate 43691) 1 192 (-382) := checked (by decide +kernel)
private theorem s43691x1_2 : Sum (candidate 43691) 193 5 460 := checked (by decide +kernel)
private theorem s43691x0_2 : Sum (candidate 43691) 1 197 78 := join (a:=1) (n:=192) (m:=5) (z:=(-382)) (w:=460) s43691x0_1 s43691x1_2
private theorem p43691x0_1 : Sum (page 43691) 0 32 21029 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43691x1_2 : Sum (page 43691) 32 32 (-16956) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43691x0_2 : Sum (page 43691) 0 64 4073 := join (a:=0) (n:=32) (m:=32) (z:=21029) (w:=(-16956)) p43691x0_1 p43691x1_2
private theorem p43691x2_3 : Sum (page 43691) 64 32 (-21667) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43691x3_4 : Sum (page 43691) 96 17 38202 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43691x2_4 : Sum (page 43691) 64 49 16535 := join (a:=64) (n:=32) (m:=17) (z:=(-21667)) (w:=38202) p43691x2_3 p43691x3_4
private theorem p43691x0_4 : Sum (page 43691) 0 113 20608 := join (a:=0) (n:=64) (m:=49) (z:=4073) (w:=16535) p43691x0_2 p43691x2_4
private theorem r43691 : Mixed 43691 43692 := rect_one (certify (K:=197) (blocks:=113) (s:=78) (t:=20608) (by decide +kernel) s43691x0_2 p43691x0_4 (by decide +kernel))
private theorem g43691 : Mixed 43692 43711 := from_sparse (skip_interval (n:=19) (w:=0x8da04018080a080580806042c8084a10048081a04) (by decide +kernel))
private theorem s43711x0_1 : Sum (candidate 43711) 1 192 (-342) := checked (by decide +kernel)
private theorem s43711x1_2 : Sum (candidate 43711) 193 5 458 := checked (by decide +kernel)
private theorem s43711x0_2 : Sum (candidate 43711) 1 197 116 := join (a:=1) (n:=192) (m:=5) (z:=(-342)) (w:=458) s43711x0_1 s43711x1_2
private theorem p43711x0_1 : Sum (page 43711) 0 32 21074 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43711x1_2 : Sum (page 43711) 32 32 (-17010) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43711x0_2 : Sum (page 43711) 0 64 4064 := join (a:=0) (n:=32) (m:=32) (z:=21074) (w:=(-17010)) p43711x0_1 p43711x1_2
private theorem p43711x2_3 : Sum (page 43711) 64 32 (-21681) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43711x3_4 : Sum (page 43711) 96 17 38187 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43711x2_4 : Sum (page 43711) 64 49 16506 := join (a:=64) (n:=32) (m:=17) (z:=(-21681)) (w:=38187) p43711x2_3 p43711x3_4
private theorem p43711x0_4 : Sum (page 43711) 0 113 20570 := join (a:=0) (n:=64) (m:=49) (z:=4064) (w:=16506) p43711x0_2 p43711x2_4
private theorem r43711 : Mixed 43711 43712 := rect_one (certify (K:=197) (blocks:=113) (s:=116) (t:=20570) (by decide +kernel) s43711x0_2 p43711x0_4 (by decide +kernel))
private theorem g43711 : Mixed 43712 43717 := from_sparse (skip_interval (n:=5) (w:=0x4028083640) (by decide +kernel))
private theorem s43717x0_1 : Sum (candidate 43717) 1 192 (-282) := checked (by decide +kernel)
private theorem s43717x1_2 : Sum (candidate 43717) 193 5 454 := checked (by decide +kernel)
private theorem s43717x0_2 : Sum (candidate 43717) 1 197 172 := join (a:=1) (n:=192) (m:=5) (z:=(-282)) (w:=454) s43717x0_1 s43717x1_2
private theorem p43717x0_1 : Sum (page 43717) 0 32 21022 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43717x1_2 : Sum (page 43717) 32 32 (-16978) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43717x0_2 : Sum (page 43717) 0 64 4044 := join (a:=0) (n:=32) (m:=32) (z:=21022) (w:=(-16978)) p43717x0_1 p43717x1_2
private theorem p43717x2_3 : Sum (page 43717) 64 32 (-21678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43717x3_4 : Sum (page 43717) 96 17 38148 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43717x2_4 : Sum (page 43717) 64 49 16470 := join (a:=64) (n:=32) (m:=17) (z:=(-21678)) (w:=38148) p43717x2_3 p43717x3_4
private theorem p43717x0_4 : Sum (page 43717) 0 113 20514 := join (a:=0) (n:=64) (m:=49) (z:=4044) (w:=16470) p43717x0_2 p43717x2_4
private theorem r43717 : Mixed 43717 43718 := rect_one (certify (K:=197) (blocks:=113) (s:=172) (t:=20514) (by decide +kernel) s43717x0_2 p43717x0_4 (by decide +kernel))
private theorem g43717 : Mixed 43718 43721 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s43721x0_1 : Sum (candidate 43721) 1 192 (-330) := checked (by decide +kernel)
private theorem s43721x1_2 : Sum (candidate 43721) 193 5 450 := checked (by decide +kernel)
private theorem s43721x0_2 : Sum (candidate 43721) 1 197 120 := join (a:=1) (n:=192) (m:=5) (z:=(-330)) (w:=450) s43721x0_1 s43721x1_2
private theorem p43721x0_1 : Sum (page 43721) 0 32 21053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43721x1_2 : Sum (page 43721) 32 32 (-16982) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43721x0_2 : Sum (page 43721) 0 64 4071 := join (a:=0) (n:=32) (m:=32) (z:=21053) (w:=(-16982)) p43721x0_1 p43721x1_2
private theorem p43721x2_3 : Sum (page 43721) 64 32 (-21671) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43721x3_4 : Sum (page 43721) 96 17 38166 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43721x2_4 : Sum (page 43721) 64 49 16495 := join (a:=64) (n:=32) (m:=17) (z:=(-21671)) (w:=38166) p43721x2_3 p43721x3_4
private theorem p43721x0_4 : Sum (page 43721) 0 113 20566 := join (a:=0) (n:=64) (m:=49) (z:=4071) (w:=16495) p43721x0_2 p43721x2_4
private theorem r43721 : Mixed 43721 43722 := rect_one (certify (K:=197) (blocks:=113) (s:=120) (t:=20566) (by decide +kernel) s43721x0_2 p43721x0_4 (by decide +kernel))
private theorem g43721 : Mixed 43722 43753 := from_sparse (skip_interval (n:=31) (w:=0x208602048101602028800602088117e02018200a02328101202038409202018102e02) (by decide +kernel))
private theorem s43753x0_1 : Sum (candidate 43753) 1 192 (-440) := checked (by decide +kernel)
private theorem s43753x1_2 : Sum (candidate 43753) 193 5 435 := checked (by decide +kernel)
private theorem s43753x0_2 : Sum (candidate 43753) 1 197 (-5) := join (a:=1) (n:=192) (m:=5) (z:=(-440)) (w:=435) s43753x0_1 s43753x1_2
private theorem p43753x0_1 : Sum (page 43753) 0 32 21007 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43753x1_2 : Sum (page 43753) 32 32 (-16893) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43753x0_2 : Sum (page 43753) 0 64 4114 := join (a:=0) (n:=32) (m:=32) (z:=21007) (w:=(-16893)) p43753x0_1 p43753x1_2
private theorem p43753x2_3 : Sum (page 43753) 64 32 (-21609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43753x3_4 : Sum (page 43753) 96 17 38186 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43753x2_4 : Sum (page 43753) 64 49 16577 := join (a:=64) (n:=32) (m:=17) (z:=(-21609)) (w:=38186) p43753x2_3 p43753x3_4
private theorem p43753x0_4 : Sum (page 43753) 0 113 20691 := join (a:=0) (n:=64) (m:=49) (z:=4114) (w:=16577) p43753x0_2 p43753x2_4
private theorem r43753 : Mixed 43753 43754 := rect_one (certify (K:=197) (blocks:=113) (s:=(-5)) (t:=20691) (by decide +kernel) s43753x0_2 p43753x0_4 (by decide +kernel))
private theorem g43753 : Mixed 43754 43759 := from_sparse (skip_interval (n:=5) (w:=0x2188100602) (by decide +kernel))
private theorem s43759x0_1 : Sum (candidate 43759) 1 192 (-438) := checked (by decide +kernel)
private theorem s43759x1_2 : Sum (candidate 43759) 193 5 427 := checked (by decide +kernel)
private theorem s43759x0_2 : Sum (candidate 43759) 1 197 (-11) := join (a:=1) (n:=192) (m:=5) (z:=(-438)) (w:=427) s43759x0_1 s43759x1_2
private theorem p43759x0_1 : Sum (page 43759) 0 32 21072 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43759x1_2 : Sum (page 43759) 32 32 (-16923) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43759x0_2 : Sum (page 43759) 0 64 4149 := join (a:=0) (n:=32) (m:=32) (z:=21072) (w:=(-16923)) p43759x0_1 p43759x1_2
private theorem p43759x2_3 : Sum (page 43759) 64 32 (-21634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43759x3_4 : Sum (page 43759) 96 17 38182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43759x2_4 : Sum (page 43759) 64 49 16548 := join (a:=64) (n:=32) (m:=17) (z:=(-21634)) (w:=38182) p43759x2_3 p43759x3_4
private theorem p43759x0_4 : Sum (page 43759) 0 113 20697 := join (a:=0) (n:=64) (m:=49) (z:=4149) (w:=16548) p43759x0_2 p43759x2_4
private theorem r43759 : Mixed 43759 43760 := rect_one (certify (K:=197) (blocks:=113) (s:=(-11)) (t:=20697) (by decide +kernel) s43759x0_2 p43759x0_4 (by decide +kernel))
private theorem g43759 : Mixed 43760 43777 := from_sparse (skip_interval (n:=17) (w:=0xab0c80806040380816080d8080a04358080610) (by decide +kernel))
private theorem s43777x0_1 : Sum (candidate 43777) 1 192 (-467) := checked (by decide +kernel)
private theorem s43777x1_2 : Sum (candidate 43777) 193 5 432 := checked (by decide +kernel)
private theorem s43777x0_2 : Sum (candidate 43777) 1 197 (-35) := join (a:=1) (n:=192) (m:=5) (z:=(-467)) (w:=432) s43777x0_1 s43777x1_2
private theorem p43777x0_1 : Sum (page 43777) 0 32 21009 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43777x1_2 : Sum (page 43777) 32 32 (-16941) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43777x0_2 : Sum (page 43777) 0 64 4068 := join (a:=0) (n:=32) (m:=32) (z:=21009) (w:=(-16941)) p43777x0_1 p43777x1_2
private theorem p43777x2_3 : Sum (page 43777) 64 32 (-21577) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43777x3_4 : Sum (page 43777) 96 17 38230 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43777x2_4 : Sum (page 43777) 64 49 16653 := join (a:=64) (n:=32) (m:=17) (z:=(-21577)) (w:=38230) p43777x2_3 p43777x3_4
private theorem p43777x0_4 : Sum (page 43777) 0 113 20721 := join (a:=0) (n:=64) (m:=49) (z:=4068) (w:=16653) p43777x0_2 p43777x2_4
private theorem r43777 : Mixed 43777 43778 := rect_one (certify (K:=197) (blocks:=113) (s:=(-35)) (t:=20721) (by decide +kernel) s43777x0_2 p43777x0_4 (by decide +kernel))
private theorem g43777 : Mixed 43778 43781 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s43781x0_1 : Sum (candidate 43781) 1 192 (-494) := checked (by decide +kernel)
private theorem s43781x1_2 : Sum (candidate 43781) 193 5 421 := checked (by decide +kernel)
private theorem s43781x0_2 : Sum (candidate 43781) 1 197 (-73) := join (a:=1) (n:=192) (m:=5) (z:=(-494)) (w:=421) s43781x0_1 s43781x1_2
private theorem p43781x0_1 : Sum (page 43781) 0 32 20981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43781x1_2 : Sum (page 43781) 32 32 (-16926) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43781x0_2 : Sum (page 43781) 0 64 4055 := join (a:=0) (n:=32) (m:=32) (z:=20981) (w:=(-16926)) p43781x0_1 p43781x1_2
private theorem p43781x2_3 : Sum (page 43781) 64 32 (-21535) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43781x3_4 : Sum (page 43781) 96 17 38239 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43781x2_4 : Sum (page 43781) 64 49 16704 := join (a:=64) (n:=32) (m:=17) (z:=(-21535)) (w:=38239) p43781x2_3 p43781x3_4
private theorem p43781x0_4 : Sum (page 43781) 0 113 20759 := join (a:=0) (n:=64) (m:=49) (z:=4055) (w:=16704) p43781x0_2 p43781x2_4
private theorem r43781 : Mixed 43781 43782 := rect_one (certify (K:=197) (blocks:=113) (s:=(-73)) (t:=20759) (by decide +kernel) s43781x0_2 p43781x0_4 (by decide +kernel))
private theorem g43781 : Mixed 43782 43783 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s43783x0_1 : Sum (candidate 43783) 1 192 (-442) := checked (by decide +kernel)
private theorem s43783x1_2 : Sum (candidate 43783) 193 5 425 := checked (by decide +kernel)
private theorem s43783x0_2 : Sum (candidate 43783) 1 197 (-17) := join (a:=1) (n:=192) (m:=5) (z:=(-442)) (w:=425) s43783x0_1 s43783x1_2
private theorem p43783x0_1 : Sum (page 43783) 0 32 20962 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43783x1_2 : Sum (page 43783) 32 32 (-16935) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43783x0_2 : Sum (page 43783) 0 64 4027 := join (a:=0) (n:=32) (m:=32) (z:=20962) (w:=(-16935)) p43783x0_1 p43783x1_2
private theorem p43783x2_3 : Sum (page 43783) 64 32 (-21548) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43783x3_4 : Sum (page 43783) 96 17 38224 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43783x2_4 : Sum (page 43783) 64 49 16676 := join (a:=64) (n:=32) (m:=17) (z:=(-21548)) (w:=38224) p43783x2_3 p43783x3_4
private theorem p43783x0_4 : Sum (page 43783) 0 113 20703 := join (a:=0) (n:=64) (m:=49) (z:=4027) (w:=16676) p43783x0_2 p43783x2_4
private theorem r43783 : Mixed 43783 43784 := rect_one (certify (K:=197) (blocks:=113) (s:=(-17)) (t:=20703) (by decide +kernel) s43783x0_2 p43783x0_4 (by decide +kernel))
private theorem g43783 : Mixed 43784 43787 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s43787x0_1 : Sum (candidate 43787) 1 192 (-424) := checked (by decide +kernel)
private theorem s43787x1_2 : Sum (candidate 43787) 193 7 598 := checked (by decide +kernel)
private theorem s43787x0_2 : Sum (candidate 43787) 1 199 174 := join (a:=1) (n:=192) (m:=7) (z:=(-424)) (w:=598) s43787x0_1 s43787x1_2
private theorem p43787x0_1 : Sum (page 43787) 0 32 20943 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43787x1_2 : Sum (page 43787) 32 32 (-16899) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43787x0_2 : Sum (page 43787) 0 64 4044 := join (a:=0) (n:=32) (m:=32) (z:=20943) (w:=(-16899)) p43787x0_1 p43787x1_2
private theorem p43787x2_3 : Sum (page 43787) 64 32 (-21565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43787x3_4 : Sum (page 43787) 96 16 35457 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43787x2_4 : Sum (page 43787) 64 48 13892 := join (a:=64) (n:=32) (m:=16) (z:=(-21565)) (w:=35457) p43787x2_3 p43787x3_4
private theorem p43787x0_4 : Sum (page 43787) 0 112 17936 := join (a:=0) (n:=64) (m:=48) (z:=4044) (w:=13892) p43787x0_2 p43787x2_4
private theorem r43787 : Mixed 43787 43788 := rect_one (certify (K:=199) (blocks:=112) (s:=174) (t:=17936) (by decide +kernel) s43787x0_2 p43787x0_4 (by decide +kernel))
private theorem g43787 : Mixed 43788 43789 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s43789x0_1 : Sum (candidate 43789) 1 192 (-431) := checked (by decide +kernel)
private theorem s43789x1_2 : Sum (candidate 43789) 193 7 597 := checked (by decide +kernel)
private theorem s43789x0_2 : Sum (candidate 43789) 1 199 166 := join (a:=1) (n:=192) (m:=7) (z:=(-431)) (w:=597) s43789x0_1 s43789x1_2
private theorem p43789x0_1 : Sum (page 43789) 0 32 20940 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43789x1_2 : Sum (page 43789) 32 32 (-16893) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43789x0_2 : Sum (page 43789) 0 64 4047 := join (a:=0) (n:=32) (m:=32) (z:=20940) (w:=(-16893)) p43789x0_1 p43789x1_2
private theorem p43789x2_3 : Sum (page 43789) 64 32 (-21570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43789x3_4 : Sum (page 43789) 96 16 35467 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43789x2_4 : Sum (page 43789) 64 48 13897 := join (a:=64) (n:=32) (m:=16) (z:=(-21570)) (w:=35467) p43789x2_3 p43789x3_4
private theorem p43789x0_4 : Sum (page 43789) 0 112 17944 := join (a:=0) (n:=64) (m:=48) (z:=4047) (w:=13897) p43789x0_2 p43789x2_4
private theorem r43789 : Mixed 43789 43790 := rect_one (certify (K:=199) (blocks:=112) (s:=166) (t:=17944) (by decide +kernel) s43789x0_2 p43789x0_4 (by decide +kernel))
private theorem g43789 : Mixed 43790 43793 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s43793x0_1 : Sum (candidate 43793) 1 192 (-382) := checked (by decide +kernel)
private theorem s43793x1_2 : Sum (candidate 43793) 193 7 605 := checked (by decide +kernel)
private theorem s43793x0_2 : Sum (candidate 43793) 1 199 223 := join (a:=1) (n:=192) (m:=7) (z:=(-382)) (w:=605) s43793x0_1 s43793x1_2
private theorem p43793x0_1 : Sum (page 43793) 0 32 20968 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43793x1_2 : Sum (page 43793) 32 32 (-16923) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43793x0_2 : Sum (page 43793) 0 64 4045 := join (a:=0) (n:=32) (m:=32) (z:=20968) (w:=(-16923)) p43793x0_1 p43793x1_2
private theorem p43793x2_3 : Sum (page 43793) 64 32 (-21622) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43793x3_4 : Sum (page 43793) 96 16 35464 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43793x2_4 : Sum (page 43793) 64 48 13842 := join (a:=64) (n:=32) (m:=16) (z:=(-21622)) (w:=35464) p43793x2_3 p43793x3_4
private theorem p43793x0_4 : Sum (page 43793) 0 112 17887 := join (a:=0) (n:=64) (m:=48) (z:=4045) (w:=13842) p43793x0_2 p43793x2_4
private theorem r43793 : Mixed 43793 43794 := rect_one (certify (K:=199) (blocks:=112) (s:=223) (t:=17887) (by decide +kernel) s43793x0_2 p43793x0_4 (by decide +kernel))
private theorem g43793 : Mixed 43794 43801 := from_sparse (skip_interval (n:=7) (w:=0x200e02018100a02) (by decide +kernel))
private theorem s43801x0_1 : Sum (candidate 43801) 1 192 (-392) := checked (by decide +kernel)
private theorem s43801x1_2 : Sum (candidate 43801) 193 7 607 := checked (by decide +kernel)
private theorem s43801x0_2 : Sum (candidate 43801) 1 199 215 := join (a:=1) (n:=192) (m:=7) (z:=(-392)) (w:=607) s43801x0_1 s43801x1_2
private theorem p43801x0_1 : Sum (page 43801) 0 32 20992 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43801x1_2 : Sum (page 43801) 32 32 (-16915) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43801x0_2 : Sum (page 43801) 0 64 4077 := join (a:=0) (n:=32) (m:=32) (z:=20992) (w:=(-16915)) p43801x0_1 p43801x1_2
private theorem p43801x2_3 : Sum (page 43801) 64 32 (-21623) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43801x3_4 : Sum (page 43801) 96 16 35441 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43801x2_4 : Sum (page 43801) 64 48 13818 := join (a:=64) (n:=32) (m:=16) (z:=(-21623)) (w:=35441) p43801x2_3 p43801x3_4
private theorem p43801x0_4 : Sum (page 43801) 0 112 17895 := join (a:=0) (n:=64) (m:=48) (z:=4077) (w:=13818) p43801x0_2 p43801x2_4
private theorem r43801 : Mixed 43801 43802 := rect_one (certify (K:=199) (blocks:=112) (s:=215) (t:=17895) (by decide +kernel) s43801x0_2 p43801x0_4 (by decide +kernel))
private theorem g43801 : Mixed 43802 43853 := from_sparse (skip_interval (n:=51) (w:=0x1006020682146020181022020390012021d8100a02018206a021481006020c8401a02288103a02158200602038118202018808e02028101202) (by decide +kernel))
private theorem s43853x0_1 : Sum (candidate 43853) 1 192 (-311) := checked (by decide +kernel)
private theorem s43853x1_2 : Sum (candidate 43853) 193 6 559 := checked (by decide +kernel)
private theorem s43853x0_2 : Sum (candidate 43853) 1 198 248 := join (a:=1) (n:=192) (m:=6) (z:=(-311)) (w:=559) s43853x0_1 s43853x1_2
private theorem p43853x0_1 : Sum (page 43853) 0 32 20966 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43853x1_2 : Sum (page 43853) 32 32 (-16985) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43853x0_2 : Sum (page 43853) 0 64 3981 := join (a:=0) (n:=32) (m:=32) (z:=20966) (w:=(-16985)) p43853x0_1 p43853x1_2
private theorem p43853x2_3 : Sum (page 43853) 64 32 (-21575) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43853x3_4 : Sum (page 43853) 96 16 35365 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43853x2_4 : Sum (page 43853) 64 48 13790 := join (a:=64) (n:=32) (m:=16) (z:=(-21575)) (w:=35365) p43853x2_3 p43853x3_4
private theorem p43853x0_4 : Sum (page 43853) 0 112 17771 := join (a:=0) (n:=64) (m:=48) (z:=3981) (w:=13790) p43853x0_2 p43853x2_4
private theorem r43853 : Mixed 43853 43854 := rect_one (certify (K:=198) (blocks:=112) (s:=248) (t:=17771) (by decide +kernel) s43853x0_2 p43853x0_4 (by decide +kernel))
private theorem g43853 : Mixed 43854 43867 := from_sparse (skip_interval (n:=13) (w:=0x20282006020b8107a02048400a02) (by decide +kernel))
private theorem s43867x0_1 : Sum (candidate 43867) 1 192 (-365) := checked (by decide +kernel)
private theorem s43867x1_2 : Sum (candidate 43867) 193 6 569 := checked (by decide +kernel)
private theorem s43867x0_2 : Sum (candidate 43867) 1 198 204 := join (a:=1) (n:=192) (m:=6) (z:=(-365)) (w:=569) s43867x0_1 s43867x1_2
private theorem p43867x0_1 : Sum (page 43867) 0 32 21005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43867x1_2 : Sum (page 43867) 32 32 (-16905) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43867x0_2 : Sum (page 43867) 0 64 4100 := join (a:=0) (n:=32) (m:=32) (z:=21005) (w:=(-16905)) p43867x0_1 p43867x1_2
private theorem p43867x2_3 : Sum (page 43867) 64 32 (-21617) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43867x3_4 : Sum (page 43867) 96 16 35332 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43867x2_4 : Sum (page 43867) 64 48 13715 := join (a:=64) (n:=32) (m:=16) (z:=(-21617)) (w:=35332) p43867x2_3 p43867x3_4
private theorem p43867x0_4 : Sum (page 43867) 0 112 17815 := join (a:=0) (n:=64) (m:=48) (z:=4100) (w:=13715) p43867x0_2 p43867x2_4
private theorem r43867 : Mixed 43867 43868 := rect_one (certify (K:=198) (blocks:=112) (s:=204) (t:=17815) (by decide +kernel) s43867x0_2 p43867x0_4 (by decide +kernel))
private theorem g43867 : Mixed 43868 43889 := from_sparse (skip_interval (n:=21) (w:=0x10018080a040380806080580822040d8089220098080604) (by decide +kernel))
private theorem s43889x0_1 : Sum (candidate 43889) 1 192 (-358) := checked (by decide +kernel)
private theorem s43889x1_2 : Sum (candidate 43889) 193 6 547 := checked (by decide +kernel)
private theorem s43889x0_2 : Sum (candidate 43889) 1 198 189 := join (a:=1) (n:=192) (m:=6) (z:=(-358)) (w:=547) s43889x0_1 s43889x1_2
private theorem p43889x0_1 : Sum (page 43889) 0 32 20994 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43889x1_2 : Sum (page 43889) 32 32 (-16881) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43889x0_2 : Sum (page 43889) 0 64 4113 := join (a:=0) (n:=32) (m:=32) (z:=20994) (w:=(-16881)) p43889x0_1 p43889x1_2
private theorem p43889x2_3 : Sum (page 43889) 64 32 (-21561) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43889x3_4 : Sum (page 43889) 96 16 35278 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43889x2_4 : Sum (page 43889) 64 48 13717 := join (a:=64) (n:=32) (m:=16) (z:=(-21561)) (w:=35278) p43889x2_3 p43889x3_4
private theorem p43889x0_4 : Sum (page 43889) 0 112 17830 := join (a:=0) (n:=64) (m:=48) (z:=4113) (w:=13717) p43889x0_2 p43889x2_4
private theorem r43889 : Mixed 43889 43890 := rect_one (certify (K:=198) (blocks:=112) (s:=189) (t:=17830) (by decide +kernel) s43889x0_2 p43889x0_4 (by decide +kernel))
private theorem g43889 : Mixed 43890 43891 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s43891x0_1 : Sum (candidate 43891) 1 192 (-369) := checked (by decide +kernel)
private theorem s43891x1_2 : Sum (candidate 43891) 193 6 549 := checked (by decide +kernel)
private theorem s43891x0_2 : Sum (candidate 43891) 1 198 180 := join (a:=1) (n:=192) (m:=6) (z:=(-369)) (w:=549) s43891x0_1 s43891x1_2
private theorem p43891x0_1 : Sum (page 43891) 0 32 20966 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43891x1_2 : Sum (page 43891) 32 32 (-16862) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43891x0_2 : Sum (page 43891) 0 64 4104 := join (a:=0) (n:=32) (m:=32) (z:=20966) (w:=(-16862)) p43891x0_1 p43891x1_2
private theorem p43891x2_3 : Sum (page 43891) 64 32 (-21538) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43891x3_4 : Sum (page 43891) 96 16 35273 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43891x2_4 : Sum (page 43891) 64 48 13735 := join (a:=64) (n:=32) (m:=16) (z:=(-21538)) (w:=35273) p43891x2_3 p43891x3_4
private theorem p43891x0_4 : Sum (page 43891) 0 112 17839 := join (a:=0) (n:=64) (m:=48) (z:=4104) (w:=13735) p43891x0_2 p43891x2_4
private theorem r43891 : Mixed 43891 43892 := rect_one (certify (K:=198) (blocks:=112) (s:=180) (t:=17839) (by decide +kernel) s43891x0_2 p43891x0_4 (by decide +kernel))
private theorem g43891 : Mixed 43892 43913 := from_sparse (skip_interval (n:=21) (w:=0x8048082604298080680158081604018080e08028081204) (by decide +kernel))
private theorem s43913x0_1 : Sum (candidate 43913) 1 192 (-372) := checked (by decide +kernel)
private theorem s43913x1_2 : Sum (candidate 43913) 193 6 548 := checked (by decide +kernel)
private theorem s43913x0_2 : Sum (candidate 43913) 1 198 176 := join (a:=1) (n:=192) (m:=6) (z:=(-372)) (w:=548) s43913x0_1 s43913x1_2
private theorem p43913x0_1 : Sum (page 43913) 0 32 20958 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43913x1_2 : Sum (page 43913) 32 32 (-16863) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43913x0_2 : Sum (page 43913) 0 64 4095 := join (a:=0) (n:=32) (m:=32) (z:=20958) (w:=(-16863)) p43913x0_1 p43913x1_2
private theorem p43913x2_3 : Sum (page 43913) 64 32 (-21515) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43913x3_4 : Sum (page 43913) 96 16 35263 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43913x2_4 : Sum (page 43913) 64 48 13748 := join (a:=64) (n:=32) (m:=16) (z:=(-21515)) (w:=35263) p43913x2_3 p43913x3_4
private theorem p43913x0_4 : Sum (page 43913) 0 112 17843 := join (a:=0) (n:=64) (m:=48) (z:=4095) (w:=13748) p43913x0_2 p43913x2_4
private theorem r43913 : Mixed 43913 43914 := rect_one (certify (K:=198) (blocks:=112) (s:=176) (t:=17843) (by decide +kernel) s43913x0_2 p43913x0_4 (by decide +kernel))
private theorem g43913 : Mixed 43914 43933 := from_sparse (skip_interval (n:=19) (w:=0x118a020d8201a020c8100602538404a02018100a02) (by decide +kernel))
private theorem s43933x0_1 : Sum (candidate 43933) 1 192 (-269) := checked (by decide +kernel)
private theorem s43933x1_2 : Sum (candidate 43933) 193 6 541 := checked (by decide +kernel)
private theorem s43933x0_2 : Sum (candidate 43933) 1 198 272 := join (a:=1) (n:=192) (m:=6) (z:=(-269)) (w:=541) s43933x0_1 s43933x1_2
private theorem p43933x0_1 : Sum (page 43933) 0 32 21027 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43933x1_2 : Sum (page 43933) 32 32 (-16978) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43933x0_2 : Sum (page 43933) 0 64 4049 := join (a:=0) (n:=32) (m:=32) (z:=21027) (w:=(-16978)) p43933x0_1 p43933x1_2
private theorem p43933x2_3 : Sum (page 43933) 64 32 (-21515) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43933x3_4 : Sum (page 43933) 96 16 35213 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43933x2_4 : Sum (page 43933) 64 48 13698 := join (a:=64) (n:=32) (m:=16) (z:=(-21515)) (w:=35213) p43933x2_3 p43933x3_4
private theorem p43933x0_4 : Sum (page 43933) 0 112 17747 := join (a:=0) (n:=64) (m:=48) (z:=4049) (w:=13698) p43933x0_2 p43933x2_4
private theorem r43933 : Mixed 43933 43934 := rect_one (certify (K:=198) (blocks:=112) (s:=272) (t:=17747) (by decide +kernel) s43933x0_2 p43933x0_4 (by decide +kernel))
private theorem g43933 : Mixed 43934 43943 := from_sparse (skip_interval (n:=9) (w:=0x2018100e021a8800602) (by decide +kernel))
private theorem s43943x0_1 : Sum (candidate 43943) 1 192 (-272) := checked (by decide +kernel)
private theorem s43943x1_2 : Sum (candidate 43943) 193 6 534 := checked (by decide +kernel)
private theorem s43943x0_2 : Sum (candidate 43943) 1 198 262 := join (a:=1) (n:=192) (m:=6) (z:=(-272)) (w:=534) s43943x0_1 s43943x1_2
private theorem p43943x0_1 : Sum (page 43943) 0 32 20932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43943x1_2 : Sum (page 43943) 32 32 (-16884) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43943x0_2 : Sum (page 43943) 0 64 4048 := join (a:=0) (n:=32) (m:=32) (z:=20932) (w:=(-16884)) p43943x0_1 p43943x1_2
private theorem p43943x2_3 : Sum (page 43943) 64 32 (-21522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43943x3_4 : Sum (page 43943) 96 16 35231 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43943x2_4 : Sum (page 43943) 64 48 13709 := join (a:=64) (n:=32) (m:=16) (z:=(-21522)) (w:=35231) p43943x2_3 p43943x3_4
private theorem p43943x0_4 : Sum (page 43943) 0 112 17757 := join (a:=0) (n:=64) (m:=48) (z:=4048) (w:=13709) p43943x0_2 p43943x2_4
private theorem r43943 : Mixed 43943 43944 := rect_one (certify (K:=198) (blocks:=112) (s:=262) (t:=17757) (by decide +kernel) s43943x0_2 p43943x0_4 (by decide +kernel))
private theorem g43943 : Mixed 43944 43951 := from_sparse (skip_interval (n:=7) (w:=0x88e04048080a08) (by decide +kernel))
private theorem s43951x0_1 : Sum (candidate 43951) 1 192 (-259) := checked (by decide +kernel)
private theorem s43951x1_2 : Sum (candidate 43951) 193 6 523 := checked (by decide +kernel)
private theorem s43951x0_2 : Sum (candidate 43951) 1 198 264 := join (a:=1) (n:=192) (m:=6) (z:=(-259)) (w:=523) s43951x0_1 s43951x1_2
private theorem p43951x0_1 : Sum (page 43951) 0 32 20944 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43951x1_2 : Sum (page 43951) 32 32 (-16865) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43951x0_2 : Sum (page 43951) 0 64 4079 := join (a:=0) (n:=32) (m:=32) (z:=20944) (w:=(-16865)) p43951x0_1 p43951x1_2
private theorem p43951x2_3 : Sum (page 43951) 64 32 (-21565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43951x3_4 : Sum (page 43951) 96 16 35241 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43951x2_4 : Sum (page 43951) 64 48 13676 := join (a:=64) (n:=32) (m:=16) (z:=(-21565)) (w:=35241) p43951x2_3 p43951x3_4
private theorem p43951x0_4 : Sum (page 43951) 0 112 17755 := join (a:=0) (n:=64) (m:=48) (z:=4079) (w:=13676) p43951x0_2 p43951x2_4
private theorem r43951 : Mixed 43951 43952 := rect_one (certify (K:=198) (blocks:=112) (s:=264) (t:=17755) (by decide +kernel) s43951x0_2 p43951x0_4 (by decide +kernel))
private theorem g43951 : Mixed 43952 43961 := from_sparse (skip_interval (n:=9) (w:=0x801808e204028080610) (by decide +kernel))
private theorem s43961x0_1 : Sum (candidate 43961) 1 192 (-294) := checked (by decide +kernel)
private theorem s43961x1_2 : Sum (candidate 43961) 193 6 522 := checked (by decide +kernel)
private theorem s43961x0_2 : Sum (candidate 43961) 1 198 228 := join (a:=1) (n:=192) (m:=6) (z:=(-294)) (w:=522) s43961x0_1 s43961x1_2
private theorem p43961x0_1 : Sum (page 43961) 0 32 20943 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43961x1_2 : Sum (page 43961) 32 32 (-16847) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43961x0_2 : Sum (page 43961) 0 64 4096 := join (a:=0) (n:=32) (m:=32) (z:=20943) (w:=(-16847)) p43961x0_1 p43961x1_2
private theorem p43961x2_3 : Sum (page 43961) 64 32 (-21574) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43961x3_4 : Sum (page 43961) 96 16 35269 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43961x2_4 : Sum (page 43961) 64 48 13695 := join (a:=64) (n:=32) (m:=16) (z:=(-21574)) (w:=35269) p43961x2_3 p43961x3_4
private theorem p43961x0_4 : Sum (page 43961) 0 112 17791 := join (a:=0) (n:=64) (m:=48) (z:=4096) (w:=13695) p43961x0_2 p43961x2_4
private theorem r43961 : Mixed 43961 43962 := rect_one (certify (K:=198) (blocks:=112) (s:=228) (t:=17791) (by decide +kernel) s43961x0_2 p43961x0_4 (by decide +kernel))
private theorem g43961 : Mixed 43962 43963 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s43963x0_1 : Sum (candidate 43963) 1 192 (-314) := checked (by decide +kernel)
private theorem s43963x1_2 : Sum (candidate 43963) 193 6 524 := checked (by decide +kernel)
private theorem s43963x0_2 : Sum (candidate 43963) 1 198 210 := join (a:=1) (n:=192) (m:=6) (z:=(-314)) (w:=524) s43963x0_1 s43963x1_2
private theorem p43963x0_1 : Sum (page 43963) 0 32 20946 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43963x1_2 : Sum (page 43963) 32 32 (-16827) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43963x0_2 : Sum (page 43963) 0 64 4119 := join (a:=0) (n:=32) (m:=32) (z:=20946) (w:=(-16827)) p43963x0_1 p43963x1_2
private theorem p43963x2_3 : Sum (page 43963) 64 32 (-21572) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43963x3_4 : Sum (page 43963) 96 16 35262 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p43963x2_4 : Sum (page 43963) 64 48 13690 := join (a:=64) (n:=32) (m:=16) (z:=(-21572)) (w:=35262) p43963x2_3 p43963x3_4
private theorem p43963x0_4 : Sum (page 43963) 0 112 17809 := join (a:=0) (n:=64) (m:=48) (z:=4119) (w:=13690) p43963x0_2 p43963x2_4
private theorem r43963 : Mixed 43963 43964 := rect_one (certify (K:=198) (blocks:=112) (s:=210) (t:=17809) (by decide +kernel) s43963x0_2 p43963x0_4 (by decide +kernel))
private theorem g43963 : Mixed 43964 43969 := from_sparse (skip_interval (n:=5) (w:=0x40038081204) (by decide +kernel))
private theorem h0_1 : Mixed 43411 43412 := r43411
private theorem h1_2 : Mixed 43412 43427 := g43411
private theorem h2_3 : Mixed 43427 43428 := r43427
private theorem h1_3 : Mixed 43412 43428 := mixed_join (b:=43427) h1_2 h2_3
private theorem h0_3 : Mixed 43411 43428 := mixed_join (b:=43412) h0_1 h1_3
private theorem h3_4 : Mixed 43428 43441 := g43427
private theorem h4_5 : Mixed 43441 43442 := r43441
private theorem h5_6 : Mixed 43442 43451 := g43441
private theorem h4_6 : Mixed 43441 43451 := mixed_join (b:=43442) h4_5 h5_6
private theorem h3_6 : Mixed 43428 43451 := mixed_join (b:=43441) h3_4 h4_6
private theorem h0_6 : Mixed 43411 43451 := mixed_join (b:=43428) h0_3 h3_6
private theorem h6_7 : Mixed 43451 43452 := r43451
private theorem h7_8 : Mixed 43452 43457 := g43451
private theorem h8_9 : Mixed 43457 43458 := r43457
private theorem h7_9 : Mixed 43452 43458 := mixed_join (b:=43457) h7_8 h8_9
private theorem h6_9 : Mixed 43451 43458 := mixed_join (b:=43452) h6_7 h7_9
private theorem h9_10 : Mixed 43458 43481 := g43457
private theorem h10_11 : Mixed 43481 43482 := r43481
private theorem h11_12 : Mixed 43482 43487 := g43481
private theorem h10_12 : Mixed 43481 43487 := mixed_join (b:=43482) h10_11 h11_12
private theorem h9_12 : Mixed 43458 43487 := mixed_join (b:=43481) h9_10 h10_12
private theorem h6_12 : Mixed 43451 43487 := mixed_join (b:=43458) h6_9 h9_12
private theorem h0_12 : Mixed 43411 43487 := mixed_join (b:=43451) h0_6 h6_12
private theorem h12_13 : Mixed 43487 43488 := r43487
private theorem h13_14 : Mixed 43488 43499 := g43487
private theorem h14_15 : Mixed 43499 43500 := r43499
private theorem h13_15 : Mixed 43488 43500 := mixed_join (b:=43499) h13_14 h14_15
private theorem h12_15 : Mixed 43487 43500 := mixed_join (b:=43488) h12_13 h13_15
private theorem h15_16 : Mixed 43500 43517 := g43499
private theorem h16_17 : Mixed 43517 43518 := r43517
private theorem h17_18 : Mixed 43518 43541 := g43517
private theorem h16_18 : Mixed 43517 43541 := mixed_join (b:=43518) h16_17 h17_18
private theorem h15_18 : Mixed 43500 43541 := mixed_join (b:=43517) h15_16 h16_18
private theorem h12_18 : Mixed 43487 43541 := mixed_join (b:=43500) h12_15 h15_18
private theorem h18_19 : Mixed 43541 43542 := r43541
private theorem h19_20 : Mixed 43542 43543 := g43541
private theorem h20_21 : Mixed 43543 43544 := r43543
private theorem h19_21 : Mixed 43542 43544 := mixed_join (b:=43543) h19_20 h20_21
private theorem h18_21 : Mixed 43541 43544 := mixed_join (b:=43542) h18_19 h19_21
private theorem h21_22 : Mixed 43544 43573 := g43543
private theorem h22_23 : Mixed 43573 43574 := r43573
private theorem h23_24 : Mixed 43574 43577 := g43573
private theorem h22_24 : Mixed 43573 43577 := mixed_join (b:=43574) h22_23 h23_24
private theorem h21_24 : Mixed 43544 43577 := mixed_join (b:=43573) h21_22 h22_24
private theorem h18_24 : Mixed 43541 43577 := mixed_join (b:=43544) h18_21 h21_24
private theorem h12_24 : Mixed 43487 43577 := mixed_join (b:=43541) h12_18 h18_24
private theorem h0_24 : Mixed 43411 43577 := mixed_join (b:=43487) h0_12 h12_24
private theorem h24_25 : Mixed 43577 43578 := r43577
private theorem h25_26 : Mixed 43578 43579 := g43577
private theorem h26_27 : Mixed 43579 43580 := r43579
private theorem h25_27 : Mixed 43578 43580 := mixed_join (b:=43579) h25_26 h26_27
private theorem h24_27 : Mixed 43577 43580 := mixed_join (b:=43578) h24_25 h25_27
private theorem h27_28 : Mixed 43580 43591 := g43579
private theorem h28_29 : Mixed 43591 43592 := r43591
private theorem h29_30 : Mixed 43592 43597 := g43591
private theorem h28_30 : Mixed 43591 43597 := mixed_join (b:=43592) h28_29 h29_30
private theorem h27_30 : Mixed 43580 43597 := mixed_join (b:=43591) h27_28 h28_30
private theorem h24_30 : Mixed 43577 43597 := mixed_join (b:=43580) h24_27 h27_30
private theorem h30_31 : Mixed 43597 43598 := r43597
private theorem h31_32 : Mixed 43598 43607 := g43597
private theorem h32_33 : Mixed 43607 43608 := r43607
private theorem h31_33 : Mixed 43598 43608 := mixed_join (b:=43607) h31_32 h32_33
private theorem h30_33 : Mixed 43597 43608 := mixed_join (b:=43598) h30_31 h31_33
private theorem h33_34 : Mixed 43608 43609 := g43607
private theorem h34_35 : Mixed 43609 43610 := r43609
private theorem h35_36 : Mixed 43610 43613 := g43609
private theorem h34_36 : Mixed 43609 43613 := mixed_join (b:=43610) h34_35 h35_36
private theorem h33_36 : Mixed 43608 43613 := mixed_join (b:=43609) h33_34 h34_36
private theorem h30_36 : Mixed 43597 43613 := mixed_join (b:=43608) h30_33 h33_36
private theorem h24_36 : Mixed 43577 43613 := mixed_join (b:=43597) h24_30 h30_36
private theorem h36_37 : Mixed 43613 43614 := r43613
private theorem h37_38 : Mixed 43614 43627 := g43613
private theorem h38_39 : Mixed 43627 43628 := r43627
private theorem h37_39 : Mixed 43614 43628 := mixed_join (b:=43627) h37_38 h38_39
private theorem h36_39 : Mixed 43613 43628 := mixed_join (b:=43614) h36_37 h37_39
private theorem h39_40 : Mixed 43628 43633 := g43627
private theorem h40_41 : Mixed 43633 43634 := r43633
private theorem h41_42 : Mixed 43634 43649 := g43633
private theorem h40_42 : Mixed 43633 43649 := mixed_join (b:=43634) h40_41 h41_42
private theorem h39_42 : Mixed 43628 43649 := mixed_join (b:=43633) h39_40 h40_42
private theorem h36_42 : Mixed 43613 43649 := mixed_join (b:=43628) h36_39 h39_42
private theorem h42_43 : Mixed 43649 43650 := r43649
private theorem h43_44 : Mixed 43650 43651 := g43649
private theorem h44_45 : Mixed 43651 43652 := r43651
private theorem h43_45 : Mixed 43650 43652 := mixed_join (b:=43651) h43_44 h44_45
private theorem h42_45 : Mixed 43649 43652 := mixed_join (b:=43650) h42_43 h43_45
private theorem h45_46 : Mixed 43652 43661 := g43651
private theorem h46_47 : Mixed 43661 43662 := r43661
private theorem h47_48 : Mixed 43662 43669 := g43661
private theorem h46_48 : Mixed 43661 43669 := mixed_join (b:=43662) h46_47 h47_48
private theorem h45_48 : Mixed 43652 43669 := mixed_join (b:=43661) h45_46 h46_48
private theorem h42_48 : Mixed 43649 43669 := mixed_join (b:=43652) h42_45 h45_48
private theorem h36_48 : Mixed 43613 43669 := mixed_join (b:=43649) h36_42 h42_48
private theorem h24_48 : Mixed 43577 43669 := mixed_join (b:=43613) h24_36 h36_48
private theorem h0_48 : Mixed 43411 43669 := mixed_join (b:=43577) h0_24 h24_48
private theorem h48_49 : Mixed 43669 43670 := r43669
private theorem h49_50 : Mixed 43670 43691 := g43669
private theorem h50_51 : Mixed 43691 43692 := r43691
private theorem h49_51 : Mixed 43670 43692 := mixed_join (b:=43691) h49_50 h50_51
private theorem h48_51 : Mixed 43669 43692 := mixed_join (b:=43670) h48_49 h49_51
private theorem h51_52 : Mixed 43692 43711 := g43691
private theorem h52_53 : Mixed 43711 43712 := r43711
private theorem h53_54 : Mixed 43712 43717 := g43711
private theorem h52_54 : Mixed 43711 43717 := mixed_join (b:=43712) h52_53 h53_54
private theorem h51_54 : Mixed 43692 43717 := mixed_join (b:=43711) h51_52 h52_54
private theorem h48_54 : Mixed 43669 43717 := mixed_join (b:=43692) h48_51 h51_54
private theorem h54_55 : Mixed 43717 43718 := r43717
private theorem h55_56 : Mixed 43718 43721 := g43717
private theorem h56_57 : Mixed 43721 43722 := r43721
private theorem h55_57 : Mixed 43718 43722 := mixed_join (b:=43721) h55_56 h56_57
private theorem h54_57 : Mixed 43717 43722 := mixed_join (b:=43718) h54_55 h55_57
private theorem h57_58 : Mixed 43722 43753 := g43721
private theorem h58_59 : Mixed 43753 43754 := r43753
private theorem h59_60 : Mixed 43754 43759 := g43753
private theorem h58_60 : Mixed 43753 43759 := mixed_join (b:=43754) h58_59 h59_60
private theorem h57_60 : Mixed 43722 43759 := mixed_join (b:=43753) h57_58 h58_60
private theorem h54_60 : Mixed 43717 43759 := mixed_join (b:=43722) h54_57 h57_60
private theorem h48_60 : Mixed 43669 43759 := mixed_join (b:=43717) h48_54 h54_60
private theorem h60_61 : Mixed 43759 43760 := r43759
private theorem h61_62 : Mixed 43760 43777 := g43759
private theorem h62_63 : Mixed 43777 43778 := r43777
private theorem h61_63 : Mixed 43760 43778 := mixed_join (b:=43777) h61_62 h62_63
private theorem h60_63 : Mixed 43759 43778 := mixed_join (b:=43760) h60_61 h61_63
private theorem h63_64 : Mixed 43778 43781 := g43777
private theorem h64_65 : Mixed 43781 43782 := r43781
private theorem h65_66 : Mixed 43782 43783 := g43781
private theorem h64_66 : Mixed 43781 43783 := mixed_join (b:=43782) h64_65 h65_66
private theorem h63_66 : Mixed 43778 43783 := mixed_join (b:=43781) h63_64 h64_66
private theorem h60_66 : Mixed 43759 43783 := mixed_join (b:=43778) h60_63 h63_66
private theorem h66_67 : Mixed 43783 43784 := r43783
private theorem h67_68 : Mixed 43784 43787 := g43783
private theorem h68_69 : Mixed 43787 43788 := r43787
private theorem h67_69 : Mixed 43784 43788 := mixed_join (b:=43787) h67_68 h68_69
private theorem h66_69 : Mixed 43783 43788 := mixed_join (b:=43784) h66_67 h67_69
private theorem h69_70 : Mixed 43788 43789 := g43787
private theorem h70_71 : Mixed 43789 43790 := r43789
private theorem h71_72 : Mixed 43790 43793 := g43789
private theorem h70_72 : Mixed 43789 43793 := mixed_join (b:=43790) h70_71 h71_72
private theorem h69_72 : Mixed 43788 43793 := mixed_join (b:=43789) h69_70 h70_72
private theorem h66_72 : Mixed 43783 43793 := mixed_join (b:=43788) h66_69 h69_72
private theorem h60_72 : Mixed 43759 43793 := mixed_join (b:=43783) h60_66 h66_72
private theorem h48_72 : Mixed 43669 43793 := mixed_join (b:=43759) h48_60 h60_72
private theorem h72_73 : Mixed 43793 43794 := r43793
private theorem h73_74 : Mixed 43794 43801 := g43793
private theorem h74_75 : Mixed 43801 43802 := r43801
private theorem h73_75 : Mixed 43794 43802 := mixed_join (b:=43801) h73_74 h74_75
private theorem h72_75 : Mixed 43793 43802 := mixed_join (b:=43794) h72_73 h73_75
private theorem h75_76 : Mixed 43802 43853 := g43801
private theorem h76_77 : Mixed 43853 43854 := r43853
private theorem h77_78 : Mixed 43854 43867 := g43853
private theorem h76_78 : Mixed 43853 43867 := mixed_join (b:=43854) h76_77 h77_78
private theorem h75_78 : Mixed 43802 43867 := mixed_join (b:=43853) h75_76 h76_78
private theorem h72_78 : Mixed 43793 43867 := mixed_join (b:=43802) h72_75 h75_78
private theorem h78_79 : Mixed 43867 43868 := r43867
private theorem h79_80 : Mixed 43868 43889 := g43867
private theorem h80_81 : Mixed 43889 43890 := r43889
private theorem h79_81 : Mixed 43868 43890 := mixed_join (b:=43889) h79_80 h80_81
private theorem h78_81 : Mixed 43867 43890 := mixed_join (b:=43868) h78_79 h79_81
private theorem h81_82 : Mixed 43890 43891 := g43889
private theorem h82_83 : Mixed 43891 43892 := r43891
private theorem h83_84 : Mixed 43892 43913 := g43891
private theorem h82_84 : Mixed 43891 43913 := mixed_join (b:=43892) h82_83 h83_84
private theorem h81_84 : Mixed 43890 43913 := mixed_join (b:=43891) h81_82 h82_84
private theorem h78_84 : Mixed 43867 43913 := mixed_join (b:=43890) h78_81 h81_84
private theorem h72_84 : Mixed 43793 43913 := mixed_join (b:=43867) h72_78 h78_84
private theorem h84_85 : Mixed 43913 43914 := r43913
private theorem h85_86 : Mixed 43914 43933 := g43913
private theorem h86_87 : Mixed 43933 43934 := r43933
private theorem h85_87 : Mixed 43914 43934 := mixed_join (b:=43933) h85_86 h86_87
private theorem h84_87 : Mixed 43913 43934 := mixed_join (b:=43914) h84_85 h85_87
private theorem h87_88 : Mixed 43934 43943 := g43933
private theorem h88_89 : Mixed 43943 43944 := r43943
private theorem h89_90 : Mixed 43944 43951 := g43943
private theorem h88_90 : Mixed 43943 43951 := mixed_join (b:=43944) h88_89 h89_90
private theorem h87_90 : Mixed 43934 43951 := mixed_join (b:=43943) h87_88 h88_90
private theorem h84_90 : Mixed 43913 43951 := mixed_join (b:=43934) h84_87 h87_90
private theorem h90_91 : Mixed 43951 43952 := r43951
private theorem h91_92 : Mixed 43952 43961 := g43951
private theorem h92_93 : Mixed 43961 43962 := r43961
private theorem h91_93 : Mixed 43952 43962 := mixed_join (b:=43961) h91_92 h92_93
private theorem h90_93 : Mixed 43951 43962 := mixed_join (b:=43952) h90_91 h91_93
private theorem h93_94 : Mixed 43962 43963 := g43961
private theorem h94_95 : Mixed 43963 43964 := r43963
private theorem h95_96 : Mixed 43964 43969 := g43963
private theorem h94_96 : Mixed 43963 43969 := mixed_join (b:=43964) h94_95 h95_96
private theorem h93_96 : Mixed 43962 43969 := mixed_join (b:=43963) h93_94 h94_96
private theorem h90_96 : Mixed 43951 43969 := mixed_join (b:=43962) h90_93 h93_96
private theorem h84_96 : Mixed 43913 43969 := mixed_join (b:=43951) h84_90 h90_96
private theorem h72_96 : Mixed 43793 43969 := mixed_join (b:=43913) h72_84 h84_96
private theorem h48_96 : Mixed 43669 43969 := mixed_join (b:=43793) h48_72 h72_96
private theorem h0_96 : Mixed 43411 43969 := mixed_join (b:=43669) h0_48 h48_96
public theorem rows : Mixed 43411 43969 := h0_96
end ButheNumeric.Rect.RectGroup096
