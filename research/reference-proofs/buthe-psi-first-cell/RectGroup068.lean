module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup068
private theorem s29387x0_1 : Sum (candidate 29387) 1 192 (-216) := checked (by decide +kernel)
private theorem s29387x1_2 : Sum (candidate 29387) 193 50 (-986) := checked (by decide +kernel)
private theorem s29387x0_2 : Sum (candidate 29387) 1 242 (-1202) := join (a:=1) (n:=192) (m:=50) (z:=(-216)) (w:=(-986)) s29387x0_1 s29387x1_2
private theorem p29387x0_1 : Sum (page 29387) 0 32 31331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29387x1_2 : Sum (page 29387) 32 32 (-25298) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29387x0_2 : Sum (page 29387) 0 64 6033 := join (a:=0) (n:=32) (m:=32) (z:=31331) (w:=(-25298)) p29387x0_1 p29387x1_2
private theorem p29387x2_3 : Sum (page 29387) 64 32 (-32229) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29387x3_4 : Sum (page 29387) 96 32 22897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29387x4_5 : Sum (page 29387) 128 9 (-14858) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29387x3_5 : Sum (page 29387) 96 41 8039 := join (a:=96) (n:=32) (m:=9) (z:=22897) (w:=(-14858)) p29387x3_4 p29387x4_5
private theorem p29387x2_5 : Sum (page 29387) 64 73 (-24190) := join (a:=64) (n:=32) (m:=41) (z:=(-32229)) (w:=8039) p29387x2_3 p29387x3_5
private theorem p29387x0_5 : Sum (page 29387) 0 137 (-18157) := join (a:=0) (n:=64) (m:=73) (z:=6033) (w:=(-24190)) p29387x0_2 p29387x2_5
private theorem r29387 : Mixed 29387 29388 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1202)) (t:=(-18157)) (by decide +kernel) s29387x0_2 p29387x0_5 (by decide +kernel))
private theorem g29387 : Mixed 29388 29389 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s29389x0_1 : Sum (candidate 29389) 1 192 (-273) := checked (by decide +kernel)
private theorem s29389x1_2 : Sum (candidate 29389) 193 50 (-993) := checked (by decide +kernel)
private theorem s29389x0_2 : Sum (candidate 29389) 1 242 (-1266) := join (a:=1) (n:=192) (m:=50) (z:=(-273)) (w:=(-993)) s29389x0_1 s29389x1_2
private theorem p29389x0_1 : Sum (page 29389) 0 32 31311 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29389x1_2 : Sum (page 29389) 32 32 (-25259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29389x0_2 : Sum (page 29389) 0 64 6052 := join (a:=0) (n:=32) (m:=32) (z:=31311) (w:=(-25259)) p29389x0_1 p29389x1_2
private theorem p29389x2_3 : Sum (page 29389) 64 32 (-32211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29389x3_4 : Sum (page 29389) 96 32 22913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29389x4_5 : Sum (page 29389) 128 9 (-14847) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29389x3_5 : Sum (page 29389) 96 41 8066 := join (a:=96) (n:=32) (m:=9) (z:=22913) (w:=(-14847)) p29389x3_4 p29389x4_5
private theorem p29389x2_5 : Sum (page 29389) 64 73 (-24145) := join (a:=64) (n:=32) (m:=41) (z:=(-32211)) (w:=8066) p29389x2_3 p29389x3_5
private theorem p29389x0_5 : Sum (page 29389) 0 137 (-18093) := join (a:=0) (n:=64) (m:=73) (z:=6052) (w:=(-24145)) p29389x0_2 p29389x2_5
private theorem r29389 : Mixed 29389 29390 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1266)) (t:=(-18093)) (by decide +kernel) s29389x0_2 p29389x0_5 (by decide +kernel))
private theorem g29389 : Mixed 29390 29399 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02038400602) (by decide +kernel))
private theorem s29399x0_1 : Sum (candidate 29399) 1 192 (-248) := checked (by decide +kernel)
private theorem s29399x1_2 : Sum (candidate 29399) 193 50 (-1025) := checked (by decide +kernel)
private theorem s29399x0_2 : Sum (candidate 29399) 1 242 (-1273) := join (a:=1) (n:=192) (m:=50) (z:=(-248)) (w:=(-1025)) s29399x0_1 s29399x1_2
private theorem p29399x0_1 : Sum (page 29399) 0 32 31301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29399x1_2 : Sum (page 29399) 32 32 (-25193) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29399x0_2 : Sum (page 29399) 0 64 6108 := join (a:=0) (n:=32) (m:=32) (z:=31301) (w:=(-25193)) p29399x0_1 p29399x1_2
private theorem p29399x2_3 : Sum (page 29399) 64 32 (-32282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29399x3_4 : Sum (page 29399) 96 32 22954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29399x4_5 : Sum (page 29399) 128 9 (-14866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29399x3_5 : Sum (page 29399) 96 41 8088 := join (a:=96) (n:=32) (m:=9) (z:=22954) (w:=(-14866)) p29399x3_4 p29399x4_5
private theorem p29399x2_5 : Sum (page 29399) 64 73 (-24194) := join (a:=64) (n:=32) (m:=41) (z:=(-32282)) (w:=8088) p29399x2_3 p29399x3_5
private theorem p29399x0_5 : Sum (page 29399) 0 137 (-18086) := join (a:=0) (n:=64) (m:=73) (z:=6108) (w:=(-24194)) p29399x0_2 p29399x2_5
private theorem r29399 : Mixed 29399 29400 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1273)) (t:=(-18086)) (by decide +kernel) s29399x0_2 p29399x0_5 (by decide +kernel))
private theorem g29399 : Mixed 29400 29401 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s29401x0_1 : Sum (candidate 29401) 1 192 (-282) := checked (by decide +kernel)
private theorem s29401x1_2 : Sum (candidate 29401) 193 50 (-1031) := checked (by decide +kernel)
private theorem s29401x0_2 : Sum (candidate 29401) 1 242 (-1313) := join (a:=1) (n:=192) (m:=50) (z:=(-282)) (w:=(-1031)) s29401x0_1 s29401x1_2
private theorem p29401x0_1 : Sum (page 29401) 0 32 31391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29401x1_2 : Sum (page 29401) 32 32 (-25219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29401x0_2 : Sum (page 29401) 0 64 6172 := join (a:=0) (n:=32) (m:=32) (z:=31391) (w:=(-25219)) p29401x0_1 p29401x1_2
private theorem p29401x2_3 : Sum (page 29401) 64 32 (-32288) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29401x3_4 : Sum (page 29401) 96 32 22929 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29401x4_5 : Sum (page 29401) 128 9 (-14859) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29401x3_5 : Sum (page 29401) 96 41 8070 := join (a:=96) (n:=32) (m:=9) (z:=22929) (w:=(-14859)) p29401x3_4 p29401x4_5
private theorem p29401x2_5 : Sum (page 29401) 64 73 (-24218) := join (a:=64) (n:=32) (m:=41) (z:=(-32288)) (w:=8070) p29401x2_3 p29401x3_5
private theorem p29401x0_5 : Sum (page 29401) 0 137 (-18046) := join (a:=0) (n:=64) (m:=73) (z:=6172) (w:=(-24218)) p29401x0_2 p29401x2_5
private theorem r29401 : Mixed 29401 29402 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1313)) (t:=(-18046)) (by decide +kernel) s29401x0_2 p29401x0_5 (by decide +kernel))
private theorem g29401 : Mixed 29402 29411 := from_sparse (skip_interval (n:=9) (w:=0x2018800e0202810f202) (by decide +kernel))
private theorem s29411x0_1 : Sum (candidate 29411) 1 192 (-224) := checked (by decide +kernel)
private theorem s29411x1_2 : Sum (candidate 29411) 193 50 (-1061) := checked (by decide +kernel)
private theorem s29411x0_2 : Sum (candidate 29411) 1 242 (-1285) := join (a:=1) (n:=192) (m:=50) (z:=(-224)) (w:=(-1061)) s29411x0_1 s29411x1_2
private theorem p29411x0_1 : Sum (page 29411) 0 32 31281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29411x1_2 : Sum (page 29411) 32 32 (-25230) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29411x0_2 : Sum (page 29411) 0 64 6051 := join (a:=0) (n:=32) (m:=32) (z:=31281) (w:=(-25230)) p29411x0_1 p29411x1_2
private theorem p29411x2_3 : Sum (page 29411) 64 32 (-32145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29411x3_4 : Sum (page 29411) 96 32 22907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29411x4_5 : Sum (page 29411) 128 9 (-14887) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29411x3_5 : Sum (page 29411) 96 41 8020 := join (a:=96) (n:=32) (m:=9) (z:=22907) (w:=(-14887)) p29411x3_4 p29411x4_5
private theorem p29411x2_5 : Sum (page 29411) 64 73 (-24125) := join (a:=64) (n:=32) (m:=41) (z:=(-32145)) (w:=8020) p29411x2_3 p29411x3_5
private theorem p29411x0_5 : Sum (page 29411) 0 137 (-18074) := join (a:=0) (n:=64) (m:=73) (z:=6051) (w:=(-24125)) p29411x0_2 p29411x2_5
private theorem r29411 : Mixed 29411 29412 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1285)) (t:=(-18074)) (by decide +kernel) s29411x0_2 p29411x0_5 (by decide +kernel))
private theorem g29411 : Mixed 29412 29423 := from_sparse (skip_interval (n:=11) (w:=0x81204068082e08018088604) (by decide +kernel))
private theorem s29423x0_1 : Sum (candidate 29423) 1 192 (-119) := checked (by decide +kernel)
private theorem s29423x1_2 : Sum (candidate 29423) 193 50 (-1037) := checked (by decide +kernel)
private theorem s29423x0_2 : Sum (candidate 29423) 1 242 (-1156) := join (a:=1) (n:=192) (m:=50) (z:=(-119)) (w:=(-1037)) s29423x0_1 s29423x1_2
private theorem p29423x0_1 : Sum (page 29423) 0 32 31340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29423x1_2 : Sum (page 29423) 32 32 (-25312) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29423x0_2 : Sum (page 29423) 0 64 6028 := join (a:=0) (n:=32) (m:=32) (z:=31340) (w:=(-25312)) p29423x0_1 p29423x1_2
private theorem p29423x2_3 : Sum (page 29423) 64 32 (-32209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29423x3_4 : Sum (page 29423) 96 32 22846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29423x4_5 : Sum (page 29423) 128 9 (-14868) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29423x3_5 : Sum (page 29423) 96 41 7978 := join (a:=96) (n:=32) (m:=9) (z:=22846) (w:=(-14868)) p29423x3_4 p29423x4_5
private theorem p29423x2_5 : Sum (page 29423) 64 73 (-24231) := join (a:=64) (n:=32) (m:=41) (z:=(-32209)) (w:=7978) p29423x2_3 p29423x3_5
private theorem p29423x0_5 : Sum (page 29423) 0 137 (-18203) := join (a:=0) (n:=64) (m:=73) (z:=6028) (w:=(-24231)) p29423x0_2 p29423x2_5
private theorem r29423 : Mixed 29423 29424 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1156)) (t:=(-18203)) (by decide +kernel) s29423x0_2 p29423x0_5 (by decide +kernel))
private theorem g29423 : Mixed 29424 29429 := from_sparse (skip_interval (n:=5) (w:=0x4018083210) (by decide +kernel))
private theorem s29429x0_1 : Sum (candidate 29429) 1 192 (-55) := checked (by decide +kernel)
private theorem s29429x1_2 : Sum (candidate 29429) 193 50 (-1094) := checked (by decide +kernel)
private theorem s29429x0_2 : Sum (candidate 29429) 1 242 (-1149) := join (a:=1) (n:=192) (m:=50) (z:=(-55)) (w:=(-1094)) s29429x0_1 s29429x1_2
private theorem p29429x0_1 : Sum (page 29429) 0 32 31244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29429x1_2 : Sum (page 29429) 32 32 (-25219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29429x0_2 : Sum (page 29429) 0 64 6025 := join (a:=0) (n:=32) (m:=32) (z:=31244) (w:=(-25219)) p29429x0_1 p29429x1_2
private theorem p29429x2_3 : Sum (page 29429) 64 32 (-32172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29429x3_4 : Sum (page 29429) 96 32 22787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29429x4_5 : Sum (page 29429) 128 9 (-14850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29429x3_5 : Sum (page 29429) 96 41 7937 := join (a:=96) (n:=32) (m:=9) (z:=22787) (w:=(-14850)) p29429x3_4 p29429x4_5
private theorem p29429x2_5 : Sum (page 29429) 64 73 (-24235) := join (a:=64) (n:=32) (m:=41) (z:=(-32172)) (w:=7937) p29429x2_3 p29429x3_5
private theorem p29429x0_5 : Sum (page 29429) 0 137 (-18210) := join (a:=0) (n:=64) (m:=73) (z:=6025) (w:=(-24235)) p29429x0_2 p29429x2_5
private theorem r29429 : Mixed 29429 29430 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1149)) (t:=(-18210)) (by decide +kernel) s29429x0_2 p29429x0_5 (by decide +kernel))
private theorem g29429 : Mixed 29430 29437 := from_sparse (skip_interval (n:=7) (w:=0x100a02018202602) (by decide +kernel))
private theorem s29437x0_1 : Sum (candidate 29437) 1 192 (-97) := checked (by decide +kernel)
private theorem s29437x1_2 : Sum (candidate 29437) 193 50 (-1109) := checked (by decide +kernel)
private theorem s29437x0_2 : Sum (candidate 29437) 1 242 (-1206) := join (a:=1) (n:=192) (m:=50) (z:=(-97)) (w:=(-1109)) s29437x0_1 s29437x1_2
private theorem p29437x0_1 : Sum (page 29437) 0 32 31295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29437x1_2 : Sum (page 29437) 32 32 (-25151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29437x0_2 : Sum (page 29437) 0 64 6144 := join (a:=0) (n:=32) (m:=32) (z:=31295) (w:=(-25151)) p29437x0_1 p29437x1_2
private theorem p29437x2_3 : Sum (page 29437) 64 32 (-32192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29437x3_4 : Sum (page 29437) 96 32 22768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29437x4_5 : Sum (page 29437) 128 9 (-14873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29437x3_5 : Sum (page 29437) 96 41 7895 := join (a:=96) (n:=32) (m:=9) (z:=22768) (w:=(-14873)) p29437x3_4 p29437x4_5
private theorem p29437x2_5 : Sum (page 29437) 64 73 (-24297) := join (a:=64) (n:=32) (m:=41) (z:=(-32192)) (w:=7895) p29437x2_3 p29437x3_5
private theorem p29437x0_5 : Sum (page 29437) 0 137 (-18153) := join (a:=0) (n:=64) (m:=73) (z:=6144) (w:=(-24297)) p29437x0_2 p29437x2_5
private theorem r29437 : Mixed 29437 29438 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1206)) (t:=(-18153)) (by decide +kernel) s29437x0_2 p29437x0_5 (by decide +kernel))
private theorem g29437 : Mixed 29438 29443 := from_sparse (skip_interval (n:=5) (w:=0x21d9cc1202) (by decide +kernel))
private theorem s29443x0_1 : Sum (candidate 29443) 1 192 (-20) := checked (by decide +kernel)
private theorem s29443x1_2 : Sum (candidate 29443) 193 50 (-1126) := checked (by decide +kernel)
private theorem s29443x0_2 : Sum (candidate 29443) 1 242 (-1146) := join (a:=1) (n:=192) (m:=50) (z:=(-20)) (w:=(-1126)) s29443x0_1 s29443x1_2
private theorem p29443x0_1 : Sum (page 29443) 0 32 31249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29443x1_2 : Sum (page 29443) 32 32 (-25192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29443x0_2 : Sum (page 29443) 0 64 6057 := join (a:=0) (n:=32) (m:=32) (z:=31249) (w:=(-25192)) p29443x0_1 p29443x1_2
private theorem p29443x2_3 : Sum (page 29443) 64 32 (-32149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29443x3_4 : Sum (page 29443) 96 32 22762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29443x4_5 : Sum (page 29443) 128 9 (-14883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29443x3_5 : Sum (page 29443) 96 41 7879 := join (a:=96) (n:=32) (m:=9) (z:=22762) (w:=(-14883)) p29443x3_4 p29443x4_5
private theorem p29443x2_5 : Sum (page 29443) 64 73 (-24270) := join (a:=64) (n:=32) (m:=41) (z:=(-32149)) (w:=7879) p29443x2_3 p29443x3_5
private theorem p29443x0_5 : Sum (page 29443) 0 137 (-18213) := join (a:=0) (n:=64) (m:=73) (z:=6057) (w:=(-24270)) p29443x0_2 p29443x2_5
private theorem r29443 : Mixed 29443 29444 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1146)) (t:=(-18213)) (by decide +kernel) s29443x0_2 p29443x0_5 (by decide +kernel))
private theorem g29443 : Mixed 29444 29453 := from_sparse (skip_interval (n:=9) (w:=0x4018086208058080604) (by decide +kernel))
private theorem s29453x0_1 : Sum (candidate 29453) 1 192 (-17) := checked (by decide +kernel)
private theorem s29453x1_2 : Sum (candidate 29453) 193 50 (-1146) := checked (by decide +kernel)
private theorem s29453x0_2 : Sum (candidate 29453) 1 242 (-1163) := join (a:=1) (n:=192) (m:=50) (z:=(-17)) (w:=(-1146)) s29453x0_1 s29453x1_2
private theorem p29453x0_1 : Sum (page 29453) 0 32 31270 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29453x1_2 : Sum (page 29453) 32 32 (-25211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29453x0_2 : Sum (page 29453) 0 64 6059 := join (a:=0) (n:=32) (m:=32) (z:=31270) (w:=(-25211)) p29453x0_1 p29453x1_2
private theorem p29453x2_3 : Sum (page 29453) 64 32 (-32205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29453x3_4 : Sum (page 29453) 96 32 22781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29453x4_5 : Sum (page 29453) 128 9 (-14831) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29453x3_5 : Sum (page 29453) 96 41 7950 := join (a:=96) (n:=32) (m:=9) (z:=22781) (w:=(-14831)) p29453x3_4 p29453x4_5
private theorem p29453x2_5 : Sum (page 29453) 64 73 (-24255) := join (a:=64) (n:=32) (m:=41) (z:=(-32205)) (w:=7950) p29453x2_3 p29453x3_5
private theorem p29453x0_5 : Sum (page 29453) 0 137 (-18196) := join (a:=0) (n:=64) (m:=73) (z:=6059) (w:=(-24255)) p29453x0_2 p29453x2_5
private theorem r29453 : Mixed 29453 29454 := rect_one (certify (K:=242) (blocks:=137) (s:=(-1163)) (t:=(-18196)) (by decide +kernel) s29453x0_2 p29453x0_5 (by decide +kernel))
private theorem g29453 : Mixed 29454 29473 := from_sparse (skip_interval (n:=19) (w:=0x801a02018109e0202820060208810b2020d8400a02) (by decide +kernel))
private theorem s29473x0_1 : Sum (candidate 29473) 1 192 (-151) := checked (by decide +kernel)
private theorem s29473x1_2 : Sum (candidate 29473) 193 49 (-1094) := checked (by decide +kernel)
private theorem s29473x0_2 : Sum (candidate 29473) 1 241 (-1245) := join (a:=1) (n:=192) (m:=49) (z:=(-151)) (w:=(-1094)) s29473x0_1 s29473x1_2
private theorem p29473x0_1 : Sum (page 29473) 0 32 31255 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29473x1_2 : Sum (page 29473) 32 32 (-25204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29473x0_2 : Sum (page 29473) 0 64 6051 := join (a:=0) (n:=32) (m:=32) (z:=31255) (w:=(-25204)) p29473x0_1 p29473x1_2
private theorem p29473x2_3 : Sum (page 29473) 64 32 (-32097) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29473x3_4 : Sum (page 29473) 96 32 22812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29473x4_5 : Sum (page 29473) 128 9 (-14800) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29473x3_5 : Sum (page 29473) 96 41 8012 := join (a:=96) (n:=32) (m:=9) (z:=22812) (w:=(-14800)) p29473x3_4 p29473x4_5
private theorem p29473x2_5 : Sum (page 29473) 64 73 (-24085) := join (a:=64) (n:=32) (m:=41) (z:=(-32097)) (w:=8012) p29473x2_3 p29473x3_5
private theorem p29473x0_5 : Sum (page 29473) 0 137 (-18034) := join (a:=0) (n:=64) (m:=73) (z:=6051) (w:=(-24085)) p29473x0_2 p29473x2_5
private theorem r29473 : Mixed 29473 29474 := rect_one (certify (K:=241) (blocks:=137) (s:=(-1245)) (t:=(-18034)) (by decide +kernel) s29473x0_2 p29473x0_5 (by decide +kernel))
private theorem g29473 : Mixed 29474 29483 := from_sparse (skip_interval (n:=9) (w:=0x2018205202038101202) (by decide +kernel))
private theorem s29483x0_1 : Sum (candidate 29483) 1 192 (-126) := checked (by decide +kernel)
private theorem s29483x1_2 : Sum (candidate 29483) 193 49 (-1132) := checked (by decide +kernel)
private theorem s29483x0_2 : Sum (candidate 29483) 1 241 (-1258) := join (a:=1) (n:=192) (m:=49) (z:=(-126)) (w:=(-1132)) s29483x0_1 s29483x1_2
private theorem p29483x0_1 : Sum (page 29483) 0 32 31284 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29483x1_2 : Sum (page 29483) 32 32 (-25187) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29483x0_2 : Sum (page 29483) 0 64 6097 := join (a:=0) (n:=32) (m:=32) (z:=31284) (w:=(-25187)) p29483x0_1 p29483x1_2
private theorem p29483x2_3 : Sum (page 29483) 64 32 (-32133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29483x3_4 : Sum (page 29483) 96 32 22823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29483x4_5 : Sum (page 29483) 128 9 (-14808) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29483x3_5 : Sum (page 29483) 96 41 8015 := join (a:=96) (n:=32) (m:=9) (z:=22823) (w:=(-14808)) p29483x3_4 p29483x4_5
private theorem p29483x2_5 : Sum (page 29483) 64 73 (-24118) := join (a:=64) (n:=32) (m:=41) (z:=(-32133)) (w:=8015) p29483x2_3 p29483x3_5
private theorem p29483x0_5 : Sum (page 29483) 0 137 (-18021) := join (a:=0) (n:=64) (m:=73) (z:=6097) (w:=(-24118)) p29483x0_2 p29483x2_5
private theorem r29483 : Mixed 29483 29484 := rect_one (certify (K:=241) (blocks:=137) (s:=(-1258)) (t:=(-18021)) (by decide +kernel) s29483x0_2 p29483x0_5 (by decide +kernel))
private theorem g29483 : Mixed 29484 29501 := from_sparse (skip_interval (n:=17) (w:=0x4018081a08028081204038084a10018080a04) (by decide +kernel))
private theorem s29501x0_1 : Sum (candidate 29501) 1 192 (-205) := checked (by decide +kernel)
private theorem s29501x1_2 : Sum (candidate 29501) 193 49 (-1067) := checked (by decide +kernel)
private theorem s29501x0_2 : Sum (candidate 29501) 1 241 (-1272) := join (a:=1) (n:=192) (m:=49) (z:=(-205)) (w:=(-1067)) s29501x0_1 s29501x1_2
private theorem p29501x0_1 : Sum (page 29501) 0 32 31217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29501x1_2 : Sum (page 29501) 32 32 (-25133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29501x0_2 : Sum (page 29501) 0 64 6084 := join (a:=0) (n:=32) (m:=32) (z:=31217) (w:=(-25133)) p29501x0_1 p29501x1_2
private theorem p29501x2_3 : Sum (page 29501) 64 32 (-32142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29501x3_4 : Sum (page 29501) 96 32 22840 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29501x4_5 : Sum (page 29501) 128 9 (-14789) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29501x3_5 : Sum (page 29501) 96 41 8051 := join (a:=96) (n:=32) (m:=9) (z:=22840) (w:=(-14789)) p29501x3_4 p29501x4_5
private theorem p29501x2_5 : Sum (page 29501) 64 73 (-24091) := join (a:=64) (n:=32) (m:=41) (z:=(-32142)) (w:=8051) p29501x2_3 p29501x3_5
private theorem p29501x0_5 : Sum (page 29501) 0 137 (-18007) := join (a:=0) (n:=64) (m:=73) (z:=6084) (w:=(-24091)) p29501x0_2 p29501x2_5
private theorem r29501 : Mixed 29501 29502 := rect_one (certify (K:=241) (blocks:=137) (s:=(-1272)) (t:=(-18007)) (by decide +kernel) s29501x0_2 p29501x0_5 (by decide +kernel))
private theorem g29501 : Mixed 29502 29527 := from_sparse (skip_interval (n:=25) (w:=0x20c81006021a8400e02018100a020582036020b8102602019014602) (by decide +kernel))
private theorem s29527x0_1 : Sum (candidate 29527) 1 192 (-94) := checked (by decide +kernel)
private theorem s29527x1_2 : Sum (candidate 29527) 193 49 (-1101) := checked (by decide +kernel)
private theorem s29527x0_2 : Sum (candidate 29527) 1 241 (-1195) := join (a:=1) (n:=192) (m:=49) (z:=(-94)) (w:=(-1101)) s29527x0_1 s29527x1_2
private theorem p29527x0_1 : Sum (page 29527) 0 32 31194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29527x1_2 : Sum (page 29527) 32 32 (-25111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29527x0_2 : Sum (page 29527) 0 64 6083 := join (a:=0) (n:=32) (m:=32) (z:=31194) (w:=(-25111)) p29527x0_1 p29527x1_2
private theorem p29527x2_3 : Sum (page 29527) 64 32 (-32078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29527x3_4 : Sum (page 29527) 96 32 22744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29527x4_5 : Sum (page 29527) 128 9 (-14833) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29527x3_5 : Sum (page 29527) 96 41 7911 := join (a:=96) (n:=32) (m:=9) (z:=22744) (w:=(-14833)) p29527x3_4 p29527x4_5
private theorem p29527x2_5 : Sum (page 29527) 64 73 (-24167) := join (a:=64) (n:=32) (m:=41) (z:=(-32078)) (w:=7911) p29527x2_3 p29527x3_5
private theorem p29527x0_5 : Sum (page 29527) 0 137 (-18084) := join (a:=0) (n:=64) (m:=73) (z:=6083) (w:=(-24167)) p29527x0_2 p29527x2_5
private theorem r29527 : Mixed 29527 29528 := rect_one (certify (K:=241) (blocks:=137) (s:=(-1195)) (t:=(-18084)) (by decide +kernel) s29527x0_2 p29527x0_5 (by decide +kernel))
private theorem g29527 : Mixed 29528 29531 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s29531x0_1 : Sum (candidate 29531) 1 192 (-26) := checked (by decide +kernel)
private theorem s29531x1_2 : Sum (candidate 29531) 193 49 (-1126) := checked (by decide +kernel)
private theorem s29531x0_2 : Sum (candidate 29531) 1 241 (-1152) := join (a:=1) (n:=192) (m:=49) (z:=(-26)) (w:=(-1126)) s29531x0_1 s29531x1_2
private theorem p29531x0_1 : Sum (page 29531) 0 32 31180 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29531x1_2 : Sum (page 29531) 32 32 (-25102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29531x0_2 : Sum (page 29531) 0 64 6078 := join (a:=0) (n:=32) (m:=32) (z:=31180) (w:=(-25102)) p29531x0_1 p29531x1_2
private theorem p29531x2_3 : Sum (page 29531) 64 32 (-32082) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29531x3_4 : Sum (page 29531) 96 32 22699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29531x4_5 : Sum (page 29531) 128 9 (-14822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29531x3_5 : Sum (page 29531) 96 41 7877 := join (a:=96) (n:=32) (m:=9) (z:=22699) (w:=(-14822)) p29531x3_4 p29531x4_5
private theorem p29531x2_5 : Sum (page 29531) 64 73 (-24205) := join (a:=64) (n:=32) (m:=41) (z:=(-32082)) (w:=7877) p29531x2_3 p29531x3_5
private theorem p29531x0_5 : Sum (page 29531) 0 137 (-18127) := join (a:=0) (n:=64) (m:=73) (z:=6078) (w:=(-24205)) p29531x0_2 p29531x2_5
private theorem r29531 : Mixed 29531 29532 := rect_one (certify (K:=241) (blocks:=137) (s:=(-1152)) (t:=(-18127)) (by decide +kernel) s29531x0_2 p29531x0_5 (by decide +kernel))
private theorem g29531 : Mixed 29532 29537 := from_sparse (skip_interval (n:=5) (w:=0x20018080e04) (by decide +kernel))
private theorem s29537x0_1 : Sum (candidate 29537) 1 192 (-84) := checked (by decide +kernel)
private theorem s29537x1_2 : Sum (candidate 29537) 193 49 (-1077) := checked (by decide +kernel)
private theorem s29537x0_2 : Sum (candidate 29537) 1 241 (-1161) := join (a:=1) (n:=192) (m:=49) (z:=(-84)) (w:=(-1077)) s29537x0_1 s29537x1_2
private theorem p29537x0_1 : Sum (page 29537) 0 32 31164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29537x1_2 : Sum (page 29537) 32 32 (-25111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29537x0_2 : Sum (page 29537) 0 64 6053 := join (a:=0) (n:=32) (m:=32) (z:=31164) (w:=(-25111)) p29537x0_1 p29537x1_2
private theorem p29537x2_3 : Sum (page 29537) 64 32 (-32067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29537x3_4 : Sum (page 29537) 96 32 22708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29537x4_5 : Sum (page 29537) 128 9 (-14812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29537x3_5 : Sum (page 29537) 96 41 7896 := join (a:=96) (n:=32) (m:=9) (z:=22708) (w:=(-14812)) p29537x3_4 p29537x4_5
private theorem p29537x2_5 : Sum (page 29537) 64 73 (-24171) := join (a:=64) (n:=32) (m:=41) (z:=(-32067)) (w:=7896) p29537x2_3 p29537x3_5
private theorem p29537x0_5 : Sum (page 29537) 0 137 (-18118) := join (a:=0) (n:=64) (m:=73) (z:=6053) (w:=(-24171)) p29537x0_2 p29537x2_5
private theorem r29537 : Mixed 29537 29538 := rect_one (certify (K:=241) (blocks:=137) (s:=(-1161)) (t:=(-18118)) (by decide +kernel) s29537x0_2 p29537x0_5 (by decide +kernel))
private theorem g29537 : Mixed 29538 29567 := from_sparse (skip_interval (n:=29) (w:=0x2288102202038200602058100a02018403a02068101202028203e0201810da02) (by decide +kernel))
private theorem s29567x0_1 : Sum (candidate 29567) 1 192 (-59) := checked (by decide +kernel)
private theorem s29567x1_2 : Sum (candidate 29567) 193 49 (-1188) := checked (by decide +kernel)
private theorem s29567x0_2 : Sum (candidate 29567) 1 241 (-1247) := join (a:=1) (n:=192) (m:=49) (z:=(-59)) (w:=(-1188)) s29567x0_1 s29567x1_2
private theorem p29567x0_1 : Sum (page 29567) 0 32 31156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29567x1_2 : Sum (page 29567) 32 32 (-25065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29567x0_2 : Sum (page 29567) 0 64 6091 := join (a:=0) (n:=32) (m:=32) (z:=31156) (w:=(-25065)) p29567x0_1 p29567x1_2
private theorem p29567x2_3 : Sum (page 29567) 64 32 (-32073) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29567x3_4 : Sum (page 29567) 96 32 22756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29567x4_5 : Sum (page 29567) 128 9 (-14806) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29567x3_5 : Sum (page 29567) 96 41 7950 := join (a:=96) (n:=32) (m:=9) (z:=22756) (w:=(-14806)) p29567x3_4 p29567x4_5
private theorem p29567x2_5 : Sum (page 29567) 64 73 (-24123) := join (a:=64) (n:=32) (m:=41) (z:=(-32073)) (w:=7950) p29567x2_3 p29567x3_5
private theorem p29567x0_5 : Sum (page 29567) 0 137 (-18032) := join (a:=0) (n:=64) (m:=73) (z:=6091) (w:=(-24123)) p29567x0_2 p29567x2_5
private theorem r29567 : Mixed 29567 29568 := rect_one (certify (K:=241) (blocks:=137) (s:=(-1247)) (t:=(-18032)) (by decide +kernel) s29567x0_2 p29567x0_5 (by decide +kernel))
private theorem g29567 : Mixed 29568 29569 := from_sparse (skip_interval (n:=1) (w:=0x80) (by decide +kernel))
private theorem s29569x0_1 : Sum (candidate 29569) 1 192 (-76) := checked (by decide +kernel)
private theorem s29569x1_2 : Sum (candidate 29569) 193 49 (-1177) := checked (by decide +kernel)
private theorem s29569x0_2 : Sum (candidate 29569) 1 241 (-1253) := join (a:=1) (n:=192) (m:=49) (z:=(-76)) (w:=(-1177)) s29569x0_1 s29569x1_2
private theorem p29569x0_1 : Sum (page 29569) 0 32 31137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29569x1_2 : Sum (page 29569) 32 32 (-25073) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29569x0_2 : Sum (page 29569) 0 64 6064 := join (a:=0) (n:=32) (m:=32) (z:=31137) (w:=(-25073)) p29569x0_1 p29569x1_2
private theorem p29569x2_3 : Sum (page 29569) 64 32 (-32078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29569x3_4 : Sum (page 29569) 96 32 22781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29569x4_5 : Sum (page 29569) 128 9 (-14793) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29569x3_5 : Sum (page 29569) 96 41 7988 := join (a:=96) (n:=32) (m:=9) (z:=22781) (w:=(-14793)) p29569x3_4 p29569x4_5
private theorem p29569x2_5 : Sum (page 29569) 64 73 (-24090) := join (a:=64) (n:=32) (m:=41) (z:=(-32078)) (w:=7988) p29569x2_3 p29569x3_5
private theorem p29569x0_5 : Sum (page 29569) 0 137 (-18026) := join (a:=0) (n:=64) (m:=73) (z:=6064) (w:=(-24090)) p29569x0_2 p29569x2_5
private theorem r29569 : Mixed 29569 29570 := rect_one (certify (K:=241) (blocks:=137) (s:=(-1253)) (t:=(-18026)) (by decide +kernel) s29569x0_2 p29569x0_5 (by decide +kernel))
private theorem g29569 : Mixed 29570 29573 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s29573x0_1 : Sum (candidate 29573) 1 192 14 := checked (by decide +kernel)
private theorem s29573x1_2 : Sum (candidate 29573) 193 49 (-1194) := checked (by decide +kernel)
private theorem s29573x0_2 : Sum (candidate 29573) 1 241 (-1180) := join (a:=1) (n:=192) (m:=49) (z:=14) (w:=(-1194)) s29573x0_1 s29573x1_2
private theorem p29573x0_1 : Sum (page 29573) 0 32 31126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29573x1_2 : Sum (page 29573) 32 32 (-25096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29573x0_2 : Sum (page 29573) 0 64 6030 := join (a:=0) (n:=32) (m:=32) (z:=31126) (w:=(-25096)) p29573x0_1 p29573x1_2
private theorem p29573x2_3 : Sum (page 29573) 64 32 (-32093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29573x3_4 : Sum (page 29573) 96 32 22728 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29573x4_5 : Sum (page 29573) 128 9 (-14764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29573x3_5 : Sum (page 29573) 96 41 7964 := join (a:=96) (n:=32) (m:=9) (z:=22728) (w:=(-14764)) p29573x3_4 p29573x4_5
private theorem p29573x2_5 : Sum (page 29573) 64 73 (-24129) := join (a:=64) (n:=32) (m:=41) (z:=(-32093)) (w:=7964) p29573x2_3 p29573x3_5
private theorem p29573x0_5 : Sum (page 29573) 0 137 (-18099) := join (a:=0) (n:=64) (m:=73) (z:=6030) (w:=(-24129)) p29573x0_2 p29573x2_5
private theorem r29573 : Mixed 29573 29574 := rect_one (certify (K:=241) (blocks:=137) (s:=(-1180)) (t:=(-18099)) (by decide +kernel) s29573x0_2 p29573x0_5 (by decide +kernel))
private theorem g29573 : Mixed 29574 29581 := from_sparse (skip_interval (n:=7) (w:=0x101602018203202) (by decide +kernel))
private theorem s29581x0_1 : Sum (candidate 29581) 1 192 (-19) := checked (by decide +kernel)
private theorem s29581x1_2 : Sum (candidate 29581) 193 48 (-1142) := checked (by decide +kernel)
private theorem s29581x0_2 : Sum (candidate 29581) 1 240 (-1161) := join (a:=1) (n:=192) (m:=48) (z:=(-19)) (w:=(-1142)) s29581x0_1 s29581x1_2
private theorem p29581x0_1 : Sum (page 29581) 0 32 31109 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29581x1_2 : Sum (page 29581) 32 32 (-25125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29581x0_2 : Sum (page 29581) 0 64 5984 := join (a:=0) (n:=32) (m:=32) (z:=31109) (w:=(-25125)) p29581x0_1 p29581x1_2
private theorem p29581x2_3 : Sum (page 29581) 64 32 (-32037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29581x3_4 : Sum (page 29581) 96 32 22759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29581x4_5 : Sum (page 29581) 128 9 (-14744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29581x3_5 : Sum (page 29581) 96 41 8015 := join (a:=96) (n:=32) (m:=9) (z:=22759) (w:=(-14744)) p29581x3_4 p29581x4_5
private theorem p29581x2_5 : Sum (page 29581) 64 73 (-24022) := join (a:=64) (n:=32) (m:=41) (z:=(-32037)) (w:=8015) p29581x2_3 p29581x3_5
private theorem p29581x0_5 : Sum (page 29581) 0 137 (-18038) := join (a:=0) (n:=64) (m:=73) (z:=5984) (w:=(-24022)) p29581x0_2 p29581x2_5
private theorem r29581 : Mixed 29581 29582 := rect_one (certify (K:=240) (blocks:=137) (s:=(-1161)) (t:=(-18038)) (by decide +kernel) s29581x0_2 p29581x0_5 (by decide +kernel))
private theorem g29581 : Mixed 29582 29587 := from_sparse (skip_interval (n:=5) (w:=0x2028401202) (by decide +kernel))
private theorem s29587x0_1 : Sum (candidate 29587) 1 192 (-74) := checked (by decide +kernel)
private theorem s29587x1_2 : Sum (candidate 29587) 193 48 (-1167) := checked (by decide +kernel)
private theorem s29587x0_2 : Sum (candidate 29587) 1 240 (-1241) := join (a:=1) (n:=192) (m:=48) (z:=(-74)) (w:=(-1167)) s29587x0_1 s29587x1_2
private theorem p29587x0_1 : Sum (page 29587) 0 32 31125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29587x1_2 : Sum (page 29587) 32 32 (-25082) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29587x0_2 : Sum (page 29587) 0 64 6043 := join (a:=0) (n:=32) (m:=32) (z:=31125) (w:=(-25082)) p29587x0_1 p29587x1_2
private theorem p29587x2_3 : Sum (page 29587) 64 32 (-32014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29587x3_4 : Sum (page 29587) 96 32 22753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29587x4_5 : Sum (page 29587) 128 9 (-14740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29587x3_5 : Sum (page 29587) 96 41 8013 := join (a:=96) (n:=32) (m:=9) (z:=22753) (w:=(-14740)) p29587x3_4 p29587x4_5
private theorem p29587x2_5 : Sum (page 29587) 64 73 (-24001) := join (a:=64) (n:=32) (m:=41) (z:=(-32014)) (w:=8013) p29587x2_3 p29587x3_5
private theorem p29587x0_5 : Sum (page 29587) 0 137 (-17958) := join (a:=0) (n:=64) (m:=73) (z:=6043) (w:=(-24001)) p29587x0_2 p29587x2_5
private theorem r29587 : Mixed 29587 29588 := rect_one (certify (K:=240) (blocks:=137) (s:=(-1241)) (t:=(-17958)) (by decide +kernel) s29587x0_2 p29587x0_5 (by decide +kernel))
private theorem g29587 : Mixed 29588 29599 := from_sparse (skip_interval (n:=11) (w:=0x8220401808ca083f8080604) (by decide +kernel))
private theorem s29599x0_1 : Sum (candidate 29599) 1 192 (-103) := checked (by decide +kernel)
private theorem s29599x1_2 : Sum (candidate 29599) 193 48 (-1172) := checked (by decide +kernel)
private theorem s29599x0_2 : Sum (candidate 29599) 1 240 (-1275) := join (a:=1) (n:=192) (m:=48) (z:=(-103)) (w:=(-1172)) s29599x0_1 s29599x1_2
private theorem p29599x0_1 : Sum (page 29599) 0 32 31155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29599x1_2 : Sum (page 29599) 32 32 (-25116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29599x0_2 : Sum (page 29599) 0 64 6039 := join (a:=0) (n:=32) (m:=32) (z:=31155) (w:=(-25116)) p29599x0_1 p29599x1_2
private theorem p29599x2_3 : Sum (page 29599) 64 32 (-31975) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29599x3_4 : Sum (page 29599) 96 32 22745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29599x4_5 : Sum (page 29599) 128 9 (-14733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29599x3_5 : Sum (page 29599) 96 41 8012 := join (a:=96) (n:=32) (m:=9) (z:=22745) (w:=(-14733)) p29599x3_4 p29599x4_5
private theorem p29599x2_5 : Sum (page 29599) 64 73 (-23963) := join (a:=64) (n:=32) (m:=41) (z:=(-31975)) (w:=8012) p29599x2_3 p29599x3_5
private theorem p29599x0_5 : Sum (page 29599) 0 137 (-17924) := join (a:=0) (n:=64) (m:=73) (z:=6039) (w:=(-23963)) p29599x0_2 p29599x2_5
private theorem r29599 : Mixed 29599 29600 := rect_one (certify (K:=240) (blocks:=137) (s:=(-1275)) (t:=(-17924)) (by decide +kernel) s29599x0_2 p29599x0_5 (by decide +kernel))
private theorem g29599 : Mixed 29600 29611 := from_sparse (skip_interval (n:=11) (w:=0x83a08018080a04038081220) (by decide +kernel))
private theorem s29611x0_1 : Sum (candidate 29611) 1 192 (-46) := checked (by decide +kernel)
private theorem s29611x1_2 : Sum (candidate 29611) 193 48 (-1155) := checked (by decide +kernel)
private theorem s29611x0_2 : Sum (candidate 29611) 1 240 (-1201) := join (a:=1) (n:=192) (m:=48) (z:=(-46)) (w:=(-1155)) s29611x0_1 s29611x1_2
private theorem p29611x0_1 : Sum (page 29611) 0 32 31072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29611x1_2 : Sum (page 29611) 32 32 (-25002) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29611x0_2 : Sum (page 29611) 0 64 6070 := join (a:=0) (n:=32) (m:=32) (z:=31072) (w:=(-25002)) p29611x0_1 p29611x1_2
private theorem p29611x2_3 : Sum (page 29611) 64 32 (-32027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29611x3_4 : Sum (page 29611) 96 32 22692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29611x4_5 : Sum (page 29611) 128 9 (-14733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29611x3_5 : Sum (page 29611) 96 41 7959 := join (a:=96) (n:=32) (m:=9) (z:=22692) (w:=(-14733)) p29611x3_4 p29611x4_5
private theorem p29611x2_5 : Sum (page 29611) 64 73 (-24068) := join (a:=64) (n:=32) (m:=41) (z:=(-32027)) (w:=7959) p29611x2_3 p29611x3_5
private theorem p29611x0_5 : Sum (page 29611) 0 137 (-17998) := join (a:=0) (n:=64) (m:=73) (z:=6070) (w:=(-24068)) p29611x0_2 p29611x2_5
private theorem r29611 : Mixed 29611 29612 := rect_one (certify (K:=240) (blocks:=137) (s:=(-1201)) (t:=(-17998)) (by decide +kernel) s29611x0_2 p29611x0_5 (by decide +kernel))
private theorem g29611 : Mixed 29612 29629 := from_sparse (skip_interval (n:=17) (w:=0x40680806080580826040d8080e10028080604) (by decide +kernel))
private theorem s29629x0_1 : Sum (candidate 29629) 1 192 (-7) := checked (by decide +kernel)
private theorem s29629x1_2 : Sum (candidate 29629) 193 48 (-1181) := checked (by decide +kernel)
private theorem s29629x0_2 : Sum (candidate 29629) 1 240 (-1188) := join (a:=1) (n:=192) (m:=48) (z:=(-7)) (w:=(-1181)) s29629x0_1 s29629x1_2
private theorem p29629x0_1 : Sum (page 29629) 0 32 31081 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29629x1_2 : Sum (page 29629) 32 32 (-25086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29629x0_2 : Sum (page 29629) 0 64 5995 := join (a:=0) (n:=32) (m:=32) (z:=31081) (w:=(-25086)) p29629x0_1 p29629x1_2
private theorem p29629x2_3 : Sum (page 29629) 64 32 (-31939) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29629x3_4 : Sum (page 29629) 96 32 22675 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29629x4_5 : Sum (page 29629) 128 9 (-14742) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29629x3_5 : Sum (page 29629) 96 41 7933 := join (a:=96) (n:=32) (m:=9) (z:=22675) (w:=(-14742)) p29629x3_4 p29629x4_5
private theorem p29629x2_5 : Sum (page 29629) 64 73 (-24006) := join (a:=64) (n:=32) (m:=41) (z:=(-31939)) (w:=7933) p29629x2_3 p29629x3_5
private theorem p29629x0_5 : Sum (page 29629) 0 137 (-18011) := join (a:=0) (n:=64) (m:=73) (z:=5995) (w:=(-24006)) p29629x0_2 p29629x2_5
private theorem r29629 : Mixed 29629 29630 := rect_one (certify (K:=240) (blocks:=137) (s:=(-1188)) (t:=(-18011)) (by decide +kernel) s29629x0_2 p29629x0_5 (by decide +kernel))
private theorem g29629 : Mixed 29630 29633 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s29633x0_1 : Sum (candidate 29633) 1 192 72 := checked (by decide +kernel)
private theorem s29633x1_2 : Sum (candidate 29633) 193 48 (-1172) := checked (by decide +kernel)
private theorem s29633x0_2 : Sum (candidate 29633) 1 240 (-1100) := join (a:=1) (n:=192) (m:=48) (z:=72) (w:=(-1172)) s29633x0_1 s29633x1_2
private theorem p29633x0_1 : Sum (page 29633) 0 32 31092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29633x1_2 : Sum (page 29633) 32 32 (-25085) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29633x0_2 : Sum (page 29633) 0 64 6007 := join (a:=0) (n:=32) (m:=32) (z:=31092) (w:=(-25085)) p29633x0_1 p29633x1_2
private theorem p29633x2_3 : Sum (page 29633) 64 32 (-31967) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29633x3_4 : Sum (page 29633) 96 32 22602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29633x4_5 : Sum (page 29633) 128 9 (-14741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29633x3_5 : Sum (page 29633) 96 41 7861 := join (a:=96) (n:=32) (m:=9) (z:=22602) (w:=(-14741)) p29633x3_4 p29633x4_5
private theorem p29633x2_5 : Sum (page 29633) 64 73 (-24106) := join (a:=64) (n:=32) (m:=41) (z:=(-31967)) (w:=7861) p29633x2_3 p29633x3_5
private theorem p29633x0_5 : Sum (page 29633) 0 137 (-18099) := join (a:=0) (n:=64) (m:=73) (z:=6007) (w:=(-24106)) p29633x0_2 p29633x2_5
private theorem r29633 : Mixed 29633 29634 := rect_one (certify (K:=240) (blocks:=137) (s:=(-1100)) (t:=(-18099)) (by decide +kernel) s29633x0_2 p29633x0_5 (by decide +kernel))
private theorem g29633 : Mixed 29634 29641 := from_sparse (skip_interval (n:=7) (w:=0x20d602048100a02) (by decide +kernel))
private theorem s29641x0_1 : Sum (candidate 29641) 1 192 15 := checked (by decide +kernel)
private theorem s29641x1_2 : Sum (candidate 29641) 193 48 (-1202) := checked (by decide +kernel)
private theorem s29641x0_2 : Sum (candidate 29641) 1 240 (-1187) := join (a:=1) (n:=192) (m:=48) (z:=15) (w:=(-1202)) s29641x0_1 s29641x1_2
private theorem p29641x0_1 : Sum (page 29641) 0 32 31072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29641x1_2 : Sum (page 29641) 32 32 (-25015) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29641x0_2 : Sum (page 29641) 0 64 6057 := join (a:=0) (n:=32) (m:=32) (z:=31072) (w:=(-25015)) p29641x0_1 p29641x1_2
private theorem p29641x2_3 : Sum (page 29641) 64 32 (-31911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29641x3_4 : Sum (page 29641) 96 32 22607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29641x4_5 : Sum (page 29641) 128 9 (-14765) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29641x3_5 : Sum (page 29641) 96 41 7842 := join (a:=96) (n:=32) (m:=9) (z:=22607) (w:=(-14765)) p29641x3_4 p29641x4_5
private theorem p29641x2_5 : Sum (page 29641) 64 73 (-24069) := join (a:=64) (n:=32) (m:=41) (z:=(-31911)) (w:=7842) p29641x2_3 p29641x3_5
private theorem p29641x0_5 : Sum (page 29641) 0 137 (-18012) := join (a:=0) (n:=64) (m:=73) (z:=6057) (w:=(-24069)) p29641x0_2 p29641x2_5
private theorem r29641 : Mixed 29641 29642 := rect_one (certify (K:=240) (blocks:=137) (s:=(-1187)) (t:=(-18012)) (by decide +kernel) s29641x0_2 p29641x0_5 (by decide +kernel))
private theorem g29641 : Mixed 29642 29663 := from_sparse (skip_interval (n:=21) (w:=0x2018100e02178201202068112a02018402e02028100602) (by decide +kernel))
private theorem s29663x0_1 : Sum (candidate 29663) 1 192 55 := checked (by decide +kernel)
private theorem s29663x1_2 : Sum (candidate 29663) 193 48 (-1235) := checked (by decide +kernel)
private theorem s29663x0_2 : Sum (candidate 29663) 1 240 (-1180) := join (a:=1) (n:=192) (m:=48) (z:=55) (w:=(-1235)) s29663x0_1 s29663x1_2
private theorem p29663x0_1 : Sum (page 29663) 0 32 31051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29663x1_2 : Sum (page 29663) 32 32 (-25069) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29663x0_2 : Sum (page 29663) 0 64 5982 := join (a:=0) (n:=32) (m:=32) (z:=31051) (w:=(-25069)) p29663x0_1 p29663x1_2
private theorem p29663x2_3 : Sum (page 29663) 64 32 (-31943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29663x3_4 : Sum (page 29663) 96 32 22696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29663x4_5 : Sum (page 29663) 128 9 (-14754) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29663x3_5 : Sum (page 29663) 96 41 7942 := join (a:=96) (n:=32) (m:=9) (z:=22696) (w:=(-14754)) p29663x3_4 p29663x4_5
private theorem p29663x2_5 : Sum (page 29663) 64 73 (-24001) := join (a:=64) (n:=32) (m:=41) (z:=(-31943)) (w:=7942) p29663x2_3 p29663x3_5
private theorem p29663x0_5 : Sum (page 29663) 0 137 (-18019) := join (a:=0) (n:=64) (m:=73) (z:=5982) (w:=(-24001)) p29663x0_2 p29663x2_5
private theorem r29663 : Mixed 29663 29664 := rect_one (certify (K:=240) (blocks:=137) (s:=(-1180)) (t:=(-18019)) (by decide +kernel) s29663x0_2 p29663x0_5 (by decide +kernel))
private theorem g29663 : Mixed 29664 29669 := from_sparse (skip_interval (n:=5) (w:=0x4018080a20) (by decide +kernel))
private theorem s29669x0_1 : Sum (candidate 29669) 1 192 60 := checked (by decide +kernel)
private theorem s29669x1_2 : Sum (candidate 29669) 193 48 (-1245) := checked (by decide +kernel)
private theorem s29669x0_2 : Sum (candidate 29669) 1 240 (-1185) := join (a:=1) (n:=192) (m:=48) (z:=60) (w:=(-1245)) s29669x0_1 s29669x1_2
private theorem p29669x0_1 : Sum (page 29669) 0 32 31035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29669x1_2 : Sum (page 29669) 32 32 (-25005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29669x0_2 : Sum (page 29669) 0 64 6030 := join (a:=0) (n:=32) (m:=32) (z:=31035) (w:=(-25005)) p29669x0_1 p29669x1_2
private theorem p29669x2_3 : Sum (page 29669) 64 32 (-31930) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29669x3_4 : Sum (page 29669) 96 32 22644 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29669x4_5 : Sum (page 29669) 128 9 (-14758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29669x3_5 : Sum (page 29669) 96 41 7886 := join (a:=96) (n:=32) (m:=9) (z:=22644) (w:=(-14758)) p29669x3_4 p29669x4_5
private theorem p29669x2_5 : Sum (page 29669) 64 73 (-24044) := join (a:=64) (n:=32) (m:=41) (z:=(-31930)) (w:=7886) p29669x2_3 p29669x3_5
private theorem p29669x0_5 : Sum (page 29669) 0 137 (-18014) := join (a:=0) (n:=64) (m:=73) (z:=6030) (w:=(-24044)) p29669x0_2 p29669x2_5
private theorem r29669 : Mixed 29669 29670 := rect_one (certify (K:=240) (blocks:=137) (s:=(-1185)) (t:=(-18014)) (by decide +kernel) s29669x0_2 p29669x0_5 (by decide +kernel))
private theorem g29669 : Mixed 29670 29671 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s29671x0_1 : Sum (candidate 29671) 1 192 62 := checked (by decide +kernel)
private theorem s29671x1_2 : Sum (candidate 29671) 193 48 (-1222) := checked (by decide +kernel)
private theorem s29671x0_2 : Sum (candidate 29671) 1 240 (-1160) := join (a:=1) (n:=192) (m:=48) (z:=62) (w:=(-1222)) s29671x0_1 s29671x1_2
private theorem p29671x0_1 : Sum (page 29671) 0 32 31029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29671x1_2 : Sum (page 29671) 32 32 (-24996) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29671x0_2 : Sum (page 29671) 0 64 6033 := join (a:=0) (n:=32) (m:=32) (z:=31029) (w:=(-24996)) p29671x0_1 p29671x1_2
private theorem p29671x2_3 : Sum (page 29671) 64 32 (-31971) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29671x3_4 : Sum (page 29671) 96 32 22659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29671x4_5 : Sum (page 29671) 128 9 (-14760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29671x3_5 : Sum (page 29671) 96 41 7899 := join (a:=96) (n:=32) (m:=9) (z:=22659) (w:=(-14760)) p29671x3_4 p29671x4_5
private theorem p29671x2_5 : Sum (page 29671) 64 73 (-24072) := join (a:=64) (n:=32) (m:=41) (z:=(-31971)) (w:=7899) p29671x2_3 p29671x3_5
private theorem p29671x0_5 : Sum (page 29671) 0 137 (-18039) := join (a:=0) (n:=64) (m:=73) (z:=6033) (w:=(-24072)) p29671x0_2 p29671x2_5
private theorem r29671 : Mixed 29671 29672 := rect_one (certify (K:=240) (blocks:=137) (s:=(-1160)) (t:=(-18039)) (by decide +kernel) s29671x0_2 p29671x0_5 (by decide +kernel))
private theorem g29671 : Mixed 29672 29683 := from_sparse (skip_interval (n:=11) (w:=0x886100180876040c8083608) (by decide +kernel))
private theorem s29683x0_1 : Sum (candidate 29683) 1 192 14 := checked (by decide +kernel)
private theorem s29683x1_2 : Sum (candidate 29683) 193 48 (-1210) := checked (by decide +kernel)
private theorem s29683x0_2 : Sum (candidate 29683) 1 240 (-1196) := join (a:=1) (n:=192) (m:=48) (z:=14) (w:=(-1210)) s29683x0_1 s29683x1_2
private theorem p29683x0_1 : Sum (page 29683) 0 32 31032 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29683x1_2 : Sum (page 29683) 32 32 (-25027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29683x0_2 : Sum (page 29683) 0 64 6005 := join (a:=0) (n:=32) (m:=32) (z:=31032) (w:=(-25027)) p29683x0_1 p29683x1_2
private theorem p29683x2_3 : Sum (page 29683) 64 32 (-31920) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29683x3_4 : Sum (page 29683) 96 32 22662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29683x4_5 : Sum (page 29683) 128 9 (-14750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29683x3_5 : Sum (page 29683) 96 41 7912 := join (a:=96) (n:=32) (m:=9) (z:=22662) (w:=(-14750)) p29683x3_4 p29683x4_5
private theorem p29683x2_5 : Sum (page 29683) 64 73 (-24008) := join (a:=64) (n:=32) (m:=41) (z:=(-31920)) (w:=7912) p29683x2_3 p29683x3_5
private theorem p29683x0_5 : Sum (page 29683) 0 137 (-18003) := join (a:=0) (n:=64) (m:=73) (z:=6005) (w:=(-24008)) p29683x0_2 p29683x2_5
private theorem r29683 : Mixed 29683 29684 := rect_one (certify (K:=240) (blocks:=137) (s:=(-1196)) (t:=(-18003)) (by decide +kernel) s29683x0_2 p29683x0_5 (by decide +kernel))
private theorem g29683 : Mixed 29684 29717 := from_sparse (skip_interval (n:=33) (w:=0x40180856100580812041e8080a08018080e0408808061d028082e04048081608038080604) (by decide +kernel))
private theorem s29717x0_1 : Sum (candidate 29717) 1 192 (-16) := checked (by decide +kernel)
private theorem s29717x1_2 : Sum (candidate 29717) 193 49 (-1436) := checked (by decide +kernel)
private theorem s29717x0_2 : Sum (candidate 29717) 1 241 (-1452) := join (a:=1) (n:=192) (m:=49) (z:=(-16)) (w:=(-1436)) s29717x0_1 s29717x1_2
private theorem p29717x0_1 : Sum (page 29717) 0 32 31055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29717x1_2 : Sum (page 29717) 32 32 (-25007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29717x0_2 : Sum (page 29717) 0 64 6048 := join (a:=0) (n:=32) (m:=32) (z:=31055) (w:=(-25007)) p29717x0_1 p29717x1_2
private theorem p29717x2_3 : Sum (page 29717) 64 32 (-31824) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29717x3_4 : Sum (page 29717) 96 32 22607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29717x4_5 : Sum (page 29717) 128 8 (-18273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29717x3_5 : Sum (page 29717) 96 40 4334 := join (a:=96) (n:=32) (m:=8) (z:=22607) (w:=(-18273)) p29717x3_4 p29717x4_5
private theorem p29717x2_5 : Sum (page 29717) 64 72 (-27490) := join (a:=64) (n:=32) (m:=40) (z:=(-31824)) (w:=4334) p29717x2_3 p29717x3_5
private theorem p29717x0_5 : Sum (page 29717) 0 136 (-21442) := join (a:=0) (n:=64) (m:=72) (z:=6048) (w:=(-27490)) p29717x0_2 p29717x2_5
private theorem r29717 : Mixed 29717 29718 := rect_one (certify (K:=241) (blocks:=136) (s:=(-1452)) (t:=(-21442)) (by decide +kernel) s29717x0_2 p29717x0_5 (by decide +kernel))
private theorem g29717 : Mixed 29718 29723 := from_sparse (skip_interval (n:=5) (w:=0x201820e202) (by decide +kernel))
private theorem s29723x0_1 : Sum (candidate 29723) 1 192 62 := checked (by decide +kernel)
private theorem s29723x1_2 : Sum (candidate 29723) 193 49 (-1396) := checked (by decide +kernel)
private theorem s29723x0_2 : Sum (candidate 29723) 1 241 (-1334) := join (a:=1) (n:=192) (m:=49) (z:=62) (w:=(-1396)) s29723x0_1 s29723x1_2
private theorem p29723x0_1 : Sum (page 29723) 0 32 30954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29723x1_2 : Sum (page 29723) 32 32 (-24997) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29723x0_2 : Sum (page 29723) 0 64 5957 := join (a:=0) (n:=32) (m:=32) (z:=30954) (w:=(-24997)) p29723x0_1 p29723x1_2
private theorem p29723x2_3 : Sum (page 29723) 64 32 (-31812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29723x3_4 : Sum (page 29723) 96 32 22567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29723x4_5 : Sum (page 29723) 128 8 (-18272) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29723x3_5 : Sum (page 29723) 96 40 4295 := join (a:=96) (n:=32) (m:=8) (z:=22567) (w:=(-18272)) p29723x3_4 p29723x4_5
private theorem p29723x2_5 : Sum (page 29723) 64 72 (-27517) := join (a:=64) (n:=32) (m:=40) (z:=(-31812)) (w:=4295) p29723x2_3 p29723x3_5
private theorem p29723x0_5 : Sum (page 29723) 0 136 (-21560) := join (a:=0) (n:=64) (m:=72) (z:=5957) (w:=(-27517)) p29723x0_2 p29723x2_5
private theorem r29723 : Mixed 29723 29724 := rect_one (certify (K:=241) (blocks:=136) (s:=(-1334)) (t:=(-21560)) (by decide +kernel) s29723x0_2 p29723x0_5 (by decide +kernel))
private theorem g29723 : Mixed 29724 29741 := from_sparse (skip_interval (n:=17) (w:=0x4018090608028080604068080e20288083204) (by decide +kernel))
private theorem s29741x0_1 : Sum (candidate 29741) 1 192 39 := checked (by decide +kernel)
private theorem s29741x1_2 : Sum (candidate 29741) 193 49 (-1466) := checked (by decide +kernel)
private theorem s29741x0_2 : Sum (candidate 29741) 1 241 (-1427) := join (a:=1) (n:=192) (m:=49) (z:=39) (w:=(-1466)) s29741x0_1 s29741x1_2
private theorem p29741x0_1 : Sum (page 29741) 0 32 30979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29741x1_2 : Sum (page 29741) 32 32 (-24933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29741x0_2 : Sum (page 29741) 0 64 6046 := join (a:=0) (n:=32) (m:=32) (z:=30979) (w:=(-24933)) p29741x0_1 p29741x1_2
private theorem p29741x2_3 : Sum (page 29741) 64 32 (-31876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29741x3_4 : Sum (page 29741) 96 32 22610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29741x4_5 : Sum (page 29741) 128 8 (-18247) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29741x3_5 : Sum (page 29741) 96 40 4363 := join (a:=96) (n:=32) (m:=8) (z:=22610) (w:=(-18247)) p29741x3_4 p29741x4_5
private theorem p29741x2_5 : Sum (page 29741) 64 72 (-27513) := join (a:=64) (n:=32) (m:=40) (z:=(-31876)) (w:=4363) p29741x2_3 p29741x3_5
private theorem p29741x0_5 : Sum (page 29741) 0 136 (-21467) := join (a:=0) (n:=64) (m:=72) (z:=6046) (w:=(-27513)) p29741x0_2 p29741x2_5
private theorem r29741 : Mixed 29741 29742 := rect_one (certify (K:=241) (blocks:=136) (s:=(-1427)) (t:=(-21467)) (by decide +kernel) s29741x0_2 p29741x0_5 (by decide +kernel))
private theorem g29741 : Mixed 29742 29753 := from_sparse (skip_interval (n:=11) (w:=0x200602238112e02048406202) (by decide +kernel))
private theorem s29753x0_1 : Sum (candidate 29753) 1 192 (-9) := checked (by decide +kernel)
private theorem s29753x1_2 : Sum (candidate 29753) 193 49 (-1409) := checked (by decide +kernel)
private theorem s29753x0_2 : Sum (candidate 29753) 1 241 (-1418) := join (a:=1) (n:=192) (m:=49) (z:=(-9)) (w:=(-1409)) s29753x0_1 s29753x1_2
private theorem p29753x0_1 : Sum (page 29753) 0 32 30953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29753x1_2 : Sum (page 29753) 32 32 (-24891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29753x0_2 : Sum (page 29753) 0 64 6062 := join (a:=0) (n:=32) (m:=32) (z:=30953) (w:=(-24891)) p29753x0_1 p29753x1_2
private theorem p29753x2_3 : Sum (page 29753) 64 32 (-31915) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29753x3_4 : Sum (page 29753) 96 32 22641 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29753x4_5 : Sum (page 29753) 128 8 (-18264) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29753x3_5 : Sum (page 29753) 96 40 4377 := join (a:=96) (n:=32) (m:=8) (z:=22641) (w:=(-18264)) p29753x3_4 p29753x4_5
private theorem p29753x2_5 : Sum (page 29753) 64 72 (-27538) := join (a:=64) (n:=32) (m:=40) (z:=(-31915)) (w:=4377) p29753x2_3 p29753x3_5
private theorem p29753x0_5 : Sum (page 29753) 0 136 (-21476) := join (a:=0) (n:=64) (m:=72) (z:=6062) (w:=(-27538)) p29753x0_2 p29753x2_5
private theorem r29753 : Mixed 29753 29754 := rect_one (certify (K:=241) (blocks:=136) (s:=(-1418)) (t:=(-21476)) (by decide +kernel) s29753x0_2 p29753x0_5 (by decide +kernel))
private theorem g29753 : Mixed 29754 29759 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s29759x0_1 : Sum (candidate 29759) 1 192 32 := checked (by decide +kernel)
private theorem s29759x1_2 : Sum (candidate 29759) 193 49 (-1408) := checked (by decide +kernel)
private theorem s29759x0_2 : Sum (candidate 29759) 1 241 (-1376) := join (a:=1) (n:=192) (m:=49) (z:=32) (w:=(-1408)) s29759x0_1 s29759x1_2
private theorem p29759x0_1 : Sum (page 29759) 0 32 30943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29759x1_2 : Sum (page 29759) 32 32 (-24939) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29759x0_2 : Sum (page 29759) 0 64 6004 := join (a:=0) (n:=32) (m:=32) (z:=30943) (w:=(-24939)) p29759x0_1 p29759x1_2
private theorem p29759x2_3 : Sum (page 29759) 64 32 (-31865) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29759x3_4 : Sum (page 29759) 96 32 22631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29759x4_5 : Sum (page 29759) 128 8 (-18288) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29759x3_5 : Sum (page 29759) 96 40 4343 := join (a:=96) (n:=32) (m:=8) (z:=22631) (w:=(-18288)) p29759x3_4 p29759x4_5
private theorem p29759x2_5 : Sum (page 29759) 64 72 (-27522) := join (a:=64) (n:=32) (m:=40) (z:=(-31865)) (w:=4343) p29759x2_3 p29759x3_5
private theorem p29759x0_5 : Sum (page 29759) 0 136 (-21518) := join (a:=0) (n:=64) (m:=72) (z:=6004) (w:=(-27522)) p29759x0_2 p29759x2_5
private theorem r29759 : Mixed 29759 29760 := rect_one (certify (K:=241) (blocks:=136) (s:=(-1376)) (t:=(-21518)) (by decide +kernel) s29759x0_2 p29759x0_5 (by decide +kernel))
private theorem g29759 : Mixed 29760 29761 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s29761x0_1 : Sum (candidate 29761) 1 192 52 := checked (by decide +kernel)
private theorem s29761x1_2 : Sum (candidate 29761) 193 49 (-1415) := checked (by decide +kernel)
private theorem s29761x0_2 : Sum (candidate 29761) 1 241 (-1363) := join (a:=1) (n:=192) (m:=49) (z:=52) (w:=(-1415)) s29761x0_1 s29761x1_2
private theorem p29761x0_1 : Sum (page 29761) 0 32 30932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29761x1_2 : Sum (page 29761) 32 32 (-24934) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29761x0_2 : Sum (page 29761) 0 64 5998 := join (a:=0) (n:=32) (m:=32) (z:=30932) (w:=(-24934)) p29761x0_1 p29761x1_2
private theorem p29761x2_3 : Sum (page 29761) 64 32 (-31849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29761x3_4 : Sum (page 29761) 96 32 22603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29761x4_5 : Sum (page 29761) 128 8 (-18283) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29761x3_5 : Sum (page 29761) 96 40 4320 := join (a:=96) (n:=32) (m:=8) (z:=22603) (w:=(-18283)) p29761x3_4 p29761x4_5
private theorem p29761x2_5 : Sum (page 29761) 64 72 (-27529) := join (a:=64) (n:=32) (m:=40) (z:=(-31849)) (w:=4320) p29761x2_3 p29761x3_5
private theorem p29761x0_5 : Sum (page 29761) 0 136 (-21531) := join (a:=0) (n:=64) (m:=72) (z:=5998) (w:=(-27529)) p29761x0_2 p29761x2_5
private theorem r29761 : Mixed 29761 29762 := rect_one (certify (K:=241) (blocks:=136) (s:=(-1363)) (t:=(-21531)) (by decide +kernel) s29761x0_2 p29761x0_5 (by decide +kernel))
private theorem g29761 : Mixed 29762 29789 := from_sparse (skip_interval (n:=27) (w:=0x100602028201a020d810c202058400602098100e0201820ce02028101202) (by decide +kernel))
private theorem s29789x0_1 : Sum (candidate 29789) 1 192 71 := checked (by decide +kernel)
private theorem s29789x1_2 : Sum (candidate 29789) 193 49 (-1458) := checked (by decide +kernel)
private theorem s29789x0_2 : Sum (candidate 29789) 1 241 (-1387) := join (a:=1) (n:=192) (m:=49) (z:=71) (w:=(-1458)) s29789x0_1 s29789x1_2
private theorem p29789x0_1 : Sum (page 29789) 0 32 30936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29789x1_2 : Sum (page 29789) 32 32 (-24898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29789x0_2 : Sum (page 29789) 0 64 6038 := join (a:=0) (n:=32) (m:=32) (z:=30936) (w:=(-24898)) p29789x0_1 p29789x1_2
private theorem p29789x2_3 : Sum (page 29789) 64 32 (-31763) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29789x3_4 : Sum (page 29789) 96 32 22507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29789x4_5 : Sum (page 29789) 128 8 (-18289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29789x3_5 : Sum (page 29789) 96 40 4218 := join (a:=96) (n:=32) (m:=8) (z:=22507) (w:=(-18289)) p29789x3_4 p29789x4_5
private theorem p29789x2_5 : Sum (page 29789) 64 72 (-27545) := join (a:=64) (n:=32) (m:=40) (z:=(-31763)) (w:=4218) p29789x2_3 p29789x3_5
private theorem p29789x0_5 : Sum (page 29789) 0 136 (-21507) := join (a:=0) (n:=64) (m:=72) (z:=6038) (w:=(-27545)) p29789x0_2 p29789x2_5
private theorem r29789 : Mixed 29789 29790 := rect_one (certify (K:=241) (blocks:=136) (s:=(-1387)) (t:=(-21507)) (by decide +kernel) s29789x0_2 p29789x0_5 (by decide +kernel))
private theorem g29789 : Mixed 29790 29791 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s29791x0_1 : Sum (candidate 29791) 1 192 63 := checked (by decide +kernel)
private theorem s29791x1_2 : Sum (candidate 29791) 193 49 (-1473) := checked (by decide +kernel)
private theorem s29791x0_2 : Sum (candidate 29791) 1 241 (-1410) := join (a:=1) (n:=192) (m:=49) (z:=63) (w:=(-1473)) s29791x0_1 s29791x1_2
private theorem p29791x0_1 : Sum (page 29791) 0 32 30833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29791x1_2 : Sum (page 29791) 32 32 (-24827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29791x0_2 : Sum (page 29791) 0 64 6006 := join (a:=0) (n:=32) (m:=32) (z:=30833) (w:=(-24827)) p29791x0_1 p29791x1_2
private theorem p29791x2_3 : Sum (page 29791) 64 32 (-31703) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29791x3_4 : Sum (page 29791) 96 32 22506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29791x4_5 : Sum (page 29791) 128 8 (-18293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29791x3_5 : Sum (page 29791) 96 40 4213 := join (a:=96) (n:=32) (m:=8) (z:=22506) (w:=(-18293)) p29791x3_4 p29791x4_5
private theorem p29791x2_5 : Sum (page 29791) 64 72 (-27490) := join (a:=64) (n:=32) (m:=40) (z:=(-31703)) (w:=4213) p29791x2_3 p29791x3_5
private theorem p29791x0_5 : Sum (page 29791) 0 136 (-21484) := join (a:=0) (n:=64) (m:=72) (z:=6006) (w:=(-27490)) p29791x0_2 p29791x2_5
private theorem r29791 : Mixed 29791 29792 := rect_one (certify (K:=241) (blocks:=136) (s:=(-1410)) (t:=(-21484)) (by decide +kernel) s29791x0_2 p29791x0_5 (by decide +kernel))
private theorem g29791 : Mixed 29792 29803 := from_sparse (skip_interval (n:=11) (w:=0x8220804808a604028080620) (by decide +kernel))
private theorem s29803x0_1 : Sum (candidate 29803) 1 192 127 := checked (by decide +kernel)
private theorem s29803x1_2 : Sum (candidate 29803) 193 48 (-1408) := checked (by decide +kernel)
private theorem s29803x0_2 : Sum (candidate 29803) 1 240 (-1281) := join (a:=1) (n:=192) (m:=48) (z:=127) (w:=(-1408)) s29803x0_1 s29803x1_2
private theorem p29803x0_1 : Sum (page 29803) 0 32 30886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29803x1_2 : Sum (page 29803) 32 32 (-24935) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29803x0_2 : Sum (page 29803) 0 64 5951 := join (a:=0) (n:=32) (m:=32) (z:=30886) (w:=(-24935)) p29803x0_1 p29803x1_2
private theorem p29803x2_3 : Sum (page 29803) 64 32 (-31726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29803x3_4 : Sum (page 29803) 96 32 22543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29803x4_5 : Sum (page 29803) 128 8 (-18286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29803x3_5 : Sum (page 29803) 96 40 4257 := join (a:=96) (n:=32) (m:=8) (z:=22543) (w:=(-18286)) p29803x3_4 p29803x4_5
private theorem p29803x2_5 : Sum (page 29803) 64 72 (-27469) := join (a:=64) (n:=32) (m:=40) (z:=(-31726)) (w:=4257) p29803x2_3 p29803x3_5
private theorem p29803x0_5 : Sum (page 29803) 0 136 (-21518) := join (a:=0) (n:=64) (m:=72) (z:=5951) (w:=(-27469)) p29803x0_2 p29803x2_5
private theorem r29803 : Mixed 29803 29804 := rect_one (certify (K:=240) (blocks:=136) (s:=(-1281)) (t:=(-21518)) (by decide +kernel) s29803x0_2 p29803x0_5 (by decide +kernel))
private theorem g29803 : Mixed 29804 29819 := from_sparse (skip_interval (n:=15) (w:=0x81208028080e04018081a10148080604) (by decide +kernel))
private theorem s29819x0_1 : Sum (candidate 29819) 1 192 201 := checked (by decide +kernel)
private theorem s29819x1_2 : Sum (candidate 29819) 193 48 (-1420) := checked (by decide +kernel)
private theorem s29819x0_2 : Sum (candidate 29819) 1 240 (-1219) := join (a:=1) (n:=192) (m:=48) (z:=201) (w:=(-1420)) s29819x0_1 s29819x1_2
private theorem p29819x0_1 : Sum (page 29819) 0 32 30895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29819x1_2 : Sum (page 29819) 32 32 (-24861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29819x0_2 : Sum (page 29819) 0 64 6034 := join (a:=0) (n:=32) (m:=32) (z:=30895) (w:=(-24861)) p29819x0_1 p29819x1_2
private theorem p29819x2_3 : Sum (page 29819) 64 32 (-31842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29819x3_4 : Sum (page 29819) 96 32 22454 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29819x4_5 : Sum (page 29819) 128 8 (-18226) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29819x3_5 : Sum (page 29819) 96 40 4228 := join (a:=96) (n:=32) (m:=8) (z:=22454) (w:=(-18226)) p29819x3_4 p29819x4_5
private theorem p29819x2_5 : Sum (page 29819) 64 72 (-27614) := join (a:=64) (n:=32) (m:=40) (z:=(-31842)) (w:=4228) p29819x2_3 p29819x3_5
private theorem p29819x0_5 : Sum (page 29819) 0 136 (-21580) := join (a:=0) (n:=64) (m:=72) (z:=6034) (w:=(-27614)) p29819x0_2 p29819x2_5
private theorem r29819 : Mixed 29819 29820 := rect_one (certify (K:=240) (blocks:=136) (s:=(-1219)) (t:=(-21580)) (by decide +kernel) s29819x0_2 p29819x0_5 (by decide +kernel))
private theorem g29819 : Mixed 29820 29833 := from_sparse (skip_interval (n:=13) (w:=0x80b8080604038083280018081604) (by decide +kernel))
private theorem s29833x0_1 : Sum (candidate 29833) 1 192 149 := checked (by decide +kernel)
private theorem s29833x1_2 : Sum (candidate 29833) 193 48 (-1442) := checked (by decide +kernel)
private theorem s29833x0_2 : Sum (candidate 29833) 1 240 (-1293) := join (a:=1) (n:=192) (m:=48) (z:=149) (w:=(-1442)) s29833x0_1 s29833x1_2
private theorem p29833x0_1 : Sum (page 29833) 0 32 30831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29833x1_2 : Sum (page 29833) 32 32 (-24886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29833x0_2 : Sum (page 29833) 0 64 5945 := join (a:=0) (n:=32) (m:=32) (z:=30831) (w:=(-24886)) p29833x0_1 p29833x1_2
private theorem p29833x2_3 : Sum (page 29833) 64 32 (-31762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29833x3_4 : Sum (page 29833) 96 32 22504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29833x4_5 : Sum (page 29833) 128 8 (-18193) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29833x3_5 : Sum (page 29833) 96 40 4311 := join (a:=96) (n:=32) (m:=8) (z:=22504) (w:=(-18193)) p29833x3_4 p29833x4_5
private theorem p29833x2_5 : Sum (page 29833) 64 72 (-27451) := join (a:=64) (n:=32) (m:=40) (z:=(-31762)) (w:=4311) p29833x2_3 p29833x3_5
private theorem p29833x0_5 : Sum (page 29833) 0 136 (-21506) := join (a:=0) (n:=64) (m:=72) (z:=5945) (w:=(-27451)) p29833x0_2 p29833x2_5
private theorem r29833 : Mixed 29833 29834 := rect_one (certify (K:=240) (blocks:=136) (s:=(-1293)) (t:=(-21506)) (by decide +kernel) s29833x0_2 p29833x0_5 (by decide +kernel))
private theorem g29833 : Mixed 29834 29837 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s29837x0_1 : Sum (candidate 29837) 1 192 101 := checked (by decide +kernel)
private theorem s29837x1_2 : Sum (candidate 29837) 193 48 (-1449) := checked (by decide +kernel)
private theorem s29837x0_2 : Sum (candidate 29837) 1 240 (-1348) := join (a:=1) (n:=192) (m:=48) (z:=101) (w:=(-1449)) s29837x0_1 s29837x1_2
private theorem p29837x0_1 : Sum (page 29837) 0 32 30849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29837x1_2 : Sum (page 29837) 32 32 (-24840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29837x0_2 : Sum (page 29837) 0 64 6009 := join (a:=0) (n:=32) (m:=32) (z:=30849) (w:=(-24840)) p29837x0_1 p29837x1_2
private theorem p29837x2_3 : Sum (page 29837) 64 32 (-31779) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29837x3_4 : Sum (page 29837) 96 32 22528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29837x4_5 : Sum (page 29837) 128 8 (-18209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29837x3_5 : Sum (page 29837) 96 40 4319 := join (a:=96) (n:=32) (m:=8) (z:=22528) (w:=(-18209)) p29837x3_4 p29837x4_5
private theorem p29837x2_5 : Sum (page 29837) 64 72 (-27460) := join (a:=64) (n:=32) (m:=40) (z:=(-31779)) (w:=4319) p29837x2_3 p29837x3_5
private theorem p29837x0_5 : Sum (page 29837) 0 136 (-21451) := join (a:=0) (n:=64) (m:=72) (z:=6009) (w:=(-27460)) p29837x0_2 p29837x2_5
private theorem r29837 : Mixed 29837 29838 := rect_one (certify (K:=240) (blocks:=136) (s:=(-1348)) (t:=(-21451)) (by decide +kernel) s29837x0_2 p29837x0_5 (by decide +kernel))
private theorem g29837 : Mixed 29838 29851 := from_sparse (skip_interval (n:=13) (w:=0x2098200602028101602018406a02) (by decide +kernel))
private theorem s29851x0_1 : Sum (candidate 29851) 1 192 61 := checked (by decide +kernel)
private theorem s29851x1_2 : Sum (candidate 29851) 193 48 (-1497) := checked (by decide +kernel)
private theorem s29851x0_2 : Sum (candidate 29851) 1 240 (-1436) := join (a:=1) (n:=192) (m:=48) (z:=61) (w:=(-1497)) s29851x0_1 s29851x1_2
private theorem p29851x0_1 : Sum (page 29851) 0 32 30803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29851x1_2 : Sum (page 29851) 32 32 (-24845) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29851x0_2 : Sum (page 29851) 0 64 5958 := join (a:=0) (n:=32) (m:=32) (z:=30803) (w:=(-24845)) p29851x0_1 p29851x1_2
private theorem p29851x2_3 : Sum (page 29851) 64 32 (-31709) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29851x3_4 : Sum (page 29851) 96 32 22580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29851x4_5 : Sum (page 29851) 128 8 (-18192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29851x3_5 : Sum (page 29851) 96 40 4388 := join (a:=96) (n:=32) (m:=8) (z:=22580) (w:=(-18192)) p29851x3_4 p29851x4_5
private theorem p29851x2_5 : Sum (page 29851) 64 72 (-27321) := join (a:=64) (n:=32) (m:=40) (z:=(-31709)) (w:=4388) p29851x2_3 p29851x3_5
private theorem p29851x0_5 : Sum (page 29851) 0 136 (-21363) := join (a:=0) (n:=64) (m:=72) (z:=5958) (w:=(-27321)) p29851x0_2 p29851x2_5
private theorem r29851 : Mixed 29851 29852 := rect_one (certify (K:=240) (blocks:=136) (s:=(-1436)) (t:=(-21363)) (by decide +kernel) s29851x0_2 p29851x0_5 (by decide +kernel))
private theorem g29851 : Mixed 29852 29863 := from_sparse (skip_interval (n:=11) (w:=0x81a04018089220028081204) (by decide +kernel))
private theorem s29863x0_1 : Sum (candidate 29863) 1 192 (-16) := checked (by decide +kernel)
private theorem s29863x1_2 : Sum (candidate 29863) 193 48 (-1486) := checked (by decide +kernel)
private theorem s29863x0_2 : Sum (candidate 29863) 1 240 (-1502) := join (a:=1) (n:=192) (m:=48) (z:=(-16)) (w:=(-1486)) s29863x0_1 s29863x1_2
private theorem p29863x0_1 : Sum (page 29863) 0 32 30836 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29863x1_2 : Sum (page 29863) 32 32 (-24841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29863x0_2 : Sum (page 29863) 0 64 5995 := join (a:=0) (n:=32) (m:=32) (z:=30836) (w:=(-24841)) p29863x0_1 p29863x1_2
private theorem p29863x2_3 : Sum (page 29863) 64 32 (-31684) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29863x3_4 : Sum (page 29863) 96 32 22570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29863x4_5 : Sum (page 29863) 128 8 (-18178) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29863x3_5 : Sum (page 29863) 96 40 4392 := join (a:=96) (n:=32) (m:=8) (z:=22570) (w:=(-18178)) p29863x3_4 p29863x4_5
private theorem p29863x2_5 : Sum (page 29863) 64 72 (-27292) := join (a:=64) (n:=32) (m:=40) (z:=(-31684)) (w:=4392) p29863x2_3 p29863x3_5
private theorem p29863x0_5 : Sum (page 29863) 0 136 (-21297) := join (a:=0) (n:=64) (m:=72) (z:=5995) (w:=(-27292)) p29863x0_2 p29863x2_5
private theorem r29863 : Mixed 29863 29864 := rect_one (certify (K:=240) (blocks:=136) (s:=(-1502)) (t:=(-21297)) (by decide +kernel) s29863x0_2 p29863x0_5 (by decide +kernel))
private theorem g29863 : Mixed 29864 29867 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s29867x0_1 : Sum (candidate 29867) 1 192 43 := checked (by decide +kernel)
private theorem s29867x1_2 : Sum (candidate 29867) 193 48 (-1491) := checked (by decide +kernel)
private theorem s29867x0_2 : Sum (candidate 29867) 1 240 (-1448) := join (a:=1) (n:=192) (m:=48) (z:=43) (w:=(-1491)) s29867x0_1 s29867x1_2
private theorem p29867x0_1 : Sum (page 29867) 0 32 30807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29867x1_2 : Sum (page 29867) 32 32 (-24822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29867x0_2 : Sum (page 29867) 0 64 5985 := join (a:=0) (n:=32) (m:=32) (z:=30807) (w:=(-24822)) p29867x0_1 p29867x1_2
private theorem p29867x2_3 : Sum (page 29867) 64 32 (-31704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29867x3_4 : Sum (page 29867) 96 32 22560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29867x4_5 : Sum (page 29867) 128 8 (-18192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29867x3_5 : Sum (page 29867) 96 40 4368 := join (a:=96) (n:=32) (m:=8) (z:=22560) (w:=(-18192)) p29867x3_4 p29867x4_5
private theorem p29867x2_5 : Sum (page 29867) 64 72 (-27336) := join (a:=64) (n:=32) (m:=40) (z:=(-31704)) (w:=4368) p29867x2_3 p29867x3_5
private theorem p29867x0_5 : Sum (page 29867) 0 136 (-21351) := join (a:=0) (n:=64) (m:=72) (z:=5985) (w:=(-27336)) p29867x0_2 p29867x2_5
private theorem r29867 : Mixed 29867 29868 := rect_one (certify (K:=240) (blocks:=136) (s:=(-1448)) (t:=(-21351)) (by decide +kernel) s29867x0_2 p29867x0_5 (by decide +kernel))
private theorem g29867 : Mixed 29868 29873 := from_sparse (skip_interval (n:=5) (w:=0x10048080e04) (by decide +kernel))
private theorem s29873x0_1 : Sum (candidate 29873) 1 192 27 := checked (by decide +kernel)
private theorem s29873x1_2 : Sum (candidate 29873) 193 48 (-1451) := checked (by decide +kernel)
private theorem s29873x0_2 : Sum (candidate 29873) 1 240 (-1424) := join (a:=1) (n:=192) (m:=48) (z:=27) (w:=(-1451)) s29873x0_1 s29873x1_2
private theorem p29873x0_1 : Sum (page 29873) 0 32 30843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29873x1_2 : Sum (page 29873) 32 32 (-24829) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29873x0_2 : Sum (page 29873) 0 64 6014 := join (a:=0) (n:=32) (m:=32) (z:=30843) (w:=(-24829)) p29873x0_1 p29873x1_2
private theorem p29873x2_3 : Sum (page 29873) 64 32 (-31699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29873x3_4 : Sum (page 29873) 96 32 22505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29873x4_5 : Sum (page 29873) 128 8 (-18195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29873x3_5 : Sum (page 29873) 96 40 4310 := join (a:=96) (n:=32) (m:=8) (z:=22505) (w:=(-18195)) p29873x3_4 p29873x4_5
private theorem p29873x2_5 : Sum (page 29873) 64 72 (-27389) := join (a:=64) (n:=32) (m:=40) (z:=(-31699)) (w:=4310) p29873x2_3 p29873x3_5
private theorem p29873x0_5 : Sum (page 29873) 0 136 (-21375) := join (a:=0) (n:=64) (m:=72) (z:=6014) (w:=(-27389)) p29873x0_2 p29873x2_5
private theorem r29873 : Mixed 29873 29874 := rect_one (certify (K:=240) (blocks:=136) (s:=(-1424)) (t:=(-21375)) (by decide +kernel) s29873x0_2 p29873x0_5 (by decide +kernel))
private theorem g29873 : Mixed 29874 29879 := from_sparse (skip_interval (n:=5) (w:=0x201810fa02) (by decide +kernel))
private theorem s29879x0_1 : Sum (candidate 29879) 1 192 121 := checked (by decide +kernel)
private theorem s29879x1_2 : Sum (candidate 29879) 193 48 (-1470) := checked (by decide +kernel)
private theorem s29879x0_2 : Sum (candidate 29879) 1 240 (-1349) := join (a:=1) (n:=192) (m:=48) (z:=121) (w:=(-1470)) s29879x0_1 s29879x1_2
private theorem p29879x0_1 : Sum (page 29879) 0 32 30774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29879x1_2 : Sum (page 29879) 32 32 (-24786) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29879x0_2 : Sum (page 29879) 0 64 5988 := join (a:=0) (n:=32) (m:=32) (z:=30774) (w:=(-24786)) p29879x0_1 p29879x1_2
private theorem p29879x2_3 : Sum (page 29879) 64 32 (-31689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29879x3_4 : Sum (page 29879) 96 32 22463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29879x4_5 : Sum (page 29879) 128 8 (-18212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29879x3_5 : Sum (page 29879) 96 40 4251 := join (a:=96) (n:=32) (m:=8) (z:=22463) (w:=(-18212)) p29879x3_4 p29879x4_5
private theorem p29879x2_5 : Sum (page 29879) 64 72 (-27438) := join (a:=64) (n:=32) (m:=40) (z:=(-31689)) (w:=4251) p29879x2_3 p29879x3_5
private theorem p29879x0_5 : Sum (page 29879) 0 136 (-21450) := join (a:=0) (n:=64) (m:=72) (z:=5988) (w:=(-27438)) p29879x0_2 p29879x2_5
private theorem r29879 : Mixed 29879 29880 := rect_one (certify (K:=240) (blocks:=136) (s:=(-1349)) (t:=(-21450)) (by decide +kernel) s29879x0_2 p29879x0_5 (by decide +kernel))
private theorem g29879 : Mixed 29880 29881 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s29881x0_1 : Sum (candidate 29881) 1 192 119 := checked (by decide +kernel)
private theorem s29881x1_2 : Sum (candidate 29881) 193 48 (-1456) := checked (by decide +kernel)
private theorem s29881x0_2 : Sum (candidate 29881) 1 240 (-1337) := join (a:=1) (n:=192) (m:=48) (z:=119) (w:=(-1456)) s29881x0_1 s29881x1_2
private theorem p29881x0_1 : Sum (page 29881) 0 32 30817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29881x1_2 : Sum (page 29881) 32 32 (-24833) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29881x0_2 : Sum (page 29881) 0 64 5984 := join (a:=0) (n:=32) (m:=32) (z:=30817) (w:=(-24833)) p29881x0_1 p29881x1_2
private theorem p29881x2_3 : Sum (page 29881) 64 32 (-31713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29881x3_4 : Sum (page 29881) 96 32 22476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29881x4_5 : Sum (page 29881) 128 8 (-18209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29881x3_5 : Sum (page 29881) 96 40 4267 := join (a:=96) (n:=32) (m:=8) (z:=22476) (w:=(-18209)) p29881x3_4 p29881x4_5
private theorem p29881x2_5 : Sum (page 29881) 64 72 (-27446) := join (a:=64) (n:=32) (m:=40) (z:=(-31713)) (w:=4267) p29881x2_3 p29881x3_5
private theorem p29881x0_5 : Sum (page 29881) 0 136 (-21462) := join (a:=0) (n:=64) (m:=72) (z:=5984) (w:=(-27446)) p29881x0_2 p29881x2_5
private theorem r29881 : Mixed 29881 29882 := rect_one (certify (K:=240) (blocks:=136) (s:=(-1337)) (t:=(-21462)) (by decide +kernel) s29881x0_2 p29881x0_5 (by decide +kernel))
private theorem g29881 : Mixed 29882 29917 := from_sparse (skip_interval (n:=35) (w:=0x100a02018200e02058101202028402202018103a02038200602538108e0214900f202028100602) (by decide +kernel))
private theorem h0_1 : Mixed 29387 29388 := r29387
private theorem h1_2 : Mixed 29388 29389 := g29387
private theorem h2_3 : Mixed 29389 29390 := r29389
private theorem h1_3 : Mixed 29388 29390 := mixed_join (b:=29389) h1_2 h2_3
private theorem h0_3 : Mixed 29387 29390 := mixed_join (b:=29388) h0_1 h1_3
private theorem h3_4 : Mixed 29390 29399 := g29389
private theorem h4_5 : Mixed 29399 29400 := r29399
private theorem h5_6 : Mixed 29400 29401 := g29399
private theorem h4_6 : Mixed 29399 29401 := mixed_join (b:=29400) h4_5 h5_6
private theorem h3_6 : Mixed 29390 29401 := mixed_join (b:=29399) h3_4 h4_6
private theorem h0_6 : Mixed 29387 29401 := mixed_join (b:=29390) h0_3 h3_6
private theorem h6_7 : Mixed 29401 29402 := r29401
private theorem h7_8 : Mixed 29402 29411 := g29401
private theorem h8_9 : Mixed 29411 29412 := r29411
private theorem h7_9 : Mixed 29402 29412 := mixed_join (b:=29411) h7_8 h8_9
private theorem h6_9 : Mixed 29401 29412 := mixed_join (b:=29402) h6_7 h7_9
private theorem h9_10 : Mixed 29412 29423 := g29411
private theorem h10_11 : Mixed 29423 29424 := r29423
private theorem h11_12 : Mixed 29424 29429 := g29423
private theorem h10_12 : Mixed 29423 29429 := mixed_join (b:=29424) h10_11 h11_12
private theorem h9_12 : Mixed 29412 29429 := mixed_join (b:=29423) h9_10 h10_12
private theorem h6_12 : Mixed 29401 29429 := mixed_join (b:=29412) h6_9 h9_12
private theorem h0_12 : Mixed 29387 29429 := mixed_join (b:=29401) h0_6 h6_12
private theorem h12_13 : Mixed 29429 29430 := r29429
private theorem h13_14 : Mixed 29430 29437 := g29429
private theorem h14_15 : Mixed 29437 29438 := r29437
private theorem h13_15 : Mixed 29430 29438 := mixed_join (b:=29437) h13_14 h14_15
private theorem h12_15 : Mixed 29429 29438 := mixed_join (b:=29430) h12_13 h13_15
private theorem h15_16 : Mixed 29438 29443 := g29437
private theorem h16_17 : Mixed 29443 29444 := r29443
private theorem h17_18 : Mixed 29444 29453 := g29443
private theorem h16_18 : Mixed 29443 29453 := mixed_join (b:=29444) h16_17 h17_18
private theorem h15_18 : Mixed 29438 29453 := mixed_join (b:=29443) h15_16 h16_18
private theorem h12_18 : Mixed 29429 29453 := mixed_join (b:=29438) h12_15 h15_18
private theorem h18_19 : Mixed 29453 29454 := r29453
private theorem h19_20 : Mixed 29454 29473 := g29453
private theorem h20_21 : Mixed 29473 29474 := r29473
private theorem h19_21 : Mixed 29454 29474 := mixed_join (b:=29473) h19_20 h20_21
private theorem h18_21 : Mixed 29453 29474 := mixed_join (b:=29454) h18_19 h19_21
private theorem h21_22 : Mixed 29474 29483 := g29473
private theorem h22_23 : Mixed 29483 29484 := r29483
private theorem h23_24 : Mixed 29484 29501 := g29483
private theorem h22_24 : Mixed 29483 29501 := mixed_join (b:=29484) h22_23 h23_24
private theorem h21_24 : Mixed 29474 29501 := mixed_join (b:=29483) h21_22 h22_24
private theorem h18_24 : Mixed 29453 29501 := mixed_join (b:=29474) h18_21 h21_24
private theorem h12_24 : Mixed 29429 29501 := mixed_join (b:=29453) h12_18 h18_24
private theorem h0_24 : Mixed 29387 29501 := mixed_join (b:=29429) h0_12 h12_24
private theorem h24_25 : Mixed 29501 29502 := r29501
private theorem h25_26 : Mixed 29502 29527 := g29501
private theorem h26_27 : Mixed 29527 29528 := r29527
private theorem h25_27 : Mixed 29502 29528 := mixed_join (b:=29527) h25_26 h26_27
private theorem h24_27 : Mixed 29501 29528 := mixed_join (b:=29502) h24_25 h25_27
private theorem h27_28 : Mixed 29528 29531 := g29527
private theorem h28_29 : Mixed 29531 29532 := r29531
private theorem h29_30 : Mixed 29532 29537 := g29531
private theorem h28_30 : Mixed 29531 29537 := mixed_join (b:=29532) h28_29 h29_30
private theorem h27_30 : Mixed 29528 29537 := mixed_join (b:=29531) h27_28 h28_30
private theorem h24_30 : Mixed 29501 29537 := mixed_join (b:=29528) h24_27 h27_30
private theorem h30_31 : Mixed 29537 29538 := r29537
private theorem h31_32 : Mixed 29538 29567 := g29537
private theorem h32_33 : Mixed 29567 29568 := r29567
private theorem h31_33 : Mixed 29538 29568 := mixed_join (b:=29567) h31_32 h32_33
private theorem h30_33 : Mixed 29537 29568 := mixed_join (b:=29538) h30_31 h31_33
private theorem h33_34 : Mixed 29568 29569 := g29567
private theorem h34_35 : Mixed 29569 29570 := r29569
private theorem h35_36 : Mixed 29570 29573 := g29569
private theorem h34_36 : Mixed 29569 29573 := mixed_join (b:=29570) h34_35 h35_36
private theorem h33_36 : Mixed 29568 29573 := mixed_join (b:=29569) h33_34 h34_36
private theorem h30_36 : Mixed 29537 29573 := mixed_join (b:=29568) h30_33 h33_36
private theorem h24_36 : Mixed 29501 29573 := mixed_join (b:=29537) h24_30 h30_36
private theorem h36_37 : Mixed 29573 29574 := r29573
private theorem h37_38 : Mixed 29574 29581 := g29573
private theorem h38_39 : Mixed 29581 29582 := r29581
private theorem h37_39 : Mixed 29574 29582 := mixed_join (b:=29581) h37_38 h38_39
private theorem h36_39 : Mixed 29573 29582 := mixed_join (b:=29574) h36_37 h37_39
private theorem h39_40 : Mixed 29582 29587 := g29581
private theorem h40_41 : Mixed 29587 29588 := r29587
private theorem h41_42 : Mixed 29588 29599 := g29587
private theorem h40_42 : Mixed 29587 29599 := mixed_join (b:=29588) h40_41 h41_42
private theorem h39_42 : Mixed 29582 29599 := mixed_join (b:=29587) h39_40 h40_42
private theorem h36_42 : Mixed 29573 29599 := mixed_join (b:=29582) h36_39 h39_42
private theorem h42_43 : Mixed 29599 29600 := r29599
private theorem h43_44 : Mixed 29600 29611 := g29599
private theorem h44_45 : Mixed 29611 29612 := r29611
private theorem h43_45 : Mixed 29600 29612 := mixed_join (b:=29611) h43_44 h44_45
private theorem h42_45 : Mixed 29599 29612 := mixed_join (b:=29600) h42_43 h43_45
private theorem h45_46 : Mixed 29612 29629 := g29611
private theorem h46_47 : Mixed 29629 29630 := r29629
private theorem h47_48 : Mixed 29630 29633 := g29629
private theorem h46_48 : Mixed 29629 29633 := mixed_join (b:=29630) h46_47 h47_48
private theorem h45_48 : Mixed 29612 29633 := mixed_join (b:=29629) h45_46 h46_48
private theorem h42_48 : Mixed 29599 29633 := mixed_join (b:=29612) h42_45 h45_48
private theorem h36_48 : Mixed 29573 29633 := mixed_join (b:=29599) h36_42 h42_48
private theorem h24_48 : Mixed 29501 29633 := mixed_join (b:=29573) h24_36 h36_48
private theorem h0_48 : Mixed 29387 29633 := mixed_join (b:=29501) h0_24 h24_48
private theorem h48_49 : Mixed 29633 29634 := r29633
private theorem h49_50 : Mixed 29634 29641 := g29633
private theorem h50_51 : Mixed 29641 29642 := r29641
private theorem h49_51 : Mixed 29634 29642 := mixed_join (b:=29641) h49_50 h50_51
private theorem h48_51 : Mixed 29633 29642 := mixed_join (b:=29634) h48_49 h49_51
private theorem h51_52 : Mixed 29642 29663 := g29641
private theorem h52_53 : Mixed 29663 29664 := r29663
private theorem h53_54 : Mixed 29664 29669 := g29663
private theorem h52_54 : Mixed 29663 29669 := mixed_join (b:=29664) h52_53 h53_54
private theorem h51_54 : Mixed 29642 29669 := mixed_join (b:=29663) h51_52 h52_54
private theorem h48_54 : Mixed 29633 29669 := mixed_join (b:=29642) h48_51 h51_54
private theorem h54_55 : Mixed 29669 29670 := r29669
private theorem h55_56 : Mixed 29670 29671 := g29669
private theorem h56_57 : Mixed 29671 29672 := r29671
private theorem h55_57 : Mixed 29670 29672 := mixed_join (b:=29671) h55_56 h56_57
private theorem h54_57 : Mixed 29669 29672 := mixed_join (b:=29670) h54_55 h55_57
private theorem h57_58 : Mixed 29672 29683 := g29671
private theorem h58_59 : Mixed 29683 29684 := r29683
private theorem h59_60 : Mixed 29684 29717 := g29683
private theorem h58_60 : Mixed 29683 29717 := mixed_join (b:=29684) h58_59 h59_60
private theorem h57_60 : Mixed 29672 29717 := mixed_join (b:=29683) h57_58 h58_60
private theorem h54_60 : Mixed 29669 29717 := mixed_join (b:=29672) h54_57 h57_60
private theorem h48_60 : Mixed 29633 29717 := mixed_join (b:=29669) h48_54 h54_60
private theorem h60_61 : Mixed 29717 29718 := r29717
private theorem h61_62 : Mixed 29718 29723 := g29717
private theorem h62_63 : Mixed 29723 29724 := r29723
private theorem h61_63 : Mixed 29718 29724 := mixed_join (b:=29723) h61_62 h62_63
private theorem h60_63 : Mixed 29717 29724 := mixed_join (b:=29718) h60_61 h61_63
private theorem h63_64 : Mixed 29724 29741 := g29723
private theorem h64_65 : Mixed 29741 29742 := r29741
private theorem h65_66 : Mixed 29742 29753 := g29741
private theorem h64_66 : Mixed 29741 29753 := mixed_join (b:=29742) h64_65 h65_66
private theorem h63_66 : Mixed 29724 29753 := mixed_join (b:=29741) h63_64 h64_66
private theorem h60_66 : Mixed 29717 29753 := mixed_join (b:=29724) h60_63 h63_66
private theorem h66_67 : Mixed 29753 29754 := r29753
private theorem h67_68 : Mixed 29754 29759 := g29753
private theorem h68_69 : Mixed 29759 29760 := r29759
private theorem h67_69 : Mixed 29754 29760 := mixed_join (b:=29759) h67_68 h68_69
private theorem h66_69 : Mixed 29753 29760 := mixed_join (b:=29754) h66_67 h67_69
private theorem h69_70 : Mixed 29760 29761 := g29759
private theorem h70_71 : Mixed 29761 29762 := r29761
private theorem h71_72 : Mixed 29762 29789 := g29761
private theorem h70_72 : Mixed 29761 29789 := mixed_join (b:=29762) h70_71 h71_72
private theorem h69_72 : Mixed 29760 29789 := mixed_join (b:=29761) h69_70 h70_72
private theorem h66_72 : Mixed 29753 29789 := mixed_join (b:=29760) h66_69 h69_72
private theorem h60_72 : Mixed 29717 29789 := mixed_join (b:=29753) h60_66 h66_72
private theorem h48_72 : Mixed 29633 29789 := mixed_join (b:=29717) h48_60 h60_72
private theorem h72_73 : Mixed 29789 29790 := r29789
private theorem h73_74 : Mixed 29790 29791 := g29789
private theorem h74_75 : Mixed 29791 29792 := r29791
private theorem h73_75 : Mixed 29790 29792 := mixed_join (b:=29791) h73_74 h74_75
private theorem h72_75 : Mixed 29789 29792 := mixed_join (b:=29790) h72_73 h73_75
private theorem h75_76 : Mixed 29792 29803 := g29791
private theorem h76_77 : Mixed 29803 29804 := r29803
private theorem h77_78 : Mixed 29804 29819 := g29803
private theorem h76_78 : Mixed 29803 29819 := mixed_join (b:=29804) h76_77 h77_78
private theorem h75_78 : Mixed 29792 29819 := mixed_join (b:=29803) h75_76 h76_78
private theorem h72_78 : Mixed 29789 29819 := mixed_join (b:=29792) h72_75 h75_78
private theorem h78_79 : Mixed 29819 29820 := r29819
private theorem h79_80 : Mixed 29820 29833 := g29819
private theorem h80_81 : Mixed 29833 29834 := r29833
private theorem h79_81 : Mixed 29820 29834 := mixed_join (b:=29833) h79_80 h80_81
private theorem h78_81 : Mixed 29819 29834 := mixed_join (b:=29820) h78_79 h79_81
private theorem h81_82 : Mixed 29834 29837 := g29833
private theorem h82_83 : Mixed 29837 29838 := r29837
private theorem h83_84 : Mixed 29838 29851 := g29837
private theorem h82_84 : Mixed 29837 29851 := mixed_join (b:=29838) h82_83 h83_84
private theorem h81_84 : Mixed 29834 29851 := mixed_join (b:=29837) h81_82 h82_84
private theorem h78_84 : Mixed 29819 29851 := mixed_join (b:=29834) h78_81 h81_84
private theorem h72_84 : Mixed 29789 29851 := mixed_join (b:=29819) h72_78 h78_84
private theorem h84_85 : Mixed 29851 29852 := r29851
private theorem h85_86 : Mixed 29852 29863 := g29851
private theorem h86_87 : Mixed 29863 29864 := r29863
private theorem h85_87 : Mixed 29852 29864 := mixed_join (b:=29863) h85_86 h86_87
private theorem h84_87 : Mixed 29851 29864 := mixed_join (b:=29852) h84_85 h85_87
private theorem h87_88 : Mixed 29864 29867 := g29863
private theorem h88_89 : Mixed 29867 29868 := r29867
private theorem h89_90 : Mixed 29868 29873 := g29867
private theorem h88_90 : Mixed 29867 29873 := mixed_join (b:=29868) h88_89 h89_90
private theorem h87_90 : Mixed 29864 29873 := mixed_join (b:=29867) h87_88 h88_90
private theorem h84_90 : Mixed 29851 29873 := mixed_join (b:=29864) h84_87 h87_90
private theorem h90_91 : Mixed 29873 29874 := r29873
private theorem h91_92 : Mixed 29874 29879 := g29873
private theorem h92_93 : Mixed 29879 29880 := r29879
private theorem h91_93 : Mixed 29874 29880 := mixed_join (b:=29879) h91_92 h92_93
private theorem h90_93 : Mixed 29873 29880 := mixed_join (b:=29874) h90_91 h91_93
private theorem h93_94 : Mixed 29880 29881 := g29879
private theorem h94_95 : Mixed 29881 29882 := r29881
private theorem h95_96 : Mixed 29882 29917 := g29881
private theorem h94_96 : Mixed 29881 29917 := mixed_join (b:=29882) h94_95 h95_96
private theorem h93_96 : Mixed 29880 29917 := mixed_join (b:=29881) h93_94 h94_96
private theorem h90_96 : Mixed 29873 29917 := mixed_join (b:=29880) h90_93 h93_96
private theorem h84_96 : Mixed 29851 29917 := mixed_join (b:=29873) h84_90 h90_96
private theorem h72_96 : Mixed 29789 29917 := mixed_join (b:=29851) h72_84 h84_96
private theorem h48_96 : Mixed 29633 29917 := mixed_join (b:=29789) h48_72 h72_96
private theorem h0_96 : Mixed 29387 29917 := mixed_join (b:=29633) h0_48 h48_96
public theorem rows : Mixed 29387 29917 := h0_96
end ButheNumeric.Rect.RectGroup068
