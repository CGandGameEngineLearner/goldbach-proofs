module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup128
private theorem s59957x0_1 : Sum (candidate 59957) 1 169 (-50) := checked (by decide +kernel)
private theorem p59957x0_1 : Sum (page 59957) 0 32 15367 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59957x1_2 : Sum (page 59957) 32 32 (-12392) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59957x2_3 : Sum (page 59957) 64 32 (-15768) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59957x1_3 : Sum (page 59957) 32 64 (-28160) := join (a:=32) (n:=32) (m:=32) (z:=(-12392)) (w:=(-15768)) p59957x1_2 p59957x2_3
private theorem p59957x0_3 : Sum (page 59957) 0 96 (-12793) := join (a:=0) (n:=32) (m:=64) (z:=15367) (w:=(-28160)) p59957x0_1 p59957x1_3
private theorem r59957 : Mixed 59957 59958 := rect_one (certify (K:=169) (blocks:=96) (s:=(-50)) (t:=(-12793)) (by decide +kernel) s59957x0_1 p59957x0_3 (by decide +kernel))
private theorem g59957 : Mixed 59958 59971 := from_sparse (skip_interval (n:=13) (w:=0x2039003602028107a02018202202) (by decide +kernel))
private theorem s59971x0_1 : Sum (candidate 59971) 1 169 (-52) := checked (by decide +kernel)
private theorem p59971x0_1 : Sum (page 59971) 0 32 15327 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59971x1_2 : Sum (page 59971) 32 32 (-12379) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59971x2_3 : Sum (page 59971) 64 32 (-15739) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59971x1_3 : Sum (page 59971) 32 64 (-28118) := join (a:=32) (n:=32) (m:=32) (z:=(-12379)) (w:=(-15739)) p59971x1_2 p59971x2_3
private theorem p59971x0_3 : Sum (page 59971) 0 96 (-12791) := join (a:=0) (n:=32) (m:=64) (z:=15327) (w:=(-28118)) p59971x0_1 p59971x1_3
private theorem r59971 : Mixed 59971 59972 := rect_one (certify (K:=169) (blocks:=96) (s:=(-52)) (t:=(-12791)) (by decide +kernel) s59971x0_1 p59971x0_3 (by decide +kernel))
private theorem g59971 : Mixed 59972 59981 := from_sparse (skip_interval (n:=9) (w:=0x4018084a080c8080604) (by decide +kernel))
private theorem s59981x0_1 : Sum (candidate 59981) 1 169 (-31) := checked (by decide +kernel)
private theorem p59981x0_1 : Sum (page 59981) 0 32 15339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59981x1_2 : Sum (page 59981) 32 32 (-12392) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59981x2_3 : Sum (page 59981) 64 32 (-15759) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59981x1_3 : Sum (page 59981) 32 64 (-28151) := join (a:=32) (n:=32) (m:=32) (z:=(-12392)) (w:=(-15759)) p59981x1_2 p59981x2_3
private theorem p59981x0_3 : Sum (page 59981) 0 96 (-12812) := join (a:=0) (n:=32) (m:=64) (z:=15339) (w:=(-28151)) p59981x0_1 p59981x1_3
private theorem r59981 : Mixed 59981 59982 := rect_one (certify (K:=169) (blocks:=96) (s:=(-31)) (t:=(-12812)) (by decide +kernel) s59981x0_1 p59981x0_3 (by decide +kernel))
private theorem g59981 : Mixed 59982 59999 := from_sparse (skip_interval (n:=17) (w:=0x2018100a0208820060277811be02048400e02) (by decide +kernel))
private theorem s59999x0_1 : Sum (candidate 59999) 1 169 4 := checked (by decide +kernel)
private theorem p59999x0_1 : Sum (page 59999) 0 32 15328 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59999x1_2 : Sum (page 59999) 32 32 (-12381) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59999x2_3 : Sum (page 59999) 64 32 (-15794) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59999x1_3 : Sum (page 59999) 32 64 (-28175) := join (a:=32) (n:=32) (m:=32) (z:=(-12381)) (w:=(-15794)) p59999x1_2 p59999x2_3
private theorem p59999x0_3 : Sum (page 59999) 0 96 (-12847) := join (a:=0) (n:=32) (m:=64) (z:=15328) (w:=(-28175)) p59999x0_1 p59999x1_3
private theorem r59999 : Mixed 59999 60000 := rect_one (certify (K:=169) (blocks:=96) (s:=4) (t:=(-12847)) (by decide +kernel) s59999x0_1 p59999x0_3 (by decide +kernel))
private theorem g59999 : Mixed 60000 60013 := from_sparse (skip_interval (n:=13) (w:=0x40380806080b8080a04048083a20) (by decide +kernel))
private theorem s60013x0_1 : Sum (candidate 60013) 1 169 (-40) := checked (by decide +kernel)
private theorem p60013x0_1 : Sum (page 60013) 0 32 15339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60013x1_2 : Sum (page 60013) 32 32 (-12346) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60013x2_3 : Sum (page 60013) 64 32 (-15796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60013x1_3 : Sum (page 60013) 32 64 (-28142) := join (a:=32) (n:=32) (m:=32) (z:=(-12346)) (w:=(-15796)) p60013x1_2 p60013x2_3
private theorem p60013x0_3 : Sum (page 60013) 0 96 (-12803) := join (a:=0) (n:=32) (m:=64) (z:=15339) (w:=(-28142)) p60013x0_1 p60013x1_3
private theorem r60013 : Mixed 60013 60014 := rect_one (certify (K:=169) (blocks:=96) (s:=(-40)) (t:=(-12803)) (by decide +kernel) s60013x0_1 p60013x0_3 (by decide +kernel))
private theorem g60013 : Mixed 60014 60017 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s60017x0_1 : Sum (candidate 60017) 1 169 (-15) := checked (by decide +kernel)
private theorem p60017x0_1 : Sum (page 60017) 0 32 15300 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60017x1_2 : Sum (page 60017) 32 32 (-12340) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60017x2_3 : Sum (page 60017) 64 32 (-15788) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60017x1_3 : Sum (page 60017) 32 64 (-28128) := join (a:=32) (n:=32) (m:=32) (z:=(-12340)) (w:=(-15788)) p60017x1_2 p60017x2_3
private theorem p60017x0_3 : Sum (page 60017) 0 96 (-12828) := join (a:=0) (n:=32) (m:=64) (z:=15300) (w:=(-28128)) p60017x0_1 p60017x1_3
private theorem r60017 : Mixed 60017 60018 := rect_one (certify (K:=169) (blocks:=96) (s:=(-15)) (t:=(-12828)) (by decide +kernel) s60017x0_1 p60017x0_3 (by decide +kernel))
private theorem g60017 : Mixed 60018 60029 := from_sparse (skip_interval (n:=11) (w:=0x1006020c8218202798105e02) (by decide +kernel))
private theorem s60029x0_1 : Sum (candidate 60029) 1 169 (-76) := checked (by decide +kernel)
private theorem p60029x0_1 : Sum (page 60029) 0 32 15317 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60029x1_2 : Sum (page 60029) 32 32 (-12303) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60029x2_3 : Sum (page 60029) 64 32 (-15781) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60029x1_3 : Sum (page 60029) 32 64 (-28084) := join (a:=32) (n:=32) (m:=32) (z:=(-12303)) (w:=(-15781)) p60029x1_2 p60029x2_3
private theorem p60029x0_3 : Sum (page 60029) 0 96 (-12767) := join (a:=0) (n:=32) (m:=64) (z:=15317) (w:=(-28084)) p60029x0_1 p60029x1_3
private theorem r60029 : Mixed 60029 60030 := rect_one (certify (K:=169) (blocks:=96) (s:=(-76)) (t:=(-12767)) (by decide +kernel) s60029x0_1 p60029x0_3 (by decide +kernel))
private theorem g60029 : Mixed 60030 60037 := from_sparse (skip_interval (n:=7) (w:=0x100a0201a015a02) (by decide +kernel))
private theorem s60037x0_1 : Sum (candidate 60037) 1 169 (-79) := checked (by decide +kernel)
private theorem p60037x0_1 : Sum (page 60037) 0 32 15328 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60037x1_2 : Sum (page 60037) 32 32 (-12304) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60037x2_3 : Sum (page 60037) 64 32 (-15788) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60037x1_3 : Sum (page 60037) 32 64 (-28092) := join (a:=32) (n:=32) (m:=32) (z:=(-12304)) (w:=(-15788)) p60037x1_2 p60037x2_3
private theorem p60037x0_3 : Sum (page 60037) 0 96 (-12764) := join (a:=0) (n:=32) (m:=64) (z:=15328) (w:=(-28092)) p60037x0_1 p60037x1_3
private theorem r60037 : Mixed 60037 60038 := rect_one (certify (K:=169) (blocks:=96) (s:=(-79)) (t:=(-12764)) (by decide +kernel) s60037x0_1 p60037x0_3 (by decide +kernel))
private theorem g60037 : Mixed 60038 60041 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s60041x0_1 : Sum (candidate 60041) 1 169 (-51) := checked (by decide +kernel)
private theorem p60041x0_1 : Sum (page 60041) 0 32 15312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60041x1_2 : Sum (page 60041) 32 32 (-12306) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60041x2_3 : Sum (page 60041) 64 32 (-15798) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60041x1_3 : Sum (page 60041) 32 64 (-28104) := join (a:=32) (n:=32) (m:=32) (z:=(-12306)) (w:=(-15798)) p60041x1_2 p60041x2_3
private theorem p60041x0_3 : Sum (page 60041) 0 96 (-12792) := join (a:=0) (n:=32) (m:=64) (z:=15312) (w:=(-28104)) p60041x0_1 p60041x1_3
private theorem r60041 : Mixed 60041 60042 := rect_one (certify (K:=169) (blocks:=96) (s:=(-51)) (t:=(-12792)) (by decide +kernel) s60041x0_1 p60041x0_3 (by decide +kernel))
private theorem g60041 : Mixed 60042 60077 := from_sparse (skip_interval (n:=35) (w:=0x103602068201602018100e02028800602088102602048200a02038100602058401a0201810c202) (by decide +kernel))
private theorem s60077x0_1 : Sum (candidate 60077) 1 169 (-127) := checked (by decide +kernel)
private theorem p60077x0_1 : Sum (page 60077) 0 32 15380 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60077x1_2 : Sum (page 60077) 32 32 (-12321) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60077x2_3 : Sum (page 60077) 64 32 (-15775) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60077x1_3 : Sum (page 60077) 32 64 (-28096) := join (a:=32) (n:=32) (m:=32) (z:=(-12321)) (w:=(-15775)) p60077x1_2 p60077x2_3
private theorem p60077x0_3 : Sum (page 60077) 0 96 (-12716) := join (a:=0) (n:=32) (m:=64) (z:=15380) (w:=(-28096)) p60077x0_1 p60077x1_3
private theorem r60077 : Mixed 60077 60078 := rect_one (certify (K:=169) (blocks:=96) (s:=(-127)) (t:=(-12716)) (by decide +kernel) s60077x0_1 p60077x0_3 (by decide +kernel))
private theorem g60077 : Mixed 60078 60083 := from_sparse (skip_interval (n:=5) (w:=0x2018409202) (by decide +kernel))
private theorem s60083x0_1 : Sum (candidate 60083) 1 169 (-77) := checked (by decide +kernel)
private theorem p60083x0_1 : Sum (page 60083) 0 32 15356 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60083x1_2 : Sum (page 60083) 32 32 (-12361) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60083x2_3 : Sum (page 60083) 64 32 (-15761) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60083x1_3 : Sum (page 60083) 32 64 (-28122) := join (a:=32) (n:=32) (m:=32) (z:=(-12361)) (w:=(-15761)) p60083x1_2 p60083x2_3
private theorem p60083x0_3 : Sum (page 60083) 0 96 (-12766) := join (a:=0) (n:=32) (m:=64) (z:=15356) (w:=(-28122)) p60083x0_1 p60083x1_3
private theorem r60083 : Mixed 60083 60084 := rect_one (certify (K:=169) (blocks:=96) (s:=(-77)) (t:=(-12766)) (by decide +kernel) s60083x0_1 p60083x0_3 (by decide +kernel))
private theorem g60083 : Mixed 60084 60089 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s60089x0_1 : Sum (candidate 60089) 1 169 (-84) := checked (by decide +kernel)
private theorem p60089x0_1 : Sum (page 60089) 0 32 15305 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60089x1_2 : Sum (page 60089) 32 32 (-12334) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60089x2_3 : Sum (page 60089) 64 32 (-15730) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60089x1_3 : Sum (page 60089) 32 64 (-28064) := join (a:=32) (n:=32) (m:=32) (z:=(-12334)) (w:=(-15730)) p60089x1_2 p60089x2_3
private theorem p60089x0_3 : Sum (page 60089) 0 96 (-12759) := join (a:=0) (n:=32) (m:=64) (z:=15305) (w:=(-28064)) p60089x0_1 p60089x1_3
private theorem r60089 : Mixed 60089 60090 := rect_one (certify (K:=169) (blocks:=96) (s:=(-84)) (t:=(-12759)) (by decide +kernel) s60089x0_1 p60089x0_3 (by decide +kernel))
private theorem g60089 : Mixed 60090 60091 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s60091x0_1 : Sum (candidate 60091) 1 169 (-62) := checked (by decide +kernel)
private theorem p60091x0_1 : Sum (page 60091) 0 32 15300 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60091x1_2 : Sum (page 60091) 32 32 (-12343) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60091x2_3 : Sum (page 60091) 64 32 (-15738) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60091x1_3 : Sum (page 60091) 32 64 (-28081) := join (a:=32) (n:=32) (m:=32) (z:=(-12343)) (w:=(-15738)) p60091x1_2 p60091x2_3
private theorem p60091x0_3 : Sum (page 60091) 0 96 (-12781) := join (a:=0) (n:=32) (m:=64) (z:=15300) (w:=(-28081)) p60091x0_1 p60091x1_3
private theorem r60091 : Mixed 60091 60092 := rect_one (certify (K:=169) (blocks:=96) (s:=(-62)) (t:=(-12781)) (by decide +kernel) s60091x0_1 p60091x0_3 (by decide +kernel))
private theorem g60091 : Mixed 60092 60101 := from_sparse (skip_interval (n:=9) (w:=0x4018082640028081204) (by decide +kernel))
private theorem s60101x0_1 : Sum (candidate 60101) 1 169 (-54) := checked (by decide +kernel)
private theorem p60101x0_1 : Sum (page 60101) 0 32 15286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60101x1_2 : Sum (page 60101) 32 32 (-12357) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60101x2_3 : Sum (page 60101) 64 32 (-15718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60101x1_3 : Sum (page 60101) 32 64 (-28075) := join (a:=32) (n:=32) (m:=32) (z:=(-12357)) (w:=(-15718)) p60101x1_2 p60101x2_3
private theorem p60101x0_3 : Sum (page 60101) 0 96 (-12789) := join (a:=0) (n:=32) (m:=64) (z:=15286) (w:=(-28075)) p60101x0_1 p60101x1_3
private theorem r60101 : Mixed 60101 60102 := rect_one (certify (K:=169) (blocks:=96) (s:=(-54)) (t:=(-12789)) (by decide +kernel) s60101x0_1 p60101x0_3 (by decide +kernel))
private theorem g60101 : Mixed 60102 60103 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s60103x0_1 : Sum (candidate 60103) 1 169 (-19) := checked (by decide +kernel)
private theorem p60103x0_1 : Sum (page 60103) 0 32 15270 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60103x1_2 : Sum (page 60103) 32 32 (-12373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60103x2_3 : Sum (page 60103) 64 32 (-15721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60103x1_3 : Sum (page 60103) 32 64 (-28094) := join (a:=32) (n:=32) (m:=32) (z:=(-12373)) (w:=(-15721)) p60103x1_2 p60103x2_3
private theorem p60103x0_3 : Sum (page 60103) 0 96 (-12824) := join (a:=0) (n:=32) (m:=64) (z:=15270) (w:=(-28094)) p60103x0_1 p60103x1_3
private theorem r60103 : Mixed 60103 60104 := rect_one (certify (K:=169) (blocks:=96) (s:=(-19)) (t:=(-12824)) (by decide +kernel) s60103x0_1 p60103x0_3 (by decide +kernel))
private theorem g60103 : Mixed 60104 60107 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s60107x0_1 : Sum (candidate 60107) 1 169 (-1) := checked (by decide +kernel)
private theorem p60107x0_1 : Sum (page 60107) 0 32 15266 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60107x1_2 : Sum (page 60107) 32 32 (-12384) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60107x2_3 : Sum (page 60107) 64 32 (-15724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60107x1_3 : Sum (page 60107) 32 64 (-28108) := join (a:=32) (n:=32) (m:=32) (z:=(-12384)) (w:=(-15724)) p60107x1_2 p60107x2_3
private theorem p60107x0_3 : Sum (page 60107) 0 96 (-12842) := join (a:=0) (n:=32) (m:=64) (z:=15266) (w:=(-28108)) p60107x0_1 p60107x1_3
private theorem r60107 : Mixed 60107 60108 := rect_one (certify (K:=169) (blocks:=96) (s:=(-1)) (t:=(-12842)) (by decide +kernel) s60107x0_1 p60107x0_3 (by decide +kernel))
private theorem g60107 : Mixed 60108 60127 := from_sparse (skip_interval (n:=19) (w:=0x8fa04018087608278080604028085e10048080e04) (by decide +kernel))
private theorem s60127x0_1 : Sum (candidate 60127) 1 169 (-31) := checked (by decide +kernel)
private theorem p60127x0_1 : Sum (page 60127) 0 32 15277 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60127x1_2 : Sum (page 60127) 32 32 (-12385) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60127x2_3 : Sum (page 60127) 64 32 (-15704) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60127x1_3 : Sum (page 60127) 32 64 (-28089) := join (a:=32) (n:=32) (m:=32) (z:=(-12385)) (w:=(-15704)) p60127x1_2 p60127x2_3
private theorem p60127x0_3 : Sum (page 60127) 0 96 (-12812) := join (a:=0) (n:=32) (m:=64) (z:=15277) (w:=(-28089)) p60127x0_1 p60127x1_3
private theorem r60127 : Mixed 60127 60128 := rect_one (certify (K:=169) (blocks:=96) (s:=(-31)) (t:=(-12812)) (by decide +kernel) s60127x0_1 p60127x0_3 (by decide +kernel))
private theorem g60127 : Mixed 60128 60133 := from_sparse (skip_interval (n:=5) (w:=0x44e8083620) (by decide +kernel))
private theorem s60133x0_1 : Sum (candidate 60133) 1 169 (-44) := checked (by decide +kernel)
private theorem p60133x0_1 : Sum (page 60133) 0 32 15237 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60133x1_2 : Sum (page 60133) 32 32 (-12353) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60133x2_3 : Sum (page 60133) 64 32 (-15683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60133x1_3 : Sum (page 60133) 32 64 (-28036) := join (a:=32) (n:=32) (m:=32) (z:=(-12353)) (w:=(-15683)) p60133x1_2 p60133x2_3
private theorem p60133x0_3 : Sum (page 60133) 0 96 (-12799) := join (a:=0) (n:=32) (m:=64) (z:=15237) (w:=(-28036)) p60133x0_1 p60133x1_3
private theorem r60133 : Mixed 60133 60134 := rect_one (certify (K:=169) (blocks:=96) (s:=(-44)) (t:=(-12799)) (by decide +kernel) s60133x0_1 p60133x0_3 (by decide +kernel))
private theorem g60133 : Mixed 60134 60139 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s60139x0_1 : Sum (candidate 60139) 1 169 (-1) := checked (by decide +kernel)
private theorem p60139x0_1 : Sum (page 60139) 0 32 15284 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60139x1_2 : Sum (page 60139) 32 32 (-12405) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60139x2_3 : Sum (page 60139) 64 32 (-15721) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60139x1_3 : Sum (page 60139) 32 64 (-28126) := join (a:=32) (n:=32) (m:=32) (z:=(-12405)) (w:=(-15721)) p60139x1_2 p60139x2_3
private theorem p60139x0_3 : Sum (page 60139) 0 96 (-12842) := join (a:=0) (n:=32) (m:=64) (z:=15284) (w:=(-28126)) p60139x0_1 p60139x1_3
private theorem r60139 : Mixed 60139 60140 := rect_one (certify (K:=169) (blocks:=96) (s:=(-1)) (t:=(-12842)) (by decide +kernel) s60139x0_1 p60139x0_3 (by decide +kernel))
private theorem g60139 : Mixed 60140 60149 := from_sparse (skip_interval (n:=9) (w:=0x4048080a10448080604) (by decide +kernel))
private theorem s60149x0_1 : Sum (candidate 60149) 1 169 (-41) := checked (by decide +kernel)
private theorem p60149x0_1 : Sum (page 60149) 0 32 15335 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60149x1_2 : Sum (page 60149) 32 32 (-12430) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60149x2_3 : Sum (page 60149) 64 32 (-15707) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60149x1_3 : Sum (page 60149) 32 64 (-28137) := join (a:=32) (n:=32) (m:=32) (z:=(-12430)) (w:=(-15707)) p60149x1_2 p60149x2_3
private theorem p60149x0_3 : Sum (page 60149) 0 96 (-12802) := join (a:=0) (n:=32) (m:=64) (z:=15335) (w:=(-28137)) p60149x0_1 p60149x1_3
private theorem r60149 : Mixed 60149 60150 := rect_one (certify (K:=169) (blocks:=96) (s:=(-41)) (t:=(-12802)) (by decide +kernel) s60149x0_1 p60149x0_3 (by decide +kernel))
private theorem g60149 : Mixed 60150 60161 := from_sparse (skip_interval (n:=11) (w:=0x3ac0602158100a02018200e02) (by decide +kernel))
private theorem s60161x0_1 : Sum (candidate 60161) 1 169 (-176) := checked (by decide +kernel)
private theorem p60161x0_1 : Sum (page 60161) 0 32 15381 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60161x1_2 : Sum (page 60161) 32 32 (-12328) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60161x2_3 : Sum (page 60161) 64 32 (-15720) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60161x1_3 : Sum (page 60161) 32 64 (-28048) := join (a:=32) (n:=32) (m:=32) (z:=(-12328)) (w:=(-15720)) p60161x1_2 p60161x2_3
private theorem p60161x0_3 : Sum (page 60161) 0 96 (-12667) := join (a:=0) (n:=32) (m:=64) (z:=15381) (w:=(-28048)) p60161x0_1 p60161x1_3
private theorem r60161 : Mixed 60161 60162 := rect_one (certify (K:=169) (blocks:=96) (s:=(-176)) (t:=(-12667)) (by decide +kernel) s60161x0_1 p60161x0_3 (by decide +kernel))
private theorem g60161 : Mixed 60162 60167 := from_sparse (skip_interval (n:=5) (w:=0x2048102202) (by decide +kernel))
private theorem s60167x0_1 : Sum (candidate 60167) 1 169 (-182) := checked (by decide +kernel)
private theorem p60167x0_1 : Sum (page 60167) 0 32 15369 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60167x1_2 : Sum (page 60167) 32 32 (-12321) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60167x2_3 : Sum (page 60167) 64 32 (-15709) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60167x1_3 : Sum (page 60167) 32 64 (-28030) := join (a:=32) (n:=32) (m:=32) (z:=(-12321)) (w:=(-15709)) p60167x1_2 p60167x2_3
private theorem p60167x0_3 : Sum (page 60167) 0 96 (-12661) := join (a:=0) (n:=32) (m:=64) (z:=15369) (w:=(-28030)) p60167x0_1 p60167x1_3
private theorem r60167 : Mixed 60167 60168 := rect_one (certify (K:=169) (blocks:=96) (s:=(-182)) (t:=(-12661)) (by decide +kernel) s60167x0_1 p60167x0_3 (by decide +kernel))
private theorem g60167 : Mixed 60168 60169 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s60169x0_1 : Sum (candidate 60169) 1 169 (-190) := checked (by decide +kernel)
private theorem p60169x0_1 : Sum (page 60169) 0 32 15379 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60169x1_2 : Sum (page 60169) 32 32 (-12317) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60169x2_3 : Sum (page 60169) 64 32 (-15715) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60169x1_3 : Sum (page 60169) 32 64 (-28032) := join (a:=32) (n:=32) (m:=32) (z:=(-12317)) (w:=(-15715)) p60169x1_2 p60169x2_3
private theorem p60169x0_3 : Sum (page 60169) 0 96 (-12653) := join (a:=0) (n:=32) (m:=64) (z:=15379) (w:=(-28032)) p60169x0_1 p60169x1_3
private theorem r60169 : Mixed 60169 60170 := rect_one (certify (K:=169) (blocks:=96) (s:=(-190)) (t:=(-12653)) (by decide +kernel) s60169x0_1 p60169x0_3 (by decide +kernel))
private theorem g60169 : Mixed 60170 60209 := from_sparse (skip_interval (n:=39) (w:=0x400602028101602048204a02088100602038802e0201811160202820a202058100e02018403202098100602) (by decide +kernel))
private theorem s60209x0_1 : Sum (candidate 60209) 1 168 11 := checked (by decide +kernel)
private theorem p60209x0_1 : Sum (page 60209) 0 32 15243 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60209x1_2 : Sum (page 60209) 32 32 (-12315) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60209x2_3 : Sum (page 60209) 64 32 (-15706) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60209x1_3 : Sum (page 60209) 32 64 (-28021) := join (a:=32) (n:=32) (m:=32) (z:=(-12315)) (w:=(-15706)) p60209x1_2 p60209x2_3
private theorem p60209x0_3 : Sum (page 60209) 0 96 (-12778) := join (a:=0) (n:=32) (m:=64) (z:=15243) (w:=(-28021)) p60209x0_1 p60209x1_3
private theorem r60209 : Mixed 60209 60210 := rect_one (certify (K:=168) (blocks:=96) (s:=11) (t:=(-12778)) (by decide +kernel) s60209x0_1 p60209x0_3 (by decide +kernel))
private theorem g60209 : Mixed 60210 60217 := from_sparse (skip_interval (n:=7) (w:=0x200a02018102602) (by decide +kernel))
private theorem s60217x0_1 : Sum (candidate 60217) 1 168 27 := checked (by decide +kernel)
private theorem p60217x0_1 : Sum (page 60217) 0 32 15247 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60217x1_2 : Sum (page 60217) 32 32 (-12317) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60217x2_3 : Sum (page 60217) 64 32 (-15724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60217x1_3 : Sum (page 60217) 32 64 (-28041) := join (a:=32) (n:=32) (m:=32) (z:=(-12317)) (w:=(-15724)) p60217x1_2 p60217x2_3
private theorem p60217x0_3 : Sum (page 60217) 0 96 (-12794) := join (a:=0) (n:=32) (m:=64) (z:=15247) (w:=(-28041)) p60217x0_1 p60217x1_3
private theorem r60217 : Mixed 60217 60218 := rect_one (certify (K:=168) (blocks:=96) (s:=27) (t:=(-12794)) (by decide +kernel) s60217x0_1 p60217x0_3 (by decide +kernel))
private theorem g60217 : Mixed 60218 60223 := from_sparse (skip_interval (n:=5) (w:=0x2188101202) (by decide +kernel))
private theorem s60223x0_1 : Sum (candidate 60223) 1 168 (-5) := checked (by decide +kernel)
private theorem p60223x0_1 : Sum (page 60223) 0 32 15268 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60223x1_2 : Sum (page 60223) 32 32 (-12361) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60223x2_3 : Sum (page 60223) 64 32 (-15669) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60223x1_3 : Sum (page 60223) 32 64 (-28030) := join (a:=32) (n:=32) (m:=32) (z:=(-12361)) (w:=(-15669)) p60223x1_2 p60223x2_3
private theorem p60223x0_3 : Sum (page 60223) 0 96 (-12762) := join (a:=0) (n:=32) (m:=64) (z:=15268) (w:=(-28030)) p60223x0_1 p60223x1_3
private theorem r60223 : Mixed 60223 60224 := rect_one (certify (K:=168) (blocks:=96) (s:=(-5)) (t:=(-12762)) (by decide +kernel) s60223x0_1 p60223x0_3 (by decide +kernel))
private theorem g60223 : Mixed 60224 60251 := from_sparse (skip_interval (n:=27) (w:=0x80608058080a0401808d6101d8083604028083a08018081a04728080640) (by decide +kernel))
private theorem s60251x0_1 : Sum (candidate 60251) 1 168 (-64) := checked (by decide +kernel)
private theorem p60251x0_1 : Sum (page 60251) 0 32 15284 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60251x1_2 : Sum (page 60251) 32 32 (-12292) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60251x2_3 : Sum (page 60251) 64 32 (-15695) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60251x1_3 : Sum (page 60251) 32 64 (-27987) := join (a:=32) (n:=32) (m:=32) (z:=(-12292)) (w:=(-15695)) p60251x1_2 p60251x2_3
private theorem p60251x0_3 : Sum (page 60251) 0 96 (-12703) := join (a:=0) (n:=32) (m:=64) (z:=15284) (w:=(-27987)) p60251x0_1 p60251x1_3
private theorem r60251 : Mixed 60251 60252 := rect_one (certify (K:=168) (blocks:=96) (s:=(-64)) (t:=(-12703)) (by decide +kernel) s60251x0_1 p60251x0_3 (by decide +kernel))
private theorem g60251 : Mixed 60252 60257 := from_sparse (skip_interval (n:=5) (w:=0x2004808b204) (by decide +kernel))
private theorem s60257x0_1 : Sum (candidate 60257) 1 168 (-114) := checked (by decide +kernel)
private theorem p60257x0_1 : Sum (page 60257) 0 32 15323 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60257x1_2 : Sum (page 60257) 32 32 (-12287) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60257x2_3 : Sum (page 60257) 64 32 (-15689) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60257x1_3 : Sum (page 60257) 32 64 (-27976) := join (a:=32) (n:=32) (m:=32) (z:=(-12287)) (w:=(-15689)) p60257x1_2 p60257x2_3
private theorem p60257x0_3 : Sum (page 60257) 0 96 (-12653) := join (a:=0) (n:=32) (m:=64) (z:=15323) (w:=(-27976)) p60257x0_1 p60257x1_3
private theorem r60257 : Mixed 60257 60258 := rect_one (certify (K:=168) (blocks:=96) (s:=(-114)) (t:=(-12653)) (by decide +kernel) s60257x0_1 p60257x0_3 (by decide +kernel))
private theorem g60257 : Mixed 60258 60259 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s60259x0_1 : Sum (candidate 60259) 1 168 (-110) := checked (by decide +kernel)
private theorem p60259x0_1 : Sum (page 60259) 0 32 15309 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60259x1_2 : Sum (page 60259) 32 32 (-12275) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60259x2_3 : Sum (page 60259) 64 32 (-15691) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60259x1_3 : Sum (page 60259) 32 64 (-27966) := join (a:=32) (n:=32) (m:=32) (z:=(-12275)) (w:=(-15691)) p60259x1_2 p60259x2_3
private theorem p60259x0_3 : Sum (page 60259) 0 96 (-12657) := join (a:=0) (n:=32) (m:=64) (z:=15309) (w:=(-27966)) p60259x0_1 p60259x1_3
private theorem r60259 : Mixed 60259 60260 := rect_one (certify (K:=168) (blocks:=96) (s:=(-110)) (t:=(-12657)) (by decide +kernel) s60259x0_1 p60259x0_3 (by decide +kernel))
private theorem g60259 : Mixed 60260 60271 := from_sparse (skip_interval (n:=11) (w:=0x81604018080a08038080604) (by decide +kernel))
private theorem s60271x0_1 : Sum (candidate 60271) 1 168 (-120) := checked (by decide +kernel)
private theorem p60271x0_1 : Sum (page 60271) 0 32 15316 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60271x1_2 : Sum (page 60271) 32 32 (-12283) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60271x2_3 : Sum (page 60271) 64 32 (-15680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60271x1_3 : Sum (page 60271) 32 64 (-27963) := join (a:=32) (n:=32) (m:=32) (z:=(-12283)) (w:=(-15680)) p60271x1_2 p60271x2_3
private theorem p60271x0_3 : Sum (page 60271) 0 96 (-12647) := join (a:=0) (n:=32) (m:=64) (z:=15316) (w:=(-27963)) p60271x0_1 p60271x1_3
private theorem r60271 : Mixed 60271 60272 := rect_one (certify (K:=168) (blocks:=96) (s:=(-120)) (t:=(-12647)) (by decide +kernel) s60271x0_1 p60271x0_3 (by decide +kernel))
private theorem g60271 : Mixed 60272 60289 := from_sparse (skip_interval (n:=17) (w:=0x805380806040b8081a08018080e040c8081210) (by decide +kernel))
private theorem s60289x0_1 : Sum (candidate 60289) 1 168 (-19) := checked (by decide +kernel)
private theorem p60289x0_1 : Sum (page 60289) 0 32 15273 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60289x1_2 : Sum (page 60289) 32 32 (-12356) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60289x2_3 : Sum (page 60289) 64 32 (-15665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60289x1_3 : Sum (page 60289) 32 64 (-28021) := join (a:=32) (n:=32) (m:=32) (z:=(-12356)) (w:=(-15665)) p60289x1_2 p60289x2_3
private theorem p60289x0_3 : Sum (page 60289) 0 96 (-12748) := join (a:=0) (n:=32) (m:=64) (z:=15273) (w:=(-28021)) p60289x0_1 p60289x1_3
private theorem r60289 : Mixed 60289 60290 := rect_one (certify (K:=168) (blocks:=96) (s:=(-19)) (t:=(-12748)) (by decide +kernel) s60289x0_1 p60289x0_3 (by decide +kernel))
private theorem g60289 : Mixed 60290 60293 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s60293x0_1 : Sum (candidate 60293) 1 168 14 := checked (by decide +kernel)
private theorem p60293x0_1 : Sum (page 60293) 0 32 15250 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60293x1_2 : Sum (page 60293) 32 32 (-12339) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60293x2_3 : Sum (page 60293) 64 32 (-15692) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60293x1_3 : Sum (page 60293) 32 64 (-28031) := join (a:=32) (n:=32) (m:=32) (z:=(-12339)) (w:=(-15692)) p60293x1_2 p60293x2_3
private theorem p60293x0_3 : Sum (page 60293) 0 96 (-12781) := join (a:=0) (n:=32) (m:=64) (z:=15250) (w:=(-28031)) p60293x0_1 p60293x1_3
private theorem r60293 : Mixed 60293 60294 := rect_one (certify (K:=168) (blocks:=96) (s:=14) (t:=(-12781)) (by decide +kernel) s60293x0_1 p60293x0_3 (by decide +kernel))
private theorem g60293 : Mixed 60294 60317 := from_sparse (skip_interval (n:=23) (w:=0x100602058205202048101a02028400602178102202018200a02) (by decide +kernel))
private theorem s60317x0_1 : Sum (candidate 60317) 1 168 (-2) := checked (by decide +kernel)
private theorem p60317x0_1 : Sum (page 60317) 0 32 15232 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60317x1_2 : Sum (page 60317) 32 32 (-12300) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60317x2_3 : Sum (page 60317) 64 32 (-15697) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60317x1_3 : Sum (page 60317) 32 64 (-27997) := join (a:=32) (n:=32) (m:=32) (z:=(-12300)) (w:=(-15697)) p60317x1_2 p60317x2_3
private theorem p60317x0_3 : Sum (page 60317) 0 96 (-12765) := join (a:=0) (n:=32) (m:=64) (z:=15232) (w:=(-27997)) p60317x0_1 p60317x1_3
private theorem r60317 : Mixed 60317 60318 := rect_one (certify (K:=168) (blocks:=96) (s:=(-2)) (t:=(-12765)) (by decide +kernel) s60317x0_1 p60317x0_3 (by decide +kernel))
private theorem g60317 : Mixed 60318 60331 := from_sparse (skip_interval (n:=13) (w:=0x20b82012020c8116602018806202) (by decide +kernel))
private theorem s60331x0_1 : Sum (candidate 60331) 1 168 (-16) := checked (by decide +kernel)
private theorem p60331x0_1 : Sum (page 60331) 0 32 15213 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60331x1_2 : Sum (page 60331) 32 32 (-12246) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60331x2_3 : Sum (page 60331) 64 32 (-15718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60331x1_3 : Sum (page 60331) 32 64 (-27964) := join (a:=32) (n:=32) (m:=32) (z:=(-12246)) (w:=(-15718)) p60331x1_2 p60331x2_3
private theorem p60331x0_3 : Sum (page 60331) 0 96 (-12751) := join (a:=0) (n:=32) (m:=64) (z:=15213) (w:=(-27964)) p60331x0_1 p60331x1_3
private theorem r60331 : Mixed 60331 60332 := rect_one (certify (K:=168) (blocks:=96) (s:=(-16)) (t:=(-12751)) (by decide +kernel) s60331x0_1 p60331x0_3 (by decide +kernel))
private theorem g60331 : Mixed 60332 60337 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s60337x0_1 : Sum (candidate 60337) 1 168 (-10) := checked (by decide +kernel)
private theorem p60337x0_1 : Sum (page 60337) 0 32 15220 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60337x1_2 : Sum (page 60337) 32 32 (-12251) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60337x2_3 : Sum (page 60337) 64 32 (-15726) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60337x1_3 : Sum (page 60337) 32 64 (-27977) := join (a:=32) (n:=32) (m:=32) (z:=(-12251)) (w:=(-15726)) p60337x1_2 p60337x2_3
private theorem p60337x0_3 : Sum (page 60337) 0 96 (-12757) := join (a:=0) (n:=32) (m:=64) (z:=15220) (w:=(-27977)) p60337x0_1 p60337x1_3
private theorem r60337 : Mixed 60337 60338 := rect_one (certify (K:=168) (blocks:=96) (s:=(-10)) (t:=(-12757)) (by decide +kernel) s60337x0_1 p60337x0_3 (by decide +kernel))
private theorem g60337 : Mixed 60338 60343 := from_sparse (skip_interval (n:=5) (w:=0x2298100602) (by decide +kernel))
private theorem s60343x0_1 : Sum (candidate 60343) 1 168 (-53) := checked (by decide +kernel)
private theorem p60343x0_1 : Sum (page 60343) 0 32 15268 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60343x1_2 : Sum (page 60343) 32 32 (-12263) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60343x2_3 : Sum (page 60343) 64 32 (-15719) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60343x1_3 : Sum (page 60343) 32 64 (-27982) := join (a:=32) (n:=32) (m:=32) (z:=(-12263)) (w:=(-15719)) p60343x1_2 p60343x2_3
private theorem p60343x0_3 : Sum (page 60343) 0 96 (-12714) := join (a:=0) (n:=32) (m:=64) (z:=15268) (w:=(-27982)) p60343x0_1 p60343x1_3
private theorem r60343 : Mixed 60343 60344 := rect_one (certify (K:=168) (blocks:=96) (s:=(-53)) (t:=(-12714)) (by decide +kernel) s60343x0_1 p60343x0_3 (by decide +kernel))
private theorem g60343 : Mixed 60344 60353 := from_sparse (skip_interval (n:=9) (w:=0x40018083a0403808a208) (by decide +kernel))
private theorem s60353x0_1 : Sum (candidate 60353) 1 168 (-12) := checked (by decide +kernel)
private theorem p60353x0_1 : Sum (page 60353) 0 32 15292 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60353x1_2 : Sum (page 60353) 32 32 (-12296) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60353x2_3 : Sum (page 60353) 64 32 (-15751) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60353x1_3 : Sum (page 60353) 32 64 (-28047) := join (a:=32) (n:=32) (m:=32) (z:=(-12296)) (w:=(-15751)) p60353x1_2 p60353x2_3
private theorem p60353x0_3 : Sum (page 60353) 0 96 (-12755) := join (a:=0) (n:=32) (m:=64) (z:=15292) (w:=(-28047)) p60353x0_1 p60353x1_3
private theorem r60353 : Mixed 60353 60354 := rect_one (certify (K:=168) (blocks:=96) (s:=(-12)) (t:=(-12755)) (by decide +kernel) s60353x0_1 p60353x0_3 (by decide +kernel))
private theorem g60353 : Mixed 60354 60373 := from_sparse (skip_interval (n:=19) (w:=0x109202018402202028101202038201a02018100a02) (by decide +kernel))
private theorem s60373x0_1 : Sum (candidate 60373) 1 168 (-51) := checked (by decide +kernel)
private theorem p60373x0_1 : Sum (page 60373) 0 32 15235 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60373x1_2 : Sum (page 60373) 32 32 (-12291) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60373x2_3 : Sum (page 60373) 64 32 (-15660) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60373x1_3 : Sum (page 60373) 32 64 (-27951) := join (a:=32) (n:=32) (m:=32) (z:=(-12291)) (w:=(-15660)) p60373x1_2 p60373x2_3
private theorem p60373x0_3 : Sum (page 60373) 0 96 (-12716) := join (a:=0) (n:=32) (m:=64) (z:=15235) (w:=(-27951)) p60373x0_1 p60373x1_3
private theorem r60373 : Mixed 60373 60374 := rect_one (certify (K:=168) (blocks:=96) (s:=(-51)) (t:=(-12716)) (by decide +kernel) s60373x0_1 p60373x0_3 (by decide +kernel))
private theorem g60373 : Mixed 60374 60383 := from_sparse (skip_interval (n:=9) (w:=0x204810f202568200602) (by decide +kernel))
private theorem s60383x0_1 : Sum (candidate 60383) 1 168 (-55) := checked (by decide +kernel)
private theorem p60383x0_1 : Sum (page 60383) 0 32 15278 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60383x1_2 : Sum (page 60383) 32 32 (-12329) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60383x2_3 : Sum (page 60383) 64 32 (-15661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60383x1_3 : Sum (page 60383) 32 64 (-27990) := join (a:=32) (n:=32) (m:=32) (z:=(-12329)) (w:=(-15661)) p60383x1_2 p60383x2_3
private theorem p60383x0_3 : Sum (page 60383) 0 96 (-12712) := join (a:=0) (n:=32) (m:=64) (z:=15278) (w:=(-27990)) p60383x0_1 p60383x1_3
private theorem r60383 : Mixed 60383 60384 := rect_one (certify (K:=168) (blocks:=96) (s:=(-55)) (t:=(-12712)) (by decide +kernel) s60383x0_1 p60383x0_3 (by decide +kernel))
private theorem g60383 : Mixed 60384 60397 := from_sparse (skip_interval (n:=13) (w:=0x4028080608418080e04018080a20) (by decide +kernel))
private theorem s60397x0_1 : Sum (candidate 60397) 1 168 (-61) := checked (by decide +kernel)
private theorem p60397x0_1 : Sum (page 60397) 0 32 15260 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60397x1_2 : Sum (page 60397) 32 32 (-12282) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60397x2_3 : Sum (page 60397) 64 32 (-15684) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60397x1_3 : Sum (page 60397) 32 64 (-27966) := join (a:=32) (n:=32) (m:=32) (z:=(-12282)) (w:=(-15684)) p60397x1_2 p60397x2_3
private theorem p60397x0_3 : Sum (page 60397) 0 96 (-12706) := join (a:=0) (n:=32) (m:=64) (z:=15260) (w:=(-27966)) p60397x0_1 p60397x1_3
private theorem r60397 : Mixed 60397 60398 := rect_one (certify (K:=168) (blocks:=96) (s:=(-61)) (t:=(-12706)) (by decide +kernel) s60397x0_1 p60397x0_3 (by decide +kernel))
private theorem g60397 : Mixed 60398 60413 := from_sparse (skip_interval (n:=15) (w:=0x100602608203a02018100e02058403602) (by decide +kernel))
private theorem s60413x0_1 : Sum (candidate 60413) 1 168 (-32) := checked (by decide +kernel)
private theorem p60413x0_1 : Sum (page 60413) 0 32 15193 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60413x1_2 : Sum (page 60413) 32 32 (-12245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60413x2_3 : Sum (page 60413) 64 32 (-15683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60413x1_3 : Sum (page 60413) 32 64 (-27928) := join (a:=32) (n:=32) (m:=32) (z:=(-12245)) (w:=(-15683)) p60413x1_2 p60413x2_3
private theorem p60413x0_3 : Sum (page 60413) 0 96 (-12735) := join (a:=0) (n:=32) (m:=64) (z:=15193) (w:=(-27928)) p60413x0_1 p60413x1_3
private theorem r60413 : Mixed 60413 60414 := rect_one (certify (K:=168) (blocks:=96) (s:=(-32)) (t:=(-12735)) (by decide +kernel) s60413x0_1 p60413x0_3 (by decide +kernel))
private theorem g60413 : Mixed 60414 60427 := from_sparse (skip_interval (n:=13) (w:=0x20c82006020b8103e02048ec0a02) (by decide +kernel))
private theorem s60427x0_1 : Sum (candidate 60427) 1 168 (-9) := checked (by decide +kernel)
private theorem p60427x0_1 : Sum (page 60427) 0 32 15190 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60427x1_2 : Sum (page 60427) 32 32 (-12272) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60427x2_3 : Sum (page 60427) 64 32 (-15676) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60427x1_3 : Sum (page 60427) 32 64 (-27948) := join (a:=32) (n:=32) (m:=32) (z:=(-12272)) (w:=(-15676)) p60427x1_2 p60427x2_3
private theorem p60427x0_3 : Sum (page 60427) 0 96 (-12758) := join (a:=0) (n:=32) (m:=64) (z:=15190) (w:=(-27948)) p60427x0_1 p60427x1_3
private theorem r60427 : Mixed 60427 60428 := rect_one (certify (K:=168) (blocks:=96) (s:=(-9)) (t:=(-12758)) (by decide +kernel) s60427x0_1 p60427x0_3 (by decide +kernel))
private theorem g60427 : Mixed 60428 60443 := from_sparse (skip_interval (n:=15) (w:=0x80608098081a0404809be10038080604) (by decide +kernel))
private theorem s60443x0_1 : Sum (candidate 60443) 1 168 (-120) := checked (by decide +kernel)
private theorem p60443x0_1 : Sum (page 60443) 0 32 15229 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60443x1_2 : Sum (page 60443) 32 32 (-12265) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60443x2_3 : Sum (page 60443) 64 32 (-15611) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60443x1_3 : Sum (page 60443) 32 64 (-27876) := join (a:=32) (n:=32) (m:=32) (z:=(-12265)) (w:=(-15611)) p60443x1_2 p60443x2_3
private theorem p60443x0_3 : Sum (page 60443) 0 96 (-12647) := join (a:=0) (n:=32) (m:=64) (z:=15229) (w:=(-27876)) p60443x0_1 p60443x1_3
private theorem r60443 : Mixed 60443 60444 := rect_one (certify (K:=168) (blocks:=96) (s:=(-120)) (t:=(-12647)) (by decide +kernel) s60443x0_1 p60443x0_3 (by decide +kernel))
private theorem g60443 : Mixed 60444 60449 := from_sparse (skip_interval (n:=5) (w:=0x20018080a04) (by decide +kernel))
private theorem s60449x0_1 : Sum (candidate 60449) 1 168 (-131) := checked (by decide +kernel)
private theorem p60449x0_1 : Sum (page 60449) 0 32 15202 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60449x1_2 : Sum (page 60449) 32 32 (-12251) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60449x2_3 : Sum (page 60449) 64 32 (-15587) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60449x1_3 : Sum (page 60449) 32 64 (-27838) := join (a:=32) (n:=32) (m:=32) (z:=(-12251)) (w:=(-15587)) p60449x1_2 p60449x2_3
private theorem p60449x0_3 : Sum (page 60449) 0 96 (-12636) := join (a:=0) (n:=32) (m:=64) (z:=15202) (w:=(-27838)) p60449x0_1 p60449x1_3
private theorem r60449 : Mixed 60449 60450 := rect_one (certify (K:=168) (blocks:=96) (s:=(-131)) (t:=(-12636)) (by decide +kernel) s60449x0_1 p60449x0_3 (by decide +kernel))
private theorem g60449 : Mixed 60450 60457 := from_sparse (skip_interval (n:=7) (w:=0x200a020d8107a02) (by decide +kernel))
private theorem s60457x0_1 : Sum (candidate 60457) 1 168 (-138) := checked (by decide +kernel)
private theorem p60457x0_1 : Sum (page 60457) 0 32 15232 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60457x1_2 : Sum (page 60457) 32 32 (-12272) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60457x2_3 : Sum (page 60457) 64 32 (-15589) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60457x1_3 : Sum (page 60457) 32 64 (-27861) := join (a:=32) (n:=32) (m:=32) (z:=(-12272)) (w:=(-15589)) p60457x1_2 p60457x2_3
private theorem p60457x0_3 : Sum (page 60457) 0 96 (-12629) := join (a:=0) (n:=32) (m:=64) (z:=15232) (w:=(-27861)) p60457x0_1 p60457x1_3
private theorem r60457 : Mixed 60457 60458 := rect_one (certify (K:=168) (blocks:=96) (s:=(-138)) (t:=(-12629)) (by decide +kernel) s60457x0_1 p60457x0_3 (by decide +kernel))
private theorem g60457 : Mixed 60458 60493 := from_sparse (skip_interval (n:=35) (w:=0x11e202048200e020281006020f9018a02018103202038201202088101602018401a02338100602) (by decide +kernel))
private theorem s60493x0_1 : Sum (candidate 60493) 1 168 (-133) := checked (by decide +kernel)
private theorem p60493x0_1 : Sum (page 60493) 0 32 15203 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60493x1_2 : Sum (page 60493) 32 32 (-12229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60493x2_3 : Sum (page 60493) 64 32 (-15608) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60493x1_3 : Sum (page 60493) 32 64 (-27837) := join (a:=32) (n:=32) (m:=32) (z:=(-12229)) (w:=(-15608)) p60493x1_2 p60493x2_3
private theorem p60493x0_3 : Sum (page 60493) 0 96 (-12634) := join (a:=0) (n:=32) (m:=64) (z:=15203) (w:=(-27837)) p60493x0_1 p60493x1_3
private theorem r60493 : Mixed 60493 60494 := rect_one (certify (K:=168) (blocks:=96) (s:=(-133)) (t:=(-12634)) (by decide +kernel) s60493x0_1 p60493x0_3 (by decide +kernel))
private theorem g60493 : Mixed 60494 60497 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s60497x0_1 : Sum (candidate 60497) 1 168 (-103) := checked (by decide +kernel)
private theorem p60497x0_1 : Sum (page 60497) 0 32 15232 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60497x1_2 : Sum (page 60497) 32 32 (-12269) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60497x2_3 : Sum (page 60497) 64 32 (-15627) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60497x1_3 : Sum (page 60497) 32 64 (-27896) := join (a:=32) (n:=32) (m:=32) (z:=(-12269)) (w:=(-15627)) p60497x1_2 p60497x2_3
private theorem p60497x0_3 : Sum (page 60497) 0 96 (-12664) := join (a:=0) (n:=32) (m:=64) (z:=15232) (w:=(-27896)) p60497x0_1 p60497x1_3
private theorem r60497 : Mixed 60497 60498 := rect_one (certify (K:=168) (blocks:=96) (s:=(-103)) (t:=(-12664)) (by decide +kernel) s60497x0_1 p60497x0_3 (by decide +kernel))
private theorem g60497 : Mixed 60498 60509 := from_sparse (skip_interval (n:=11) (w:=0x10a60202820220201810ca02) (by decide +kernel))
private theorem s60509x0_1 : Sum (candidate 60509) 1 168 (-113) := checked (by decide +kernel)
private theorem p60509x0_1 : Sum (page 60509) 0 32 15199 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60509x1_2 : Sum (page 60509) 32 32 (-12248) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60509x2_3 : Sum (page 60509) 64 32 (-15605) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p60509x1_3 : Sum (page 60509) 32 64 (-27853) := join (a:=32) (n:=32) (m:=32) (z:=(-12248)) (w:=(-15605)) p60509x1_2 p60509x2_3
private theorem p60509x0_3 : Sum (page 60509) 0 96 (-12654) := join (a:=0) (n:=32) (m:=64) (z:=15199) (w:=(-27853)) p60509x0_1 p60509x1_3
private theorem r60509 : Mixed 60509 60510 := rect_one (certify (K:=168) (blocks:=96) (s:=(-113)) (t:=(-12654)) (by decide +kernel) s60509x0_1 p60509x0_3 (by decide +kernel))
private theorem g60509 : Mixed 60510 60521 := from_sparse (skip_interval (n:=11) (w:=0x200602248100a02018801602) (by decide +kernel))
private theorem h0_1 : Mixed 59957 59958 := r59957
private theorem h1_2 : Mixed 59958 59971 := g59957
private theorem h2_3 : Mixed 59971 59972 := r59971
private theorem h1_3 : Mixed 59958 59972 := mixed_join (b:=59971) h1_2 h2_3
private theorem h0_3 : Mixed 59957 59972 := mixed_join (b:=59958) h0_1 h1_3
private theorem h3_4 : Mixed 59972 59981 := g59971
private theorem h4_5 : Mixed 59981 59982 := r59981
private theorem h5_6 : Mixed 59982 59999 := g59981
private theorem h4_6 : Mixed 59981 59999 := mixed_join (b:=59982) h4_5 h5_6
private theorem h3_6 : Mixed 59972 59999 := mixed_join (b:=59981) h3_4 h4_6
private theorem h0_6 : Mixed 59957 59999 := mixed_join (b:=59972) h0_3 h3_6
private theorem h6_7 : Mixed 59999 60000 := r59999
private theorem h7_8 : Mixed 60000 60013 := g59999
private theorem h8_9 : Mixed 60013 60014 := r60013
private theorem h7_9 : Mixed 60000 60014 := mixed_join (b:=60013) h7_8 h8_9
private theorem h6_9 : Mixed 59999 60014 := mixed_join (b:=60000) h6_7 h7_9
private theorem h9_10 : Mixed 60014 60017 := g60013
private theorem h10_11 : Mixed 60017 60018 := r60017
private theorem h11_12 : Mixed 60018 60029 := g60017
private theorem h10_12 : Mixed 60017 60029 := mixed_join (b:=60018) h10_11 h11_12
private theorem h9_12 : Mixed 60014 60029 := mixed_join (b:=60017) h9_10 h10_12
private theorem h6_12 : Mixed 59999 60029 := mixed_join (b:=60014) h6_9 h9_12
private theorem h0_12 : Mixed 59957 60029 := mixed_join (b:=59999) h0_6 h6_12
private theorem h12_13 : Mixed 60029 60030 := r60029
private theorem h13_14 : Mixed 60030 60037 := g60029
private theorem h14_15 : Mixed 60037 60038 := r60037
private theorem h13_15 : Mixed 60030 60038 := mixed_join (b:=60037) h13_14 h14_15
private theorem h12_15 : Mixed 60029 60038 := mixed_join (b:=60030) h12_13 h13_15
private theorem h15_16 : Mixed 60038 60041 := g60037
private theorem h16_17 : Mixed 60041 60042 := r60041
private theorem h17_18 : Mixed 60042 60077 := g60041
private theorem h16_18 : Mixed 60041 60077 := mixed_join (b:=60042) h16_17 h17_18
private theorem h15_18 : Mixed 60038 60077 := mixed_join (b:=60041) h15_16 h16_18
private theorem h12_18 : Mixed 60029 60077 := mixed_join (b:=60038) h12_15 h15_18
private theorem h18_19 : Mixed 60077 60078 := r60077
private theorem h19_20 : Mixed 60078 60083 := g60077
private theorem h20_21 : Mixed 60083 60084 := r60083
private theorem h19_21 : Mixed 60078 60084 := mixed_join (b:=60083) h19_20 h20_21
private theorem h18_21 : Mixed 60077 60084 := mixed_join (b:=60078) h18_19 h19_21
private theorem h21_22 : Mixed 60084 60089 := g60083
private theorem h22_23 : Mixed 60089 60090 := r60089
private theorem h23_24 : Mixed 60090 60091 := g60089
private theorem h22_24 : Mixed 60089 60091 := mixed_join (b:=60090) h22_23 h23_24
private theorem h21_24 : Mixed 60084 60091 := mixed_join (b:=60089) h21_22 h22_24
private theorem h18_24 : Mixed 60077 60091 := mixed_join (b:=60084) h18_21 h21_24
private theorem h12_24 : Mixed 60029 60091 := mixed_join (b:=60077) h12_18 h18_24
private theorem h0_24 : Mixed 59957 60091 := mixed_join (b:=60029) h0_12 h12_24
private theorem h24_25 : Mixed 60091 60092 := r60091
private theorem h25_26 : Mixed 60092 60101 := g60091
private theorem h26_27 : Mixed 60101 60102 := r60101
private theorem h25_27 : Mixed 60092 60102 := mixed_join (b:=60101) h25_26 h26_27
private theorem h24_27 : Mixed 60091 60102 := mixed_join (b:=60092) h24_25 h25_27
private theorem h27_28 : Mixed 60102 60103 := g60101
private theorem h28_29 : Mixed 60103 60104 := r60103
private theorem h29_30 : Mixed 60104 60107 := g60103
private theorem h28_30 : Mixed 60103 60107 := mixed_join (b:=60104) h28_29 h29_30
private theorem h27_30 : Mixed 60102 60107 := mixed_join (b:=60103) h27_28 h28_30
private theorem h24_30 : Mixed 60091 60107 := mixed_join (b:=60102) h24_27 h27_30
private theorem h30_31 : Mixed 60107 60108 := r60107
private theorem h31_32 : Mixed 60108 60127 := g60107
private theorem h32_33 : Mixed 60127 60128 := r60127
private theorem h31_33 : Mixed 60108 60128 := mixed_join (b:=60127) h31_32 h32_33
private theorem h30_33 : Mixed 60107 60128 := mixed_join (b:=60108) h30_31 h31_33
private theorem h33_34 : Mixed 60128 60133 := g60127
private theorem h34_35 : Mixed 60133 60134 := r60133
private theorem h35_36 : Mixed 60134 60139 := g60133
private theorem h34_36 : Mixed 60133 60139 := mixed_join (b:=60134) h34_35 h35_36
private theorem h33_36 : Mixed 60128 60139 := mixed_join (b:=60133) h33_34 h34_36
private theorem h30_36 : Mixed 60107 60139 := mixed_join (b:=60128) h30_33 h33_36
private theorem h24_36 : Mixed 60091 60139 := mixed_join (b:=60107) h24_30 h30_36
private theorem h36_37 : Mixed 60139 60140 := r60139
private theorem h37_38 : Mixed 60140 60149 := g60139
private theorem h38_39 : Mixed 60149 60150 := r60149
private theorem h37_39 : Mixed 60140 60150 := mixed_join (b:=60149) h37_38 h38_39
private theorem h36_39 : Mixed 60139 60150 := mixed_join (b:=60140) h36_37 h37_39
private theorem h39_40 : Mixed 60150 60161 := g60149
private theorem h40_41 : Mixed 60161 60162 := r60161
private theorem h41_42 : Mixed 60162 60167 := g60161
private theorem h40_42 : Mixed 60161 60167 := mixed_join (b:=60162) h40_41 h41_42
private theorem h39_42 : Mixed 60150 60167 := mixed_join (b:=60161) h39_40 h40_42
private theorem h36_42 : Mixed 60139 60167 := mixed_join (b:=60150) h36_39 h39_42
private theorem h42_43 : Mixed 60167 60168 := r60167
private theorem h43_44 : Mixed 60168 60169 := g60167
private theorem h44_45 : Mixed 60169 60170 := r60169
private theorem h43_45 : Mixed 60168 60170 := mixed_join (b:=60169) h43_44 h44_45
private theorem h42_45 : Mixed 60167 60170 := mixed_join (b:=60168) h42_43 h43_45
private theorem h45_46 : Mixed 60170 60209 := g60169
private theorem h46_47 : Mixed 60209 60210 := r60209
private theorem h47_48 : Mixed 60210 60217 := g60209
private theorem h46_48 : Mixed 60209 60217 := mixed_join (b:=60210) h46_47 h47_48
private theorem h45_48 : Mixed 60170 60217 := mixed_join (b:=60209) h45_46 h46_48
private theorem h42_48 : Mixed 60167 60217 := mixed_join (b:=60170) h42_45 h45_48
private theorem h36_48 : Mixed 60139 60217 := mixed_join (b:=60167) h36_42 h42_48
private theorem h24_48 : Mixed 60091 60217 := mixed_join (b:=60139) h24_36 h36_48
private theorem h0_48 : Mixed 59957 60217 := mixed_join (b:=60091) h0_24 h24_48
private theorem h48_49 : Mixed 60217 60218 := r60217
private theorem h49_50 : Mixed 60218 60223 := g60217
private theorem h50_51 : Mixed 60223 60224 := r60223
private theorem h49_51 : Mixed 60218 60224 := mixed_join (b:=60223) h49_50 h50_51
private theorem h48_51 : Mixed 60217 60224 := mixed_join (b:=60218) h48_49 h49_51
private theorem h51_52 : Mixed 60224 60251 := g60223
private theorem h52_53 : Mixed 60251 60252 := r60251
private theorem h53_54 : Mixed 60252 60257 := g60251
private theorem h52_54 : Mixed 60251 60257 := mixed_join (b:=60252) h52_53 h53_54
private theorem h51_54 : Mixed 60224 60257 := mixed_join (b:=60251) h51_52 h52_54
private theorem h48_54 : Mixed 60217 60257 := mixed_join (b:=60224) h48_51 h51_54
private theorem h54_55 : Mixed 60257 60258 := r60257
private theorem h55_56 : Mixed 60258 60259 := g60257
private theorem h56_57 : Mixed 60259 60260 := r60259
private theorem h55_57 : Mixed 60258 60260 := mixed_join (b:=60259) h55_56 h56_57
private theorem h54_57 : Mixed 60257 60260 := mixed_join (b:=60258) h54_55 h55_57
private theorem h57_58 : Mixed 60260 60271 := g60259
private theorem h58_59 : Mixed 60271 60272 := r60271
private theorem h59_60 : Mixed 60272 60289 := g60271
private theorem h58_60 : Mixed 60271 60289 := mixed_join (b:=60272) h58_59 h59_60
private theorem h57_60 : Mixed 60260 60289 := mixed_join (b:=60271) h57_58 h58_60
private theorem h54_60 : Mixed 60257 60289 := mixed_join (b:=60260) h54_57 h57_60
private theorem h48_60 : Mixed 60217 60289 := mixed_join (b:=60257) h48_54 h54_60
private theorem h60_61 : Mixed 60289 60290 := r60289
private theorem h61_62 : Mixed 60290 60293 := g60289
private theorem h62_63 : Mixed 60293 60294 := r60293
private theorem h61_63 : Mixed 60290 60294 := mixed_join (b:=60293) h61_62 h62_63
private theorem h60_63 : Mixed 60289 60294 := mixed_join (b:=60290) h60_61 h61_63
private theorem h63_64 : Mixed 60294 60317 := g60293
private theorem h64_65 : Mixed 60317 60318 := r60317
private theorem h65_66 : Mixed 60318 60331 := g60317
private theorem h64_66 : Mixed 60317 60331 := mixed_join (b:=60318) h64_65 h65_66
private theorem h63_66 : Mixed 60294 60331 := mixed_join (b:=60317) h63_64 h64_66
private theorem h60_66 : Mixed 60289 60331 := mixed_join (b:=60294) h60_63 h63_66
private theorem h66_67 : Mixed 60331 60332 := r60331
private theorem h67_68 : Mixed 60332 60337 := g60331
private theorem h68_69 : Mixed 60337 60338 := r60337
private theorem h67_69 : Mixed 60332 60338 := mixed_join (b:=60337) h67_68 h68_69
private theorem h66_69 : Mixed 60331 60338 := mixed_join (b:=60332) h66_67 h67_69
private theorem h69_70 : Mixed 60338 60343 := g60337
private theorem h70_71 : Mixed 60343 60344 := r60343
private theorem h71_72 : Mixed 60344 60353 := g60343
private theorem h70_72 : Mixed 60343 60353 := mixed_join (b:=60344) h70_71 h71_72
private theorem h69_72 : Mixed 60338 60353 := mixed_join (b:=60343) h69_70 h70_72
private theorem h66_72 : Mixed 60331 60353 := mixed_join (b:=60338) h66_69 h69_72
private theorem h60_72 : Mixed 60289 60353 := mixed_join (b:=60331) h60_66 h66_72
private theorem h48_72 : Mixed 60217 60353 := mixed_join (b:=60289) h48_60 h60_72
private theorem h72_73 : Mixed 60353 60354 := r60353
private theorem h73_74 : Mixed 60354 60373 := g60353
private theorem h74_75 : Mixed 60373 60374 := r60373
private theorem h73_75 : Mixed 60354 60374 := mixed_join (b:=60373) h73_74 h74_75
private theorem h72_75 : Mixed 60353 60374 := mixed_join (b:=60354) h72_73 h73_75
private theorem h75_76 : Mixed 60374 60383 := g60373
private theorem h76_77 : Mixed 60383 60384 := r60383
private theorem h77_78 : Mixed 60384 60397 := g60383
private theorem h76_78 : Mixed 60383 60397 := mixed_join (b:=60384) h76_77 h77_78
private theorem h75_78 : Mixed 60374 60397 := mixed_join (b:=60383) h75_76 h76_78
private theorem h72_78 : Mixed 60353 60397 := mixed_join (b:=60374) h72_75 h75_78
private theorem h78_79 : Mixed 60397 60398 := r60397
private theorem h79_80 : Mixed 60398 60413 := g60397
private theorem h80_81 : Mixed 60413 60414 := r60413
private theorem h79_81 : Mixed 60398 60414 := mixed_join (b:=60413) h79_80 h80_81
private theorem h78_81 : Mixed 60397 60414 := mixed_join (b:=60398) h78_79 h79_81
private theorem h81_82 : Mixed 60414 60427 := g60413
private theorem h82_83 : Mixed 60427 60428 := r60427
private theorem h83_84 : Mixed 60428 60443 := g60427
private theorem h82_84 : Mixed 60427 60443 := mixed_join (b:=60428) h82_83 h83_84
private theorem h81_84 : Mixed 60414 60443 := mixed_join (b:=60427) h81_82 h82_84
private theorem h78_84 : Mixed 60397 60443 := mixed_join (b:=60414) h78_81 h81_84
private theorem h72_84 : Mixed 60353 60443 := mixed_join (b:=60397) h72_78 h78_84
private theorem h84_85 : Mixed 60443 60444 := r60443
private theorem h85_86 : Mixed 60444 60449 := g60443
private theorem h86_87 : Mixed 60449 60450 := r60449
private theorem h85_87 : Mixed 60444 60450 := mixed_join (b:=60449) h85_86 h86_87
private theorem h84_87 : Mixed 60443 60450 := mixed_join (b:=60444) h84_85 h85_87
private theorem h87_88 : Mixed 60450 60457 := g60449
private theorem h88_89 : Mixed 60457 60458 := r60457
private theorem h89_90 : Mixed 60458 60493 := g60457
private theorem h88_90 : Mixed 60457 60493 := mixed_join (b:=60458) h88_89 h89_90
private theorem h87_90 : Mixed 60450 60493 := mixed_join (b:=60457) h87_88 h88_90
private theorem h84_90 : Mixed 60443 60493 := mixed_join (b:=60450) h84_87 h87_90
private theorem h90_91 : Mixed 60493 60494 := r60493
private theorem h91_92 : Mixed 60494 60497 := g60493
private theorem h92_93 : Mixed 60497 60498 := r60497
private theorem h91_93 : Mixed 60494 60498 := mixed_join (b:=60497) h91_92 h92_93
private theorem h90_93 : Mixed 60493 60498 := mixed_join (b:=60494) h90_91 h91_93
private theorem h93_94 : Mixed 60498 60509 := g60497
private theorem h94_95 : Mixed 60509 60510 := r60509
private theorem h95_96 : Mixed 60510 60521 := g60509
private theorem h94_96 : Mixed 60509 60521 := mixed_join (b:=60510) h94_95 h95_96
private theorem h93_96 : Mixed 60498 60521 := mixed_join (b:=60509) h93_94 h94_96
private theorem h90_96 : Mixed 60493 60521 := mixed_join (b:=60498) h90_93 h93_96
private theorem h84_96 : Mixed 60443 60521 := mixed_join (b:=60493) h84_90 h90_96
private theorem h72_96 : Mixed 60353 60521 := mixed_join (b:=60443) h72_84 h84_96
private theorem h48_96 : Mixed 60217 60521 := mixed_join (b:=60353) h48_72 h72_96
private theorem h0_96 : Mixed 59957 60521 := mixed_join (b:=60217) h0_48 h48_96
public theorem rows : Mixed 59957 60521 := h0_96
end ButheNumeric.Rect.RectGroup128
