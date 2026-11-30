module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup053
private theorem s22111x0_1 : Sum (candidate 22111) 1 192 137 := checked (by decide +kernel)
private theorem s22111x1_2 : Sum (candidate 22111) 193 87 1058 := checked (by decide +kernel)
private theorem s22111x0_2 : Sum (candidate 22111) 1 279 1195 := join (a:=1) (n:=192) (m:=87) (z:=137) (w:=1058) s22111x0_1 s22111x1_2
private theorem p22111x0_1 : Sum (page 22111) 0 32 41639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22111x1_2 : Sum (page 22111) 32 32 (-33472) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22111x0_2 : Sum (page 22111) 0 64 8167 := join (a:=0) (n:=32) (m:=32) (z:=41639) (w:=(-33472)) p22111x0_1 p22111x1_2
private theorem p22111x2_3 : Sum (page 22111) 64 32 (-42891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22111x3_4 : Sum (page 22111) 96 32 30403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22111x4_5 : Sum (page 22111) 128 30 (-9707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22111x3_5 : Sum (page 22111) 96 62 20696 := join (a:=96) (n:=32) (m:=30) (z:=30403) (w:=(-9707)) p22111x3_4 p22111x4_5
private theorem p22111x2_5 : Sum (page 22111) 64 94 (-22195) := join (a:=64) (n:=32) (m:=62) (z:=(-42891)) (w:=20696) p22111x2_3 p22111x3_5
private theorem p22111x0_5 : Sum (page 22111) 0 158 (-14028) := join (a:=0) (n:=64) (m:=94) (z:=8167) (w:=(-22195)) p22111x0_2 p22111x2_5
private theorem r22111 : Mixed 22111 22112 := rect_one (certify (K:=279) (blocks:=158) (s:=1195) (t:=(-14028)) (by decide +kernel) s22111x0_2 p22111x0_5 (by decide +kernel))
private theorem g22111 : Mixed 22112 22123 := from_sparse (skip_interval (n:=11) (w:=0x8160801808220402808b620) (by decide +kernel))
private theorem s22123x0_1 : Sum (candidate 22123) 1 192 121 := checked (by decide +kernel)
private theorem s22123x1_2 : Sum (candidate 22123) 193 87 1196 := checked (by decide +kernel)
private theorem s22123x0_2 : Sum (candidate 22123) 1 279 1317 := join (a:=1) (n:=192) (m:=87) (z:=121) (w:=1196) s22123x0_1 s22123x1_2
private theorem p22123x0_1 : Sum (page 22123) 0 32 41626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22123x1_2 : Sum (page 22123) 32 32 (-33634) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22123x0_2 : Sum (page 22123) 0 64 7992 := join (a:=0) (n:=32) (m:=32) (z:=41626) (w:=(-33634)) p22123x0_1 p22123x1_2
private theorem p22123x2_3 : Sum (page 22123) 64 32 (-42875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22123x3_4 : Sum (page 22123) 96 32 30432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22123x4_5 : Sum (page 22123) 128 30 (-9699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22123x3_5 : Sum (page 22123) 96 62 20733 := join (a:=96) (n:=32) (m:=30) (z:=30432) (w:=(-9699)) p22123x3_4 p22123x4_5
private theorem p22123x2_5 : Sum (page 22123) 64 94 (-22142) := join (a:=64) (n:=32) (m:=62) (z:=(-42875)) (w:=20733) p22123x2_3 p22123x3_5
private theorem p22123x0_5 : Sum (page 22123) 0 158 (-14150) := join (a:=0) (n:=64) (m:=94) (z:=7992) (w:=(-22142)) p22123x0_2 p22123x2_5
private theorem r22123 : Mixed 22123 22124 := rect_one (certify (K:=279) (blocks:=158) (s:=1317) (t:=(-14150)) (by decide +kernel) s22123x0_2 p22123x0_5 (by decide +kernel))
private theorem g22123 : Mixed 22124 22129 := from_sparse (skip_interval (n:=5) (w:=0x10038080604) (by decide +kernel))
private theorem s22129x0_1 : Sum (candidate 22129) 1 192 (-25) := checked (by decide +kernel)
private theorem s22129x1_2 : Sum (candidate 22129) 193 87 1286 := checked (by decide +kernel)
private theorem s22129x0_2 : Sum (candidate 22129) 1 279 1261 := join (a:=1) (n:=192) (m:=87) (z:=(-25)) (w:=1286) s22129x0_1 s22129x1_2
private theorem p22129x0_1 : Sum (page 22129) 0 32 41629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22129x1_2 : Sum (page 22129) 32 32 (-33531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22129x0_2 : Sum (page 22129) 0 64 8098 := join (a:=0) (n:=32) (m:=32) (z:=41629) (w:=(-33531)) p22129x0_1 p22129x1_2
private theorem p22129x2_3 : Sum (page 22129) 64 32 (-42891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22129x3_4 : Sum (page 22129) 96 32 30369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22129x4_5 : Sum (page 22129) 128 30 (-9670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22129x3_5 : Sum (page 22129) 96 62 20699 := join (a:=96) (n:=32) (m:=30) (z:=30369) (w:=(-9670)) p22129x3_4 p22129x4_5
private theorem p22129x2_5 : Sum (page 22129) 64 94 (-22192) := join (a:=64) (n:=32) (m:=62) (z:=(-42891)) (w:=20699) p22129x2_3 p22129x3_5
private theorem p22129x0_5 : Sum (page 22129) 0 158 (-14094) := join (a:=0) (n:=64) (m:=94) (z:=8098) (w:=(-22192)) p22129x0_2 p22129x2_5
private theorem r22129 : Mixed 22129 22130 := rect_one (certify (K:=279) (blocks:=158) (s:=1261) (t:=(-14094)) (by decide +kernel) s22129x0_2 p22129x0_5 (by decide +kernel))
private theorem g22129 : Mixed 22130 22133 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s22133x0_1 : Sum (candidate 22133) 1 192 (-83) := checked (by decide +kernel)
private theorem s22133x1_2 : Sum (candidate 22133) 193 87 1273 := checked (by decide +kernel)
private theorem s22133x0_2 : Sum (candidate 22133) 1 279 1190 := join (a:=1) (n:=192) (m:=87) (z:=(-83)) (w:=1273) s22133x0_1 s22133x1_2
private theorem p22133x0_1 : Sum (page 22133) 0 32 41565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22133x1_2 : Sum (page 22133) 32 32 (-33460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22133x0_2 : Sum (page 22133) 0 64 8105 := join (a:=0) (n:=32) (m:=32) (z:=41565) (w:=(-33460)) p22133x0_1 p22133x1_2
private theorem p22133x2_3 : Sum (page 22133) 64 32 (-42817) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22133x3_4 : Sum (page 22133) 96 32 30314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22133x4_5 : Sum (page 22133) 128 30 (-9625) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22133x3_5 : Sum (page 22133) 96 62 20689 := join (a:=96) (n:=32) (m:=30) (z:=30314) (w:=(-9625)) p22133x3_4 p22133x4_5
private theorem p22133x2_5 : Sum (page 22133) 64 94 (-22128) := join (a:=64) (n:=32) (m:=62) (z:=(-42817)) (w:=20689) p22133x2_3 p22133x3_5
private theorem p22133x0_5 : Sum (page 22133) 0 158 (-14023) := join (a:=0) (n:=64) (m:=94) (z:=8105) (w:=(-22128)) p22133x0_2 p22133x2_5
private theorem r22133 : Mixed 22133 22134 := rect_one (certify (K:=279) (blocks:=158) (s:=1190) (t:=(-14023)) (by decide +kernel) s22133x0_2 p22133x0_5 (by decide +kernel))
private theorem g22133 : Mixed 22134 22147 := from_sparse (skip_interval (n:=13) (w:=0x202a000602038110602018200a02) (by decide +kernel))
private theorem s22147x0_1 : Sum (candidate 22147) 1 192 (-123) := checked (by decide +kernel)
private theorem s22147x1_2 : Sum (candidate 22147) 193 87 1318 := checked (by decide +kernel)
private theorem s22147x0_2 : Sum (candidate 22147) 1 279 1195 := join (a:=1) (n:=192) (m:=87) (z:=(-123)) (w:=1318) s22147x0_1 s22147x1_2
private theorem p22147x0_1 : Sum (page 22147) 0 32 41562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22147x1_2 : Sum (page 22147) 32 32 (-33468) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22147x0_2 : Sum (page 22147) 0 64 8094 := join (a:=0) (n:=32) (m:=32) (z:=41562) (w:=(-33468)) p22147x0_1 p22147x1_2
private theorem p22147x2_3 : Sum (page 22147) 64 32 (-42794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22147x3_4 : Sum (page 22147) 96 32 30290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22147x4_5 : Sum (page 22147) 128 30 (-9618) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22147x3_5 : Sum (page 22147) 96 62 20672 := join (a:=96) (n:=32) (m:=30) (z:=30290) (w:=(-9618)) p22147x3_4 p22147x4_5
private theorem p22147x2_5 : Sum (page 22147) 64 94 (-22122) := join (a:=64) (n:=32) (m:=62) (z:=(-42794)) (w:=20672) p22147x2_3 p22147x3_5
private theorem p22147x0_5 : Sum (page 22147) 0 158 (-14028) := join (a:=0) (n:=64) (m:=94) (z:=8094) (w:=(-22122)) p22147x0_2 p22147x2_5
private theorem r22147 : Mixed 22147 22148 := rect_one (certify (K:=279) (blocks:=158) (s:=1195) (t:=(-14028)) (by decide +kernel) s22147x0_2 p22147x0_5 (by decide +kernel))
private theorem g22147 : Mixed 22148 22153 := from_sparse (skip_interval (n:=5) (w:=0x8088081204) (by decide +kernel))
private theorem s22153x0_1 : Sum (candidate 22153) 1 192 (-120) := checked (by decide +kernel)
private theorem s22153x1_2 : Sum (candidate 22153) 193 87 1267 := checked (by decide +kernel)
private theorem s22153x0_2 : Sum (candidate 22153) 1 279 1147 := join (a:=1) (n:=192) (m:=87) (z:=(-120)) (w:=1267) s22153x0_1 s22153x1_2
private theorem p22153x0_1 : Sum (page 22153) 0 32 41554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22153x1_2 : Sum (page 22153) 32 32 (-33508) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22153x0_2 : Sum (page 22153) 0 64 8046 := join (a:=0) (n:=32) (m:=32) (z:=41554) (w:=(-33508)) p22153x0_1 p22153x1_2
private theorem p22153x2_3 : Sum (page 22153) 64 32 (-42740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22153x3_4 : Sum (page 22153) 96 32 30351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22153x4_5 : Sum (page 22153) 128 30 (-9637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22153x3_5 : Sum (page 22153) 96 62 20714 := join (a:=96) (n:=32) (m:=30) (z:=30351) (w:=(-9637)) p22153x3_4 p22153x4_5
private theorem p22153x2_5 : Sum (page 22153) 64 94 (-22026) := join (a:=64) (n:=32) (m:=62) (z:=(-42740)) (w:=20714) p22153x2_3 p22153x3_5
private theorem p22153x0_5 : Sum (page 22153) 0 158 (-13980) := join (a:=0) (n:=64) (m:=94) (z:=8046) (w:=(-22026)) p22153x0_2 p22153x2_5
private theorem r22153 : Mixed 22153 22154 := rect_one (certify (K:=279) (blocks:=158) (s:=1147) (t:=(-13980)) (by decide +kernel) s22153x0_2 p22153x0_5 (by decide +kernel))
private theorem g22153 : Mixed 22154 22157 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s22157x0_1 : Sum (candidate 22157) 1 192 (-196) := checked (by decide +kernel)
private theorem s22157x1_2 : Sum (candidate 22157) 193 86 1351 := checked (by decide +kernel)
private theorem s22157x0_2 : Sum (candidate 22157) 1 278 1155 := join (a:=1) (n:=192) (m:=86) (z:=(-196)) (w:=1351) s22157x0_1 s22157x1_2
private theorem p22157x0_1 : Sum (page 22157) 0 32 41583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22157x1_2 : Sum (page 22157) 32 32 (-33499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22157x0_2 : Sum (page 22157) 0 64 8084 := join (a:=0) (n:=32) (m:=32) (z:=41583) (w:=(-33499)) p22157x0_1 p22157x1_2
private theorem p22157x2_3 : Sum (page 22157) 64 32 (-42763) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22157x3_4 : Sum (page 22157) 96 32 30343 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22157x4_5 : Sum (page 22157) 128 30 (-9606) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22157x3_5 : Sum (page 22157) 96 62 20737 := join (a:=96) (n:=32) (m:=30) (z:=30343) (w:=(-9606)) p22157x3_4 p22157x4_5
private theorem p22157x2_5 : Sum (page 22157) 64 94 (-22026) := join (a:=64) (n:=32) (m:=62) (z:=(-42763)) (w:=20737) p22157x2_3 p22157x3_5
private theorem p22157x0_5 : Sum (page 22157) 0 158 (-13942) := join (a:=0) (n:=64) (m:=94) (z:=8084) (w:=(-22026)) p22157x0_2 p22157x2_5
private theorem r22157 : Mixed 22157 22158 := rect_one (certify (K:=278) (blocks:=158) (s:=1155) (t:=(-13942)) (by decide +kernel) s22157x0_2 p22157x0_5 (by decide +kernel))
private theorem g22157 : Mixed 22158 22159 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s22159x0_1 : Sum (candidate 22159) 1 192 (-162) := checked (by decide +kernel)
private theorem s22159x1_2 : Sum (candidate 22159) 193 86 1337 := checked (by decide +kernel)
private theorem s22159x0_2 : Sum (candidate 22159) 1 278 1175 := join (a:=1) (n:=192) (m:=86) (z:=(-162)) (w:=1337) s22159x0_1 s22159x1_2
private theorem p22159x0_1 : Sum (page 22159) 0 32 41538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22159x1_2 : Sum (page 22159) 32 32 (-33480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22159x0_2 : Sum (page 22159) 0 64 8058 := join (a:=0) (n:=32) (m:=32) (z:=41538) (w:=(-33480)) p22159x0_1 p22159x1_2
private theorem p22159x2_3 : Sum (page 22159) 64 32 (-42777) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22159x3_4 : Sum (page 22159) 96 32 30361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22159x4_5 : Sum (page 22159) 128 30 (-9604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22159x3_5 : Sum (page 22159) 96 62 20757 := join (a:=96) (n:=32) (m:=30) (z:=30361) (w:=(-9604)) p22159x3_4 p22159x4_5
private theorem p22159x2_5 : Sum (page 22159) 64 94 (-22020) := join (a:=64) (n:=32) (m:=62) (z:=(-42777)) (w:=20757) p22159x2_3 p22159x3_5
private theorem p22159x0_5 : Sum (page 22159) 0 158 (-13962) := join (a:=0) (n:=64) (m:=94) (z:=8058) (w:=(-22020)) p22159x0_2 p22159x2_5
private theorem r22159 : Mixed 22159 22160 := rect_one (certify (K:=278) (blocks:=158) (s:=1175) (t:=(-13962)) (by decide +kernel) s22159x0_2 p22159x0_5 (by decide +kernel))
private theorem g22159 : Mixed 22160 22171 := from_sparse (skip_interval (n:=11) (w:=0x80e080d8080a04128080610) (by decide +kernel))
private theorem s22171x0_1 : Sum (candidate 22171) 1 192 (-96) := checked (by decide +kernel)
private theorem s22171x1_2 : Sum (candidate 22171) 193 86 1346 := checked (by decide +kernel)
private theorem s22171x0_2 : Sum (candidate 22171) 1 278 1250 := join (a:=1) (n:=192) (m:=86) (z:=(-96)) (w:=1346) s22171x0_1 s22171x1_2
private theorem p22171x0_1 : Sum (page 22171) 0 32 41527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22171x1_2 : Sum (page 22171) 32 32 (-33432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22171x0_2 : Sum (page 22171) 0 64 8095 := join (a:=0) (n:=32) (m:=32) (z:=41527) (w:=(-33432)) p22171x0_1 p22171x1_2
private theorem p22171x2_3 : Sum (page 22171) 64 32 (-42820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22171x3_4 : Sum (page 22171) 96 32 30325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22171x4_5 : Sum (page 22171) 128 30 (-9637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22171x3_5 : Sum (page 22171) 96 62 20688 := join (a:=96) (n:=32) (m:=30) (z:=30325) (w:=(-9637)) p22171x3_4 p22171x4_5
private theorem p22171x2_5 : Sum (page 22171) 64 94 (-22132) := join (a:=64) (n:=32) (m:=62) (z:=(-42820)) (w:=20688) p22171x2_3 p22171x3_5
private theorem p22171x0_5 : Sum (page 22171) 0 158 (-14037) := join (a:=0) (n:=64) (m:=94) (z:=8095) (w:=(-22132)) p22171x0_2 p22171x2_5
private theorem r22171 : Mixed 22171 22172 := rect_one (certify (K:=278) (blocks:=158) (s:=1250) (t:=(-14037)) (by decide +kernel) s22171x0_2 p22171x0_5 (by decide +kernel))
private theorem g22171 : Mixed 22172 22189 := from_sparse (skip_interval (n:=17) (w:=0x40580812080380852040180886200c8080604) (by decide +kernel))
private theorem s22189x0_1 : Sum (candidate 22189) 1 192 (-87) := checked (by decide +kernel)
private theorem s22189x1_2 : Sum (candidate 22189) 193 86 1282 := checked (by decide +kernel)
private theorem s22189x0_2 : Sum (candidate 22189) 1 278 1195 := join (a:=1) (n:=192) (m:=86) (z:=(-87)) (w:=1282) s22189x0_1 s22189x1_2
private theorem p22189x0_1 : Sum (page 22189) 0 32 41493 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22189x1_2 : Sum (page 22189) 32 32 (-33410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22189x0_2 : Sum (page 22189) 0 64 8083 := join (a:=0) (n:=32) (m:=32) (z:=41493) (w:=(-33410)) p22189x0_1 p22189x1_2
private theorem p22189x2_3 : Sum (page 22189) 64 32 (-42657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22189x3_4 : Sum (page 22189) 96 32 30286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22189x4_5 : Sum (page 22189) 128 30 (-9694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22189x3_5 : Sum (page 22189) 96 62 20592 := join (a:=96) (n:=32) (m:=30) (z:=30286) (w:=(-9694)) p22189x3_4 p22189x4_5
private theorem p22189x2_5 : Sum (page 22189) 64 94 (-22065) := join (a:=64) (n:=32) (m:=62) (z:=(-42657)) (w:=20592) p22189x2_3 p22189x3_5
private theorem p22189x0_5 : Sum (page 22189) 0 158 (-13982) := join (a:=0) (n:=64) (m:=94) (z:=8083) (w:=(-22065)) p22189x0_2 p22189x2_5
private theorem r22189 : Mixed 22189 22190 := rect_one (certify (K:=278) (blocks:=158) (s:=1195) (t:=(-13982)) (by decide +kernel) s22189x0_2 p22189x0_5 (by decide +kernel))
private theorem g22189 : Mixed 22190 22193 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s22193x0_1 : Sum (candidate 22193) 1 192 (-74) := checked (by decide +kernel)
private theorem s22193x1_2 : Sum (candidate 22193) 193 86 1269 := checked (by decide +kernel)
private theorem s22193x0_2 : Sum (candidate 22193) 1 278 1195 := join (a:=1) (n:=192) (m:=86) (z:=(-74)) (w:=1269) s22193x0_1 s22193x1_2
private theorem p22193x0_1 : Sum (page 22193) 0 32 41512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22193x1_2 : Sum (page 22193) 32 32 (-33484) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22193x0_2 : Sum (page 22193) 0 64 8028 := join (a:=0) (n:=32) (m:=32) (z:=41512) (w:=(-33484)) p22193x0_1 p22193x1_2
private theorem p22193x2_3 : Sum (page 22193) 64 32 (-42655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22193x3_4 : Sum (page 22193) 96 32 30264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22193x4_5 : Sum (page 22193) 128 30 (-9619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22193x3_5 : Sum (page 22193) 96 62 20645 := join (a:=96) (n:=32) (m:=30) (z:=30264) (w:=(-9619)) p22193x3_4 p22193x4_5
private theorem p22193x2_5 : Sum (page 22193) 64 94 (-22010) := join (a:=64) (n:=32) (m:=62) (z:=(-42655)) (w:=20645) p22193x2_3 p22193x3_5
private theorem p22193x0_5 : Sum (page 22193) 0 158 (-13982) := join (a:=0) (n:=64) (m:=94) (z:=8028) (w:=(-22010)) p22193x0_2 p22193x2_5
private theorem r22193 : Mixed 22193 22194 := rect_one (certify (K:=278) (blocks:=158) (s:=1195) (t:=(-13982)) (by decide +kernel) s22193x0_2 p22193x0_5 (by decide +kernel))
private theorem g22193 : Mixed 22194 22201 := from_sparse (skip_interval (n:=7) (w:=0x209e02018100a02) (by decide +kernel))
private theorem s22201x0_1 : Sum (candidate 22201) 1 192 98 := checked (by decide +kernel)
private theorem s22201x1_2 : Sum (candidate 22201) 193 86 1180 := checked (by decide +kernel)
private theorem s22201x0_2 : Sum (candidate 22201) 1 278 1278 := join (a:=1) (n:=192) (m:=86) (z:=98) (w:=1180) s22201x0_1 s22201x1_2
private theorem p22201x0_1 : Sum (page 22201) 0 32 41477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22201x1_2 : Sum (page 22201) 32 32 (-33417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22201x0_2 : Sum (page 22201) 0 64 8060 := join (a:=0) (n:=32) (m:=32) (z:=41477) (w:=(-33417)) p22201x0_1 p22201x1_2
private theorem p22201x2_3 : Sum (page 22201) 64 32 (-42724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22201x3_4 : Sum (page 22201) 96 32 30200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22201x4_5 : Sum (page 22201) 128 30 (-9601) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22201x3_5 : Sum (page 22201) 96 62 20599 := join (a:=96) (n:=32) (m:=30) (z:=30200) (w:=(-9601)) p22201x3_4 p22201x4_5
private theorem p22201x2_5 : Sum (page 22201) 64 94 (-22125) := join (a:=64) (n:=32) (m:=62) (z:=(-42724)) (w:=20599) p22201x2_3 p22201x3_5
private theorem p22201x0_5 : Sum (page 22201) 0 158 (-14065) := join (a:=0) (n:=64) (m:=94) (z:=8060) (w:=(-22125)) p22201x0_2 p22201x2_5
private theorem r22201 : Mixed 22201 22202 := rect_one (certify (K:=278) (blocks:=158) (s:=1278) (t:=(-14065)) (by decide +kernel) s22201x0_2 p22201x0_5 (by decide +kernel))
private theorem g22201 : Mixed 22202 22229 := from_sparse (skip_interval (n:=27) (w:=0x1006020c8408e020d8102202068200602308100e02019006a02028101202) (by decide +kernel))
private theorem s22229x0_1 : Sum (candidate 22229) 1 192 (-216) := checked (by decide +kernel)
private theorem s22229x1_2 : Sum (candidate 22229) 193 86 1295 := checked (by decide +kernel)
private theorem s22229x0_2 : Sum (candidate 22229) 1 278 1079 := join (a:=1) (n:=192) (m:=86) (z:=(-216)) (w:=1295) s22229x0_1 s22229x1_2
private theorem p22229x0_1 : Sum (page 22229) 0 32 41413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22229x1_2 : Sum (page 22229) 32 32 (-33390) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22229x0_2 : Sum (page 22229) 0 64 8023 := join (a:=0) (n:=32) (m:=32) (z:=41413) (w:=(-33390)) p22229x0_1 p22229x1_2
private theorem p22229x2_3 : Sum (page 22229) 64 32 (-42602) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22229x3_4 : Sum (page 22229) 96 32 30313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22229x4_5 : Sum (page 22229) 128 30 (-9600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22229x3_5 : Sum (page 22229) 96 62 20713 := join (a:=96) (n:=32) (m:=30) (z:=30313) (w:=(-9600)) p22229x3_4 p22229x4_5
private theorem p22229x2_5 : Sum (page 22229) 64 94 (-21889) := join (a:=64) (n:=32) (m:=62) (z:=(-42602)) (w:=20713) p22229x2_3 p22229x3_5
private theorem p22229x0_5 : Sum (page 22229) 0 158 (-13866) := join (a:=0) (n:=64) (m:=94) (z:=8023) (w:=(-21889)) p22229x0_2 p22229x2_5
private theorem r22229 : Mixed 22229 22230 := rect_one (certify (K:=278) (blocks:=158) (s:=1079) (t:=(-13866)) (by decide +kernel) s22229x0_2 p22229x0_5 (by decide +kernel))
private theorem g22229 : Mixed 22230 22247 := from_sparse (skip_interval (n:=17) (w:=0x2018101a020b8801202128100a02018201602) (by decide +kernel))
private theorem s22247x0_1 : Sum (candidate 22247) 1 192 (-135) := checked (by decide +kernel)
private theorem s22247x1_2 : Sum (candidate 22247) 193 85 1408 := checked (by decide +kernel)
private theorem s22247x0_2 : Sum (candidate 22247) 1 277 1273 := join (a:=1) (n:=192) (m:=85) (z:=(-135)) (w:=1408) s22247x0_1 s22247x1_2
private theorem p22247x0_1 : Sum (page 22247) 0 32 41375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22247x1_2 : Sum (page 22247) 32 32 (-33392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22247x0_2 : Sum (page 22247) 0 64 7983 := join (a:=0) (n:=32) (m:=32) (z:=41375) (w:=(-33392)) p22247x0_1 p22247x1_2
private theorem p22247x2_3 : Sum (page 22247) 64 32 (-42622) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22247x3_4 : Sum (page 22247) 96 32 30184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22247x4_5 : Sum (page 22247) 128 30 (-9559) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22247x3_5 : Sum (page 22247) 96 62 20625 := join (a:=96) (n:=32) (m:=30) (z:=30184) (w:=(-9559)) p22247x3_4 p22247x4_5
private theorem p22247x2_5 : Sum (page 22247) 64 94 (-21997) := join (a:=64) (n:=32) (m:=62) (z:=(-42622)) (w:=20625) p22247x2_3 p22247x3_5
private theorem p22247x0_5 : Sum (page 22247) 0 158 (-14014) := join (a:=0) (n:=64) (m:=94) (z:=7983) (w:=(-21997)) p22247x0_2 p22247x2_5
private theorem r22247 : Mixed 22247 22248 := rect_one (certify (K:=277) (blocks:=158) (s:=1273) (t:=(-14014)) (by decide +kernel) s22247x0_2 p22247x0_5 (by decide +kernel))
private theorem g22247 : Mixed 22248 22259 := from_sparse (skip_interval (n:=11) (w:=0x81210028080e04018082608) (by decide +kernel))
private theorem s22259x0_1 : Sum (candidate 22259) 1 192 (-79) := checked (by decide +kernel)
private theorem s22259x1_2 : Sum (candidate 22259) 193 85 1383 := checked (by decide +kernel)
private theorem s22259x0_2 : Sum (candidate 22259) 1 277 1304 := join (a:=1) (n:=192) (m:=85) (z:=(-79)) (w:=1383) s22259x0_1 s22259x1_2
private theorem p22259x0_1 : Sum (page 22259) 0 32 41371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22259x1_2 : Sum (page 22259) 32 32 (-33383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22259x0_2 : Sum (page 22259) 0 64 7988 := join (a:=0) (n:=32) (m:=32) (z:=41371) (w:=(-33383)) p22259x0_1 p22259x1_2
private theorem p22259x2_3 : Sum (page 22259) 64 32 (-42583) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22259x3_4 : Sum (page 22259) 96 32 30169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22259x4_5 : Sum (page 22259) 128 30 (-9619) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22259x3_5 : Sum (page 22259) 96 62 20550 := join (a:=96) (n:=32) (m:=30) (z:=30169) (w:=(-9619)) p22259x3_4 p22259x4_5
private theorem p22259x2_5 : Sum (page 22259) 64 94 (-22033) := join (a:=64) (n:=32) (m:=62) (z:=(-42583)) (w:=20550) p22259x2_3 p22259x3_5
private theorem p22259x0_5 : Sum (page 22259) 0 158 (-14045) := join (a:=0) (n:=64) (m:=94) (z:=7988) (w:=(-22033)) p22259x0_2 p22259x2_5
private theorem r22259 : Mixed 22259 22260 := rect_one (certify (K:=277) (blocks:=158) (s:=1304) (t:=(-14045)) (by decide +kernel) s22259x0_2 p22259x0_5 (by decide +kernel))
private theorem g22259 : Mixed 22260 22271 := from_sparse (skip_interval (n:=11) (w:=0x80604038080a0801808e204) (by decide +kernel))
private theorem s22271x0_1 : Sum (candidate 22271) 1 192 (-240) := checked (by decide +kernel)
private theorem s22271x1_2 : Sum (candidate 22271) 193 85 1417 := checked (by decide +kernel)
private theorem s22271x0_2 : Sum (candidate 22271) 1 277 1177 := join (a:=1) (n:=192) (m:=85) (z:=(-240)) (w:=1417) s22271x0_1 s22271x1_2
private theorem p22271x0_1 : Sum (page 22271) 0 32 41323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22271x1_2 : Sum (page 22271) 32 32 (-33309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22271x0_2 : Sum (page 22271) 0 64 8014 := join (a:=0) (n:=32) (m:=32) (z:=41323) (w:=(-33309)) p22271x0_1 p22271x1_2
private theorem p22271x2_3 : Sum (page 22271) 64 32 (-42579) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22271x3_4 : Sum (page 22271) 96 32 30224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22271x4_5 : Sum (page 22271) 128 30 (-9577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22271x3_5 : Sum (page 22271) 96 62 20647 := join (a:=96) (n:=32) (m:=30) (z:=30224) (w:=(-9577)) p22271x3_4 p22271x4_5
private theorem p22271x2_5 : Sum (page 22271) 64 94 (-21932) := join (a:=64) (n:=32) (m:=62) (z:=(-42579)) (w:=20647) p22271x2_3 p22271x3_5
private theorem p22271x0_5 : Sum (page 22271) 0 158 (-13918) := join (a:=0) (n:=64) (m:=94) (z:=8014) (w:=(-21932)) p22271x0_2 p22271x2_5
private theorem r22271 : Mixed 22271 22272 := rect_one (certify (K:=277) (blocks:=158) (s:=1177) (t:=(-13918)) (by decide +kernel) s22271x0_2 p22271x0_5 (by decide +kernel))
private theorem g22271 : Mixed 22272 22273 := from_sparse (skip_interval (n:=1) (w:=0x57) (by decide +kernel))
private theorem s22273x0_1 : Sum (candidate 22273) 1 192 (-229) := checked (by decide +kernel)
private theorem s22273x1_2 : Sum (candidate 22273) 193 85 1347 := checked (by decide +kernel)
private theorem s22273x0_2 : Sum (candidate 22273) 1 277 1118 := join (a:=1) (n:=192) (m:=85) (z:=(-229)) (w:=1347) s22273x0_1 s22273x1_2
private theorem p22273x0_1 : Sum (page 22273) 0 32 41365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22273x1_2 : Sum (page 22273) 32 32 (-33291) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22273x0_2 : Sum (page 22273) 0 64 8074 := join (a:=0) (n:=32) (m:=32) (z:=41365) (w:=(-33291)) p22273x0_1 p22273x1_2
private theorem p22273x2_3 : Sum (page 22273) 64 32 (-42556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22273x3_4 : Sum (page 22273) 96 32 30207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22273x4_5 : Sum (page 22273) 128 30 (-9584) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22273x3_5 : Sum (page 22273) 96 62 20623 := join (a:=96) (n:=32) (m:=30) (z:=30207) (w:=(-9584)) p22273x3_4 p22273x4_5
private theorem p22273x2_5 : Sum (page 22273) 64 94 (-21933) := join (a:=64) (n:=32) (m:=62) (z:=(-42556)) (w:=20623) p22273x2_3 p22273x3_5
private theorem p22273x0_5 : Sum (page 22273) 0 158 (-13859) := join (a:=0) (n:=64) (m:=94) (z:=8074) (w:=(-21933)) p22273x0_2 p22273x2_5
private theorem r22273 : Mixed 22273 22274 := rect_one (certify (K:=277) (blocks:=158) (s:=1118) (t:=(-13859)) (by decide +kernel) s22273x0_2 p22273x0_5 (by decide +kernel))
private theorem g22273 : Mixed 22274 22277 := from_sparse (skip_interval (n:=3) (w:=0x10a202) (by decide +kernel))
private theorem s22277x0_1 : Sum (candidate 22277) 1 192 (-193) := checked (by decide +kernel)
private theorem s22277x1_2 : Sum (candidate 22277) 193 85 1321 := checked (by decide +kernel)
private theorem s22277x0_2 : Sum (candidate 22277) 1 277 1128 := join (a:=1) (n:=192) (m:=85) (z:=(-193)) (w:=1321) s22277x0_1 s22277x1_2
private theorem p22277x0_1 : Sum (page 22277) 0 32 41336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22277x1_2 : Sum (page 22277) 32 32 (-33284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22277x0_2 : Sum (page 22277) 0 64 8052 := join (a:=0) (n:=32) (m:=32) (z:=41336) (w:=(-33284)) p22277x0_1 p22277x1_2
private theorem p22277x2_3 : Sum (page 22277) 64 32 (-42502) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22277x3_4 : Sum (page 22277) 96 32 30173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22277x4_5 : Sum (page 22277) 128 30 (-9592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22277x3_5 : Sum (page 22277) 96 62 20581 := join (a:=96) (n:=32) (m:=30) (z:=30173) (w:=(-9592)) p22277x3_4 p22277x4_5
private theorem p22277x2_5 : Sum (page 22277) 64 94 (-21921) := join (a:=64) (n:=32) (m:=62) (z:=(-42502)) (w:=20581) p22277x2_3 p22277x3_5
private theorem p22277x0_5 : Sum (page 22277) 0 158 (-13869) := join (a:=0) (n:=64) (m:=94) (z:=8052) (w:=(-21921)) p22277x0_2 p22277x2_5
private theorem r22277 : Mixed 22277 22278 := rect_one (certify (K:=277) (blocks:=158) (s:=1128) (t:=(-13869)) (by decide +kernel) s22277x0_2 p22277x0_5 (by decide +kernel))
private theorem g22277 : Mixed 22278 22279 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s22279x0_1 : Sum (candidate 22279) 1 192 (-151) := checked (by decide +kernel)
private theorem s22279x1_2 : Sum (candidate 22279) 193 85 1310 := checked (by decide +kernel)
private theorem s22279x0_2 : Sum (candidate 22279) 1 277 1159 := join (a:=1) (n:=192) (m:=85) (z:=(-151)) (w:=1310) s22279x0_1 s22279x1_2
private theorem p22279x0_1 : Sum (page 22279) 0 32 41331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22279x1_2 : Sum (page 22279) 32 32 (-33274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22279x0_2 : Sum (page 22279) 0 64 8057 := join (a:=0) (n:=32) (m:=32) (z:=41331) (w:=(-33274)) p22279x0_1 p22279x1_2
private theorem p22279x2_3 : Sum (page 22279) 64 32 (-42499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22279x3_4 : Sum (page 22279) 96 32 30157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22279x4_5 : Sum (page 22279) 128 30 (-9615) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22279x3_5 : Sum (page 22279) 96 62 20542 := join (a:=96) (n:=32) (m:=30) (z:=30157) (w:=(-9615)) p22279x3_4 p22279x4_5
private theorem p22279x2_5 : Sum (page 22279) 64 94 (-21957) := join (a:=64) (n:=32) (m:=62) (z:=(-42499)) (w:=20542) p22279x2_3 p22279x3_5
private theorem p22279x0_5 : Sum (page 22279) 0 158 (-13900) := join (a:=0) (n:=64) (m:=94) (z:=8057) (w:=(-21957)) p22279x0_2 p22279x2_5
private theorem r22279 : Mixed 22279 22280 := rect_one (certify (K:=277) (blocks:=158) (s:=1159) (t:=(-13900)) (by decide +kernel) s22279x0_2 p22279x0_5 (by decide +kernel))
private theorem g22279 : Mixed 22280 22283 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s22283x0_1 : Sum (candidate 22283) 1 192 (-115) := checked (by decide +kernel)
private theorem s22283x1_2 : Sum (candidate 22283) 193 85 1277 := checked (by decide +kernel)
private theorem s22283x0_2 : Sum (candidate 22283) 1 277 1162 := join (a:=1) (n:=192) (m:=85) (z:=(-115)) (w:=1277) s22283x0_1 s22283x1_2
private theorem p22283x0_1 : Sum (page 22283) 0 32 41322 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22283x1_2 : Sum (page 22283) 32 32 (-33363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22283x0_2 : Sum (page 22283) 0 64 7959 := join (a:=0) (n:=32) (m:=32) (z:=41322) (w:=(-33363)) p22283x0_1 p22283x1_2
private theorem p22283x2_3 : Sum (page 22283) 64 32 (-42461) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22283x3_4 : Sum (page 22283) 96 32 30213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22283x4_5 : Sum (page 22283) 128 30 (-9614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22283x3_5 : Sum (page 22283) 96 62 20599 := join (a:=96) (n:=32) (m:=30) (z:=30213) (w:=(-9614)) p22283x3_4 p22283x4_5
private theorem p22283x2_5 : Sum (page 22283) 64 94 (-21862) := join (a:=64) (n:=32) (m:=62) (z:=(-42461)) (w:=20599) p22283x2_3 p22283x3_5
private theorem p22283x0_5 : Sum (page 22283) 0 158 (-13903) := join (a:=0) (n:=64) (m:=94) (z:=7959) (w:=(-21862)) p22283x0_2 p22283x2_5
private theorem r22283 : Mixed 22283 22284 := rect_one (certify (K:=277) (blocks:=158) (s:=1162) (t:=(-13903)) (by decide +kernel) s22283x0_2 p22283x0_5 (by decide +kernel))
private theorem g22283 : Mixed 22284 22291 := from_sparse (skip_interval (n:=7) (w:=0x83e10018080a04) (by decide +kernel))
private theorem s22291x0_1 : Sum (candidate 22291) 1 192 (-142) := checked (by decide +kernel)
private theorem s22291x1_2 : Sum (candidate 22291) 193 87 1178 := checked (by decide +kernel)
private theorem s22291x0_2 : Sum (candidate 22291) 1 279 1036 := join (a:=1) (n:=192) (m:=87) (z:=(-142)) (w:=1178) s22291x0_1 s22291x1_2
private theorem p22291x0_1 : Sum (page 22291) 0 32 41331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22291x1_2 : Sum (page 22291) 32 32 (-33281) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22291x0_2 : Sum (page 22291) 0 64 8050 := join (a:=0) (n:=32) (m:=32) (z:=41331) (w:=(-33281)) p22291x0_1 p22291x1_2
private theorem p22291x2_3 : Sum (page 22291) 64 32 (-42510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22291x3_4 : Sum (page 22291) 96 32 30169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22291x4_5 : Sum (page 22291) 128 29 (-13205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22291x3_5 : Sum (page 22291) 96 61 16964 := join (a:=96) (n:=32) (m:=29) (z:=30169) (w:=(-13205)) p22291x3_4 p22291x4_5
private theorem p22291x2_5 : Sum (page 22291) 64 93 (-25546) := join (a:=64) (n:=32) (m:=61) (z:=(-42510)) (w:=16964) p22291x2_3 p22291x3_5
private theorem p22291x0_5 : Sum (page 22291) 0 157 (-17496) := join (a:=0) (n:=64) (m:=93) (z:=8050) (w:=(-25546)) p22291x0_2 p22291x2_5
private theorem r22291 : Mixed 22291 22292 := rect_one (certify (K:=279) (blocks:=157) (s:=1036) (t:=(-17496)) (by decide +kernel) s22291x0_2 p22291x0_5 (by decide +kernel))
private theorem g22291 : Mixed 22292 22303 := from_sparse (skip_interval (n:=11) (w:=0x83a04018081608028081204) (by decide +kernel))
private theorem s22303x0_1 : Sum (candidate 22303) 1 192 11 := checked (by decide +kernel)
private theorem s22303x1_2 : Sum (candidate 22303) 193 86 1212 := checked (by decide +kernel)
private theorem s22303x0_2 : Sum (candidate 22303) 1 278 1223 := join (a:=1) (n:=192) (m:=86) (z:=11) (w:=1212) s22303x0_1 s22303x1_2
private theorem p22303x0_1 : Sum (page 22303) 0 32 41280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22303x1_2 : Sum (page 22303) 32 32 (-33238) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22303x0_2 : Sum (page 22303) 0 64 8042 := join (a:=0) (n:=32) (m:=32) (z:=41280) (w:=(-33238)) p22303x0_1 p22303x1_2
private theorem p22303x2_3 : Sum (page 22303) 64 32 (-42546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22303x3_4 : Sum (page 22303) 96 32 30063 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22303x4_5 : Sum (page 22303) 128 29 (-13183) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22303x3_5 : Sum (page 22303) 96 61 16880 := join (a:=96) (n:=32) (m:=29) (z:=30063) (w:=(-13183)) p22303x3_4 p22303x4_5
private theorem p22303x2_5 : Sum (page 22303) 64 93 (-25666) := join (a:=64) (n:=32) (m:=61) (z:=(-42546)) (w:=16880) p22303x2_3 p22303x3_5
private theorem p22303x0_5 : Sum (page 22303) 0 157 (-17624) := join (a:=0) (n:=64) (m:=93) (z:=8042) (w:=(-25666)) p22303x0_2 p22303x2_5
private theorem r22303 : Mixed 22303 22304 := rect_one (certify (K:=278) (blocks:=157) (s:=1223) (t:=(-17624)) (by decide +kernel) s22303x0_2 p22303x0_5 (by decide +kernel))
private theorem g22303 : Mixed 22304 22307 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s22307x0_1 : Sum (candidate 22307) 1 192 (-44) := checked (by decide +kernel)
private theorem s22307x1_2 : Sum (candidate 22307) 193 86 1187 := checked (by decide +kernel)
private theorem s22307x0_2 : Sum (candidate 22307) 1 278 1143 := join (a:=1) (n:=192) (m:=86) (z:=(-44)) (w:=1187) s22307x0_1 s22307x1_2
private theorem p22307x0_1 : Sum (page 22307) 0 32 41266 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22307x1_2 : Sum (page 22307) 32 32 (-33188) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22307x0_2 : Sum (page 22307) 0 64 8078 := join (a:=0) (n:=32) (m:=32) (z:=41266) (w:=(-33188)) p22307x0_1 p22307x1_2
private theorem p22307x2_3 : Sum (page 22307) 64 32 (-42549) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22307x3_4 : Sum (page 22307) 96 32 30095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22307x4_5 : Sum (page 22307) 128 29 (-13168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22307x3_5 : Sum (page 22307) 96 61 16927 := join (a:=96) (n:=32) (m:=29) (z:=30095) (w:=(-13168)) p22307x3_4 p22307x4_5
private theorem p22307x2_5 : Sum (page 22307) 64 93 (-25622) := join (a:=64) (n:=32) (m:=61) (z:=(-42549)) (w:=16927) p22307x2_3 p22307x3_5
private theorem p22307x0_5 : Sum (page 22307) 0 157 (-17544) := join (a:=0) (n:=64) (m:=93) (z:=8078) (w:=(-25622)) p22307x0_2 p22307x2_5
private theorem r22307 : Mixed 22307 22308 := rect_one (certify (K:=278) (blocks:=157) (s:=1143) (t:=(-17544)) (by decide +kernel) s22307x0_2 p22307x0_5 (by decide +kernel))
private theorem g22307 : Mixed 22308 22343 := from_sparse (skip_interval (n:=35) (w:=0x806042c8080e40018082e04448083608298083204018081a10058080604028086a08048080e04) (by decide +kernel))
private theorem s22343x0_1 : Sum (candidate 22343) 1 192 (-221) := checked (by decide +kernel)
private theorem s22343x1_2 : Sum (candidate 22343) 193 86 1330 := checked (by decide +kernel)
private theorem s22343x0_2 : Sum (candidate 22343) 1 278 1109 := join (a:=1) (n:=192) (m:=86) (z:=(-221)) (w:=1330) s22343x0_1 s22343x1_2
private theorem p22343x0_1 : Sum (page 22343) 0 32 41206 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22343x1_2 : Sum (page 22343) 32 32 (-33193) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22343x0_2 : Sum (page 22343) 0 64 8013 := join (a:=0) (n:=32) (m:=32) (z:=41206) (w:=(-33193)) p22343x0_1 p22343x1_2
private theorem p22343x2_3 : Sum (page 22343) 64 32 (-42450) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22343x3_4 : Sum (page 22343) 96 32 30065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22343x4_5 : Sum (page 22343) 128 29 (-13138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22343x3_5 : Sum (page 22343) 96 61 16927 := join (a:=96) (n:=32) (m:=29) (z:=30065) (w:=(-13138)) p22343x3_4 p22343x4_5
private theorem p22343x2_5 : Sum (page 22343) 64 93 (-25523) := join (a:=64) (n:=32) (m:=61) (z:=(-42450)) (w:=16927) p22343x2_3 p22343x3_5
private theorem p22343x0_5 : Sum (page 22343) 0 157 (-17510) := join (a:=0) (n:=64) (m:=93) (z:=8013) (w:=(-25523)) p22343x0_2 p22343x2_5
private theorem r22343 : Mixed 22343 22344 := rect_one (certify (K:=278) (blocks:=157) (s:=1109) (t:=(-17510)) (by decide +kernel) s22343x0_2 p22343x0_5 (by decide +kernel))
private theorem g22343 : Mixed 22344 22349 := from_sparse (skip_interval (n:=5) (w:=0x4048080a08) (by decide +kernel))
private theorem s22349x0_1 : Sum (candidate 22349) 1 192 (-170) := checked (by decide +kernel)
private theorem s22349x1_2 : Sum (candidate 22349) 193 86 1384 := checked (by decide +kernel)
private theorem s22349x0_2 : Sum (candidate 22349) 1 278 1214 := join (a:=1) (n:=192) (m:=86) (z:=(-170)) (w:=1384) s22349x0_1 s22349x1_2
private theorem p22349x0_1 : Sum (page 22349) 0 32 41179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22349x1_2 : Sum (page 22349) 32 32 (-33252) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22349x0_2 : Sum (page 22349) 0 64 7927 := join (a:=0) (n:=32) (m:=32) (z:=41179) (w:=(-33252)) p22349x0_1 p22349x1_2
private theorem p22349x2_3 : Sum (page 22349) 64 32 (-42455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22349x3_4 : Sum (page 22349) 96 32 30086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22349x4_5 : Sum (page 22349) 128 29 (-13173) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22349x3_5 : Sum (page 22349) 96 61 16913 := join (a:=96) (n:=32) (m:=29) (z:=30086) (w:=(-13173)) p22349x3_4 p22349x4_5
private theorem p22349x2_5 : Sum (page 22349) 64 93 (-25542) := join (a:=64) (n:=32) (m:=61) (z:=(-42455)) (w:=16913) p22349x2_3 p22349x3_5
private theorem p22349x0_5 : Sum (page 22349) 0 157 (-17615) := join (a:=0) (n:=64) (m:=93) (z:=7927) (w:=(-25542)) p22349x0_2 p22349x2_5
private theorem r22349 : Mixed 22349 22350 := rect_one (certify (K:=278) (blocks:=157) (s:=1214) (t:=(-17615)) (by decide +kernel) s22349x0_2 p22349x0_5 (by decide +kernel))
private theorem g22349 : Mixed 22350 22367 := from_sparse (skip_interval (n:=17) (w:=0x20481016021d8200602278100a02018400e02) (by decide +kernel))
private theorem s22367x0_1 : Sum (candidate 22367) 1 192 (-303) := checked (by decide +kernel)
private theorem s22367x1_2 : Sum (candidate 22367) 193 86 1334 := checked (by decide +kernel)
private theorem s22367x0_2 : Sum (candidate 22367) 1 278 1031 := join (a:=1) (n:=192) (m:=86) (z:=(-303)) (w:=1334) s22367x0_1 s22367x1_2
private theorem p22367x0_1 : Sum (page 22367) 0 32 41191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22367x1_2 : Sum (page 22367) 32 32 (-33212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22367x0_2 : Sum (page 22367) 0 64 7979 := join (a:=0) (n:=32) (m:=32) (z:=41191) (w:=(-33212)) p22367x0_1 p22367x1_2
private theorem p22367x2_3 : Sum (page 22367) 64 32 (-42328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22367x3_4 : Sum (page 22367) 96 32 30073 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22367x4_5 : Sum (page 22367) 128 29 (-13156) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22367x3_5 : Sum (page 22367) 96 61 16917 := join (a:=96) (n:=32) (m:=29) (z:=30073) (w:=(-13156)) p22367x3_4 p22367x4_5
private theorem p22367x2_5 : Sum (page 22367) 64 93 (-25411) := join (a:=64) (n:=32) (m:=61) (z:=(-42328)) (w:=16917) p22367x2_3 p22367x3_5
private theorem p22367x0_5 : Sum (page 22367) 0 157 (-17432) := join (a:=0) (n:=64) (m:=93) (z:=7979) (w:=(-25411)) p22367x0_2 p22367x2_5
private theorem r22367 : Mixed 22367 22368 := rect_one (certify (K:=278) (blocks:=157) (s:=1031) (t:=(-17432)) (by decide +kernel) s22367x0_2 p22367x0_5 (by decide +kernel))
private theorem g22367 : Mixed 22368 22369 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s22369x0_1 : Sum (candidate 22369) 1 192 (-317) := checked (by decide +kernel)
private theorem s22369x1_2 : Sum (candidate 22369) 193 86 1288 := checked (by decide +kernel)
private theorem s22369x0_2 : Sum (candidate 22369) 1 278 971 := join (a:=1) (n:=192) (m:=86) (z:=(-317)) (w:=1288) s22369x0_1 s22369x1_2
private theorem p22369x0_1 : Sum (page 22369) 0 32 41182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22369x1_2 : Sum (page 22369) 32 32 (-33204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22369x0_2 : Sum (page 22369) 0 64 7978 := join (a:=0) (n:=32) (m:=32) (z:=41182) (w:=(-33204)) p22369x0_1 p22369x1_2
private theorem p22369x2_3 : Sum (page 22369) 64 32 (-42290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22369x3_4 : Sum (page 22369) 96 32 30103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22369x4_5 : Sum (page 22369) 128 29 (-13163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22369x3_5 : Sum (page 22369) 96 61 16940 := join (a:=96) (n:=32) (m:=29) (z:=30103) (w:=(-13163)) p22369x3_4 p22369x4_5
private theorem p22369x2_5 : Sum (page 22369) 64 93 (-25350) := join (a:=64) (n:=32) (m:=61) (z:=(-42290)) (w:=16940) p22369x2_3 p22369x3_5
private theorem p22369x0_5 : Sum (page 22369) 0 157 (-17372) := join (a:=0) (n:=64) (m:=93) (z:=7978) (w:=(-25350)) p22369x0_2 p22369x2_5
private theorem r22369 : Mixed 22369 22370 := rect_one (certify (K:=278) (blocks:=157) (s:=971) (t:=(-17372)) (by decide +kernel) s22369x0_2 p22369x0_5 (by decide +kernel))
private theorem g22369 : Mixed 22370 22381 := from_sparse (skip_interval (n:=11) (w:=0x100e0201820fa02068100602) (by decide +kernel))
private theorem s22381x0_1 : Sum (candidate 22381) 1 192 (-251) := checked (by decide +kernel)
private theorem s22381x1_2 : Sum (candidate 22381) 193 85 1338 := checked (by decide +kernel)
private theorem s22381x0_2 : Sum (candidate 22381) 1 277 1087 := join (a:=1) (n:=192) (m:=85) (z:=(-251)) (w:=1338) s22381x0_1 s22381x1_2
private theorem p22381x0_1 : Sum (page 22381) 0 32 41206 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22381x1_2 : Sum (page 22381) 32 32 (-33221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22381x0_2 : Sum (page 22381) 0 64 7985 := join (a:=0) (n:=32) (m:=32) (z:=41206) (w:=(-33221)) p22381x0_1 p22381x1_2
private theorem p22381x2_3 : Sum (page 22381) 64 32 (-42335) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22381x3_4 : Sum (page 22381) 96 32 30021 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22381x4_5 : Sum (page 22381) 128 29 (-13100) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22381x3_5 : Sum (page 22381) 96 61 16921 := join (a:=96) (n:=32) (m:=29) (z:=30021) (w:=(-13100)) p22381x3_4 p22381x4_5
private theorem p22381x2_5 : Sum (page 22381) 64 93 (-25414) := join (a:=64) (n:=32) (m:=61) (z:=(-42335)) (w:=16921) p22381x2_3 p22381x3_5
private theorem p22381x0_5 : Sum (page 22381) 0 157 (-17429) := join (a:=0) (n:=64) (m:=93) (z:=7985) (w:=(-25414)) p22381x0_2 p22381x2_5
private theorem r22381 : Mixed 22381 22382 := rect_one (certify (K:=277) (blocks:=157) (s:=1087) (t:=(-17429)) (by decide +kernel) s22381x0_2 p22381x0_5 (by decide +kernel))
private theorem g22381 : Mixed 22382 22391 := from_sparse (skip_interval (n:=9) (w:=0x2018107a02028403602) (by decide +kernel))
private theorem s22391x0_1 : Sum (candidate 22391) 1 192 (-177) := checked (by decide +kernel)
private theorem s22391x1_2 : Sum (candidate 22391) 193 85 1310 := checked (by decide +kernel)
private theorem s22391x0_2 : Sum (candidate 22391) 1 277 1133 := join (a:=1) (n:=192) (m:=85) (z:=(-177)) (w:=1310) s22391x0_1 s22391x1_2
private theorem p22391x0_1 : Sum (page 22391) 0 32 41182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22391x1_2 : Sum (page 22391) 32 32 (-33139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22391x0_2 : Sum (page 22391) 0 64 8043 := join (a:=0) (n:=32) (m:=32) (z:=41182) (w:=(-33139)) p22391x0_1 p22391x1_2
private theorem p22391x2_3 : Sum (page 22391) 64 32 (-42376) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22391x3_4 : Sum (page 22391) 96 32 30002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22391x4_5 : Sum (page 22391) 128 29 (-13144) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22391x3_5 : Sum (page 22391) 96 61 16858 := join (a:=96) (n:=32) (m:=29) (z:=30002) (w:=(-13144)) p22391x3_4 p22391x4_5
private theorem p22391x2_5 : Sum (page 22391) 64 93 (-25518) := join (a:=64) (n:=32) (m:=61) (z:=(-42376)) (w:=16858) p22391x2_3 p22391x3_5
private theorem p22391x0_5 : Sum (page 22391) 0 157 (-17475) := join (a:=0) (n:=64) (m:=93) (z:=8043) (w:=(-25518)) p22391x0_2 p22391x2_5
private theorem r22391 : Mixed 22391 22392 := rect_one (certify (K:=277) (blocks:=157) (s:=1133) (t:=(-17475)) (by decide +kernel) s22391x0_2 p22391x0_5 (by decide +kernel))
private theorem g22391 : Mixed 22392 22397 := from_sparse (skip_interval (n:=5) (w:=0x4018086208) (by decide +kernel))
private theorem s22397x0_1 : Sum (candidate 22397) 1 192 (-151) := checked (by decide +kernel)
private theorem s22397x1_2 : Sum (candidate 22397) 193 85 1306 := checked (by decide +kernel)
private theorem s22397x0_2 : Sum (candidate 22397) 1 277 1155 := join (a:=1) (n:=192) (m:=85) (z:=(-151)) (w:=1306) s22397x0_1 s22397x1_2
private theorem p22397x0_1 : Sum (page 22397) 0 32 41135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22397x1_2 : Sum (page 22397) 32 32 (-33108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22397x0_2 : Sum (page 22397) 0 64 8027 := join (a:=0) (n:=32) (m:=32) (z:=41135) (w:=(-33108)) p22397x0_1 p22397x1_2
private theorem p22397x2_3 : Sum (page 22397) 64 32 (-42344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22397x3_4 : Sum (page 22397) 96 32 29960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22397x4_5 : Sum (page 22397) 128 29 (-13140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22397x3_5 : Sum (page 22397) 96 61 16820 := join (a:=96) (n:=32) (m:=29) (z:=29960) (w:=(-13140)) p22397x3_4 p22397x4_5
private theorem p22397x2_5 : Sum (page 22397) 64 93 (-25524) := join (a:=64) (n:=32) (m:=61) (z:=(-42344)) (w:=16820) p22397x2_3 p22397x3_5
private theorem p22397x0_5 : Sum (page 22397) 0 157 (-17497) := join (a:=0) (n:=64) (m:=93) (z:=8027) (w:=(-25524)) p22397x0_2 p22397x2_5
private theorem r22397 : Mixed 22397 22398 := rect_one (certify (K:=277) (blocks:=157) (s:=1155) (t:=(-17497)) (by decide +kernel) s22397x0_2 p22397x0_5 (by decide +kernel))
private theorem g22397 : Mixed 22398 22409 := from_sparse (skip_interval (n:=11) (w:=0x20060202810560204a001a02) (by decide +kernel))
private theorem s22409x0_1 : Sum (candidate 22409) 1 192 (-227) := checked (by decide +kernel)
private theorem s22409x1_2 : Sum (candidate 22409) 193 85 1307 := checked (by decide +kernel)
private theorem s22409x0_2 : Sum (candidate 22409) 1 277 1080 := join (a:=1) (n:=192) (m:=85) (z:=(-227)) (w:=1307) s22409x0_1 s22409x1_2
private theorem p22409x0_1 : Sum (page 22409) 0 32 41043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22409x1_2 : Sum (page 22409) 32 32 (-33060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22409x0_2 : Sum (page 22409) 0 64 7983 := join (a:=0) (n:=32) (m:=32) (z:=41043) (w:=(-33060)) p22409x0_1 p22409x1_2
private theorem p22409x2_3 : Sum (page 22409) 64 32 (-42259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22409x3_4 : Sum (page 22409) 96 32 29976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22409x4_5 : Sum (page 22409) 128 29 (-13122) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22409x3_5 : Sum (page 22409) 96 61 16854 := join (a:=96) (n:=32) (m:=29) (z:=29976) (w:=(-13122)) p22409x3_4 p22409x4_5
private theorem p22409x2_5 : Sum (page 22409) 64 93 (-25405) := join (a:=64) (n:=32) (m:=61) (z:=(-42259)) (w:=16854) p22409x2_3 p22409x3_5
private theorem p22409x0_5 : Sum (page 22409) 0 157 (-17422) := join (a:=0) (n:=64) (m:=93) (z:=7983) (w:=(-25405)) p22409x0_2 p22409x2_5
private theorem r22409 : Mixed 22409 22410 := rect_one (certify (K:=277) (blocks:=157) (s:=1080) (t:=(-17422)) (by decide +kernel) s22409x0_2 p22409x0_5 (by decide +kernel))
private theorem g22409 : Mixed 22410 22433 := from_sparse (skip_interval (n:=23) (w:=0x8006020581052020182022020381012020e8400a02018109202) (by decide +kernel))
private theorem s22433x0_1 : Sum (candidate 22433) 1 192 (-272) := checked (by decide +kernel)
private theorem s22433x1_2 : Sum (candidate 22433) 193 85 1310 := checked (by decide +kernel)
private theorem s22433x0_2 : Sum (candidate 22433) 1 277 1038 := join (a:=1) (n:=192) (m:=85) (z:=(-272)) (w:=1310) s22433x0_1 s22433x1_2
private theorem p22433x0_1 : Sum (page 22433) 0 32 41065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22433x1_2 : Sum (page 22433) 32 32 (-33022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22433x0_2 : Sum (page 22433) 0 64 8043 := join (a:=0) (n:=32) (m:=32) (z:=41065) (w:=(-33022)) p22433x0_1 p22433x1_2
private theorem p22433x2_3 : Sum (page 22433) 64 32 (-42280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22433x3_4 : Sum (page 22433) 96 32 30032 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22433x4_5 : Sum (page 22433) 128 29 (-13175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22433x3_5 : Sum (page 22433) 96 61 16857 := join (a:=96) (n:=32) (m:=29) (z:=30032) (w:=(-13175)) p22433x3_4 p22433x4_5
private theorem p22433x2_5 : Sum (page 22433) 64 93 (-25423) := join (a:=64) (n:=32) (m:=61) (z:=(-42280)) (w:=16857) p22433x2_3 p22433x3_5
private theorem p22433x0_5 : Sum (page 22433) 0 157 (-17380) := join (a:=0) (n:=64) (m:=93) (z:=8043) (w:=(-25423)) p22433x0_2 p22433x2_5
private theorem r22433 : Mixed 22433 22434 := rect_one (certify (K:=277) (blocks:=157) (s:=1038) (t:=(-17380)) (by decide +kernel) s22433x0_2 p22433x0_5 (by decide +kernel))
private theorem g22433 : Mixed 22434 22441 := from_sparse (skip_interval (n:=7) (w:=0x202602288100a02) (by decide +kernel))
private theorem s22441x0_1 : Sum (candidate 22441) 1 192 (-213) := checked (by decide +kernel)
private theorem s22441x1_2 : Sum (candidate 22441) 193 85 1312 := checked (by decide +kernel)
private theorem s22441x0_2 : Sum (candidate 22441) 1 277 1099 := join (a:=1) (n:=192) (m:=85) (z:=(-213)) (w:=1312) s22441x0_1 s22441x1_2
private theorem p22441x0_1 : Sum (page 22441) 0 32 41054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22441x1_2 : Sum (page 22441) 32 32 (-33120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22441x0_2 : Sum (page 22441) 0 64 7934 := join (a:=0) (n:=32) (m:=32) (z:=41054) (w:=(-33120)) p22441x0_1 p22441x1_2
private theorem p22441x2_3 : Sum (page 22441) 64 32 (-42235) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22441x3_4 : Sum (page 22441) 96 32 29964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22441x4_5 : Sum (page 22441) 128 29 (-13104) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22441x3_5 : Sum (page 22441) 96 61 16860 := join (a:=96) (n:=32) (m:=29) (z:=29964) (w:=(-13104)) p22441x3_4 p22441x4_5
private theorem p22441x2_5 : Sum (page 22441) 64 93 (-25375) := join (a:=64) (n:=32) (m:=61) (z:=(-42235)) (w:=16860) p22441x2_3 p22441x3_5
private theorem p22441x0_5 : Sum (page 22441) 0 157 (-17441) := join (a:=0) (n:=64) (m:=93) (z:=7934) (w:=(-25375)) p22441x0_2 p22441x2_5
private theorem r22441 : Mixed 22441 22442 := rect_one (certify (K:=277) (blocks:=157) (s:=1099) (t:=(-17441)) (by decide +kernel) s22441x0_2 p22441x0_5 (by decide +kernel))
private theorem g22441 : Mixed 22442 22447 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s22447x0_1 : Sum (candidate 22447) 1 192 (-297) := checked (by decide +kernel)
private theorem s22447x1_2 : Sum (candidate 22447) 193 85 1381 := checked (by decide +kernel)
private theorem s22447x0_2 : Sum (candidate 22447) 1 277 1084 := join (a:=1) (n:=192) (m:=85) (z:=(-297)) (w:=1381) s22447x0_1 s22447x1_2
private theorem p22447x0_1 : Sum (page 22447) 0 32 41067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22447x1_2 : Sum (page 22447) 32 32 (-33134) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22447x0_2 : Sum (page 22447) 0 64 7933 := join (a:=0) (n:=32) (m:=32) (z:=41067) (w:=(-33134)) p22447x0_1 p22447x1_2
private theorem p22447x2_3 : Sum (page 22447) 64 32 (-42180) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22447x3_4 : Sum (page 22447) 96 32 29903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22447x4_5 : Sum (page 22447) 128 29 (-13082) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22447x3_5 : Sum (page 22447) 96 61 16821 := join (a:=96) (n:=32) (m:=29) (z:=29903) (w:=(-13082)) p22447x3_4 p22447x4_5
private theorem p22447x2_5 : Sum (page 22447) 64 93 (-25359) := join (a:=64) (n:=32) (m:=61) (z:=(-42180)) (w:=16821) p22447x2_3 p22447x3_5
private theorem p22447x0_5 : Sum (page 22447) 0 157 (-17426) := join (a:=0) (n:=64) (m:=93) (z:=7933) (w:=(-25359)) p22447x0_2 p22447x2_5
private theorem r22447 : Mixed 22447 22448 := rect_one (certify (K:=277) (blocks:=157) (s:=1084) (t:=(-17426)) (by decide +kernel) s22447x0_2 p22447x0_5 (by decide +kernel))
private theorem g22447 : Mixed 22448 22453 := from_sparse (skip_interval (n:=5) (w:=0x4058080610) (by decide +kernel))
private theorem s22453x0_1 : Sum (candidate 22453) 1 192 (-339) := checked (by decide +kernel)
private theorem s22453x1_2 : Sum (candidate 22453) 193 85 1445 := checked (by decide +kernel)
private theorem s22453x0_2 : Sum (candidate 22453) 1 277 1106 := join (a:=1) (n:=192) (m:=85) (z:=(-339)) (w:=1445) s22453x0_1 s22453x1_2
private theorem p22453x0_1 : Sum (page 22453) 0 32 41000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22453x1_2 : Sum (page 22453) 32 32 (-33048) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22453x0_2 : Sum (page 22453) 0 64 7952 := join (a:=0) (n:=32) (m:=32) (z:=41000) (w:=(-33048)) p22453x0_1 p22453x1_2
private theorem p22453x2_3 : Sum (page 22453) 64 32 (-42224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22453x3_4 : Sum (page 22453) 96 32 29877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22453x4_5 : Sum (page 22453) 128 29 (-13053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22453x3_5 : Sum (page 22453) 96 61 16824 := join (a:=96) (n:=32) (m:=29) (z:=29877) (w:=(-13053)) p22453x3_4 p22453x4_5
private theorem p22453x2_5 : Sum (page 22453) 64 93 (-25400) := join (a:=64) (n:=32) (m:=61) (z:=(-42224)) (w:=16824) p22453x2_3 p22453x3_5
private theorem p22453x0_5 : Sum (page 22453) 0 157 (-17448) := join (a:=0) (n:=64) (m:=93) (z:=7952) (w:=(-25400)) p22453x0_2 p22453x2_5
private theorem r22453 : Mixed 22453 22454 := rect_one (certify (K:=277) (blocks:=157) (s:=1106) (t:=(-17448)) (by decide +kernel) s22453x0_2 p22453x0_5 (by decide +kernel))
private theorem g22453 : Mixed 22454 22469 := from_sparse (skip_interval (n:=15) (w:=0x100602029000e02018104a02088201202) (by decide +kernel))
private theorem s22469x0_1 : Sum (candidate 22469) 1 192 (-299) := checked (by decide +kernel)
private theorem s22469x1_2 : Sum (candidate 22469) 193 84 1432 := checked (by decide +kernel)
private theorem s22469x0_2 : Sum (candidate 22469) 1 276 1133 := join (a:=1) (n:=192) (m:=84) (z:=(-299)) (w:=1432) s22469x0_1 s22469x1_2
private theorem p22469x0_1 : Sum (page 22469) 0 32 40979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22469x1_2 : Sum (page 22469) 32 32 (-33140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22469x0_2 : Sum (page 22469) 0 64 7839 := join (a:=0) (n:=32) (m:=32) (z:=40979) (w:=(-33140)) p22469x0_1 p22469x1_2
private theorem p22469x2_3 : Sum (page 22469) 64 32 (-42089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22469x3_4 : Sum (page 22469) 96 32 29923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22469x4_5 : Sum (page 22469) 128 29 (-13089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22469x3_5 : Sum (page 22469) 96 61 16834 := join (a:=96) (n:=32) (m:=29) (z:=29923) (w:=(-13089)) p22469x3_4 p22469x4_5
private theorem p22469x2_5 : Sum (page 22469) 64 93 (-25255) := join (a:=64) (n:=32) (m:=61) (z:=(-42089)) (w:=16834) p22469x2_3 p22469x3_5
private theorem p22469x0_5 : Sum (page 22469) 0 157 (-17416) := join (a:=0) (n:=64) (m:=93) (z:=7839) (w:=(-25255)) p22469x0_2 p22469x2_5
private theorem r22469 : Mixed 22469 22470 := rect_one (certify (K:=276) (blocks:=157) (s:=1133) (t:=(-17416)) (by decide +kernel) s22469x0_2 p22469x0_5 (by decide +kernel))
private theorem g22469 : Mixed 22470 22481 := from_sparse (skip_interval (n:=11) (w:=0x400602038103202048202e02) (by decide +kernel))
private theorem s22481x0_1 : Sum (candidate 22481) 1 192 (-381) := checked (by decide +kernel)
private theorem s22481x1_2 : Sum (candidate 22481) 193 84 1395 := checked (by decide +kernel)
private theorem s22481x0_2 : Sum (candidate 22481) 1 276 1014 := join (a:=1) (n:=192) (m:=84) (z:=(-381)) (w:=1395) s22481x0_1 s22481x1_2
private theorem p22481x0_1 : Sum (page 22481) 0 32 40964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22481x1_2 : Sum (page 22481) 32 32 (-32997) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22481x0_2 : Sum (page 22481) 0 64 7967 := join (a:=0) (n:=32) (m:=32) (z:=40964) (w:=(-32997)) p22481x0_1 p22481x1_2
private theorem p22481x2_3 : Sum (page 22481) 64 32 (-42185) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22481x3_4 : Sum (page 22481) 96 32 29957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22481x4_5 : Sum (page 22481) 128 29 (-13036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22481x3_5 : Sum (page 22481) 96 61 16921 := join (a:=96) (n:=32) (m:=29) (z:=29957) (w:=(-13036)) p22481x3_4 p22481x4_5
private theorem p22481x2_5 : Sum (page 22481) 64 93 (-25264) := join (a:=64) (n:=32) (m:=61) (z:=(-42185)) (w:=16921) p22481x2_3 p22481x3_5
private theorem p22481x0_5 : Sum (page 22481) 0 157 (-17297) := join (a:=0) (n:=64) (m:=93) (z:=7967) (w:=(-25264)) p22481x0_2 p22481x2_5
private theorem r22481 : Mixed 22481 22482 := rect_one (certify (K:=276) (blocks:=157) (s:=1014) (t:=(-17297)) (by decide +kernel) s22481x0_2 p22481x0_5 (by decide +kernel))
private theorem g22481 : Mixed 22482 22483 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s22483x0_1 : Sum (candidate 22483) 1 192 (-447) := checked (by decide +kernel)
private theorem s22483x1_2 : Sum (candidate 22483) 193 84 1417 := checked (by decide +kernel)
private theorem s22483x0_2 : Sum (candidate 22483) 1 276 970 := join (a:=1) (n:=192) (m:=84) (z:=(-447)) (w:=1417) s22483x0_1 s22483x1_2
private theorem p22483x0_1 : Sum (page 22483) 0 32 41006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22483x1_2 : Sum (page 22483) 32 32 (-32970) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22483x0_2 : Sum (page 22483) 0 64 8036 := join (a:=0) (n:=32) (m:=32) (z:=41006) (w:=(-32970)) p22483x0_1 p22483x1_2
private theorem p22483x2_3 : Sum (page 22483) 64 32 (-42205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22483x3_4 : Sum (page 22483) 96 32 29947 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22483x4_5 : Sum (page 22483) 128 29 (-13031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22483x3_5 : Sum (page 22483) 96 61 16916 := join (a:=96) (n:=32) (m:=29) (z:=29947) (w:=(-13031)) p22483x3_4 p22483x4_5
private theorem p22483x2_5 : Sum (page 22483) 64 93 (-25289) := join (a:=64) (n:=32) (m:=61) (z:=(-42205)) (w:=16916) p22483x2_3 p22483x3_5
private theorem p22483x0_5 : Sum (page 22483) 0 157 (-17253) := join (a:=0) (n:=64) (m:=93) (z:=8036) (w:=(-25289)) p22483x0_2 p22483x2_5
private theorem r22483 : Mixed 22483 22484 := rect_one (certify (K:=276) (blocks:=157) (s:=970) (t:=(-17253)) (by decide +kernel) s22483x0_2 p22483x0_5 (by decide +kernel))
private theorem g22483 : Mixed 22484 22501 := from_sparse (skip_interval (n:=17) (w:=0x44a808062002808a6040d8085608388080604) (by decide +kernel))
private theorem s22501x0_1 : Sum (candidate 22501) 1 192 (-259) := checked (by decide +kernel)
private theorem s22501x1_2 : Sum (candidate 22501) 193 84 1429 := checked (by decide +kernel)
private theorem s22501x0_2 : Sum (candidate 22501) 1 276 1170 := join (a:=1) (n:=192) (m:=84) (z:=(-259)) (w:=1429) s22501x0_1 s22501x1_2
private theorem p22501x0_1 : Sum (page 22501) 0 32 40954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22501x1_2 : Sum (page 22501) 32 32 (-33024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22501x0_2 : Sum (page 22501) 0 64 7930 := join (a:=0) (n:=32) (m:=32) (z:=40954) (w:=(-33024)) p22501x0_1 p22501x1_2
private theorem p22501x2_3 : Sum (page 22501) 64 32 (-42141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22501x3_4 : Sum (page 22501) 96 32 29853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22501x4_5 : Sum (page 22501) 128 29 (-13095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22501x3_5 : Sum (page 22501) 96 61 16758 := join (a:=96) (n:=32) (m:=29) (z:=29853) (w:=(-13095)) p22501x3_4 p22501x4_5
private theorem p22501x2_5 : Sum (page 22501) 64 93 (-25383) := join (a:=64) (n:=32) (m:=61) (z:=(-42141)) (w:=16758) p22501x2_3 p22501x3_5
private theorem p22501x0_5 : Sum (page 22501) 0 157 (-17453) := join (a:=0) (n:=64) (m:=93) (z:=7930) (w:=(-25383)) p22501x0_2 p22501x2_5
private theorem r22501 : Mixed 22501 22502 := rect_one (certify (K:=276) (blocks:=157) (s:=1170) (t:=(-17453)) (by decide +kernel) s22501x0_2 p22501x0_5 (by decide +kernel))
private theorem g22501 : Mixed 22502 22511 := from_sparse (skip_interval (n:=9) (w:=0x2048108e02028200602) (by decide +kernel))
private theorem s22511x0_1 : Sum (candidate 22511) 1 192 (-371) := checked (by decide +kernel)
private theorem s22511x1_2 : Sum (candidate 22511) 193 84 1420 := checked (by decide +kernel)
private theorem s22511x0_2 : Sum (candidate 22511) 1 276 1049 := join (a:=1) (n:=192) (m:=84) (z:=(-371)) (w:=1420) s22511x0_1 s22511x1_2
private theorem p22511x0_1 : Sum (page 22511) 0 32 41013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22511x1_2 : Sum (page 22511) 32 32 (-32955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22511x0_2 : Sum (page 22511) 0 64 8058 := join (a:=0) (n:=32) (m:=32) (z:=41013) (w:=(-32955)) p22511x0_1 p22511x1_2
private theorem p22511x2_3 : Sum (page 22511) 64 32 (-42110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22511x3_4 : Sum (page 22511) 96 32 29819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22511x4_5 : Sum (page 22511) 128 29 (-13099) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22511x3_5 : Sum (page 22511) 96 61 16720 := join (a:=96) (n:=32) (m:=29) (z:=29819) (w:=(-13099)) p22511x3_4 p22511x4_5
private theorem p22511x2_5 : Sum (page 22511) 64 93 (-25390) := join (a:=64) (n:=32) (m:=61) (z:=(-42110)) (w:=16720) p22511x2_3 p22511x3_5
private theorem p22511x0_5 : Sum (page 22511) 0 157 (-17332) := join (a:=0) (n:=64) (m:=93) (z:=8058) (w:=(-25390)) p22511x0_2 p22511x2_5
private theorem r22511 : Mixed 22511 22512 := rect_one (certify (K:=276) (blocks:=157) (s:=1049) (t:=(-17332)) (by decide +kernel) s22511x0_2 p22511x0_5 (by decide +kernel))
private theorem g22511 : Mixed 22512 22531 := from_sparse (skip_interval (n:=19) (w:=0x81a0b048083204328080608038081604018085e10) (by decide +kernel))
private theorem s22531x0_1 : Sum (candidate 22531) 1 192 (-269) := checked (by decide +kernel)
private theorem s22531x1_2 : Sum (candidate 22531) 193 84 1376 := checked (by decide +kernel)
private theorem s22531x0_2 : Sum (candidate 22531) 1 276 1107 := join (a:=1) (n:=192) (m:=84) (z:=(-269)) (w:=1376) s22531x0_1 s22531x1_2
private theorem p22531x0_1 : Sum (page 22531) 0 32 40875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22531x1_2 : Sum (page 22531) 32 32 (-32976) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22531x0_2 : Sum (page 22531) 0 64 7899 := join (a:=0) (n:=32) (m:=32) (z:=40875) (w:=(-32976)) p22531x0_1 p22531x1_2
private theorem p22531x2_3 : Sum (page 22531) 64 32 (-42061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22531x3_4 : Sum (page 22531) 96 32 29792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22531x4_5 : Sum (page 22531) 128 29 (-13020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22531x3_5 : Sum (page 22531) 96 61 16772 := join (a:=96) (n:=32) (m:=29) (z:=29792) (w:=(-13020)) p22531x3_4 p22531x4_5
private theorem p22531x2_5 : Sum (page 22531) 64 93 (-25289) := join (a:=64) (n:=32) (m:=61) (z:=(-42061)) (w:=16772) p22531x2_3 p22531x3_5
private theorem p22531x0_5 : Sum (page 22531) 0 157 (-17390) := join (a:=0) (n:=64) (m:=93) (z:=7899) (w:=(-25289)) p22531x0_2 p22531x2_5
private theorem r22531 : Mixed 22531 22532 := rect_one (certify (K:=276) (blocks:=157) (s:=1107) (t:=(-17390)) (by decide +kernel) s22531x0_2 p22531x0_5 (by decide +kernel))
private theorem g22531 : Mixed 22532 22541 := from_sparse (skip_interval (n:=9) (w:=0x4018083e08028080604) (by decide +kernel))
private theorem s22541x0_1 : Sum (candidate 22541) 1 192 (-390) := checked (by decide +kernel)
private theorem s22541x1_2 : Sum (candidate 22541) 193 83 1441 := checked (by decide +kernel)
private theorem s22541x0_2 : Sum (candidate 22541) 1 275 1051 := join (a:=1) (n:=192) (m:=83) (z:=(-390)) (w:=1441) s22541x0_1 s22541x1_2
private theorem p22541x0_1 : Sum (page 22541) 0 32 40867 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22541x1_2 : Sum (page 22541) 32 32 (-32893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22541x0_2 : Sum (page 22541) 0 64 7974 := join (a:=0) (n:=32) (m:=32) (z:=40867) (w:=(-32893)) p22541x0_1 p22541x1_2
private theorem p22541x2_3 : Sum (page 22541) 64 32 (-42020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22541x3_4 : Sum (page 22541) 96 32 29827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22541x4_5 : Sum (page 22541) 128 29 (-13056) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22541x3_5 : Sum (page 22541) 96 61 16771 := join (a:=96) (n:=32) (m:=29) (z:=29827) (w:=(-13056)) p22541x3_4 p22541x4_5
private theorem p22541x2_5 : Sum (page 22541) 64 93 (-25249) := join (a:=64) (n:=32) (m:=61) (z:=(-42020)) (w:=16771) p22541x2_3 p22541x3_5
private theorem p22541x0_5 : Sum (page 22541) 0 157 (-17275) := join (a:=0) (n:=64) (m:=93) (z:=7974) (w:=(-25249)) p22541x0_2 p22541x2_5
private theorem r22541 : Mixed 22541 22542 := rect_one (certify (K:=275) (blocks:=157) (s:=1051) (t:=(-17275)) (by decide +kernel) s22541x0_2 p22541x0_5 (by decide +kernel))
private theorem g22541 : Mixed 22542 22543 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s22543x0_1 : Sum (candidate 22543) 1 192 (-414) := checked (by decide +kernel)
private theorem s22543x1_2 : Sum (candidate 22543) 193 83 1431 := checked (by decide +kernel)
private theorem s22543x0_2 : Sum (candidate 22543) 1 275 1017 := join (a:=1) (n:=192) (m:=83) (z:=(-414)) (w:=1431) s22543x0_1 s22543x1_2
private theorem p22543x0_1 : Sum (page 22543) 0 32 40859 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22543x1_2 : Sum (page 22543) 32 32 (-32911) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22543x0_2 : Sum (page 22543) 0 64 7948 := join (a:=0) (n:=32) (m:=32) (z:=40859) (w:=(-32911)) p22543x0_1 p22543x1_2
private theorem p22543x2_3 : Sum (page 22543) 64 32 (-42021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22543x3_4 : Sum (page 22543) 96 32 29869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22543x4_5 : Sum (page 22543) 128 29 (-13037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22543x3_5 : Sum (page 22543) 96 61 16832 := join (a:=96) (n:=32) (m:=29) (z:=29869) (w:=(-13037)) p22543x3_4 p22543x4_5
private theorem p22543x2_5 : Sum (page 22543) 64 93 (-25189) := join (a:=64) (n:=32) (m:=61) (z:=(-42021)) (w:=16832) p22543x2_3 p22543x3_5
private theorem p22543x0_5 : Sum (page 22543) 0 157 (-17241) := join (a:=0) (n:=64) (m:=93) (z:=7948) (w:=(-25189)) p22543x0_2 p22543x2_5
private theorem r22543 : Mixed 22543 22544 := rect_one (certify (K:=275) (blocks:=157) (s:=1017) (t:=(-17241)) (by decide +kernel) s22543x0_2 p22543x0_5 (by decide +kernel))
private theorem g22543 : Mixed 22544 22549 := from_sparse (skip_interval (n:=5) (w:=0x4038083610) (by decide +kernel))
private theorem s22549x0_1 : Sum (candidate 22549) 1 192 (-373) := checked (by decide +kernel)
private theorem s22549x1_2 : Sum (candidate 22549) 193 83 1476 := checked (by decide +kernel)
private theorem s22549x0_2 : Sum (candidate 22549) 1 275 1103 := join (a:=1) (n:=192) (m:=83) (z:=(-373)) (w:=1476) s22549x0_1 s22549x1_2
private theorem p22549x0_1 : Sum (page 22549) 0 32 40841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22549x1_2 : Sum (page 22549) 32 32 (-32889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22549x0_2 : Sum (page 22549) 0 64 7952 := join (a:=0) (n:=32) (m:=32) (z:=40841) (w:=(-32889)) p22549x0_1 p22549x1_2
private theorem p22549x2_3 : Sum (page 22549) 64 32 (-42072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22549x3_4 : Sum (page 22549) 96 32 29874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22549x4_5 : Sum (page 22549) 128 29 (-13081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22549x3_5 : Sum (page 22549) 96 61 16793 := join (a:=96) (n:=32) (m:=29) (z:=29874) (w:=(-13081)) p22549x3_4 p22549x4_5
private theorem p22549x2_5 : Sum (page 22549) 64 93 (-25279) := join (a:=64) (n:=32) (m:=61) (z:=(-42072)) (w:=16793) p22549x2_3 p22549x3_5
private theorem p22549x0_5 : Sum (page 22549) 0 157 (-17327) := join (a:=0) (n:=64) (m:=93) (z:=7952) (w:=(-25279)) p22549x0_2 p22549x2_5
private theorem r22549 : Mixed 22549 22550 := rect_one (certify (K:=275) (blocks:=157) (s:=1103) (t:=(-17327)) (by decide +kernel) s22549x0_2 p22549x0_5 (by decide +kernel))
private theorem g22549 : Mixed 22550 22567 := from_sparse (skip_interval (n:=17) (w:=0x2028101202038802202018100a02098200602) (by decide +kernel))
private theorem s22567x0_1 : Sum (candidate 22567) 1 192 (-502) := checked (by decide +kernel)
private theorem s22567x1_2 : Sum (candidate 22567) 193 85 1437 := checked (by decide +kernel)
private theorem s22567x0_2 : Sum (candidate 22567) 1 277 935 := join (a:=1) (n:=192) (m:=85) (z:=(-502)) (w:=1437) s22567x0_1 s22567x1_2
private theorem p22567x0_1 : Sum (page 22567) 0 32 40831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22567x1_2 : Sum (page 22567) 32 32 (-32845) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22567x0_2 : Sum (page 22567) 0 64 7986 := join (a:=0) (n:=32) (m:=32) (z:=40831) (w:=(-32845)) p22567x0_1 p22567x1_2
private theorem p22567x2_3 : Sum (page 22567) 64 32 (-41955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22567x3_4 : Sum (page 22567) 96 32 29746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22567x4_5 : Sum (page 22567) 128 28 (-15270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22567x3_5 : Sum (page 22567) 96 60 14476 := join (a:=96) (n:=32) (m:=28) (z:=29746) (w:=(-15270)) p22567x3_4 p22567x4_5
private theorem p22567x2_5 : Sum (page 22567) 64 92 (-27479) := join (a:=64) (n:=32) (m:=60) (z:=(-41955)) (w:=14476) p22567x2_3 p22567x3_5
private theorem p22567x0_5 : Sum (page 22567) 0 156 (-19493) := join (a:=0) (n:=64) (m:=92) (z:=7986) (w:=(-27479)) p22567x0_2 p22567x2_5
private theorem r22567 : Mixed 22567 22568 := rect_one (certify (K:=277) (blocks:=156) (s:=935) (t:=(-19493)) (by decide +kernel) s22567x0_2 p22567x0_5 (by decide +kernel))
private theorem g22567 : Mixed 22568 22571 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s22571x0_1 : Sum (candidate 22571) 1 192 (-387) := checked (by decide +kernel)
private theorem s22571x1_2 : Sum (candidate 22571) 193 85 1363 := checked (by decide +kernel)
private theorem s22571x0_2 : Sum (candidate 22571) 1 277 976 := join (a:=1) (n:=192) (m:=85) (z:=(-387)) (w:=1363) s22571x0_1 s22571x1_2
private theorem p22571x0_1 : Sum (page 22571) 0 32 40791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22571x1_2 : Sum (page 22571) 32 32 (-32821) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22571x0_2 : Sum (page 22571) 0 64 7970 := join (a:=0) (n:=32) (m:=32) (z:=40791) (w:=(-32821)) p22571x0_1 p22571x1_2
private theorem p22571x2_3 : Sum (page 22571) 64 32 (-42030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22571x3_4 : Sum (page 22571) 96 32 29760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22571x4_5 : Sum (page 22571) 128 28 (-15234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22571x3_5 : Sum (page 22571) 96 60 14526 := join (a:=96) (n:=32) (m:=28) (z:=29760) (w:=(-15234)) p22571x3_4 p22571x4_5
private theorem p22571x2_5 : Sum (page 22571) 64 92 (-27504) := join (a:=64) (n:=32) (m:=60) (z:=(-42030)) (w:=14526) p22571x2_3 p22571x3_5
private theorem p22571x0_5 : Sum (page 22571) 0 156 (-19534) := join (a:=0) (n:=64) (m:=92) (z:=7970) (w:=(-27504)) p22571x0_2 p22571x2_5
private theorem r22571 : Mixed 22571 22572 := rect_one (certify (K:=277) (blocks:=156) (s:=976) (t:=(-19534)) (by decide +kernel) s22571x0_2 p22571x0_5 (by decide +kernel))
private theorem g22571 : Mixed 22572 22573 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s22573x0_1 : Sum (candidate 22573) 1 192 (-434) := checked (by decide +kernel)
private theorem s22573x1_2 : Sum (candidate 22573) 193 85 1398 := checked (by decide +kernel)
private theorem s22573x0_2 : Sum (candidate 22573) 1 277 964 := join (a:=1) (n:=192) (m:=85) (z:=(-434)) (w:=1398) s22573x0_1 s22573x1_2
private theorem p22573x0_1 : Sum (page 22573) 0 32 40792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22573x1_2 : Sum (page 22573) 32 32 (-32859) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22573x0_2 : Sum (page 22573) 0 64 7933 := join (a:=0) (n:=32) (m:=32) (z:=40792) (w:=(-32859)) p22573x0_1 p22573x1_2
private theorem p22573x2_3 : Sum (page 22573) 64 32 (-41993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22573x3_4 : Sum (page 22573) 96 32 29785 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22573x4_5 : Sum (page 22573) 128 28 (-15247) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22573x3_5 : Sum (page 22573) 96 60 14538 := join (a:=96) (n:=32) (m:=28) (z:=29785) (w:=(-15247)) p22573x3_4 p22573x4_5
private theorem p22573x2_5 : Sum (page 22573) 64 92 (-27455) := join (a:=64) (n:=32) (m:=60) (z:=(-41993)) (w:=14538) p22573x2_3 p22573x3_5
private theorem p22573x0_5 : Sum (page 22573) 0 156 (-19522) := join (a:=0) (n:=64) (m:=92) (z:=7933) (w:=(-27455)) p22573x0_2 p22573x2_5
private theorem r22573 : Mixed 22573 22574 := rect_one (certify (K:=277) (blocks:=156) (s:=964) (t:=(-19522)) (by decide +kernel) s22573x0_2 p22573x0_5 (by decide +kernel))
private theorem g22573 : Mixed 22574 22613 := from_sparse (skip_interval (n:=39) (w:=0x1006020b8401a02018100e02308203e021d8100a02019002602188100602028201602048108602358400602) (by decide +kernel))
private theorem s22613x0_1 : Sum (candidate 22613) 1 192 (-492) := checked (by decide +kernel)
private theorem s22613x1_2 : Sum (candidate 22613) 193 84 1481 := checked (by decide +kernel)
private theorem s22613x0_2 : Sum (candidate 22613) 1 276 989 := join (a:=1) (n:=192) (m:=84) (z:=(-492)) (w:=1481) s22613x0_1 s22613x1_2
private theorem p22613x0_1 : Sum (page 22613) 0 32 40734 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22613x1_2 : Sum (page 22613) 32 32 (-32837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22613x0_2 : Sum (page 22613) 0 64 7897 := join (a:=0) (n:=32) (m:=32) (z:=40734) (w:=(-32837)) p22613x0_1 p22613x1_2
private theorem p22613x2_3 : Sum (page 22613) 64 32 (-41894) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22613x3_4 : Sum (page 22613) 96 32 29786 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22613x4_5 : Sum (page 22613) 128 28 (-15269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22613x3_5 : Sum (page 22613) 96 60 14517 := join (a:=96) (n:=32) (m:=28) (z:=29786) (w:=(-15269)) p22613x3_4 p22613x4_5
private theorem p22613x2_5 : Sum (page 22613) 64 92 (-27377) := join (a:=64) (n:=32) (m:=60) (z:=(-41894)) (w:=14517) p22613x2_3 p22613x3_5
private theorem p22613x0_5 : Sum (page 22613) 0 156 (-19480) := join (a:=0) (n:=64) (m:=92) (z:=7897) (w:=(-27377)) p22613x0_2 p22613x2_5
private theorem r22613 : Mixed 22613 22614 := rect_one (certify (K:=276) (blocks:=156) (s:=989) (t:=(-19480)) (by decide +kernel) s22613x0_2 p22613x0_5 (by decide +kernel))
private theorem g22613 : Mixed 22614 22619 := from_sparse (skip_interval (n:=5) (w:=0x2048200a02) (by decide +kernel))
private theorem h0_1 : Mixed 22111 22112 := r22111
private theorem h1_2 : Mixed 22112 22123 := g22111
private theorem h2_3 : Mixed 22123 22124 := r22123
private theorem h1_3 : Mixed 22112 22124 := mixed_join (b:=22123) h1_2 h2_3
private theorem h0_3 : Mixed 22111 22124 := mixed_join (b:=22112) h0_1 h1_3
private theorem h3_4 : Mixed 22124 22129 := g22123
private theorem h4_5 : Mixed 22129 22130 := r22129
private theorem h5_6 : Mixed 22130 22133 := g22129
private theorem h4_6 : Mixed 22129 22133 := mixed_join (b:=22130) h4_5 h5_6
private theorem h3_6 : Mixed 22124 22133 := mixed_join (b:=22129) h3_4 h4_6
private theorem h0_6 : Mixed 22111 22133 := mixed_join (b:=22124) h0_3 h3_6
private theorem h6_7 : Mixed 22133 22134 := r22133
private theorem h7_8 : Mixed 22134 22147 := g22133
private theorem h8_9 : Mixed 22147 22148 := r22147
private theorem h7_9 : Mixed 22134 22148 := mixed_join (b:=22147) h7_8 h8_9
private theorem h6_9 : Mixed 22133 22148 := mixed_join (b:=22134) h6_7 h7_9
private theorem h9_10 : Mixed 22148 22153 := g22147
private theorem h10_11 : Mixed 22153 22154 := r22153
private theorem h11_12 : Mixed 22154 22157 := g22153
private theorem h10_12 : Mixed 22153 22157 := mixed_join (b:=22154) h10_11 h11_12
private theorem h9_12 : Mixed 22148 22157 := mixed_join (b:=22153) h9_10 h10_12
private theorem h6_12 : Mixed 22133 22157 := mixed_join (b:=22148) h6_9 h9_12
private theorem h0_12 : Mixed 22111 22157 := mixed_join (b:=22133) h0_6 h6_12
private theorem h12_13 : Mixed 22157 22158 := r22157
private theorem h13_14 : Mixed 22158 22159 := g22157
private theorem h14_15 : Mixed 22159 22160 := r22159
private theorem h13_15 : Mixed 22158 22160 := mixed_join (b:=22159) h13_14 h14_15
private theorem h12_15 : Mixed 22157 22160 := mixed_join (b:=22158) h12_13 h13_15
private theorem h15_16 : Mixed 22160 22171 := g22159
private theorem h16_17 : Mixed 22171 22172 := r22171
private theorem h17_18 : Mixed 22172 22189 := g22171
private theorem h16_18 : Mixed 22171 22189 := mixed_join (b:=22172) h16_17 h17_18
private theorem h15_18 : Mixed 22160 22189 := mixed_join (b:=22171) h15_16 h16_18
private theorem h12_18 : Mixed 22157 22189 := mixed_join (b:=22160) h12_15 h15_18
private theorem h18_19 : Mixed 22189 22190 := r22189
private theorem h19_20 : Mixed 22190 22193 := g22189
private theorem h20_21 : Mixed 22193 22194 := r22193
private theorem h19_21 : Mixed 22190 22194 := mixed_join (b:=22193) h19_20 h20_21
private theorem h18_21 : Mixed 22189 22194 := mixed_join (b:=22190) h18_19 h19_21
private theorem h21_22 : Mixed 22194 22201 := g22193
private theorem h22_23 : Mixed 22201 22202 := r22201
private theorem h23_24 : Mixed 22202 22229 := g22201
private theorem h22_24 : Mixed 22201 22229 := mixed_join (b:=22202) h22_23 h23_24
private theorem h21_24 : Mixed 22194 22229 := mixed_join (b:=22201) h21_22 h22_24
private theorem h18_24 : Mixed 22189 22229 := mixed_join (b:=22194) h18_21 h21_24
private theorem h12_24 : Mixed 22157 22229 := mixed_join (b:=22189) h12_18 h18_24
private theorem h0_24 : Mixed 22111 22229 := mixed_join (b:=22157) h0_12 h12_24
private theorem h24_25 : Mixed 22229 22230 := r22229
private theorem h25_26 : Mixed 22230 22247 := g22229
private theorem h26_27 : Mixed 22247 22248 := r22247
private theorem h25_27 : Mixed 22230 22248 := mixed_join (b:=22247) h25_26 h26_27
private theorem h24_27 : Mixed 22229 22248 := mixed_join (b:=22230) h24_25 h25_27
private theorem h27_28 : Mixed 22248 22259 := g22247
private theorem h28_29 : Mixed 22259 22260 := r22259
private theorem h29_30 : Mixed 22260 22271 := g22259
private theorem h28_30 : Mixed 22259 22271 := mixed_join (b:=22260) h28_29 h29_30
private theorem h27_30 : Mixed 22248 22271 := mixed_join (b:=22259) h27_28 h28_30
private theorem h24_30 : Mixed 22229 22271 := mixed_join (b:=22248) h24_27 h27_30
private theorem h30_31 : Mixed 22271 22272 := r22271
private theorem h31_32 : Mixed 22272 22273 := g22271
private theorem h32_33 : Mixed 22273 22274 := r22273
private theorem h31_33 : Mixed 22272 22274 := mixed_join (b:=22273) h31_32 h32_33
private theorem h30_33 : Mixed 22271 22274 := mixed_join (b:=22272) h30_31 h31_33
private theorem h33_34 : Mixed 22274 22277 := g22273
private theorem h34_35 : Mixed 22277 22278 := r22277
private theorem h35_36 : Mixed 22278 22279 := g22277
private theorem h34_36 : Mixed 22277 22279 := mixed_join (b:=22278) h34_35 h35_36
private theorem h33_36 : Mixed 22274 22279 := mixed_join (b:=22277) h33_34 h34_36
private theorem h30_36 : Mixed 22271 22279 := mixed_join (b:=22274) h30_33 h33_36
private theorem h24_36 : Mixed 22229 22279 := mixed_join (b:=22271) h24_30 h30_36
private theorem h36_37 : Mixed 22279 22280 := r22279
private theorem h37_38 : Mixed 22280 22283 := g22279
private theorem h38_39 : Mixed 22283 22284 := r22283
private theorem h37_39 : Mixed 22280 22284 := mixed_join (b:=22283) h37_38 h38_39
private theorem h36_39 : Mixed 22279 22284 := mixed_join (b:=22280) h36_37 h37_39
private theorem h39_40 : Mixed 22284 22291 := g22283
private theorem h40_41 : Mixed 22291 22292 := r22291
private theorem h41_42 : Mixed 22292 22303 := g22291
private theorem h40_42 : Mixed 22291 22303 := mixed_join (b:=22292) h40_41 h41_42
private theorem h39_42 : Mixed 22284 22303 := mixed_join (b:=22291) h39_40 h40_42
private theorem h36_42 : Mixed 22279 22303 := mixed_join (b:=22284) h36_39 h39_42
private theorem h42_43 : Mixed 22303 22304 := r22303
private theorem h43_44 : Mixed 22304 22307 := g22303
private theorem h44_45 : Mixed 22307 22308 := r22307
private theorem h43_45 : Mixed 22304 22308 := mixed_join (b:=22307) h43_44 h44_45
private theorem h42_45 : Mixed 22303 22308 := mixed_join (b:=22304) h42_43 h43_45
private theorem h45_46 : Mixed 22308 22343 := g22307
private theorem h46_47 : Mixed 22343 22344 := r22343
private theorem h47_48 : Mixed 22344 22349 := g22343
private theorem h46_48 : Mixed 22343 22349 := mixed_join (b:=22344) h46_47 h47_48
private theorem h45_48 : Mixed 22308 22349 := mixed_join (b:=22343) h45_46 h46_48
private theorem h42_48 : Mixed 22303 22349 := mixed_join (b:=22308) h42_45 h45_48
private theorem h36_48 : Mixed 22279 22349 := mixed_join (b:=22303) h36_42 h42_48
private theorem h24_48 : Mixed 22229 22349 := mixed_join (b:=22279) h24_36 h36_48
private theorem h0_48 : Mixed 22111 22349 := mixed_join (b:=22229) h0_24 h24_48
private theorem h48_49 : Mixed 22349 22350 := r22349
private theorem h49_50 : Mixed 22350 22367 := g22349
private theorem h50_51 : Mixed 22367 22368 := r22367
private theorem h49_51 : Mixed 22350 22368 := mixed_join (b:=22367) h49_50 h50_51
private theorem h48_51 : Mixed 22349 22368 := mixed_join (b:=22350) h48_49 h49_51
private theorem h51_52 : Mixed 22368 22369 := g22367
private theorem h52_53 : Mixed 22369 22370 := r22369
private theorem h53_54 : Mixed 22370 22381 := g22369
private theorem h52_54 : Mixed 22369 22381 := mixed_join (b:=22370) h52_53 h53_54
private theorem h51_54 : Mixed 22368 22381 := mixed_join (b:=22369) h51_52 h52_54
private theorem h48_54 : Mixed 22349 22381 := mixed_join (b:=22368) h48_51 h51_54
private theorem h54_55 : Mixed 22381 22382 := r22381
private theorem h55_56 : Mixed 22382 22391 := g22381
private theorem h56_57 : Mixed 22391 22392 := r22391
private theorem h55_57 : Mixed 22382 22392 := mixed_join (b:=22391) h55_56 h56_57
private theorem h54_57 : Mixed 22381 22392 := mixed_join (b:=22382) h54_55 h55_57
private theorem h57_58 : Mixed 22392 22397 := g22391
private theorem h58_59 : Mixed 22397 22398 := r22397
private theorem h59_60 : Mixed 22398 22409 := g22397
private theorem h58_60 : Mixed 22397 22409 := mixed_join (b:=22398) h58_59 h59_60
private theorem h57_60 : Mixed 22392 22409 := mixed_join (b:=22397) h57_58 h58_60
private theorem h54_60 : Mixed 22381 22409 := mixed_join (b:=22392) h54_57 h57_60
private theorem h48_60 : Mixed 22349 22409 := mixed_join (b:=22381) h48_54 h54_60
private theorem h60_61 : Mixed 22409 22410 := r22409
private theorem h61_62 : Mixed 22410 22433 := g22409
private theorem h62_63 : Mixed 22433 22434 := r22433
private theorem h61_63 : Mixed 22410 22434 := mixed_join (b:=22433) h61_62 h62_63
private theorem h60_63 : Mixed 22409 22434 := mixed_join (b:=22410) h60_61 h61_63
private theorem h63_64 : Mixed 22434 22441 := g22433
private theorem h64_65 : Mixed 22441 22442 := r22441
private theorem h65_66 : Mixed 22442 22447 := g22441
private theorem h64_66 : Mixed 22441 22447 := mixed_join (b:=22442) h64_65 h65_66
private theorem h63_66 : Mixed 22434 22447 := mixed_join (b:=22441) h63_64 h64_66
private theorem h60_66 : Mixed 22409 22447 := mixed_join (b:=22434) h60_63 h63_66
private theorem h66_67 : Mixed 22447 22448 := r22447
private theorem h67_68 : Mixed 22448 22453 := g22447
private theorem h68_69 : Mixed 22453 22454 := r22453
private theorem h67_69 : Mixed 22448 22454 := mixed_join (b:=22453) h67_68 h68_69
private theorem h66_69 : Mixed 22447 22454 := mixed_join (b:=22448) h66_67 h67_69
private theorem h69_70 : Mixed 22454 22469 := g22453
private theorem h70_71 : Mixed 22469 22470 := r22469
private theorem h71_72 : Mixed 22470 22481 := g22469
private theorem h70_72 : Mixed 22469 22481 := mixed_join (b:=22470) h70_71 h71_72
private theorem h69_72 : Mixed 22454 22481 := mixed_join (b:=22469) h69_70 h70_72
private theorem h66_72 : Mixed 22447 22481 := mixed_join (b:=22454) h66_69 h69_72
private theorem h60_72 : Mixed 22409 22481 := mixed_join (b:=22447) h60_66 h66_72
private theorem h48_72 : Mixed 22349 22481 := mixed_join (b:=22409) h48_60 h60_72
private theorem h72_73 : Mixed 22481 22482 := r22481
private theorem h73_74 : Mixed 22482 22483 := g22481
private theorem h74_75 : Mixed 22483 22484 := r22483
private theorem h73_75 : Mixed 22482 22484 := mixed_join (b:=22483) h73_74 h74_75
private theorem h72_75 : Mixed 22481 22484 := mixed_join (b:=22482) h72_73 h73_75
private theorem h75_76 : Mixed 22484 22501 := g22483
private theorem h76_77 : Mixed 22501 22502 := r22501
private theorem h77_78 : Mixed 22502 22511 := g22501
private theorem h76_78 : Mixed 22501 22511 := mixed_join (b:=22502) h76_77 h77_78
private theorem h75_78 : Mixed 22484 22511 := mixed_join (b:=22501) h75_76 h76_78
private theorem h72_78 : Mixed 22481 22511 := mixed_join (b:=22484) h72_75 h75_78
private theorem h78_79 : Mixed 22511 22512 := r22511
private theorem h79_80 : Mixed 22512 22531 := g22511
private theorem h80_81 : Mixed 22531 22532 := r22531
private theorem h79_81 : Mixed 22512 22532 := mixed_join (b:=22531) h79_80 h80_81
private theorem h78_81 : Mixed 22511 22532 := mixed_join (b:=22512) h78_79 h79_81
private theorem h81_82 : Mixed 22532 22541 := g22531
private theorem h82_83 : Mixed 22541 22542 := r22541
private theorem h83_84 : Mixed 22542 22543 := g22541
private theorem h82_84 : Mixed 22541 22543 := mixed_join (b:=22542) h82_83 h83_84
private theorem h81_84 : Mixed 22532 22543 := mixed_join (b:=22541) h81_82 h82_84
private theorem h78_84 : Mixed 22511 22543 := mixed_join (b:=22532) h78_81 h81_84
private theorem h72_84 : Mixed 22481 22543 := mixed_join (b:=22511) h72_78 h78_84
private theorem h84_85 : Mixed 22543 22544 := r22543
private theorem h85_86 : Mixed 22544 22549 := g22543
private theorem h86_87 : Mixed 22549 22550 := r22549
private theorem h85_87 : Mixed 22544 22550 := mixed_join (b:=22549) h85_86 h86_87
private theorem h84_87 : Mixed 22543 22550 := mixed_join (b:=22544) h84_85 h85_87
private theorem h87_88 : Mixed 22550 22567 := g22549
private theorem h88_89 : Mixed 22567 22568 := r22567
private theorem h89_90 : Mixed 22568 22571 := g22567
private theorem h88_90 : Mixed 22567 22571 := mixed_join (b:=22568) h88_89 h89_90
private theorem h87_90 : Mixed 22550 22571 := mixed_join (b:=22567) h87_88 h88_90
private theorem h84_90 : Mixed 22543 22571 := mixed_join (b:=22550) h84_87 h87_90
private theorem h90_91 : Mixed 22571 22572 := r22571
private theorem h91_92 : Mixed 22572 22573 := g22571
private theorem h92_93 : Mixed 22573 22574 := r22573
private theorem h91_93 : Mixed 22572 22574 := mixed_join (b:=22573) h91_92 h92_93
private theorem h90_93 : Mixed 22571 22574 := mixed_join (b:=22572) h90_91 h91_93
private theorem h93_94 : Mixed 22574 22613 := g22573
private theorem h94_95 : Mixed 22613 22614 := r22613
private theorem h95_96 : Mixed 22614 22619 := g22613
private theorem h94_96 : Mixed 22613 22619 := mixed_join (b:=22614) h94_95 h95_96
private theorem h93_96 : Mixed 22574 22619 := mixed_join (b:=22613) h93_94 h94_96
private theorem h90_96 : Mixed 22571 22619 := mixed_join (b:=22574) h90_93 h93_96
private theorem h84_96 : Mixed 22543 22619 := mixed_join (b:=22571) h84_90 h90_96
private theorem h72_96 : Mixed 22481 22619 := mixed_join (b:=22543) h72_84 h84_96
private theorem h48_96 : Mixed 22349 22619 := mixed_join (b:=22481) h48_72 h72_96
private theorem h0_96 : Mixed 22111 22619 := mixed_join (b:=22349) h0_48 h48_96
public theorem rows : Mixed 22111 22619 := h0_96
end ButheNumeric.Rect.RectGroup053
