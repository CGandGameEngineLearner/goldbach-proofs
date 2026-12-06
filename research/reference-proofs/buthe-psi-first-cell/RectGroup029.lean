module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup029
private theorem s11059x0_1 : Sum (candidate 11059) 1 192 (-1370) := checked (by decide +kernel)
private theorem s11059x1_2 : Sum (candidate 11059) 193 192 1421 := checked (by decide +kernel)
private theorem s11059x2_3 : Sum (candidate 11059) 385 11 (-1090) := checked (by decide +kernel)
private theorem s11059x1_3 : Sum (candidate 11059) 193 203 331 := join (a:=193) (n:=192) (m:=11) (z:=1421) (w:=(-1090)) s11059x1_2 s11059x2_3
private theorem s11059x0_3 : Sum (candidate 11059) 1 395 (-1039) := join (a:=1) (n:=192) (m:=203) (z:=(-1370)) (w:=331) s11059x0_1 s11059x1_3
private theorem p11059x0_1 : Sum (page 11059) 0 32 83278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11059x1_2 : Sum (page 11059) 32 32 (-67093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11059x2_3 : Sum (page 11059) 64 32 (-85661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11059x1_3 : Sum (page 11059) 32 64 (-152754) := join (a:=32) (n:=32) (m:=32) (z:=(-67093)) (w:=(-85661)) p11059x1_2 p11059x2_3
private theorem p11059x0_3 : Sum (page 11059) 0 96 (-69476) := join (a:=0) (n:=32) (m:=64) (z:=83278) (w:=(-152754)) p11059x0_1 p11059x1_3
private theorem p11059x3_4 : Sum (page 11059) 96 32 60807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11059x4_5 : Sum (page 11059) 128 32 8948 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11059x3_5 : Sum (page 11059) 96 64 69755 := join (a:=96) (n:=32) (m:=32) (z:=60807) (w:=8948) p11059x3_4 p11059x4_5
private theorem p11059x5_6 : Sum (page 11059) 160 32 2878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11059x6_7 : Sum (page 11059) 192 31 (-19102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11059x5_7 : Sum (page 11059) 160 63 (-16224) := join (a:=160) (n:=32) (m:=31) (z:=2878) (w:=(-19102)) p11059x5_6 p11059x6_7
private theorem p11059x3_7 : Sum (page 11059) 96 127 53531 := join (a:=96) (n:=64) (m:=63) (z:=69755) (w:=(-16224)) p11059x3_5 p11059x5_7
private theorem p11059x0_7 : Sum (page 11059) 0 223 (-15945) := join (a:=0) (n:=96) (m:=127) (z:=(-69476)) (w:=53531) p11059x0_3 p11059x3_7
private theorem r11059 : Mixed 11059 11060 := rect_one (certify (K:=395) (blocks:=223) (s:=(-1039)) (t:=(-15945)) (by decide +kernel) s11059x0_3 p11059x0_7 (by decide +kernel))
private theorem g11059 : Mixed 11060 11069 := from_sparse (skip_interval (n:=9) (w:=0x4018080a08068081204) (by decide +kernel))
private theorem s11069x0_1 : Sum (candidate 11069) 1 192 (-1327) := checked (by decide +kernel)
private theorem s11069x1_2 : Sum (candidate 11069) 193 192 1219 := checked (by decide +kernel)
private theorem s11069x2_3 : Sum (candidate 11069) 385 11 (-1132) := checked (by decide +kernel)
private theorem s11069x1_3 : Sum (candidate 11069) 193 203 87 := join (a:=193) (n:=192) (m:=11) (z:=1219) (w:=(-1132)) s11069x1_2 s11069x2_3
private theorem s11069x0_3 : Sum (candidate 11069) 1 395 (-1240) := join (a:=1) (n:=192) (m:=203) (z:=(-1327)) (w:=87) s11069x0_1 s11069x1_3
private theorem p11069x0_1 : Sum (page 11069) 0 32 83236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11069x1_2 : Sum (page 11069) 32 32 (-67123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11069x2_3 : Sum (page 11069) 64 32 (-85578) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11069x1_3 : Sum (page 11069) 32 64 (-152701) := join (a:=32) (n:=32) (m:=32) (z:=(-67123)) (w:=(-85578)) p11069x1_2 p11069x2_3
private theorem p11069x0_3 : Sum (page 11069) 0 96 (-69465) := join (a:=0) (n:=32) (m:=64) (z:=83236) (w:=(-152701)) p11069x0_1 p11069x1_3
private theorem p11069x3_4 : Sum (page 11069) 96 32 60740 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11069x4_5 : Sum (page 11069) 128 32 9071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11069x3_5 : Sum (page 11069) 96 64 69811 := join (a:=96) (n:=32) (m:=32) (z:=60740) (w:=9071) p11069x3_4 p11069x4_5
private theorem p11069x5_6 : Sum (page 11069) 160 32 2911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11069x6_7 : Sum (page 11069) 192 31 (-19001) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11069x5_7 : Sum (page 11069) 160 63 (-16090) := join (a:=160) (n:=32) (m:=31) (z:=2911) (w:=(-19001)) p11069x5_6 p11069x6_7
private theorem p11069x3_7 : Sum (page 11069) 96 127 53721 := join (a:=96) (n:=64) (m:=63) (z:=69811) (w:=(-16090)) p11069x3_5 p11069x5_7
private theorem p11069x0_7 : Sum (page 11069) 0 223 (-15744) := join (a:=0) (n:=96) (m:=127) (z:=(-69465)) (w:=53721) p11069x0_3 p11069x3_7
private theorem r11069 : Mixed 11069 11070 := rect_one (certify (K:=395) (blocks:=223) (s:=(-1240)) (t:=(-15744)) (by decide +kernel) s11069x0_3 p11069x0_7 (by decide +kernel))
private theorem g11069 : Mixed 11070 11071 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s11071x0_1 : Sum (candidate 11071) 1 192 (-1372) := checked (by decide +kernel)
private theorem s11071x1_2 : Sum (candidate 11071) 193 192 1276 := checked (by decide +kernel)
private theorem s11071x2_3 : Sum (candidate 11071) 385 11 (-1111) := checked (by decide +kernel)
private theorem s11071x1_3 : Sum (candidate 11071) 193 203 165 := join (a:=193) (n:=192) (m:=11) (z:=1276) (w:=(-1111)) s11071x1_2 s11071x2_3
private theorem s11071x0_3 : Sum (candidate 11071) 1 395 (-1207) := join (a:=1) (n:=192) (m:=203) (z:=(-1372)) (w:=165) s11071x0_1 s11071x1_3
private theorem p11071x0_1 : Sum (page 11071) 0 32 83219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11071x1_2 : Sum (page 11071) 32 32 (-67085) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11071x2_3 : Sum (page 11071) 64 32 (-85596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11071x1_3 : Sum (page 11071) 32 64 (-152681) := join (a:=32) (n:=32) (m:=32) (z:=(-67085)) (w:=(-85596)) p11071x1_2 p11071x2_3
private theorem p11071x0_3 : Sum (page 11071) 0 96 (-69462) := join (a:=0) (n:=32) (m:=64) (z:=83219) (w:=(-152681)) p11071x0_1 p11071x1_3
private theorem p11071x3_4 : Sum (page 11071) 96 32 60730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11071x4_5 : Sum (page 11071) 128 32 8996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11071x3_5 : Sum (page 11071) 96 64 69726 := join (a:=96) (n:=32) (m:=32) (z:=60730) (w:=8996) p11071x3_4 p11071x4_5
private theorem p11071x5_6 : Sum (page 11071) 160 32 2924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11071x6_7 : Sum (page 11071) 192 31 (-18965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11071x5_7 : Sum (page 11071) 160 63 (-16041) := join (a:=160) (n:=32) (m:=31) (z:=2924) (w:=(-18965)) p11071x5_6 p11071x6_7
private theorem p11071x3_7 : Sum (page 11071) 96 127 53685 := join (a:=96) (n:=64) (m:=63) (z:=69726) (w:=(-16041)) p11071x3_5 p11071x5_7
private theorem p11071x0_7 : Sum (page 11071) 0 223 (-15777) := join (a:=0) (n:=96) (m:=127) (z:=(-69462)) (w:=53685) p11071x0_3 p11071x3_7
private theorem r11071 : Mixed 11071 11072 := rect_one (certify (K:=395) (blocks:=223) (s:=(-1207)) (t:=(-15777)) (by decide +kernel) s11071x0_3 p11071x0_7 (by decide +kernel))
private theorem g11071 : Mixed 11072 11083 := from_sparse (skip_interval (n:=11) (w:=0x80e080480816040c8080640) (by decide +kernel))
private theorem s11083x0_1 : Sum (candidate 11083) 1 192 (-1349) := checked (by decide +kernel)
private theorem s11083x1_2 : Sum (candidate 11083) 193 192 1353 := checked (by decide +kernel)
private theorem s11083x2_3 : Sum (candidate 11083) 385 11 (-1109) := checked (by decide +kernel)
private theorem s11083x1_3 : Sum (candidate 11083) 193 203 244 := join (a:=193) (n:=192) (m:=11) (z:=1353) (w:=(-1109)) s11083x1_2 s11083x2_3
private theorem s11083x0_3 : Sum (candidate 11083) 1 395 (-1105) := join (a:=1) (n:=192) (m:=203) (z:=(-1349)) (w:=244) s11083x0_1 s11083x1_3
private theorem p11083x0_1 : Sum (page 11083) 0 32 83093 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11083x1_2 : Sum (page 11083) 32 32 (-67045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11083x2_3 : Sum (page 11083) 64 32 (-85592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11083x1_3 : Sum (page 11083) 32 64 (-152637) := join (a:=32) (n:=32) (m:=32) (z:=(-67045)) (w:=(-85592)) p11083x1_2 p11083x2_3
private theorem p11083x0_3 : Sum (page 11083) 0 96 (-69544) := join (a:=0) (n:=32) (m:=64) (z:=83093) (w:=(-152637)) p11083x0_1 p11083x1_3
private theorem p11083x3_4 : Sum (page 11083) 96 32 60729 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11083x4_5 : Sum (page 11083) 128 32 9089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11083x3_5 : Sum (page 11083) 96 64 69818 := join (a:=96) (n:=32) (m:=32) (z:=60729) (w:=9089) p11083x3_4 p11083x4_5
private theorem p11083x5_6 : Sum (page 11083) 160 32 2914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11083x6_7 : Sum (page 11083) 192 31 (-19067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11083x5_7 : Sum (page 11083) 160 63 (-16153) := join (a:=160) (n:=32) (m:=31) (z:=2914) (w:=(-19067)) p11083x5_6 p11083x6_7
private theorem p11083x3_7 : Sum (page 11083) 96 127 53665 := join (a:=96) (n:=64) (m:=63) (z:=69818) (w:=(-16153)) p11083x3_5 p11083x5_7
private theorem p11083x0_7 : Sum (page 11083) 0 223 (-15879) := join (a:=0) (n:=96) (m:=127) (z:=(-69544)) (w:=53665) p11083x0_3 p11083x3_7
private theorem r11083 : Mixed 11083 11084 := rect_one (certify (K:=395) (blocks:=223) (s:=(-1105)) (t:=(-15879)) (by decide +kernel) s11083x0_3 p11083x0_7 (by decide +kernel))
private theorem g11083 : Mixed 11084 11087 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s11087x0_1 : Sum (candidate 11087) 1 192 (-1459) := checked (by decide +kernel)
private theorem s11087x1_2 : Sum (candidate 11087) 193 192 1316 := checked (by decide +kernel)
private theorem s11087x2_3 : Sum (candidate 11087) 385 10 (-1031) := checked (by decide +kernel)
private theorem s11087x1_3 : Sum (candidate 11087) 193 202 285 := join (a:=193) (n:=192) (m:=10) (z:=1316) (w:=(-1031)) s11087x1_2 s11087x2_3
private theorem s11087x0_3 : Sum (candidate 11087) 1 394 (-1174) := join (a:=1) (n:=192) (m:=202) (z:=(-1459)) (w:=285) s11087x0_1 s11087x1_3
private theorem p11087x0_1 : Sum (page 11087) 0 32 83046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11087x1_2 : Sum (page 11087) 32 32 (-66904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11087x2_3 : Sum (page 11087) 64 32 (-85478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11087x1_3 : Sum (page 11087) 32 64 (-152382) := join (a:=32) (n:=32) (m:=32) (z:=(-66904)) (w:=(-85478)) p11087x1_2 p11087x2_3
private theorem p11087x0_3 : Sum (page 11087) 0 96 (-69336) := join (a:=0) (n:=32) (m:=64) (z:=83046) (w:=(-152382)) p11087x0_1 p11087x1_3
private theorem p11087x3_4 : Sum (page 11087) 96 32 60628 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11087x4_5 : Sum (page 11087) 128 32 9028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11087x3_5 : Sum (page 11087) 96 64 69656 := join (a:=96) (n:=32) (m:=32) (z:=60628) (w:=9028) p11087x3_4 p11087x4_5
private theorem p11087x5_6 : Sum (page 11087) 160 32 2952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11087x6_7 : Sum (page 11087) 192 31 (-19039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11087x5_7 : Sum (page 11087) 160 63 (-16087) := join (a:=160) (n:=32) (m:=31) (z:=2952) (w:=(-19039)) p11087x5_6 p11087x6_7
private theorem p11087x3_7 : Sum (page 11087) 96 127 53569 := join (a:=96) (n:=64) (m:=63) (z:=69656) (w:=(-16087)) p11087x3_5 p11087x5_7
private theorem p11087x0_7 : Sum (page 11087) 0 223 (-15767) := join (a:=0) (n:=96) (m:=127) (z:=(-69336)) (w:=53569) p11087x0_3 p11087x3_7
private theorem r11087 : Mixed 11087 11088 := rect_one (certify (K:=394) (blocks:=223) (s:=(-1174)) (t:=(-15767)) (by decide +kernel) s11087x0_3 p11087x0_7 (by decide +kernel))
private theorem g11087 : Mixed 11088 11093 := from_sparse (skip_interval (n:=5) (w:=0x4018081a10) (by decide +kernel))
private theorem s11093x0_1 : Sum (candidate 11093) 1 192 (-1393) := checked (by decide +kernel)
private theorem s11093x1_2 : Sum (candidate 11093) 193 192 1267 := checked (by decide +kernel)
private theorem s11093x2_3 : Sum (candidate 11093) 385 10 (-1010) := checked (by decide +kernel)
private theorem s11093x1_3 : Sum (candidate 11093) 193 202 257 := join (a:=193) (n:=192) (m:=10) (z:=1267) (w:=(-1010)) s11093x1_2 s11093x2_3
private theorem s11093x0_3 : Sum (candidate 11093) 1 394 (-1136) := join (a:=1) (n:=192) (m:=202) (z:=(-1393)) (w:=257) s11093x0_1 s11093x1_3
private theorem p11093x0_1 : Sum (page 11093) 0 32 83071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11093x1_2 : Sum (page 11093) 32 32 (-66909) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11093x2_3 : Sum (page 11093) 64 32 (-85503) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11093x1_3 : Sum (page 11093) 32 64 (-152412) := join (a:=32) (n:=32) (m:=32) (z:=(-66909)) (w:=(-85503)) p11093x1_2 p11093x2_3
private theorem p11093x0_3 : Sum (page 11093) 0 96 (-69341) := join (a:=0) (n:=32) (m:=64) (z:=83071) (w:=(-152412)) p11093x0_1 p11093x1_3
private theorem p11093x3_4 : Sum (page 11093) 96 32 60647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11093x4_5 : Sum (page 11093) 128 32 8962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11093x3_5 : Sum (page 11093) 96 64 69609 := join (a:=96) (n:=32) (m:=32) (z:=60647) (w:=8962) p11093x3_4 p11093x4_5
private theorem p11093x5_6 : Sum (page 11093) 160 32 2919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11093x6_7 : Sum (page 11093) 192 31 (-18992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11093x5_7 : Sum (page 11093) 160 63 (-16073) := join (a:=160) (n:=32) (m:=31) (z:=2919) (w:=(-18992)) p11093x5_6 p11093x6_7
private theorem p11093x3_7 : Sum (page 11093) 96 127 53536 := join (a:=96) (n:=64) (m:=63) (z:=69609) (w:=(-16073)) p11093x3_5 p11093x5_7
private theorem p11093x0_7 : Sum (page 11093) 0 223 (-15805) := join (a:=0) (n:=96) (m:=127) (z:=(-69341)) (w:=53536) p11093x0_3 p11093x3_7
private theorem r11093 : Mixed 11093 11094 := rect_one (certify (K:=394) (blocks:=223) (s:=(-1136)) (t:=(-15805)) (by decide +kernel) s11093x0_3 p11093x0_7 (by decide +kernel))
private theorem g11093 : Mixed 11094 11113 := from_sparse (skip_interval (n:=19) (w:=0x205202018103a02028800602088101602288200a02) (by decide +kernel))
private theorem s11113x0_1 : Sum (candidate 11113) 1 192 (-1194) := checked (by decide +kernel)
private theorem s11113x1_2 : Sum (candidate 11113) 193 192 1088 := checked (by decide +kernel)
private theorem s11113x2_3 : Sum (candidate 11113) 385 10 (-1023) := checked (by decide +kernel)
private theorem s11113x1_3 : Sum (candidate 11113) 193 202 65 := join (a:=193) (n:=192) (m:=10) (z:=1088) (w:=(-1023)) s11113x1_2 s11113x2_3
private theorem s11113x0_3 : Sum (candidate 11113) 1 394 (-1129) := join (a:=1) (n:=192) (m:=202) (z:=(-1194)) (w:=65) s11113x0_1 s11113x1_3
private theorem p11113x0_1 : Sum (page 11113) 0 32 82943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11113x1_2 : Sum (page 11113) 32 32 (-66801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11113x2_3 : Sum (page 11113) 64 32 (-85397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11113x1_3 : Sum (page 11113) 32 64 (-152198) := join (a:=32) (n:=32) (m:=32) (z:=(-66801)) (w:=(-85397)) p11113x1_2 p11113x2_3
private theorem p11113x0_3 : Sum (page 11113) 0 96 (-69255) := join (a:=0) (n:=32) (m:=64) (z:=82943) (w:=(-152198)) p11113x0_1 p11113x1_3
private theorem p11113x3_4 : Sum (page 11113) 96 32 60500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11113x4_5 : Sum (page 11113) 128 32 8986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11113x3_5 : Sum (page 11113) 96 64 69486 := join (a:=96) (n:=32) (m:=32) (z:=60500) (w:=8986) p11113x3_4 p11113x4_5
private theorem p11113x5_6 : Sum (page 11113) 160 32 2984 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11113x6_7 : Sum (page 11113) 192 31 (-19027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11113x5_7 : Sum (page 11113) 160 63 (-16043) := join (a:=160) (n:=32) (m:=31) (z:=2984) (w:=(-19027)) p11113x5_6 p11113x6_7
private theorem p11113x3_7 : Sum (page 11113) 96 127 53443 := join (a:=96) (n:=64) (m:=63) (z:=69486) (w:=(-16043)) p11113x3_5 p11113x5_7
private theorem p11113x0_7 : Sum (page 11113) 0 223 (-15812) := join (a:=0) (n:=96) (m:=127) (z:=(-69255)) (w:=53443) p11113x0_3 p11113x3_7
private theorem r11113 : Mixed 11113 11114 := rect_one (certify (K:=394) (blocks:=223) (s:=(-1129)) (t:=(-15812)) (by decide +kernel) s11113x0_3 p11113x0_7 (by decide +kernel))
private theorem g11113 : Mixed 11114 11117 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s11117x0_1 : Sum (candidate 11117) 1 192 (-1285) := checked (by decide +kernel)
private theorem s11117x1_2 : Sum (candidate 11117) 193 192 1037 := checked (by decide +kernel)
private theorem s11117x2_3 : Sum (candidate 11117) 385 9 (-944) := checked (by decide +kernel)
private theorem s11117x1_3 : Sum (candidate 11117) 193 201 93 := join (a:=193) (n:=192) (m:=9) (z:=1037) (w:=(-944)) s11117x1_2 s11117x2_3
private theorem s11117x0_3 : Sum (candidate 11117) 1 393 (-1192) := join (a:=1) (n:=192) (m:=201) (z:=(-1285)) (w:=93) s11117x0_1 s11117x1_3
private theorem p11117x0_1 : Sum (page 11117) 0 32 82822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11117x1_2 : Sum (page 11117) 32 32 (-66747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11117x2_3 : Sum (page 11117) 64 32 (-85163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11117x1_3 : Sum (page 11117) 32 64 (-151910) := join (a:=32) (n:=32) (m:=32) (z:=(-66747)) (w:=(-85163)) p11117x1_2 p11117x2_3
private theorem p11117x0_3 : Sum (page 11117) 0 96 (-69088) := join (a:=0) (n:=32) (m:=64) (z:=82822) (w:=(-151910)) p11117x0_1 p11117x1_3
private theorem p11117x3_4 : Sum (page 11117) 96 32 60427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11117x4_5 : Sum (page 11117) 128 32 8966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11117x3_5 : Sum (page 11117) 96 64 69393 := join (a:=96) (n:=32) (m:=32) (z:=60427) (w:=8966) p11117x3_4 p11117x4_5
private theorem p11117x5_6 : Sum (page 11117) 160 32 2936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11117x6_7 : Sum (page 11117) 192 31 (-18947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11117x5_7 : Sum (page 11117) 160 63 (-16011) := join (a:=160) (n:=32) (m:=31) (z:=2936) (w:=(-18947)) p11117x5_6 p11117x6_7
private theorem p11117x3_7 : Sum (page 11117) 96 127 53382 := join (a:=96) (n:=64) (m:=63) (z:=69393) (w:=(-16011)) p11117x3_5 p11117x5_7
private theorem p11117x0_7 : Sum (page 11117) 0 223 (-15706) := join (a:=0) (n:=96) (m:=127) (z:=(-69088)) (w:=53382) p11117x0_3 p11117x3_7
private theorem r11117 : Mixed 11117 11118 := rect_one (certify (K:=393) (blocks:=223) (s:=(-1192)) (t:=(-15706)) (by decide +kernel) s11117x0_3 p11117x0_7 (by decide +kernel))
private theorem g11117 : Mixed 11118 11119 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s11119x0_1 : Sum (candidate 11119) 1 192 (-1435) := checked (by decide +kernel)
private theorem s11119x1_2 : Sum (candidate 11119) 193 192 1168 := checked (by decide +kernel)
private theorem s11119x2_3 : Sum (candidate 11119) 385 9 (-962) := checked (by decide +kernel)
private theorem s11119x1_3 : Sum (candidate 11119) 193 201 206 := join (a:=193) (n:=192) (m:=9) (z:=1168) (w:=(-962)) s11119x1_2 s11119x2_3
private theorem s11119x0_3 : Sum (candidate 11119) 1 393 (-1229) := join (a:=1) (n:=192) (m:=201) (z:=(-1435)) (w:=206) s11119x0_1 s11119x1_3
private theorem p11119x0_1 : Sum (page 11119) 0 32 82823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11119x1_2 : Sum (page 11119) 32 32 (-66781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11119x2_3 : Sum (page 11119) 64 32 (-85259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11119x1_3 : Sum (page 11119) 32 64 (-152040) := join (a:=32) (n:=32) (m:=32) (z:=(-66781)) (w:=(-85259)) p11119x1_2 p11119x2_3
private theorem p11119x0_3 : Sum (page 11119) 0 96 (-69217) := join (a:=0) (n:=32) (m:=64) (z:=82823) (w:=(-152040)) p11119x0_1 p11119x1_3
private theorem p11119x3_4 : Sum (page 11119) 96 32 60546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11119x4_5 : Sum (page 11119) 128 32 9013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11119x3_5 : Sum (page 11119) 96 64 69559 := join (a:=96) (n:=32) (m:=32) (z:=60546) (w:=9013) p11119x3_4 p11119x4_5
private theorem p11119x5_6 : Sum (page 11119) 160 32 2925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11119x6_7 : Sum (page 11119) 192 31 (-18936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11119x5_7 : Sum (page 11119) 160 63 (-16011) := join (a:=160) (n:=32) (m:=31) (z:=2925) (w:=(-18936)) p11119x5_6 p11119x6_7
private theorem p11119x3_7 : Sum (page 11119) 96 127 53548 := join (a:=96) (n:=64) (m:=63) (z:=69559) (w:=(-16011)) p11119x3_5 p11119x5_7
private theorem p11119x0_7 : Sum (page 11119) 0 223 (-15669) := join (a:=0) (n:=96) (m:=127) (z:=(-69217)) (w:=53548) p11119x0_3 p11119x3_7
private theorem r11119 : Mixed 11119 11120 := rect_one (certify (K:=393) (blocks:=223) (s:=(-1229)) (t:=(-15669)) (by decide +kernel) s11119x0_3 p11119x0_7 (by decide +kernel))
private theorem g11119 : Mixed 11120 11131 := from_sparse (skip_interval (n:=11) (w:=0x83e0801808b204188080610) (by decide +kernel))
private theorem s11131x0_1 : Sum (candidate 11131) 1 192 (-1173) := checked (by decide +kernel)
private theorem s11131x1_2 : Sum (candidate 11131) 193 192 1088 := checked (by decide +kernel)
private theorem s11131x2_3 : Sum (candidate 11131) 385 9 (-961) := checked (by decide +kernel)
private theorem s11131x1_3 : Sum (candidate 11131) 193 201 127 := join (a:=193) (n:=192) (m:=9) (z:=1088) (w:=(-961)) s11131x1_2 s11131x2_3
private theorem s11131x0_3 : Sum (candidate 11131) 1 393 (-1046) := join (a:=1) (n:=192) (m:=201) (z:=(-1173)) (w:=127) s11131x0_1 s11131x1_3
private theorem p11131x0_1 : Sum (page 11131) 0 32 82726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11131x1_2 : Sum (page 11131) 32 32 (-66688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11131x2_3 : Sum (page 11131) 64 32 (-85125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11131x1_3 : Sum (page 11131) 32 64 (-151813) := join (a:=32) (n:=32) (m:=32) (z:=(-66688)) (w:=(-85125)) p11131x1_2 p11131x2_3
private theorem p11131x0_3 : Sum (page 11131) 0 96 (-69087) := join (a:=0) (n:=32) (m:=64) (z:=82726) (w:=(-151813)) p11131x0_1 p11131x1_3
private theorem p11131x3_4 : Sum (page 11131) 96 32 60425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11131x4_5 : Sum (page 11131) 128 32 8934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11131x3_5 : Sum (page 11131) 96 64 69359 := join (a:=96) (n:=32) (m:=32) (z:=60425) (w:=8934) p11131x3_4 p11131x4_5
private theorem p11131x5_6 : Sum (page 11131) 160 32 2869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11131x6_7 : Sum (page 11131) 192 31 (-18993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11131x5_7 : Sum (page 11131) 160 63 (-16124) := join (a:=160) (n:=32) (m:=31) (z:=2869) (w:=(-18993)) p11131x5_6 p11131x6_7
private theorem p11131x3_7 : Sum (page 11131) 96 127 53235 := join (a:=96) (n:=64) (m:=63) (z:=69359) (w:=(-16124)) p11131x3_5 p11131x5_7
private theorem p11131x0_7 : Sum (page 11131) 0 223 (-15852) := join (a:=0) (n:=96) (m:=127) (z:=(-69087)) (w:=53235) p11131x0_3 p11131x3_7
private theorem r11131 : Mixed 11131 11132 := rect_one (certify (K:=393) (blocks:=223) (s:=(-1046)) (t:=(-15852)) (by decide +kernel) s11131x0_3 p11131x0_7 (by decide +kernel))
private theorem g11131 : Mixed 11132 11149 := from_sparse (skip_interval (n:=17) (w:=0x4238080608058081a04018080e57028081204) (by decide +kernel))
private theorem s11149x0_1 : Sum (candidate 11149) 1 192 (-1103) := checked (by decide +kernel)
private theorem s11149x1_2 : Sum (candidate 11149) 193 192 783 := checked (by decide +kernel)
private theorem s11149x2_3 : Sum (candidate 11149) 385 10 (-1001) := checked (by decide +kernel)
private theorem s11149x1_3 : Sum (candidate 11149) 193 202 (-218) := join (a:=193) (n:=192) (m:=10) (z:=783) (w:=(-1001)) s11149x1_2 s11149x2_3
private theorem s11149x0_3 : Sum (candidate 11149) 1 394 (-1321) := join (a:=1) (n:=192) (m:=202) (z:=(-1103)) (w:=(-218)) s11149x0_1 s11149x1_3
private theorem p11149x0_1 : Sum (page 11149) 0 32 82604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11149x1_2 : Sum (page 11149) 32 32 (-66600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11149x2_3 : Sum (page 11149) 64 32 (-84989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11149x1_3 : Sum (page 11149) 32 64 (-151589) := join (a:=32) (n:=32) (m:=32) (z:=(-66600)) (w:=(-84989)) p11149x1_2 p11149x2_3
private theorem p11149x0_3 : Sum (page 11149) 0 96 (-68985) := join (a:=0) (n:=32) (m:=64) (z:=82604) (w:=(-151589)) p11149x0_1 p11149x1_3
private theorem p11149x3_4 : Sum (page 11149) 96 32 60350 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11149x4_5 : Sum (page 11149) 128 32 8953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11149x3_5 : Sum (page 11149) 96 64 69303 := join (a:=96) (n:=32) (m:=32) (z:=60350) (w:=8953) p11149x3_4 p11149x4_5
private theorem p11149x5_6 : Sum (page 11149) 160 32 2885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11149x6_7 : Sum (page 11149) 192 30 (-25127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11149x5_7 : Sum (page 11149) 160 62 (-22242) := join (a:=160) (n:=32) (m:=30) (z:=2885) (w:=(-25127)) p11149x5_6 p11149x6_7
private theorem p11149x3_7 : Sum (page 11149) 96 126 47061 := join (a:=96) (n:=64) (m:=62) (z:=69303) (w:=(-22242)) p11149x3_5 p11149x5_7
private theorem p11149x0_7 : Sum (page 11149) 0 222 (-21924) := join (a:=0) (n:=96) (m:=126) (z:=(-68985)) (w:=47061) p11149x0_3 p11149x3_7
private theorem r11149 : Mixed 11149 11150 := rect_one (certify (K:=394) (blocks:=222) (s:=(-1321)) (t:=(-21924)) (by decide +kernel) s11149x0_3 p11149x0_7 (by decide +kernel))
private theorem g11149 : Mixed 11150 11159 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02098403602) (by decide +kernel))
private theorem s11159x0_1 : Sum (candidate 11159) 1 192 (-1307) := checked (by decide +kernel)
private theorem s11159x1_2 : Sum (candidate 11159) 193 192 986 := checked (by decide +kernel)
private theorem s11159x2_3 : Sum (candidate 11159) 385 10 (-1006) := checked (by decide +kernel)
private theorem s11159x1_3 : Sum (candidate 11159) 193 202 (-20) := join (a:=193) (n:=192) (m:=10) (z:=986) (w:=(-1006)) s11159x1_2 s11159x2_3
private theorem s11159x0_3 : Sum (candidate 11159) 1 394 (-1327) := join (a:=1) (n:=192) (m:=202) (z:=(-1307)) (w:=(-20)) s11159x0_1 s11159x1_3
private theorem p11159x0_1 : Sum (page 11159) 0 32 82570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11159x1_2 : Sum (page 11159) 32 32 (-66500) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11159x2_3 : Sum (page 11159) 64 32 (-84942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11159x1_3 : Sum (page 11159) 32 64 (-151442) := join (a:=32) (n:=32) (m:=32) (z:=(-66500)) (w:=(-84942)) p11159x1_2 p11159x2_3
private theorem p11159x0_3 : Sum (page 11159) 0 96 (-68872) := join (a:=0) (n:=32) (m:=64) (z:=82570) (w:=(-151442)) p11159x0_1 p11159x1_3
private theorem p11159x3_4 : Sum (page 11159) 96 32 60327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11159x4_5 : Sum (page 11159) 128 32 8929 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11159x3_5 : Sum (page 11159) 96 64 69256 := join (a:=96) (n:=32) (m:=32) (z:=60327) (w:=8929) p11159x3_4 p11159x4_5
private theorem p11159x5_6 : Sum (page 11159) 160 32 2968 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11159x6_7 : Sum (page 11159) 192 30 (-25270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11159x5_7 : Sum (page 11159) 160 62 (-22302) := join (a:=160) (n:=32) (m:=30) (z:=2968) (w:=(-25270)) p11159x5_6 p11159x6_7
private theorem p11159x3_7 : Sum (page 11159) 96 126 46954 := join (a:=96) (n:=64) (m:=62) (z:=69256) (w:=(-22302)) p11159x3_5 p11159x5_7
private theorem p11159x0_7 : Sum (page 11159) 0 222 (-21918) := join (a:=0) (n:=96) (m:=126) (z:=(-68872)) (w:=46954) p11159x0_3 p11159x3_7
private theorem r11159 : Mixed 11159 11160 := rect_one (certify (K:=394) (blocks:=222) (s:=(-1327)) (t:=(-21918)) (by decide +kernel) s11159x0_3 p11159x0_7 (by decide +kernel))
private theorem g11159 : Mixed 11160 11161 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s11161x0_1 : Sum (candidate 11161) 1 192 (-1191) := checked (by decide +kernel)
private theorem s11161x1_2 : Sum (candidate 11161) 193 192 977 := checked (by decide +kernel)
private theorem s11161x2_3 : Sum (candidate 11161) 385 10 (-989) := checked (by decide +kernel)
private theorem s11161x1_3 : Sum (candidate 11161) 193 202 (-12) := join (a:=193) (n:=192) (m:=10) (z:=977) (w:=(-989)) s11161x1_2 s11161x2_3
private theorem s11161x0_3 : Sum (candidate 11161) 1 394 (-1203) := join (a:=1) (n:=192) (m:=202) (z:=(-1191)) (w:=(-12)) s11161x0_1 s11161x1_3
private theorem p11161x0_1 : Sum (page 11161) 0 32 82470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11161x1_2 : Sum (page 11161) 32 32 (-66456) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11161x2_3 : Sum (page 11161) 64 32 (-84989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11161x1_3 : Sum (page 11161) 32 64 (-151445) := join (a:=32) (n:=32) (m:=32) (z:=(-66456)) (w:=(-84989)) p11161x1_2 p11161x2_3
private theorem p11161x0_3 : Sum (page 11161) 0 96 (-68975) := join (a:=0) (n:=32) (m:=64) (z:=82470) (w:=(-151445)) p11161x0_1 p11161x1_3
private theorem p11161x3_4 : Sum (page 11161) 96 32 60292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11161x4_5 : Sum (page 11161) 128 32 8949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11161x3_5 : Sum (page 11161) 96 64 69241 := join (a:=96) (n:=32) (m:=32) (z:=60292) (w:=8949) p11161x3_4 p11161x4_5
private theorem p11161x5_6 : Sum (page 11161) 160 32 2926 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11161x6_7 : Sum (page 11161) 192 30 (-25234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11161x5_7 : Sum (page 11161) 160 62 (-22308) := join (a:=160) (n:=32) (m:=30) (z:=2926) (w:=(-25234)) p11161x5_6 p11161x6_7
private theorem p11161x3_7 : Sum (page 11161) 96 126 46933 := join (a:=96) (n:=64) (m:=62) (z:=69241) (w:=(-22308)) p11161x3_5 p11161x5_7
private theorem p11161x0_7 : Sum (page 11161) 0 222 (-22042) := join (a:=0) (n:=96) (m:=126) (z:=(-68975)) (w:=46933) p11161x0_3 p11161x3_7
private theorem r11161 : Mixed 11161 11162 := rect_one (certify (K:=394) (blocks:=222) (s:=(-1203)) (t:=(-22042)) (by decide +kernel) s11161x0_3 p11161x0_7 (by decide +kernel))
private theorem g11161 : Mixed 11162 11171 := from_sparse (skip_interval (n:=9) (w:=0x2048801a02028100602) (by decide +kernel))
private theorem s11171x0_1 : Sum (candidate 11171) 1 192 (-1067) := checked (by decide +kernel)
private theorem s11171x1_2 : Sum (candidate 11171) 193 192 775 := checked (by decide +kernel)
private theorem s11171x2_3 : Sum (candidate 11171) 385 9 (-922) := checked (by decide +kernel)
private theorem s11171x1_3 : Sum (candidate 11171) 193 201 (-147) := join (a:=193) (n:=192) (m:=9) (z:=775) (w:=(-922)) s11171x1_2 s11171x2_3
private theorem s11171x0_3 : Sum (candidate 11171) 1 393 (-1214) := join (a:=1) (n:=192) (m:=201) (z:=(-1067)) (w:=(-147)) s11171x0_1 s11171x1_3
private theorem p11171x0_1 : Sum (page 11171) 0 32 82416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11171x1_2 : Sum (page 11171) 32 32 (-66444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11171x2_3 : Sum (page 11171) 64 32 (-84941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11171x1_3 : Sum (page 11171) 32 64 (-151385) := join (a:=32) (n:=32) (m:=32) (z:=(-66444)) (w:=(-84941)) p11171x1_2 p11171x2_3
private theorem p11171x0_3 : Sum (page 11171) 0 96 (-68969) := join (a:=0) (n:=32) (m:=64) (z:=82416) (w:=(-151385)) p11171x0_1 p11171x1_3
private theorem p11171x3_4 : Sum (page 11171) 96 32 60229 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11171x4_5 : Sum (page 11171) 128 32 8977 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11171x3_5 : Sum (page 11171) 96 64 69206 := join (a:=96) (n:=32) (m:=32) (z:=60229) (w:=8977) p11171x3_4 p11171x4_5
private theorem p11171x5_6 : Sum (page 11171) 160 32 2892 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11171x6_7 : Sum (page 11171) 192 30 (-25101) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11171x5_7 : Sum (page 11171) 160 62 (-22209) := join (a:=160) (n:=32) (m:=30) (z:=2892) (w:=(-25101)) p11171x5_6 p11171x6_7
private theorem p11171x3_7 : Sum (page 11171) 96 126 46997 := join (a:=96) (n:=64) (m:=62) (z:=69206) (w:=(-22209)) p11171x3_5 p11171x5_7
private theorem p11171x0_7 : Sum (page 11171) 0 222 (-21972) := join (a:=0) (n:=96) (m:=126) (z:=(-68969)) (w:=46997) p11171x0_3 p11171x3_7
private theorem r11171 : Mixed 11171 11172 := rect_one (certify (K:=393) (blocks:=222) (s:=(-1214)) (t:=(-21972)) (by decide +kernel) s11171x0_3 p11171x0_7 (by decide +kernel))
private theorem g11171 : Mixed 11172 11173 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s11173x0_1 : Sum (candidate 11173) 1 192 (-1197) := checked (by decide +kernel)
private theorem s11173x1_2 : Sum (candidate 11173) 193 192 758 := checked (by decide +kernel)
private theorem s11173x2_3 : Sum (candidate 11173) 385 9 (-909) := checked (by decide +kernel)
private theorem s11173x1_3 : Sum (candidate 11173) 193 201 (-151) := join (a:=193) (n:=192) (m:=9) (z:=758) (w:=(-909)) s11173x1_2 s11173x2_3
private theorem s11173x0_3 : Sum (candidate 11173) 1 393 (-1348) := join (a:=1) (n:=192) (m:=201) (z:=(-1197)) (w:=(-151)) s11173x0_1 s11173x1_3
private theorem p11173x0_1 : Sum (page 11173) 0 32 82455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11173x1_2 : Sum (page 11173) 32 32 (-66404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11173x2_3 : Sum (page 11173) 64 32 (-84898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11173x1_3 : Sum (page 11173) 32 64 (-151302) := join (a:=32) (n:=32) (m:=32) (z:=(-66404)) (w:=(-84898)) p11173x1_2 p11173x2_3
private theorem p11173x0_3 : Sum (page 11173) 0 96 (-68847) := join (a:=0) (n:=32) (m:=64) (z:=82455) (w:=(-151302)) p11173x0_1 p11173x1_3
private theorem p11173x3_4 : Sum (page 11173) 96 32 60237 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11173x4_5 : Sum (page 11173) 128 32 8979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11173x3_5 : Sum (page 11173) 96 64 69216 := join (a:=96) (n:=32) (m:=32) (z:=60237) (w:=8979) p11173x3_4 p11173x4_5
private theorem p11173x5_6 : Sum (page 11173) 160 32 2842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11173x6_7 : Sum (page 11173) 192 30 (-25049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11173x5_7 : Sum (page 11173) 160 62 (-22207) := join (a:=160) (n:=32) (m:=30) (z:=2842) (w:=(-25049)) p11173x5_6 p11173x6_7
private theorem p11173x3_7 : Sum (page 11173) 96 126 47009 := join (a:=96) (n:=64) (m:=62) (z:=69216) (w:=(-22207)) p11173x3_5 p11173x5_7
private theorem p11173x0_7 : Sum (page 11173) 0 222 (-21838) := join (a:=0) (n:=96) (m:=126) (z:=(-68847)) (w:=47009) p11173x0_3 p11173x3_7
private theorem r11173 : Mixed 11173 11174 := rect_one (certify (K:=393) (blocks:=222) (s:=(-1348)) (t:=(-21838)) (by decide +kernel) s11173x0_3 p11173x0_7 (by decide +kernel))
private theorem g11173 : Mixed 11174 11177 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s11177x0_1 : Sum (candidate 11177) 1 192 (-1058) := checked (by decide +kernel)
private theorem s11177x1_2 : Sum (candidate 11177) 193 192 704 := checked (by decide +kernel)
private theorem s11177x2_3 : Sum (candidate 11177) 385 9 (-902) := checked (by decide +kernel)
private theorem s11177x1_3 : Sum (candidate 11177) 193 201 (-198) := join (a:=193) (n:=192) (m:=9) (z:=704) (w:=(-902)) s11177x1_2 s11177x2_3
private theorem s11177x0_3 : Sum (candidate 11177) 1 393 (-1256) := join (a:=1) (n:=192) (m:=201) (z:=(-1058)) (w:=(-198)) s11177x0_1 s11177x1_3
private theorem p11177x0_1 : Sum (page 11177) 0 32 82442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11177x1_2 : Sum (page 11177) 32 32 (-66424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11177x2_3 : Sum (page 11177) 64 32 (-84783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11177x1_3 : Sum (page 11177) 32 64 (-151207) := join (a:=32) (n:=32) (m:=32) (z:=(-66424)) (w:=(-84783)) p11177x1_2 p11177x2_3
private theorem p11177x0_3 : Sum (page 11177) 0 96 (-68765) := join (a:=0) (n:=32) (m:=64) (z:=82442) (w:=(-151207)) p11177x0_1 p11177x1_3
private theorem p11177x3_4 : Sum (page 11177) 96 32 60142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11177x4_5 : Sum (page 11177) 128 32 8912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11177x3_5 : Sum (page 11177) 96 64 69054 := join (a:=96) (n:=32) (m:=32) (z:=60142) (w:=8912) p11177x3_4 p11177x4_5
private theorem p11177x5_6 : Sum (page 11177) 160 32 2872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11177x6_7 : Sum (page 11177) 192 30 (-25091) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11177x5_7 : Sum (page 11177) 160 62 (-22219) := join (a:=160) (n:=32) (m:=30) (z:=2872) (w:=(-25091)) p11177x5_6 p11177x6_7
private theorem p11177x3_7 : Sum (page 11177) 96 126 46835 := join (a:=96) (n:=64) (m:=62) (z:=69054) (w:=(-22219)) p11177x3_5 p11177x5_7
private theorem p11177x0_7 : Sum (page 11177) 0 222 (-21930) := join (a:=0) (n:=96) (m:=126) (z:=(-68765)) (w:=46835) p11177x0_3 p11177x3_7
private theorem r11177 : Mixed 11177 11178 := rect_one (certify (K:=393) (blocks:=222) (s:=(-1256)) (t:=(-21930)) (by decide +kernel) s11177x0_3 p11177x0_7 (by decide +kernel))
private theorem g11177 : Mixed 11178 11197 := from_sparse (skip_interval (n:=19) (w:=0x100a02018203e02218101202028406a02018100e02) (by decide +kernel))
private theorem s11197x0_1 : Sum (candidate 11197) 1 192 (-995) := checked (by decide +kernel)
private theorem s11197x1_2 : Sum (candidate 11197) 193 192 604 := checked (by decide +kernel)
private theorem s11197x2_3 : Sum (candidate 11197) 385 8 (-813) := checked (by decide +kernel)
private theorem s11197x1_3 : Sum (candidate 11197) 193 200 (-209) := join (a:=193) (n:=192) (m:=8) (z:=604) (w:=(-813)) s11197x1_2 s11197x2_3
private theorem s11197x0_3 : Sum (candidate 11197) 1 392 (-1204) := join (a:=1) (n:=192) (m:=200) (z:=(-995)) (w:=(-209)) s11197x0_1 s11197x1_3
private theorem p11197x0_1 : Sum (page 11197) 0 32 82261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11197x1_2 : Sum (page 11197) 32 32 (-66215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11197x2_3 : Sum (page 11197) 64 32 (-84798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11197x1_3 : Sum (page 11197) 32 64 (-151013) := join (a:=32) (n:=32) (m:=32) (z:=(-66215)) (w:=(-84798)) p11197x1_2 p11197x2_3
private theorem p11197x0_3 : Sum (page 11197) 0 96 (-68752) := join (a:=0) (n:=32) (m:=64) (z:=82261) (w:=(-151013)) p11197x0_1 p11197x1_3
private theorem p11197x3_4 : Sum (page 11197) 96 32 60026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11197x4_5 : Sum (page 11197) 128 32 8908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11197x3_5 : Sum (page 11197) 96 64 68934 := join (a:=96) (n:=32) (m:=32) (z:=60026) (w:=8908) p11197x3_4 p11197x4_5
private theorem p11197x5_6 : Sum (page 11197) 160 32 2903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11197x6_7 : Sum (page 11197) 192 30 (-25008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11197x5_7 : Sum (page 11197) 160 62 (-22105) := join (a:=160) (n:=32) (m:=30) (z:=2903) (w:=(-25008)) p11197x5_6 p11197x6_7
private theorem p11197x3_7 : Sum (page 11197) 96 126 46829 := join (a:=96) (n:=64) (m:=62) (z:=68934) (w:=(-22105)) p11197x3_5 p11197x5_7
private theorem p11197x0_7 : Sum (page 11197) 0 222 (-21923) := join (a:=0) (n:=96) (m:=126) (z:=(-68752)) (w:=46829) p11197x0_3 p11197x3_7
private theorem r11197 : Mixed 11197 11198 := rect_one (certify (K:=392) (blocks:=222) (s:=(-1204)) (t:=(-21923)) (by decide +kernel) s11197x0_3 p11197x0_7 (by decide +kernel))
private theorem g11197 : Mixed 11198 11213 := from_sparse (skip_interval (n:=15) (w:=0x100602058200e020d81022020b9000602) (by decide +kernel))
private theorem s11213x0_1 : Sum (candidate 11213) 1 192 (-886) := checked (by decide +kernel)
private theorem s11213x1_2 : Sum (candidate 11213) 193 192 498 := checked (by decide +kernel)
private theorem s11213x2_3 : Sum (candidate 11213) 385 8 (-810) := checked (by decide +kernel)
private theorem s11213x1_3 : Sum (candidate 11213) 193 200 (-312) := join (a:=193) (n:=192) (m:=8) (z:=498) (w:=(-810)) s11213x1_2 s11213x2_3
private theorem s11213x0_3 : Sum (candidate 11213) 1 392 (-1198) := join (a:=1) (n:=192) (m:=200) (z:=(-886)) (w:=(-312)) s11213x0_1 s11213x1_3
private theorem p11213x0_1 : Sum (page 11213) 0 32 82112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11213x1_2 : Sum (page 11213) 32 32 (-66223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11213x2_3 : Sum (page 11213) 64 32 (-84538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11213x1_3 : Sum (page 11213) 32 64 (-150761) := join (a:=32) (n:=32) (m:=32) (z:=(-66223)) (w:=(-84538)) p11213x1_2 p11213x2_3
private theorem p11213x0_3 : Sum (page 11213) 0 96 (-68649) := join (a:=0) (n:=32) (m:=64) (z:=82112) (w:=(-150761)) p11213x0_1 p11213x1_3
private theorem p11213x3_4 : Sum (page 11213) 96 32 60007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11213x4_5 : Sum (page 11213) 128 32 8906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11213x3_5 : Sum (page 11213) 96 64 68913 := join (a:=96) (n:=32) (m:=32) (z:=60007) (w:=8906) p11213x3_4 p11213x4_5
private theorem p11213x5_6 : Sum (page 11213) 160 32 2887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11213x6_7 : Sum (page 11213) 192 30 (-25080) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11213x5_7 : Sum (page 11213) 160 62 (-22193) := join (a:=160) (n:=32) (m:=30) (z:=2887) (w:=(-25080)) p11213x5_6 p11213x6_7
private theorem p11213x3_7 : Sum (page 11213) 96 126 46720 := join (a:=96) (n:=64) (m:=62) (z:=68913) (w:=(-22193)) p11213x3_5 p11213x5_7
private theorem p11213x0_7 : Sum (page 11213) 0 222 (-21929) := join (a:=0) (n:=96) (m:=126) (z:=(-68649)) (w:=46720) p11213x0_3 p11213x3_7
private theorem r11213 : Mixed 11213 11214 := rect_one (certify (K:=392) (blocks:=222) (s:=(-1198)) (t:=(-21929)) (by decide +kernel) s11213x0_3 p11213x0_7 (by decide +kernel))
private theorem g11213 : Mixed 11214 11239 := from_sparse (skip_interval (n:=25) (w:=0x208810060217880160201810ce020c8201202188101a02018400a02) (by decide +kernel))
private theorem s11239x0_1 : Sum (candidate 11239) 1 192 (-894) := checked (by decide +kernel)
private theorem s11239x1_2 : Sum (candidate 11239) 193 192 425 := checked (by decide +kernel)
private theorem s11239x2_3 : Sum (candidate 11239) 385 7 (-663) := checked (by decide +kernel)
private theorem s11239x1_3 : Sum (candidate 11239) 193 199 (-238) := join (a:=193) (n:=192) (m:=7) (z:=425) (w:=(-663)) s11239x1_2 s11239x2_3
private theorem s11239x0_3 : Sum (candidate 11239) 1 391 (-1132) := join (a:=1) (n:=192) (m:=199) (z:=(-894)) (w:=(-238)) s11239x0_1 s11239x1_3
private theorem p11239x0_1 : Sum (page 11239) 0 32 82022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11239x1_2 : Sum (page 11239) 32 32 (-66108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11239x2_3 : Sum (page 11239) 64 32 (-84401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11239x1_3 : Sum (page 11239) 32 64 (-150509) := join (a:=32) (n:=32) (m:=32) (z:=(-66108)) (w:=(-84401)) p11239x1_2 p11239x2_3
private theorem p11239x0_3 : Sum (page 11239) 0 96 (-68487) := join (a:=0) (n:=32) (m:=64) (z:=82022) (w:=(-150509)) p11239x0_1 p11239x1_3
private theorem p11239x3_4 : Sum (page 11239) 96 32 59821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11239x4_5 : Sum (page 11239) 128 32 8855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11239x3_5 : Sum (page 11239) 96 64 68676 := join (a:=96) (n:=32) (m:=32) (z:=59821) (w:=8855) p11239x3_4 p11239x4_5
private theorem p11239x5_6 : Sum (page 11239) 160 32 2895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11239x6_7 : Sum (page 11239) 192 30 (-25020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11239x5_7 : Sum (page 11239) 160 62 (-22125) := join (a:=160) (n:=32) (m:=30) (z:=2895) (w:=(-25020)) p11239x5_6 p11239x6_7
private theorem p11239x3_7 : Sum (page 11239) 96 126 46551 := join (a:=96) (n:=64) (m:=62) (z:=68676) (w:=(-22125)) p11239x3_5 p11239x5_7
private theorem p11239x0_7 : Sum (page 11239) 0 222 (-21936) := join (a:=0) (n:=96) (m:=126) (z:=(-68487)) (w:=46551) p11239x0_3 p11239x3_7
private theorem r11239 : Mixed 11239 11240 := rect_one (certify (K:=391) (blocks:=222) (s:=(-1132)) (t:=(-21936)) (by decide +kernel) s11239x0_3 p11239x0_7 (by decide +kernel))
private theorem g11239 : Mixed 11240 11243 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s11243x0_1 : Sum (candidate 11243) 1 192 (-757) := checked (by decide +kernel)
private theorem s11243x1_2 : Sum (candidate 11243) 193 192 177 := checked (by decide +kernel)
private theorem s11243x2_3 : Sum (candidate 11243) 385 7 (-683) := checked (by decide +kernel)
private theorem s11243x1_3 : Sum (candidate 11243) 193 199 (-506) := join (a:=193) (n:=192) (m:=7) (z:=177) (w:=(-683)) s11243x1_2 s11243x2_3
private theorem s11243x0_3 : Sum (candidate 11243) 1 391 (-1263) := join (a:=1) (n:=192) (m:=199) (z:=(-757)) (w:=(-506)) s11243x0_1 s11243x1_3
private theorem p11243x0_1 : Sum (page 11243) 0 32 81913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11243x1_2 : Sum (page 11243) 32 32 (-65995) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11243x2_3 : Sum (page 11243) 64 32 (-84301) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11243x1_3 : Sum (page 11243) 32 64 (-150296) := join (a:=32) (n:=32) (m:=32) (z:=(-65995)) (w:=(-84301)) p11243x1_2 p11243x2_3
private theorem p11243x0_3 : Sum (page 11243) 0 96 (-68383) := join (a:=0) (n:=32) (m:=64) (z:=81913) (w:=(-150296)) p11243x0_1 p11243x1_3
private theorem p11243x3_4 : Sum (page 11243) 96 32 59852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11243x4_5 : Sum (page 11243) 128 32 8893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11243x3_5 : Sum (page 11243) 96 64 68745 := join (a:=96) (n:=32) (m:=32) (z:=59852) (w:=8893) p11243x3_4 p11243x4_5
private theorem p11243x5_6 : Sum (page 11243) 160 32 2838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11243x6_7 : Sum (page 11243) 192 30 (-25005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11243x5_7 : Sum (page 11243) 160 62 (-22167) := join (a:=160) (n:=32) (m:=30) (z:=2838) (w:=(-25005)) p11243x5_6 p11243x6_7
private theorem p11243x3_7 : Sum (page 11243) 96 126 46578 := join (a:=96) (n:=64) (m:=62) (z:=68745) (w:=(-22167)) p11243x3_5 p11243x5_7
private theorem p11243x0_7 : Sum (page 11243) 0 222 (-21805) := join (a:=0) (n:=96) (m:=126) (z:=(-68383)) (w:=46578) p11243x0_3 p11243x3_7
private theorem r11243 : Mixed 11243 11244 := rect_one (certify (K:=391) (blocks:=222) (s:=(-1263)) (t:=(-21805)) (by decide +kernel) s11243x0_3 p11243x0_7 (by decide +kernel))
private theorem g11243 : Mixed 11244 11251 := from_sparse (skip_interval (n:=7) (w:=0x80e10018080a04) (by decide +kernel))
private theorem s11251x0_1 : Sum (candidate 11251) 1 192 (-742) := checked (by decide +kernel)
private theorem s11251x1_2 : Sum (candidate 11251) 193 192 142 := checked (by decide +kernel)
private theorem s11251x2_3 : Sum (candidate 11251) 385 8 (-694) := checked (by decide +kernel)
private theorem s11251x1_3 : Sum (candidate 11251) 193 200 (-552) := join (a:=193) (n:=192) (m:=8) (z:=142) (w:=(-694)) s11251x1_2 s11251x2_3
private theorem s11251x0_3 : Sum (candidate 11251) 1 392 (-1294) := join (a:=1) (n:=192) (m:=200) (z:=(-742)) (w:=(-552)) s11251x0_1 s11251x1_3
private theorem p11251x0_1 : Sum (page 11251) 0 32 81866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11251x1_2 : Sum (page 11251) 32 32 (-65966) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11251x2_3 : Sum (page 11251) 64 32 (-84319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11251x1_3 : Sum (page 11251) 32 64 (-150285) := join (a:=32) (n:=32) (m:=32) (z:=(-65966)) (w:=(-84319)) p11251x1_2 p11251x2_3
private theorem p11251x0_3 : Sum (page 11251) 0 96 (-68419) := join (a:=0) (n:=32) (m:=64) (z:=81866) (w:=(-150285)) p11251x0_1 p11251x1_3
private theorem p11251x3_4 : Sum (page 11251) 96 32 59748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11251x4_5 : Sum (page 11251) 128 32 8854 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11251x3_5 : Sum (page 11251) 96 64 68602 := join (a:=96) (n:=32) (m:=32) (z:=59748) (w:=8854) p11251x3_4 p11251x4_5
private theorem p11251x5_6 : Sum (page 11251) 160 32 2874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11251x6_7 : Sum (page 11251) 192 29 (-28026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11251x5_7 : Sum (page 11251) 160 61 (-25152) := join (a:=160) (n:=32) (m:=29) (z:=2874) (w:=(-28026)) p11251x5_6 p11251x6_7
private theorem p11251x3_7 : Sum (page 11251) 96 125 43450 := join (a:=96) (n:=64) (m:=61) (z:=68602) (w:=(-25152)) p11251x3_5 p11251x5_7
private theorem p11251x0_7 : Sum (page 11251) 0 221 (-24969) := join (a:=0) (n:=96) (m:=125) (z:=(-68419)) (w:=43450) p11251x0_3 p11251x3_7
private theorem r11251 : Mixed 11251 11252 := rect_one (certify (K:=392) (blocks:=221) (s:=(-1294)) (t:=(-24969)) (by decide +kernel) s11251x0_3 p11251x0_7 (by decide +kernel))
private theorem g11251 : Mixed 11252 11257 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s11257x0_1 : Sum (candidate 11257) 1 192 (-807) := checked (by decide +kernel)
private theorem s11257x1_2 : Sum (candidate 11257) 193 192 7 := checked (by decide +kernel)
private theorem s11257x2_3 : Sum (candidate 11257) 385 8 (-670) := checked (by decide +kernel)
private theorem s11257x1_3 : Sum (candidate 11257) 193 200 (-663) := join (a:=193) (n:=192) (m:=8) (z:=7) (w:=(-670)) s11257x1_2 s11257x2_3
private theorem s11257x0_3 : Sum (candidate 11257) 1 392 (-1470) := join (a:=1) (n:=192) (m:=200) (z:=(-807)) (w:=(-663)) s11257x0_1 s11257x1_3
private theorem p11257x0_1 : Sum (page 11257) 0 32 81818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11257x1_2 : Sum (page 11257) 32 32 (-65902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11257x2_3 : Sum (page 11257) 64 32 (-84166) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11257x1_3 : Sum (page 11257) 32 64 (-150068) := join (a:=32) (n:=32) (m:=32) (z:=(-65902)) (w:=(-84166)) p11257x1_2 p11257x2_3
private theorem p11257x0_3 : Sum (page 11257) 0 96 (-68250) := join (a:=0) (n:=32) (m:=64) (z:=81818) (w:=(-150068)) p11257x0_1 p11257x1_3
private theorem p11257x3_4 : Sum (page 11257) 96 32 59758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11257x4_5 : Sum (page 11257) 128 32 8887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11257x3_5 : Sum (page 11257) 96 64 68645 := join (a:=96) (n:=32) (m:=32) (z:=59758) (w:=8887) p11257x3_4 p11257x4_5
private theorem p11257x5_6 : Sum (page 11257) 160 32 2901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11257x6_7 : Sum (page 11257) 192 29 (-28089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11257x5_7 : Sum (page 11257) 160 61 (-25188) := join (a:=160) (n:=32) (m:=29) (z:=2901) (w:=(-28089)) p11257x5_6 p11257x6_7
private theorem p11257x3_7 : Sum (page 11257) 96 125 43457 := join (a:=96) (n:=64) (m:=61) (z:=68645) (w:=(-25188)) p11257x3_5 p11257x5_7
private theorem p11257x0_7 : Sum (page 11257) 0 221 (-24793) := join (a:=0) (n:=96) (m:=125) (z:=(-68250)) (w:=43457) p11257x0_3 p11257x3_7
private theorem r11257 : Mixed 11257 11258 := rect_one (certify (K:=392) (blocks:=221) (s:=(-1470)) (t:=(-24793)) (by decide +kernel) s11257x0_3 p11257x0_7 (by decide +kernel))
private theorem g11257 : Mixed 11258 11261 := from_sparse (skip_interval (n:=3) (w:=0x10a202) (by decide +kernel))
private theorem s11261x0_1 : Sum (candidate 11261) 1 192 (-781) := checked (by decide +kernel)
private theorem s11261x1_2 : Sum (candidate 11261) 193 192 141 := checked (by decide +kernel)
private theorem s11261x2_3 : Sum (candidate 11261) 385 8 (-667) := checked (by decide +kernel)
private theorem s11261x1_3 : Sum (candidate 11261) 193 200 (-526) := join (a:=193) (n:=192) (m:=8) (z:=141) (w:=(-667)) s11261x1_2 s11261x2_3
private theorem s11261x0_3 : Sum (candidate 11261) 1 392 (-1307) := join (a:=1) (n:=192) (m:=200) (z:=(-781)) (w:=(-526)) s11261x0_1 s11261x1_3
private theorem p11261x0_1 : Sum (page 11261) 0 32 81814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11261x1_2 : Sum (page 11261) 32 32 (-65924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11261x2_3 : Sum (page 11261) 64 32 (-84218) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11261x1_3 : Sum (page 11261) 32 64 (-150142) := join (a:=32) (n:=32) (m:=32) (z:=(-65924)) (w:=(-84218)) p11261x1_2 p11261x2_3
private theorem p11261x0_3 : Sum (page 11261) 0 96 (-68328) := join (a:=0) (n:=32) (m:=64) (z:=81814) (w:=(-150142)) p11261x0_1 p11261x1_3
private theorem p11261x3_4 : Sum (page 11261) 96 32 59708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11261x4_5 : Sum (page 11261) 128 32 8903 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11261x3_5 : Sum (page 11261) 96 64 68611 := join (a:=96) (n:=32) (m:=32) (z:=59708) (w:=8903) p11261x3_4 p11261x4_5
private theorem p11261x5_6 : Sum (page 11261) 160 32 2881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11261x6_7 : Sum (page 11261) 192 29 (-28120) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11261x5_7 : Sum (page 11261) 160 61 (-25239) := join (a:=160) (n:=32) (m:=29) (z:=2881) (w:=(-28120)) p11261x5_6 p11261x6_7
private theorem p11261x3_7 : Sum (page 11261) 96 125 43372 := join (a:=96) (n:=64) (m:=61) (z:=68611) (w:=(-25239)) p11261x3_5 p11261x5_7
private theorem p11261x0_7 : Sum (page 11261) 0 221 (-24956) := join (a:=0) (n:=96) (m:=125) (z:=(-68328)) (w:=43372) p11261x0_3 p11261x3_7
private theorem r11261 : Mixed 11261 11262 := rect_one (certify (K:=392) (blocks:=221) (s:=(-1307)) (t:=(-24956)) (by decide +kernel) s11261x0_3 p11261x0_7 (by decide +kernel))
private theorem g11261 : Mixed 11262 11273 := from_sparse (skip_interval (n:=11) (w:=0x2006021d81026020182c0e02) (by decide +kernel))
private theorem s11273x0_1 : Sum (candidate 11273) 1 192 (-752) := checked (by decide +kernel)
private theorem s11273x1_2 : Sum (candidate 11273) 193 192 129 := checked (by decide +kernel)
private theorem s11273x2_3 : Sum (candidate 11273) 385 7 (-599) := checked (by decide +kernel)
private theorem s11273x1_3 : Sum (candidate 11273) 193 199 (-470) := join (a:=193) (n:=192) (m:=7) (z:=129) (w:=(-599)) s11273x1_2 s11273x2_3
private theorem s11273x0_3 : Sum (candidate 11273) 1 391 (-1222) := join (a:=1) (n:=192) (m:=199) (z:=(-752)) (w:=(-470)) s11273x0_1 s11273x1_3
private theorem p11273x0_1 : Sum (page 11273) 0 32 81721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11273x1_2 : Sum (page 11273) 32 32 (-65961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11273x2_3 : Sum (page 11273) 64 32 (-84156) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11273x1_3 : Sum (page 11273) 32 64 (-150117) := join (a:=32) (n:=32) (m:=32) (z:=(-65961)) (w:=(-84156)) p11273x1_2 p11273x2_3
private theorem p11273x0_3 : Sum (page 11273) 0 96 (-68396) := join (a:=0) (n:=32) (m:=64) (z:=81721) (w:=(-150117)) p11273x0_1 p11273x1_3
private theorem p11273x3_4 : Sum (page 11273) 96 32 59727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11273x4_5 : Sum (page 11273) 128 32 8818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11273x3_5 : Sum (page 11273) 96 64 68545 := join (a:=96) (n:=32) (m:=32) (z:=59727) (w:=8818) p11273x3_4 p11273x4_5
private theorem p11273x5_6 : Sum (page 11273) 160 32 2902 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11273x6_7 : Sum (page 11273) 192 29 (-28025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11273x5_7 : Sum (page 11273) 160 61 (-25123) := join (a:=160) (n:=32) (m:=29) (z:=2902) (w:=(-28025)) p11273x5_6 p11273x6_7
private theorem p11273x3_7 : Sum (page 11273) 96 125 43422 := join (a:=96) (n:=64) (m:=61) (z:=68545) (w:=(-25123)) p11273x3_5 p11273x5_7
private theorem p11273x0_7 : Sum (page 11273) 0 221 (-24974) := join (a:=0) (n:=96) (m:=125) (z:=(-68396)) (w:=43422) p11273x0_3 p11273x3_7
private theorem r11273 : Mixed 11273 11274 := rect_one (certify (K:=391) (blocks:=221) (s:=(-1222)) (t:=(-24974)) (by decide +kernel) s11273x0_3 p11273x0_7 (by decide +kernel))
private theorem g11273 : Mixed 11274 11279 := from_sparse (skip_interval (n:=5) (w:=0x2048103202) (by decide +kernel))
private theorem s11279x0_1 : Sum (candidate 11279) 1 192 (-754) := checked (by decide +kernel)
private theorem s11279x1_2 : Sum (candidate 11279) 193 192 (-201) := checked (by decide +kernel)
private theorem s11279x2_3 : Sum (candidate 11279) 385 7 (-547) := checked (by decide +kernel)
private theorem s11279x1_3 : Sum (candidate 11279) 193 199 (-748) := join (a:=193) (n:=192) (m:=7) (z:=(-201)) (w:=(-547)) s11279x1_2 s11279x2_3
private theorem s11279x0_3 : Sum (candidate 11279) 1 391 (-1502) := join (a:=1) (n:=192) (m:=199) (z:=(-754)) (w:=(-748)) s11279x0_1 s11279x1_3
private theorem p11279x0_1 : Sum (page 11279) 0 32 81676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11279x1_2 : Sum (page 11279) 32 32 (-65852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11279x2_3 : Sum (page 11279) 64 32 (-83958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11279x1_3 : Sum (page 11279) 32 64 (-149810) := join (a:=32) (n:=32) (m:=32) (z:=(-65852)) (w:=(-83958)) p11279x1_2 p11279x2_3
private theorem p11279x0_3 : Sum (page 11279) 0 96 (-68134) := join (a:=0) (n:=32) (m:=64) (z:=81676) (w:=(-149810)) p11279x0_1 p11279x1_3
private theorem p11279x3_4 : Sum (page 11279) 96 32 59634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11279x4_5 : Sum (page 11279) 128 32 8874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11279x3_5 : Sum (page 11279) 96 64 68508 := join (a:=96) (n:=32) (m:=32) (z:=59634) (w:=8874) p11279x3_4 p11279x4_5
private theorem p11279x5_6 : Sum (page 11279) 160 32 2910 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11279x6_7 : Sum (page 11279) 192 29 (-27978) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11279x5_7 : Sum (page 11279) 160 61 (-25068) := join (a:=160) (n:=32) (m:=29) (z:=2910) (w:=(-27978)) p11279x5_6 p11279x6_7
private theorem p11279x3_7 : Sum (page 11279) 96 125 43440 := join (a:=96) (n:=64) (m:=61) (z:=68508) (w:=(-25068)) p11279x3_5 p11279x5_7
private theorem p11279x0_7 : Sum (page 11279) 0 221 (-24694) := join (a:=0) (n:=96) (m:=125) (z:=(-68134)) (w:=43440) p11279x0_3 p11279x3_7
private theorem r11279 : Mixed 11279 11280 := rect_one (certify (K:=391) (blocks:=221) (s:=(-1502)) (t:=(-24694)) (by decide +kernel) s11279x0_3 p11279x0_7 (by decide +kernel))
private theorem g11279 : Mixed 11280 11287 := from_sparse (skip_interval (n:=7) (w:=0x80a04018083a10) (by decide +kernel))
private theorem s11287x0_1 : Sum (candidate 11287) 1 192 (-418) := checked (by decide +kernel)
private theorem s11287x1_2 : Sum (candidate 11287) 193 192 (-246) := checked (by decide +kernel)
private theorem s11287x2_3 : Sum (candidate 11287) 385 7 (-535) := checked (by decide +kernel)
private theorem s11287x1_3 : Sum (candidate 11287) 193 199 (-781) := join (a:=193) (n:=192) (m:=7) (z:=(-246)) (w:=(-535)) s11287x1_2 s11287x2_3
private theorem s11287x0_3 : Sum (candidate 11287) 1 391 (-1199) := join (a:=1) (n:=192) (m:=199) (z:=(-418)) (w:=(-781)) s11287x0_1 s11287x1_3
private theorem p11287x0_1 : Sum (page 11287) 0 32 81609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11287x1_2 : Sum (page 11287) 32 32 (-65810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11287x2_3 : Sum (page 11287) 64 32 (-84013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11287x1_3 : Sum (page 11287) 32 64 (-149823) := join (a:=32) (n:=32) (m:=32) (z:=(-65810)) (w:=(-84013)) p11287x1_2 p11287x2_3
private theorem p11287x0_3 : Sum (page 11287) 0 96 (-68214) := join (a:=0) (n:=32) (m:=64) (z:=81609) (w:=(-149823)) p11287x0_1 p11287x1_3
private theorem p11287x3_4 : Sum (page 11287) 96 32 59613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11287x4_5 : Sum (page 11287) 128 32 8801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11287x3_5 : Sum (page 11287) 96 64 68414 := join (a:=96) (n:=32) (m:=32) (z:=59613) (w:=8801) p11287x3_4 p11287x4_5
private theorem p11287x5_6 : Sum (page 11287) 160 32 2871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11287x6_7 : Sum (page 11287) 192 29 (-28068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11287x5_7 : Sum (page 11287) 160 61 (-25197) := join (a:=160) (n:=32) (m:=29) (z:=2871) (w:=(-28068)) p11287x5_6 p11287x6_7
private theorem p11287x3_7 : Sum (page 11287) 96 125 43217 := join (a:=96) (n:=64) (m:=61) (z:=68414) (w:=(-25197)) p11287x3_5 p11287x5_7
private theorem p11287x0_7 : Sum (page 11287) 0 221 (-24997) := join (a:=0) (n:=96) (m:=125) (z:=(-68214)) (w:=43217) p11287x0_3 p11287x3_7
private theorem r11287 : Mixed 11287 11288 := rect_one (certify (K:=391) (blocks:=221) (s:=(-1199)) (t:=(-24997)) (by decide +kernel) s11287x0_3 p11287x0_7 (by decide +kernel))
private theorem g11287 : Mixed 11288 11299 := from_sparse (skip_interval (n:=11) (w:=0x81620048082e04038080608) (by decide +kernel))
private theorem s11299x0_1 : Sum (candidate 11299) 1 192 (-663) := checked (by decide +kernel)
private theorem s11299x1_2 : Sum (candidate 11299) 193 192 (-285) := checked (by decide +kernel)
private theorem s11299x2_3 : Sum (candidate 11299) 385 7 (-494) := checked (by decide +kernel)
private theorem s11299x1_3 : Sum (candidate 11299) 193 199 (-779) := join (a:=193) (n:=192) (m:=7) (z:=(-285)) (w:=(-494)) s11299x1_2 s11299x2_3
private theorem s11299x0_3 : Sum (candidate 11299) 1 391 (-1442) := join (a:=1) (n:=192) (m:=199) (z:=(-663)) (w:=(-779)) s11299x0_1 s11299x1_3
private theorem p11299x0_1 : Sum (page 11299) 0 32 81535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11299x1_2 : Sum (page 11299) 32 32 (-65705) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11299x2_3 : Sum (page 11299) 64 32 (-83882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11299x1_3 : Sum (page 11299) 32 64 (-149587) := join (a:=32) (n:=32) (m:=32) (z:=(-65705)) (w:=(-83882)) p11299x1_2 p11299x2_3
private theorem p11299x0_3 : Sum (page 11299) 0 96 (-68052) := join (a:=0) (n:=32) (m:=64) (z:=81535) (w:=(-149587)) p11299x0_1 p11299x1_3
private theorem p11299x3_4 : Sum (page 11299) 96 32 59460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11299x4_5 : Sum (page 11299) 128 32 8876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11299x3_5 : Sum (page 11299) 96 64 68336 := join (a:=96) (n:=32) (m:=32) (z:=59460) (w:=8876) p11299x3_4 p11299x4_5
private theorem p11299x5_6 : Sum (page 11299) 160 32 2912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11299x6_7 : Sum (page 11299) 192 29 (-27950) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11299x5_7 : Sum (page 11299) 160 61 (-25038) := join (a:=160) (n:=32) (m:=29) (z:=2912) (w:=(-27950)) p11299x5_6 p11299x6_7
private theorem p11299x3_7 : Sum (page 11299) 96 125 43298 := join (a:=96) (n:=64) (m:=61) (z:=68336) (w:=(-25038)) p11299x3_5 p11299x5_7
private theorem p11299x0_7 : Sum (page 11299) 0 221 (-24754) := join (a:=0) (n:=96) (m:=125) (z:=(-68052)) (w:=43298) p11299x0_3 p11299x3_7
private theorem r11299 : Mixed 11299 11300 := rect_one (certify (K:=391) (blocks:=221) (s:=(-1442)) (t:=(-24754)) (by decide +kernel) s11299x0_3 p11299x0_7 (by decide +kernel))
private theorem g11299 : Mixed 11300 11311 := from_sparse (skip_interval (n:=11) (w:=0x85604018080a082c8080604) (by decide +kernel))
private theorem s11311x0_1 : Sum (candidate 11311) 1 192 (-567) := checked (by decide +kernel)
private theorem s11311x1_2 : Sum (candidate 11311) 193 192 (-284) := checked (by decide +kernel)
private theorem s11311x2_3 : Sum (candidate 11311) 385 6 (-400) := checked (by decide +kernel)
private theorem s11311x1_3 : Sum (candidate 11311) 193 198 (-684) := join (a:=193) (n:=192) (m:=6) (z:=(-284)) (w:=(-400)) s11311x1_2 s11311x2_3
private theorem s11311x0_3 : Sum (candidate 11311) 1 390 (-1251) := join (a:=1) (n:=192) (m:=198) (z:=(-567)) (w:=(-684)) s11311x0_1 s11311x1_3
private theorem p11311x0_1 : Sum (page 11311) 0 32 81459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11311x1_2 : Sum (page 11311) 32 32 (-65627) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11311x2_3 : Sum (page 11311) 64 32 (-83866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11311x1_3 : Sum (page 11311) 32 64 (-149493) := join (a:=32) (n:=32) (m:=32) (z:=(-65627)) (w:=(-83866)) p11311x1_2 p11311x2_3
private theorem p11311x0_3 : Sum (page 11311) 0 96 (-68034) := join (a:=0) (n:=32) (m:=64) (z:=81459) (w:=(-149493)) p11311x0_1 p11311x1_3
private theorem p11311x3_4 : Sum (page 11311) 96 32 59459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11311x4_5 : Sum (page 11311) 128 32 8826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11311x3_5 : Sum (page 11311) 96 64 68285 := join (a:=96) (n:=32) (m:=32) (z:=59459) (w:=8826) p11311x3_4 p11311x4_5
private theorem p11311x5_6 : Sum (page 11311) 160 32 2841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11311x6_7 : Sum (page 11311) 192 29 (-27970) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11311x5_7 : Sum (page 11311) 160 61 (-25129) := join (a:=160) (n:=32) (m:=29) (z:=2841) (w:=(-27970)) p11311x5_6 p11311x6_7
private theorem p11311x3_7 : Sum (page 11311) 96 125 43156 := join (a:=96) (n:=64) (m:=61) (z:=68285) (w:=(-25129)) p11311x3_5 p11311x5_7
private theorem p11311x0_7 : Sum (page 11311) 0 221 (-24878) := join (a:=0) (n:=96) (m:=125) (z:=(-68034)) (w:=43156) p11311x0_3 p11311x3_7
private theorem r11311 : Mixed 11311 11312 := rect_one (certify (K:=390) (blocks:=221) (s:=(-1251)) (t:=(-24878)) (by decide +kernel) s11311x0_3 p11311x0_7 (by decide +kernel))
private theorem g11311 : Mixed 11312 11317 := from_sparse (skip_interval (n:=5) (w:=0x4028083610) (by decide +kernel))
private theorem s11317x0_1 : Sum (candidate 11317) 1 192 (-598) := checked (by decide +kernel)
private theorem s11317x1_2 : Sum (candidate 11317) 193 192 (-261) := checked (by decide +kernel)
private theorem s11317x2_3 : Sum (candidate 11317) 385 6 (-398) := checked (by decide +kernel)
private theorem s11317x1_3 : Sum (candidate 11317) 193 198 (-659) := join (a:=193) (n:=192) (m:=6) (z:=(-261)) (w:=(-398)) s11317x1_2 s11317x2_3
private theorem s11317x0_3 : Sum (candidate 11317) 1 390 (-1257) := join (a:=1) (n:=192) (m:=198) (z:=(-598)) (w:=(-659)) s11317x0_1 s11317x1_3
private theorem p11317x0_1 : Sum (page 11317) 0 32 81401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11317x1_2 : Sum (page 11317) 32 32 (-65630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11317x2_3 : Sum (page 11317) 64 32 (-83744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11317x1_3 : Sum (page 11317) 32 64 (-149374) := join (a:=32) (n:=32) (m:=32) (z:=(-65630)) (w:=(-83744)) p11317x1_2 p11317x2_3
private theorem p11317x0_3 : Sum (page 11317) 0 96 (-67973) := join (a:=0) (n:=32) (m:=64) (z:=81401) (w:=(-149374)) p11317x0_1 p11317x1_3
private theorem p11317x3_4 : Sum (page 11317) 96 32 59451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11317x4_5 : Sum (page 11317) 128 32 8842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11317x3_5 : Sum (page 11317) 96 64 68293 := join (a:=96) (n:=32) (m:=32) (z:=59451) (w:=8842) p11317x3_4 p11317x4_5
private theorem p11317x5_6 : Sum (page 11317) 160 32 2813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11317x6_7 : Sum (page 11317) 192 29 (-28005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11317x5_7 : Sum (page 11317) 160 61 (-25192) := join (a:=160) (n:=32) (m:=29) (z:=2813) (w:=(-28005)) p11317x5_6 p11317x6_7
private theorem p11317x3_7 : Sum (page 11317) 96 125 43101 := join (a:=96) (n:=64) (m:=61) (z:=68293) (w:=(-25192)) p11317x3_5 p11317x5_7
private theorem p11317x0_7 : Sum (page 11317) 0 221 (-24872) := join (a:=0) (n:=96) (m:=125) (z:=(-67973)) (w:=43101) p11317x0_3 p11317x3_7
private theorem r11317 : Mixed 11317 11318 := rect_one (certify (K:=390) (blocks:=221) (s:=(-1257)) (t:=(-24872)) (by decide +kernel) s11317x0_3 p11317x0_7 (by decide +kernel))
private theorem g11317 : Mixed 11318 11321 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s11321x0_1 : Sum (candidate 11321) 1 192 (-622) := checked (by decide +kernel)
private theorem s11321x1_2 : Sum (candidate 11321) 193 192 (-383) := checked (by decide +kernel)
private theorem s11321x2_3 : Sum (candidate 11321) 385 6 (-380) := checked (by decide +kernel)
private theorem s11321x1_3 : Sum (candidate 11321) 193 198 (-763) := join (a:=193) (n:=192) (m:=6) (z:=(-383)) (w:=(-380)) s11321x1_2 s11321x2_3
private theorem s11321x0_3 : Sum (candidate 11321) 1 390 (-1385) := join (a:=1) (n:=192) (m:=198) (z:=(-622)) (w:=(-763)) s11321x0_1 s11321x1_3
private theorem p11321x0_1 : Sum (page 11321) 0 32 81363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11321x1_2 : Sum (page 11321) 32 32 (-65534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11321x2_3 : Sum (page 11321) 64 32 (-83784) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11321x1_3 : Sum (page 11321) 32 64 (-149318) := join (a:=32) (n:=32) (m:=32) (z:=(-65534)) (w:=(-83784)) p11321x1_2 p11321x2_3
private theorem p11321x0_3 : Sum (page 11321) 0 96 (-67955) := join (a:=0) (n:=32) (m:=64) (z:=81363) (w:=(-149318)) p11321x0_1 p11321x1_3
private theorem p11321x3_4 : Sum (page 11321) 96 32 59383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11321x4_5 : Sum (page 11321) 128 32 8869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11321x3_5 : Sum (page 11321) 96 64 68252 := join (a:=96) (n:=32) (m:=32) (z:=59383) (w:=8869) p11321x3_4 p11321x4_5
private theorem p11321x5_6 : Sum (page 11321) 160 32 2900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11321x6_7 : Sum (page 11321) 192 29 (-27941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11321x5_7 : Sum (page 11321) 160 61 (-25041) := join (a:=160) (n:=32) (m:=29) (z:=2900) (w:=(-27941)) p11321x5_6 p11321x6_7
private theorem p11321x3_7 : Sum (page 11321) 96 125 43211 := join (a:=96) (n:=64) (m:=61) (z:=68252) (w:=(-25041)) p11321x3_5 p11321x5_7
private theorem p11321x0_7 : Sum (page 11321) 0 221 (-24744) := join (a:=0) (n:=96) (m:=125) (z:=(-67955)) (w:=43211) p11321x0_3 p11321x3_7
private theorem r11321 : Mixed 11321 11322 := rect_one (certify (K:=390) (blocks:=221) (s:=(-1385)) (t:=(-24744)) (by decide +kernel) s11321x0_3 p11321x0_7 (by decide +kernel))
private theorem g11321 : Mixed 11322 11329 := from_sparse (skip_interval (n:=7) (w:=0x1005e02018108602) (by decide +kernel))
private theorem s11329x0_1 : Sum (candidate 11329) 1 192 (-566) := checked (by decide +kernel)
private theorem s11329x1_2 : Sum (candidate 11329) 193 192 (-438) := checked (by decide +kernel)
private theorem s11329x2_3 : Sum (candidate 11329) 385 6 (-380) := checked (by decide +kernel)
private theorem s11329x1_3 : Sum (candidate 11329) 193 198 (-818) := join (a:=193) (n:=192) (m:=6) (z:=(-438)) (w:=(-380)) s11329x1_2 s11329x2_3
private theorem s11329x0_3 : Sum (candidate 11329) 1 390 (-1384) := join (a:=1) (n:=192) (m:=198) (z:=(-566)) (w:=(-818)) s11329x0_1 s11329x1_3
private theorem p11329x0_1 : Sum (page 11329) 0 32 81306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11329x1_2 : Sum (page 11329) 32 32 (-65546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11329x2_3 : Sum (page 11329) 64 32 (-83678) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11329x1_3 : Sum (page 11329) 32 64 (-149224) := join (a:=32) (n:=32) (m:=32) (z:=(-65546)) (w:=(-83678)) p11329x1_2 p11329x2_3
private theorem p11329x0_3 : Sum (page 11329) 0 96 (-67918) := join (a:=0) (n:=32) (m:=64) (z:=81306) (w:=(-149224)) p11329x0_1 p11329x1_3
private theorem p11329x3_4 : Sum (page 11329) 96 32 59318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11329x4_5 : Sum (page 11329) 128 32 8840 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11329x3_5 : Sum (page 11329) 96 64 68158 := join (a:=96) (n:=32) (m:=32) (z:=59318) (w:=8840) p11329x3_4 p11329x4_5
private theorem p11329x5_6 : Sum (page 11329) 160 32 2884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11329x6_7 : Sum (page 11329) 192 29 (-27869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11329x5_7 : Sum (page 11329) 160 61 (-24985) := join (a:=160) (n:=32) (m:=29) (z:=2884) (w:=(-27869)) p11329x5_6 p11329x6_7
private theorem p11329x3_7 : Sum (page 11329) 96 125 43173 := join (a:=96) (n:=64) (m:=61) (z:=68158) (w:=(-24985)) p11329x3_5 p11329x5_7
private theorem p11329x0_7 : Sum (page 11329) 0 221 (-24745) := join (a:=0) (n:=96) (m:=125) (z:=(-67918)) (w:=43173) p11329x0_3 p11329x3_7
private theorem r11329 : Mixed 11329 11330 := rect_one (certify (K:=390) (blocks:=221) (s:=(-1384)) (t:=(-24745)) (by decide +kernel) s11329x0_3 p11329x0_7 (by decide +kernel))
private theorem g11329 : Mixed 11330 11351 := from_sparse (skip_interval (n:=21) (w:=0x2048100e02028400602058102202018200a02038101202) (by decide +kernel))
private theorem s11351x0_1 : Sum (candidate 11351) 1 192 (-506) := checked (by decide +kernel)
private theorem s11351x1_2 : Sum (candidate 11351) 193 192 (-522) := checked (by decide +kernel)
private theorem s11351x2_3 : Sum (candidate 11351) 385 7 (-426) := checked (by decide +kernel)
private theorem s11351x1_3 : Sum (candidate 11351) 193 199 (-948) := join (a:=193) (n:=192) (m:=7) (z:=(-522)) (w:=(-426)) s11351x1_2 s11351x2_3
private theorem s11351x0_3 : Sum (candidate 11351) 1 391 (-1454) := join (a:=1) (n:=192) (m:=199) (z:=(-506)) (w:=(-948)) s11351x0_1 s11351x1_3
private theorem p11351x0_1 : Sum (page 11351) 0 32 81151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11351x1_2 : Sum (page 11351) 32 32 (-65430) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11351x2_3 : Sum (page 11351) 64 32 (-83512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11351x1_3 : Sum (page 11351) 32 64 (-148942) := join (a:=32) (n:=32) (m:=32) (z:=(-65430)) (w:=(-83512)) p11351x1_2 p11351x2_3
private theorem p11351x0_3 : Sum (page 11351) 0 96 (-67791) := join (a:=0) (n:=32) (m:=64) (z:=81151) (w:=(-148942)) p11351x0_1 p11351x1_3
private theorem p11351x3_4 : Sum (page 11351) 96 32 59213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11351x4_5 : Sum (page 11351) 128 32 8730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11351x3_5 : Sum (page 11351) 96 64 67943 := join (a:=96) (n:=32) (m:=32) (z:=59213) (w:=8730) p11351x3_4 p11351x4_5
private theorem p11351x5_6 : Sum (page 11351) 160 32 2916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11351x6_7 : Sum (page 11351) 192 28 (-27810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11351x5_7 : Sum (page 11351) 160 60 (-24894) := join (a:=160) (n:=32) (m:=28) (z:=2916) (w:=(-27810)) p11351x5_6 p11351x6_7
private theorem p11351x3_7 : Sum (page 11351) 96 124 43049 := join (a:=96) (n:=64) (m:=60) (z:=67943) (w:=(-24894)) p11351x3_5 p11351x5_7
private theorem p11351x0_7 : Sum (page 11351) 0 220 (-24742) := join (a:=0) (n:=96) (m:=124) (z:=(-67791)) (w:=43049) p11351x0_3 p11351x3_7
private theorem r11351 : Mixed 11351 11352 := rect_one (certify (K:=391) (blocks:=220) (s:=(-1454)) (t:=(-24742)) (by decide +kernel) s11351x0_3 p11351x0_7 (by decide +kernel))
private theorem g11351 : Mixed 11352 11353 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s11353x0_1 : Sum (candidate 11353) 1 192 (-458) := checked (by decide +kernel)
private theorem s11353x1_2 : Sum (candidate 11353) 193 192 (-651) := checked (by decide +kernel)
private theorem s11353x2_3 : Sum (candidate 11353) 385 6 (-377) := checked (by decide +kernel)
private theorem s11353x1_3 : Sum (candidate 11353) 193 198 (-1028) := join (a:=193) (n:=192) (m:=6) (z:=(-651)) (w:=(-377)) s11353x1_2 s11353x2_3
private theorem s11353x0_3 : Sum (candidate 11353) 1 390 (-1486) := join (a:=1) (n:=192) (m:=198) (z:=(-458)) (w:=(-1028)) s11353x0_1 s11353x1_3
private theorem p11353x0_1 : Sum (page 11353) 0 32 81050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11353x1_2 : Sum (page 11353) 32 32 (-65325) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11353x2_3 : Sum (page 11353) 64 32 (-83459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11353x1_3 : Sum (page 11353) 32 64 (-148784) := join (a:=32) (n:=32) (m:=32) (z:=(-65325)) (w:=(-83459)) p11353x1_2 p11353x2_3
private theorem p11353x0_3 : Sum (page 11353) 0 96 (-67734) := join (a:=0) (n:=32) (m:=64) (z:=81050) (w:=(-148784)) p11353x0_1 p11353x1_3
private theorem p11353x3_4 : Sum (page 11353) 96 32 59227 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11353x4_5 : Sum (page 11353) 128 32 8798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11353x3_5 : Sum (page 11353) 96 64 68025 := join (a:=96) (n:=32) (m:=32) (z:=59227) (w:=8798) p11353x3_4 p11353x4_5
private theorem p11353x5_6 : Sum (page 11353) 160 32 2840 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11353x6_7 : Sum (page 11353) 192 28 (-27774) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11353x5_7 : Sum (page 11353) 160 60 (-24934) := join (a:=160) (n:=32) (m:=28) (z:=2840) (w:=(-27774)) p11353x5_6 p11353x6_7
private theorem p11353x3_7 : Sum (page 11353) 96 124 43091 := join (a:=96) (n:=64) (m:=60) (z:=68025) (w:=(-24934)) p11353x3_5 p11353x5_7
private theorem p11353x0_7 : Sum (page 11353) 0 220 (-24643) := join (a:=0) (n:=96) (m:=124) (z:=(-67734)) (w:=43091) p11353x0_3 p11353x3_7
private theorem r11353 : Mixed 11353 11354 := rect_one (certify (K:=390) (blocks:=220) (s:=(-1486)) (t:=(-24643)) (by decide +kernel) s11353x0_3 p11353x0_7 (by decide +kernel))
private theorem g11353 : Mixed 11354 11369 := from_sparse (skip_interval (n:=15) (w:=0x203602028101602018804a02148100602) (by decide +kernel))
private theorem s11369x0_1 : Sum (candidate 11369) 1 192 (-470) := checked (by decide +kernel)
private theorem s11369x1_2 : Sum (candidate 11369) 193 192 (-557) := checked (by decide +kernel)
private theorem s11369x2_3 : Sum (candidate 11369) 385 6 (-380) := checked (by decide +kernel)
private theorem s11369x1_3 : Sum (candidate 11369) 193 198 (-937) := join (a:=193) (n:=192) (m:=6) (z:=(-557)) (w:=(-380)) s11369x1_2 s11369x2_3
private theorem s11369x0_3 : Sum (candidate 11369) 1 390 (-1407) := join (a:=1) (n:=192) (m:=198) (z:=(-470)) (w:=(-937)) s11369x0_1 s11369x1_3
private theorem p11369x0_1 : Sum (page 11369) 0 32 80977 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11369x1_2 : Sum (page 11369) 32 32 (-65263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11369x2_3 : Sum (page 11369) 64 32 (-83320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11369x1_3 : Sum (page 11369) 32 64 (-148583) := join (a:=32) (n:=32) (m:=32) (z:=(-65263)) (w:=(-83320)) p11369x1_2 p11369x2_3
private theorem p11369x0_3 : Sum (page 11369) 0 96 (-67606) := join (a:=0) (n:=32) (m:=64) (z:=80977) (w:=(-148583)) p11369x0_1 p11369x1_3
private theorem p11369x3_4 : Sum (page 11369) 96 32 59128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11369x4_5 : Sum (page 11369) 128 32 8696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11369x3_5 : Sum (page 11369) 96 64 67824 := join (a:=96) (n:=32) (m:=32) (z:=59128) (w:=8696) p11369x3_4 p11369x4_5
private theorem p11369x5_6 : Sum (page 11369) 160 32 2886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11369x6_7 : Sum (page 11369) 192 28 (-27826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11369x5_7 : Sum (page 11369) 160 60 (-24940) := join (a:=160) (n:=32) (m:=28) (z:=2886) (w:=(-27826)) p11369x5_6 p11369x6_7
private theorem p11369x3_7 : Sum (page 11369) 96 124 42884 := join (a:=96) (n:=64) (m:=60) (z:=67824) (w:=(-24940)) p11369x3_5 p11369x5_7
private theorem p11369x0_7 : Sum (page 11369) 0 220 (-24722) := join (a:=0) (n:=96) (m:=124) (z:=(-67606)) (w:=42884) p11369x0_3 p11369x3_7
private theorem r11369 : Mixed 11369 11370 := rect_one (certify (K:=390) (blocks:=220) (s:=(-1407)) (t:=(-24722)) (by decide +kernel) s11369x0_3 p11369x0_7 (by decide +kernel))
private theorem g11369 : Mixed 11370 11383 := from_sparse (skip_interval (n:=13) (w:=0x20981006020f840b60201810a602) (by decide +kernel))
private theorem s11383x0_1 : Sum (candidate 11383) 1 192 (-530) := checked (by decide +kernel)
private theorem s11383x1_2 : Sum (candidate 11383) 193 192 (-571) := checked (by decide +kernel)
private theorem s11383x2_3 : Sum (candidate 11383) 385 5 (-302) := checked (by decide +kernel)
private theorem s11383x1_3 : Sum (candidate 11383) 193 197 (-873) := join (a:=193) (n:=192) (m:=5) (z:=(-571)) (w:=(-302)) s11383x1_2 s11383x2_3
private theorem s11383x0_3 : Sum (candidate 11383) 1 389 (-1403) := join (a:=1) (n:=192) (m:=197) (z:=(-530)) (w:=(-873)) s11383x0_1 s11383x1_3
private theorem p11383x0_1 : Sum (page 11383) 0 32 80871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11383x1_2 : Sum (page 11383) 32 32 (-65173) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11383x2_3 : Sum (page 11383) 64 32 (-83359) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11383x1_3 : Sum (page 11383) 32 64 (-148532) := join (a:=32) (n:=32) (m:=32) (z:=(-65173)) (w:=(-83359)) p11383x1_2 p11383x2_3
private theorem p11383x0_3 : Sum (page 11383) 0 96 (-67661) := join (a:=0) (n:=32) (m:=64) (z:=80871) (w:=(-148532)) p11383x0_1 p11383x1_3
private theorem p11383x3_4 : Sum (page 11383) 96 32 59063 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11383x4_5 : Sum (page 11383) 128 32 8836 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11383x3_5 : Sum (page 11383) 96 64 67899 := join (a:=96) (n:=32) (m:=32) (z:=59063) (w:=8836) p11383x3_4 p11383x4_5
private theorem p11383x5_6 : Sum (page 11383) 160 32 2837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11383x6_7 : Sum (page 11383) 192 28 (-27734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11383x5_7 : Sum (page 11383) 160 60 (-24897) := join (a:=160) (n:=32) (m:=28) (z:=2837) (w:=(-27734)) p11383x5_6 p11383x6_7
private theorem p11383x3_7 : Sum (page 11383) 96 124 43002 := join (a:=96) (n:=64) (m:=60) (z:=67899) (w:=(-24897)) p11383x3_5 p11383x5_7
private theorem p11383x0_7 : Sum (page 11383) 0 220 (-24659) := join (a:=0) (n:=96) (m:=124) (z:=(-67661)) (w:=43002) p11383x0_3 p11383x3_7
private theorem r11383 : Mixed 11383 11384 := rect_one (certify (K:=389) (blocks:=220) (s:=(-1403)) (t:=(-24659)) (by decide +kernel) s11383x0_3 p11383x0_7 (by decide +kernel))
private theorem g11383 : Mixed 11384 11393 := from_sparse (skip_interval (n:=9) (w:=0x59018080e041d8081208) (by decide +kernel))
private theorem s11393x0_1 : Sum (candidate 11393) 1 192 (-317) := checked (by decide +kernel)
private theorem s11393x1_2 : Sum (candidate 11393) 193 192 (-896) := checked (by decide +kernel)
private theorem s11393x2_3 : Sum (candidate 11393) 385 5 (-327) := checked (by decide +kernel)
private theorem s11393x1_3 : Sum (candidate 11393) 193 197 (-1223) := join (a:=193) (n:=192) (m:=5) (z:=(-896)) (w:=(-327)) s11393x1_2 s11393x2_3
private theorem s11393x0_3 : Sum (candidate 11393) 1 389 (-1540) := join (a:=1) (n:=192) (m:=197) (z:=(-317)) (w:=(-1223)) s11393x0_1 s11393x1_3
private theorem p11393x0_1 : Sum (page 11393) 0 32 80822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11393x1_2 : Sum (page 11393) 32 32 (-65068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11393x2_3 : Sum (page 11393) 64 32 (-83219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11393x1_3 : Sum (page 11393) 32 64 (-148287) := join (a:=32) (n:=32) (m:=32) (z:=(-65068)) (w:=(-83219)) p11393x1_2 p11393x2_3
private theorem p11393x0_3 : Sum (page 11393) 0 96 (-67465) := join (a:=0) (n:=32) (m:=64) (z:=80822) (w:=(-148287)) p11393x0_1 p11393x1_3
private theorem p11393x3_4 : Sum (page 11393) 96 32 59055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11393x4_5 : Sum (page 11393) 128 32 8795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11393x3_5 : Sum (page 11393) 96 64 67850 := join (a:=96) (n:=32) (m:=32) (z:=59055) (w:=8795) p11393x3_4 p11393x4_5
private theorem p11393x5_6 : Sum (page 11393) 160 32 2834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11393x6_7 : Sum (page 11393) 192 28 (-27741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11393x5_7 : Sum (page 11393) 160 60 (-24907) := join (a:=160) (n:=32) (m:=28) (z:=2834) (w:=(-27741)) p11393x5_6 p11393x6_7
private theorem p11393x3_7 : Sum (page 11393) 96 124 42943 := join (a:=96) (n:=64) (m:=60) (z:=67850) (w:=(-24907)) p11393x3_5 p11393x5_7
private theorem p11393x0_7 : Sum (page 11393) 0 220 (-24522) := join (a:=0) (n:=96) (m:=124) (z:=(-67465)) (w:=42943) p11393x0_3 p11393x3_7
private theorem r11393 : Mixed 11393 11394 := rect_one (certify (K:=389) (blocks:=220) (s:=(-1540)) (t:=(-24522)) (by decide +kernel) s11393x0_3 p11393x0_7 (by decide +kernel))
private theorem g11393 : Mixed 11394 11399 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s11399x0_1 : Sum (candidate 11399) 1 192 (-241) := checked (by decide +kernel)
private theorem s11399x1_2 : Sum (candidate 11399) 193 192 (-854) := checked (by decide +kernel)
private theorem s11399x2_3 : Sum (candidate 11399) 385 5 (-331) := checked (by decide +kernel)
private theorem s11399x1_3 : Sum (candidate 11399) 193 197 (-1185) := join (a:=193) (n:=192) (m:=5) (z:=(-854)) (w:=(-331)) s11399x1_2 s11399x2_3
private theorem s11399x0_3 : Sum (candidate 11399) 1 389 (-1426) := join (a:=1) (n:=192) (m:=197) (z:=(-241)) (w:=(-1185)) s11399x0_1 s11399x1_3
private theorem p11399x0_1 : Sum (page 11399) 0 32 80797 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11399x1_2 : Sum (page 11399) 32 32 (-65123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11399x2_3 : Sum (page 11399) 64 32 (-83195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11399x1_3 : Sum (page 11399) 32 64 (-148318) := join (a:=32) (n:=32) (m:=32) (z:=(-65123)) (w:=(-83195)) p11399x1_2 p11399x2_3
private theorem p11399x0_3 : Sum (page 11399) 0 96 (-67521) := join (a:=0) (n:=32) (m:=64) (z:=80797) (w:=(-148318)) p11399x0_1 p11399x1_3
private theorem p11399x3_4 : Sum (page 11399) 96 32 58934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11399x4_5 : Sum (page 11399) 128 32 8787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11399x3_5 : Sum (page 11399) 96 64 67721 := join (a:=96) (n:=32) (m:=32) (z:=58934) (w:=8787) p11399x3_4 p11399x4_5
private theorem p11399x5_6 : Sum (page 11399) 160 32 2890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11399x6_7 : Sum (page 11399) 192 28 (-27726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11399x5_7 : Sum (page 11399) 160 60 (-24836) := join (a:=160) (n:=32) (m:=28) (z:=2890) (w:=(-27726)) p11399x5_6 p11399x6_7
private theorem p11399x3_7 : Sum (page 11399) 96 124 42885 := join (a:=96) (n:=64) (m:=60) (z:=67721) (w:=(-24836)) p11399x3_5 p11399x5_7
private theorem p11399x0_7 : Sum (page 11399) 0 220 (-24636) := join (a:=0) (n:=96) (m:=124) (z:=(-67521)) (w:=42885) p11399x0_3 p11399x3_7
private theorem r11399 : Mixed 11399 11400 := rect_one (certify (K:=389) (blocks:=220) (s:=(-1426)) (t:=(-24636)) (by decide +kernel) s11399x0_3 p11399x0_7 (by decide +kernel))
private theorem g11399 : Mixed 11400 11411 := from_sparse (skip_interval (n:=11) (w:=0x80610058080a04048081a08) (by decide +kernel))
private theorem s11411x0_1 : Sum (candidate 11411) 1 192 (-488) := checked (by decide +kernel)
private theorem s11411x1_2 : Sum (candidate 11411) 193 192 (-712) := checked (by decide +kernel)
private theorem s11411x2_3 : Sum (candidate 11411) 385 5 (-325) := checked (by decide +kernel)
private theorem s11411x1_3 : Sum (candidate 11411) 193 197 (-1037) := join (a:=193) (n:=192) (m:=5) (z:=(-712)) (w:=(-325)) s11411x1_2 s11411x2_3
private theorem s11411x0_3 : Sum (candidate 11411) 1 389 (-1525) := join (a:=1) (n:=192) (m:=197) (z:=(-488)) (w:=(-1037)) s11411x0_1 s11411x1_3
private theorem p11411x0_1 : Sum (page 11411) 0 32 80732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11411x1_2 : Sum (page 11411) 32 32 (-65140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11411x2_3 : Sum (page 11411) 64 32 (-83047) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11411x1_3 : Sum (page 11411) 32 64 (-148187) := join (a:=32) (n:=32) (m:=32) (z:=(-65140)) (w:=(-83047)) p11411x1_2 p11411x2_3
private theorem p11411x0_3 : Sum (page 11411) 0 96 (-67455) := join (a:=0) (n:=32) (m:=64) (z:=80732) (w:=(-148187)) p11411x0_1 p11411x1_3
private theorem p11411x3_4 : Sum (page 11411) 96 32 58955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11411x4_5 : Sum (page 11411) 128 32 8778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11411x3_5 : Sum (page 11411) 96 64 67733 := join (a:=96) (n:=32) (m:=32) (z:=58955) (w:=8778) p11411x3_4 p11411x4_5
private theorem p11411x5_6 : Sum (page 11411) 160 32 2846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11411x6_7 : Sum (page 11411) 192 28 (-27661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11411x5_7 : Sum (page 11411) 160 60 (-24815) := join (a:=160) (n:=32) (m:=28) (z:=2846) (w:=(-27661)) p11411x5_6 p11411x6_7
private theorem p11411x3_7 : Sum (page 11411) 96 124 42918 := join (a:=96) (n:=64) (m:=60) (z:=67733) (w:=(-24815)) p11411x3_5 p11411x5_7
private theorem p11411x0_7 : Sum (page 11411) 0 220 (-24537) := join (a:=0) (n:=96) (m:=124) (z:=(-67455)) (w:=42918) p11411x0_3 p11411x3_7
private theorem r11411 : Mixed 11411 11412 := rect_one (certify (K:=389) (blocks:=220) (s:=(-1525)) (t:=(-24537)) (by decide +kernel) s11411x0_3 p11411x0_7 (by decide +kernel))
private theorem g11411 : Mixed 11412 11423 := from_sparse (skip_interval (n:=11) (w:=0x85e0409808620801808ca04) (by decide +kernel))
private theorem s11423x0_1 : Sum (candidate 11423) 1 192 (-511) := checked (by decide +kernel)
private theorem s11423x1_2 : Sum (candidate 11423) 193 192 (-597) := checked (by decide +kernel)
private theorem s11423x2_3 : Sum (candidate 11423) 385 4 (-276) := checked (by decide +kernel)
private theorem s11423x1_3 : Sum (candidate 11423) 193 196 (-873) := join (a:=193) (n:=192) (m:=4) (z:=(-597)) (w:=(-276)) s11423x1_2 s11423x2_3
private theorem s11423x0_3 : Sum (candidate 11423) 1 388 (-1384) := join (a:=1) (n:=192) (m:=196) (z:=(-511)) (w:=(-873)) s11423x0_1 s11423x1_3
private theorem p11423x0_1 : Sum (page 11423) 0 32 80608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11423x1_2 : Sum (page 11423) 32 32 (-65036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11423x2_3 : Sum (page 11423) 64 32 (-82946) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11423x1_3 : Sum (page 11423) 32 64 (-147982) := join (a:=32) (n:=32) (m:=32) (z:=(-65036)) (w:=(-82946)) p11423x1_2 p11423x2_3
private theorem p11423x0_3 : Sum (page 11423) 0 96 (-67374) := join (a:=0) (n:=32) (m:=64) (z:=80608) (w:=(-147982)) p11423x0_1 p11423x1_3
private theorem p11423x3_4 : Sum (page 11423) 96 32 58913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11423x4_5 : Sum (page 11423) 128 32 8713 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11423x3_5 : Sum (page 11423) 96 64 67626 := join (a:=96) (n:=32) (m:=32) (z:=58913) (w:=8713) p11423x3_4 p11423x4_5
private theorem p11423x5_6 : Sum (page 11423) 160 32 2834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11423x6_7 : Sum (page 11423) 192 28 (-27697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11423x5_7 : Sum (page 11423) 160 60 (-24863) := join (a:=160) (n:=32) (m:=28) (z:=2834) (w:=(-27697)) p11423x5_6 p11423x6_7
private theorem p11423x3_7 : Sum (page 11423) 96 124 42763 := join (a:=96) (n:=64) (m:=60) (z:=67626) (w:=(-24863)) p11423x3_5 p11423x5_7
private theorem p11423x0_7 : Sum (page 11423) 0 220 (-24611) := join (a:=0) (n:=96) (m:=124) (z:=(-67374)) (w:=42763) p11423x0_3 p11423x3_7
private theorem r11423 : Mixed 11423 11424 := rect_one (certify (K:=388) (blocks:=220) (s:=(-1384)) (t:=(-24611)) (by decide +kernel) s11423x0_3 p11423x0_7 (by decide +kernel))
private theorem g11423 : Mixed 11424 11437 := from_sparse (skip_interval (n:=13) (w:=0x4028080608038081604018083220) (by decide +kernel))
private theorem s11437x0_1 : Sum (candidate 11437) 1 192 (-403) := checked (by decide +kernel)
private theorem s11437x1_2 : Sum (candidate 11437) 193 192 (-771) := checked (by decide +kernel)
private theorem s11437x2_3 : Sum (candidate 11437) 385 4 (-267) := checked (by decide +kernel)
private theorem s11437x1_3 : Sum (candidate 11437) 193 196 (-1038) := join (a:=193) (n:=192) (m:=4) (z:=(-771)) (w:=(-267)) s11437x1_2 s11437x2_3
private theorem s11437x0_3 : Sum (candidate 11437) 1 388 (-1441) := join (a:=1) (n:=192) (m:=196) (z:=(-403)) (w:=(-1038)) s11437x0_1 s11437x1_3
private theorem p11437x0_1 : Sum (page 11437) 0 32 80535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11437x1_2 : Sum (page 11437) 32 32 (-64937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11437x2_3 : Sum (page 11437) 64 32 (-82848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11437x1_3 : Sum (page 11437) 32 64 (-147785) := join (a:=32) (n:=32) (m:=32) (z:=(-64937)) (w:=(-82848)) p11437x1_2 p11437x2_3
private theorem p11437x0_3 : Sum (page 11437) 0 96 (-67250) := join (a:=0) (n:=32) (m:=64) (z:=80535) (w:=(-147785)) p11437x0_1 p11437x1_3
private theorem p11437x3_4 : Sum (page 11437) 96 32 58783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11437x4_5 : Sum (page 11437) 128 32 8720 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11437x3_5 : Sum (page 11437) 96 64 67503 := join (a:=96) (n:=32) (m:=32) (z:=58783) (w:=8720) p11437x3_4 p11437x4_5
private theorem p11437x5_6 : Sum (page 11437) 160 32 2814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11437x6_7 : Sum (page 11437) 192 28 (-27621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11437x5_7 : Sum (page 11437) 160 60 (-24807) := join (a:=160) (n:=32) (m:=28) (z:=2814) (w:=(-27621)) p11437x5_6 p11437x6_7
private theorem p11437x3_7 : Sum (page 11437) 96 124 42696 := join (a:=96) (n:=64) (m:=60) (z:=67503) (w:=(-24807)) p11437x3_5 p11437x5_7
private theorem p11437x0_7 : Sum (page 11437) 0 220 (-24554) := join (a:=0) (n:=96) (m:=124) (z:=(-67250)) (w:=42696) p11437x0_3 p11437x3_7
private theorem r11437 : Mixed 11437 11438 := rect_one (certify (K:=388) (blocks:=220) (s:=(-1441)) (t:=(-24554)) (by decide +kernel) s11437x0_3 p11437x0_7 (by decide +kernel))
private theorem g11437 : Mixed 11438 11443 := from_sparse (skip_interval (n:=5) (w:=0x2088401202) (by decide +kernel))
private theorem s11443x0_1 : Sum (candidate 11443) 1 192 (-466) := checked (by decide +kernel)
private theorem s11443x1_2 : Sum (candidate 11443) 193 192 (-731) := checked (by decide +kernel)
private theorem s11443x2_3 : Sum (candidate 11443) 385 3 (-207) := checked (by decide +kernel)
private theorem s11443x1_3 : Sum (candidate 11443) 193 195 (-938) := join (a:=193) (n:=192) (m:=3) (z:=(-731)) (w:=(-207)) s11443x1_2 s11443x2_3
private theorem s11443x0_3 : Sum (candidate 11443) 1 387 (-1404) := join (a:=1) (n:=192) (m:=195) (z:=(-466)) (w:=(-938)) s11443x0_1 s11443x1_3
private theorem p11443x0_1 : Sum (page 11443) 0 32 80503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11443x1_2 : Sum (page 11443) 32 32 (-64851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11443x2_3 : Sum (page 11443) 64 32 (-82873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11443x1_3 : Sum (page 11443) 32 64 (-147724) := join (a:=32) (n:=32) (m:=32) (z:=(-64851)) (w:=(-82873)) p11443x1_2 p11443x2_3
private theorem p11443x0_3 : Sum (page 11443) 0 96 (-67221) := join (a:=0) (n:=32) (m:=64) (z:=80503) (w:=(-147724)) p11443x0_1 p11443x1_3
private theorem p11443x3_4 : Sum (page 11443) 96 32 58764 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11443x4_5 : Sum (page 11443) 128 32 8732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11443x3_5 : Sum (page 11443) 96 64 67496 := join (a:=96) (n:=32) (m:=32) (z:=58764) (w:=8732) p11443x3_4 p11443x4_5
private theorem p11443x5_6 : Sum (page 11443) 160 32 2850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11443x6_7 : Sum (page 11443) 192 28 (-27649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11443x5_7 : Sum (page 11443) 160 60 (-24799) := join (a:=160) (n:=32) (m:=28) (z:=2850) (w:=(-27649)) p11443x5_6 p11443x6_7
private theorem p11443x3_7 : Sum (page 11443) 96 124 42697 := join (a:=96) (n:=64) (m:=60) (z:=67496) (w:=(-24799)) p11443x3_5 p11443x5_7
private theorem p11443x0_7 : Sum (page 11443) 0 220 (-24524) := join (a:=0) (n:=96) (m:=124) (z:=(-67221)) (w:=42697) p11443x0_3 p11443x3_7
private theorem r11443 : Mixed 11443 11444 := rect_one (certify (K:=387) (blocks:=220) (s:=(-1404)) (t:=(-24524)) (by decide +kernel) s11443x0_3 p11443x0_7 (by decide +kernel))
private theorem g11443 : Mixed 11444 11447 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s11447x0_1 : Sum (candidate 11447) 1 192 (-394) := checked (by decide +kernel)
private theorem s11447x1_2 : Sum (candidate 11447) 193 192 (-938) := checked (by decide +kernel)
private theorem s11447x2_3 : Sum (candidate 11447) 385 3 (-210) := checked (by decide +kernel)
private theorem s11447x1_3 : Sum (candidate 11447) 193 195 (-1148) := join (a:=193) (n:=192) (m:=3) (z:=(-938)) (w:=(-210)) s11447x1_2 s11447x2_3
private theorem s11447x0_3 : Sum (candidate 11447) 1 387 (-1542) := join (a:=1) (n:=192) (m:=195) (z:=(-394)) (w:=(-1148)) s11447x0_1 s11447x1_3
private theorem p11447x0_1 : Sum (page 11447) 0 32 80572 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11447x1_2 : Sum (page 11447) 32 32 (-64856) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11447x2_3 : Sum (page 11447) 64 32 (-82877) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11447x1_3 : Sum (page 11447) 32 64 (-147733) := join (a:=32) (n:=32) (m:=32) (z:=(-64856)) (w:=(-82877)) p11447x1_2 p11447x2_3
private theorem p11447x0_3 : Sum (page 11447) 0 96 (-67161) := join (a:=0) (n:=32) (m:=64) (z:=80572) (w:=(-147733)) p11447x0_1 p11447x1_3
private theorem p11447x3_4 : Sum (page 11447) 96 32 58761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11447x4_5 : Sum (page 11447) 128 32 8721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11447x3_5 : Sum (page 11447) 96 64 67482 := join (a:=96) (n:=32) (m:=32) (z:=58761) (w:=8721) p11447x3_4 p11447x4_5
private theorem p11447x5_6 : Sum (page 11447) 160 32 2852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11447x6_7 : Sum (page 11447) 192 28 (-27559) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11447x5_7 : Sum (page 11447) 160 60 (-24707) := join (a:=160) (n:=32) (m:=28) (z:=2852) (w:=(-27559)) p11447x5_6 p11447x6_7
private theorem p11447x3_7 : Sum (page 11447) 96 124 42775 := join (a:=96) (n:=64) (m:=60) (z:=67482) (w:=(-24707)) p11447x3_5 p11447x5_7
private theorem p11447x0_7 : Sum (page 11447) 0 220 (-24386) := join (a:=0) (n:=96) (m:=124) (z:=(-67161)) (w:=42775) p11447x0_3 p11447x3_7
private theorem r11447 : Mixed 11447 11448 := rect_one (certify (K:=387) (blocks:=220) (s:=(-1542)) (t:=(-24386)) (by decide +kernel) s11447x0_3 p11447x0_7 (by decide +kernel))
private theorem g11447 : Mixed 11448 11449 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s11449x0_1 : Sum (candidate 11449) 1 192 (-357) := checked (by decide +kernel)
private theorem s11449x1_2 : Sum (candidate 11449) 193 192 (-923) := checked (by decide +kernel)
private theorem s11449x2_3 : Sum (candidate 11449) 385 3 (-209) := checked (by decide +kernel)
private theorem s11449x1_3 : Sum (candidate 11449) 193 195 (-1132) := join (a:=193) (n:=192) (m:=3) (z:=(-923)) (w:=(-209)) s11449x1_2 s11449x2_3
private theorem s11449x0_3 : Sum (candidate 11449) 1 387 (-1489) := join (a:=1) (n:=192) (m:=195) (z:=(-357)) (w:=(-1132)) s11449x0_1 s11449x1_3
private theorem p11449x0_1 : Sum (page 11449) 0 32 80413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11449x1_2 : Sum (page 11449) 32 32 (-64833) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11449x2_3 : Sum (page 11449) 64 32 (-82792) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11449x1_3 : Sum (page 11449) 32 64 (-147625) := join (a:=32) (n:=32) (m:=32) (z:=(-64833)) (w:=(-82792)) p11449x1_2 p11449x2_3
private theorem p11449x0_3 : Sum (page 11449) 0 96 (-67212) := join (a:=0) (n:=32) (m:=64) (z:=80413) (w:=(-147625)) p11449x0_1 p11449x1_3
private theorem p11449x3_4 : Sum (page 11449) 96 32 58781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11449x4_5 : Sum (page 11449) 128 32 8793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11449x3_5 : Sum (page 11449) 96 64 67574 := join (a:=96) (n:=32) (m:=32) (z:=58781) (w:=8793) p11449x3_4 p11449x4_5
private theorem p11449x5_6 : Sum (page 11449) 160 32 2801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11449x6_7 : Sum (page 11449) 192 28 (-27602) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11449x5_7 : Sum (page 11449) 160 60 (-24801) := join (a:=160) (n:=32) (m:=28) (z:=2801) (w:=(-27602)) p11449x5_6 p11449x6_7
private theorem p11449x3_7 : Sum (page 11449) 96 124 42773 := join (a:=96) (n:=64) (m:=60) (z:=67574) (w:=(-24801)) p11449x3_5 p11449x5_7
private theorem p11449x0_7 : Sum (page 11449) 0 220 (-24439) := join (a:=0) (n:=96) (m:=124) (z:=(-67212)) (w:=42773) p11449x0_3 p11449x3_7
private theorem r11449 : Mixed 11449 11450 := rect_one (certify (K:=387) (blocks:=220) (s:=(-1489)) (t:=(-24439)) (by decide +kernel) s11449x0_3 p11449x0_7 (by decide +kernel))
private theorem g11449 : Mixed 11450 11467 := from_sparse (skip_interval (n:=17) (w:=0x2028200602248100e02049000a02068100602) (by decide +kernel))
private theorem s11467x0_1 : Sum (candidate 11467) 1 192 (-342) := checked (by decide +kernel)
private theorem s11467x1_2 : Sum (candidate 11467) 193 192 (-823) := checked (by decide +kernel)
private theorem s11467x2_3 : Sum (candidate 11467) 385 4 (-273) := checked (by decide +kernel)
private theorem s11467x1_3 : Sum (candidate 11467) 193 196 (-1096) := join (a:=193) (n:=192) (m:=4) (z:=(-823)) (w:=(-273)) s11467x1_2 s11467x2_3
private theorem s11467x0_3 : Sum (candidate 11467) 1 388 (-1438) := join (a:=1) (n:=192) (m:=196) (z:=(-342)) (w:=(-1096)) s11467x0_1 s11467x1_3
private theorem p11467x0_1 : Sum (page 11467) 0 32 80330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11467x1_2 : Sum (page 11467) 32 32 (-64682) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11467x2_3 : Sum (page 11467) 64 32 (-82750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11467x1_3 : Sum (page 11467) 32 64 (-147432) := join (a:=32) (n:=32) (m:=32) (z:=(-64682)) (w:=(-82750)) p11467x1_2 p11467x2_3
private theorem p11467x0_3 : Sum (page 11467) 0 96 (-67102) := join (a:=0) (n:=32) (m:=64) (z:=80330) (w:=(-147432)) p11467x0_1 p11467x1_3
private theorem p11467x3_4 : Sum (page 11467) 96 32 58591 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11467x4_5 : Sum (page 11467) 128 32 8741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11467x3_5 : Sum (page 11467) 96 64 67332 := join (a:=96) (n:=32) (m:=32) (z:=58591) (w:=8741) p11467x3_4 p11467x4_5
private theorem p11467x5_6 : Sum (page 11467) 160 32 2791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11467x6_7 : Sum (page 11467) 192 27 (-33398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11467x5_7 : Sum (page 11467) 160 59 (-30607) := join (a:=160) (n:=32) (m:=27) (z:=2791) (w:=(-33398)) p11467x5_6 p11467x6_7
private theorem p11467x3_7 : Sum (page 11467) 96 123 36725 := join (a:=96) (n:=64) (m:=59) (z:=67332) (w:=(-30607)) p11467x3_5 p11467x5_7
private theorem p11467x0_7 : Sum (page 11467) 0 219 (-30377) := join (a:=0) (n:=96) (m:=123) (z:=(-67102)) (w:=36725) p11467x0_3 p11467x3_7
private theorem r11467 : Mixed 11467 11468 := rect_one (certify (K:=388) (blocks:=219) (s:=(-1438)) (t:=(-30377)) (by decide +kernel) s11467x0_3 p11467x0_7 (by decide +kernel))
private theorem g11467 : Mixed 11468 11471 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s11471x0_1 : Sum (candidate 11471) 1 192 (-324) := checked (by decide +kernel)
private theorem s11471x1_2 : Sum (candidate 11471) 193 192 (-939) := checked (by decide +kernel)
private theorem s11471x2_3 : Sum (candidate 11471) 385 4 (-276) := checked (by decide +kernel)
private theorem s11471x1_3 : Sum (candidate 11471) 193 196 (-1215) := join (a:=193) (n:=192) (m:=4) (z:=(-939)) (w:=(-276)) s11471x1_2 s11471x2_3
private theorem s11471x0_3 : Sum (candidate 11471) 1 388 (-1539) := join (a:=1) (n:=192) (m:=196) (z:=(-324)) (w:=(-1215)) s11471x0_1 s11471x1_3
private theorem p11471x0_1 : Sum (page 11471) 0 32 80309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11471x1_2 : Sum (page 11471) 32 32 (-64722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11471x2_3 : Sum (page 11471) 64 32 (-82596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11471x1_3 : Sum (page 11471) 32 64 (-147318) := join (a:=32) (n:=32) (m:=32) (z:=(-64722)) (w:=(-82596)) p11471x1_2 p11471x2_3
private theorem p11471x0_3 : Sum (page 11471) 0 96 (-67009) := join (a:=0) (n:=32) (m:=64) (z:=80309) (w:=(-147318)) p11471x0_1 p11471x1_3
private theorem p11471x3_4 : Sum (page 11471) 96 32 58582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11471x4_5 : Sum (page 11471) 128 32 8702 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11471x3_5 : Sum (page 11471) 96 64 67284 := join (a:=96) (n:=32) (m:=32) (z:=58582) (w:=8702) p11471x3_4 p11471x4_5
private theorem p11471x5_6 : Sum (page 11471) 160 32 2855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11471x6_7 : Sum (page 11471) 192 27 (-33406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11471x5_7 : Sum (page 11471) 160 59 (-30551) := join (a:=160) (n:=32) (m:=27) (z:=2855) (w:=(-33406)) p11471x5_6 p11471x6_7
private theorem p11471x3_7 : Sum (page 11471) 96 123 36733 := join (a:=96) (n:=64) (m:=59) (z:=67284) (w:=(-30551)) p11471x3_5 p11471x5_7
private theorem p11471x0_7 : Sum (page 11471) 0 219 (-30276) := join (a:=0) (n:=96) (m:=123) (z:=(-67009)) (w:=36733) p11471x0_3 p11471x3_7
private theorem r11471 : Mixed 11471 11472 := rect_one (certify (K:=388) (blocks:=219) (s:=(-1539)) (t:=(-30276)) (by decide +kernel) s11471x0_3 p11471x0_7 (by decide +kernel))
private theorem g11471 : Mixed 11472 11483 := from_sparse (skip_interval (n:=11) (w:=0x80608068082e040d8080e10) (by decide +kernel))
private theorem s11483x0_1 : Sum (candidate 11483) 1 192 (-705) := checked (by decide +kernel)
private theorem s11483x1_2 : Sum (candidate 11483) 193 192 (-585) := checked (by decide +kernel)
private theorem s11483x2_3 : Sum (candidate 11483) 385 4 (-301) := checked (by decide +kernel)
private theorem s11483x1_3 : Sum (candidate 11483) 193 196 (-886) := join (a:=193) (n:=192) (m:=4) (z:=(-585)) (w:=(-301)) s11483x1_2 s11483x2_3
private theorem s11483x0_3 : Sum (candidate 11483) 1 388 (-1591) := join (a:=1) (n:=192) (m:=196) (z:=(-705)) (w:=(-886)) s11483x0_1 s11483x1_3
private theorem p11483x0_1 : Sum (page 11483) 0 32 80201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11483x1_2 : Sum (page 11483) 32 32 (-64547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11483x2_3 : Sum (page 11483) 64 32 (-82545) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11483x1_3 : Sum (page 11483) 32 64 (-147092) := join (a:=32) (n:=32) (m:=32) (z:=(-64547)) (w:=(-82545)) p11483x1_2 p11483x2_3
private theorem p11483x0_3 : Sum (page 11483) 0 96 (-66891) := join (a:=0) (n:=32) (m:=64) (z:=80201) (w:=(-147092)) p11483x0_1 p11483x1_3
private theorem p11483x3_4 : Sum (page 11483) 96 32 58459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11483x4_5 : Sum (page 11483) 128 32 8719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11483x3_5 : Sum (page 11483) 96 64 67178 := join (a:=96) (n:=32) (m:=32) (z:=58459) (w:=8719) p11483x3_4 p11483x4_5
private theorem p11483x5_6 : Sum (page 11483) 160 32 2793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11483x6_7 : Sum (page 11483) 192 27 (-33304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11483x5_7 : Sum (page 11483) 160 59 (-30511) := join (a:=160) (n:=32) (m:=27) (z:=2793) (w:=(-33304)) p11483x5_6 p11483x6_7
private theorem p11483x3_7 : Sum (page 11483) 96 123 36667 := join (a:=96) (n:=64) (m:=59) (z:=67178) (w:=(-30511)) p11483x3_5 p11483x5_7
private theorem p11483x0_7 : Sum (page 11483) 0 219 (-30224) := join (a:=0) (n:=96) (m:=123) (z:=(-66891)) (w:=36667) p11483x0_3 p11483x3_7
private theorem r11483 : Mixed 11483 11484 := rect_one (certify (K:=388) (blocks:=219) (s:=(-1591)) (t:=(-30224)) (by decide +kernel) s11483x0_3 p11483x0_7 (by decide +kernel))
private theorem g11483 : Mixed 11484 11489 := from_sparse (skip_interval (n:=5) (w:=0x20018080a04) (by decide +kernel))
private theorem s11489x0_1 : Sum (candidate 11489) 1 192 (-553) := checked (by decide +kernel)
private theorem s11489x1_2 : Sum (candidate 11489) 193 192 (-766) := checked (by decide +kernel)
private theorem s11489x2_3 : Sum (candidate 11489) 385 4 (-305) := checked (by decide +kernel)
private theorem s11489x1_3 : Sum (candidate 11489) 193 196 (-1071) := join (a:=193) (n:=192) (m:=4) (z:=(-766)) (w:=(-305)) s11489x1_2 s11489x2_3
private theorem s11489x0_3 : Sum (candidate 11489) 1 388 (-1624) := join (a:=1) (n:=192) (m:=196) (z:=(-553)) (w:=(-1071)) s11489x0_1 s11489x1_3
private theorem p11489x0_1 : Sum (page 11489) 0 32 80160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11489x1_2 : Sum (page 11489) 32 32 (-64630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11489x2_3 : Sum (page 11489) 64 32 (-82519) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11489x1_3 : Sum (page 11489) 32 64 (-147149) := join (a:=32) (n:=32) (m:=32) (z:=(-64630)) (w:=(-82519)) p11489x1_2 p11489x2_3
private theorem p11489x0_3 : Sum (page 11489) 0 96 (-66989) := join (a:=0) (n:=32) (m:=64) (z:=80160) (w:=(-147149)) p11489x0_1 p11489x1_3
private theorem p11489x3_4 : Sum (page 11489) 96 32 58565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11489x4_5 : Sum (page 11489) 128 32 8760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11489x3_5 : Sum (page 11489) 96 64 67325 := join (a:=96) (n:=32) (m:=32) (z:=58565) (w:=8760) p11489x3_4 p11489x4_5
private theorem p11489x5_6 : Sum (page 11489) 160 32 2811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11489x6_7 : Sum (page 11489) 192 27 (-33338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11489x5_7 : Sum (page 11489) 160 59 (-30527) := join (a:=160) (n:=32) (m:=27) (z:=2811) (w:=(-33338)) p11489x5_6 p11489x6_7
private theorem p11489x3_7 : Sum (page 11489) 96 123 36798 := join (a:=96) (n:=64) (m:=59) (z:=67325) (w:=(-30527)) p11489x3_5 p11489x5_7
private theorem p11489x0_7 : Sum (page 11489) 0 219 (-30191) := join (a:=0) (n:=96) (m:=123) (z:=(-66989)) (w:=36798) p11489x0_3 p11489x3_7
private theorem r11489 : Mixed 11489 11490 := rect_one (certify (K:=388) (blocks:=219) (s:=(-1624)) (t:=(-30191)) (by decide +kernel) s11489x0_3 p11489x0_7 (by decide +kernel))
private theorem g11489 : Mixed 11490 11491 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s11491x0_1 : Sum (candidate 11491) 1 192 (-469) := checked (by decide +kernel)
private theorem s11491x1_2 : Sum (candidate 11491) 193 192 (-927) := checked (by decide +kernel)
private theorem s11491x2_3 : Sum (candidate 11491) 385 4 (-305) := checked (by decide +kernel)
private theorem s11491x1_3 : Sum (candidate 11491) 193 196 (-1232) := join (a:=193) (n:=192) (m:=4) (z:=(-927)) (w:=(-305)) s11491x1_2 s11491x2_3
private theorem s11491x0_3 : Sum (candidate 11491) 1 388 (-1701) := join (a:=1) (n:=192) (m:=196) (z:=(-469)) (w:=(-1232)) s11491x0_1 s11491x1_3
private theorem p11491x0_1 : Sum (page 11491) 0 32 80171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11491x1_2 : Sum (page 11491) 32 32 (-64504) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11491x2_3 : Sum (page 11491) 64 32 (-82455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11491x1_3 : Sum (page 11491) 32 64 (-146959) := join (a:=32) (n:=32) (m:=32) (z:=(-64504)) (w:=(-82455)) p11491x1_2 p11491x2_3
private theorem p11491x0_3 : Sum (page 11491) 0 96 (-66788) := join (a:=0) (n:=32) (m:=64) (z:=80171) (w:=(-146959)) p11491x0_1 p11491x1_3
private theorem p11491x3_4 : Sum (page 11491) 96 32 58573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11491x4_5 : Sum (page 11491) 128 32 8629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11491x3_5 : Sum (page 11491) 96 64 67202 := join (a:=96) (n:=32) (m:=32) (z:=58573) (w:=8629) p11491x3_4 p11491x4_5
private theorem p11491x5_6 : Sum (page 11491) 160 32 2781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11491x6_7 : Sum (page 11491) 192 27 (-33309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p11491x5_7 : Sum (page 11491) 160 59 (-30528) := join (a:=160) (n:=32) (m:=27) (z:=2781) (w:=(-33309)) p11491x5_6 p11491x6_7
private theorem p11491x3_7 : Sum (page 11491) 96 123 36674 := join (a:=96) (n:=64) (m:=59) (z:=67202) (w:=(-30528)) p11491x3_5 p11491x5_7
private theorem p11491x0_7 : Sum (page 11491) 0 219 (-30114) := join (a:=0) (n:=96) (m:=123) (z:=(-66788)) (w:=36674) p11491x0_3 p11491x3_7
private theorem r11491 : Mixed 11491 11492 := rect_one (certify (K:=388) (blocks:=219) (s:=(-1701)) (t:=(-30114)) (by decide +kernel) s11491x0_3 p11491x0_7 (by decide +kernel))
private theorem g11491 : Mixed 11492 11497 := from_sparse (skip_interval (n:=5) (w:=0x8028081204) (by decide +kernel))
private theorem h0_1 : Mixed 11059 11060 := r11059
private theorem h1_2 : Mixed 11060 11069 := g11059
private theorem h2_3 : Mixed 11069 11070 := r11069
private theorem h1_3 : Mixed 11060 11070 := mixed_join (b:=11069) h1_2 h2_3
private theorem h0_3 : Mixed 11059 11070 := mixed_join (b:=11060) h0_1 h1_3
private theorem h3_4 : Mixed 11070 11071 := g11069
private theorem h4_5 : Mixed 11071 11072 := r11071
private theorem h5_6 : Mixed 11072 11083 := g11071
private theorem h4_6 : Mixed 11071 11083 := mixed_join (b:=11072) h4_5 h5_6
private theorem h3_6 : Mixed 11070 11083 := mixed_join (b:=11071) h3_4 h4_6
private theorem h0_6 : Mixed 11059 11083 := mixed_join (b:=11070) h0_3 h3_6
private theorem h6_7 : Mixed 11083 11084 := r11083
private theorem h7_8 : Mixed 11084 11087 := g11083
private theorem h8_9 : Mixed 11087 11088 := r11087
private theorem h7_9 : Mixed 11084 11088 := mixed_join (b:=11087) h7_8 h8_9
private theorem h6_9 : Mixed 11083 11088 := mixed_join (b:=11084) h6_7 h7_9
private theorem h9_10 : Mixed 11088 11093 := g11087
private theorem h10_11 : Mixed 11093 11094 := r11093
private theorem h11_12 : Mixed 11094 11113 := g11093
private theorem h10_12 : Mixed 11093 11113 := mixed_join (b:=11094) h10_11 h11_12
private theorem h9_12 : Mixed 11088 11113 := mixed_join (b:=11093) h9_10 h10_12
private theorem h6_12 : Mixed 11083 11113 := mixed_join (b:=11088) h6_9 h9_12
private theorem h0_12 : Mixed 11059 11113 := mixed_join (b:=11083) h0_6 h6_12
private theorem h12_13 : Mixed 11113 11114 := r11113
private theorem h13_14 : Mixed 11114 11117 := g11113
private theorem h14_15 : Mixed 11117 11118 := r11117
private theorem h13_15 : Mixed 11114 11118 := mixed_join (b:=11117) h13_14 h14_15
private theorem h12_15 : Mixed 11113 11118 := mixed_join (b:=11114) h12_13 h13_15
private theorem h15_16 : Mixed 11118 11119 := g11117
private theorem h16_17 : Mixed 11119 11120 := r11119
private theorem h17_18 : Mixed 11120 11131 := g11119
private theorem h16_18 : Mixed 11119 11131 := mixed_join (b:=11120) h16_17 h17_18
private theorem h15_18 : Mixed 11118 11131 := mixed_join (b:=11119) h15_16 h16_18
private theorem h12_18 : Mixed 11113 11131 := mixed_join (b:=11118) h12_15 h15_18
private theorem h18_19 : Mixed 11131 11132 := r11131
private theorem h19_20 : Mixed 11132 11149 := g11131
private theorem h20_21 : Mixed 11149 11150 := r11149
private theorem h19_21 : Mixed 11132 11150 := mixed_join (b:=11149) h19_20 h20_21
private theorem h18_21 : Mixed 11131 11150 := mixed_join (b:=11132) h18_19 h19_21
private theorem h21_22 : Mixed 11150 11159 := g11149
private theorem h22_23 : Mixed 11159 11160 := r11159
private theorem h23_24 : Mixed 11160 11161 := g11159
private theorem h22_24 : Mixed 11159 11161 := mixed_join (b:=11160) h22_23 h23_24
private theorem h21_24 : Mixed 11150 11161 := mixed_join (b:=11159) h21_22 h22_24
private theorem h18_24 : Mixed 11131 11161 := mixed_join (b:=11150) h18_21 h21_24
private theorem h12_24 : Mixed 11113 11161 := mixed_join (b:=11131) h12_18 h18_24
private theorem h0_24 : Mixed 11059 11161 := mixed_join (b:=11113) h0_12 h12_24
private theorem h24_25 : Mixed 11161 11162 := r11161
private theorem h25_26 : Mixed 11162 11171 := g11161
private theorem h26_27 : Mixed 11171 11172 := r11171
private theorem h25_27 : Mixed 11162 11172 := mixed_join (b:=11171) h25_26 h26_27
private theorem h24_27 : Mixed 11161 11172 := mixed_join (b:=11162) h24_25 h25_27
private theorem h27_28 : Mixed 11172 11173 := g11171
private theorem h28_29 : Mixed 11173 11174 := r11173
private theorem h29_30 : Mixed 11174 11177 := g11173
private theorem h28_30 : Mixed 11173 11177 := mixed_join (b:=11174) h28_29 h29_30
private theorem h27_30 : Mixed 11172 11177 := mixed_join (b:=11173) h27_28 h28_30
private theorem h24_30 : Mixed 11161 11177 := mixed_join (b:=11172) h24_27 h27_30
private theorem h30_31 : Mixed 11177 11178 := r11177
private theorem h31_32 : Mixed 11178 11197 := g11177
private theorem h32_33 : Mixed 11197 11198 := r11197
private theorem h31_33 : Mixed 11178 11198 := mixed_join (b:=11197) h31_32 h32_33
private theorem h30_33 : Mixed 11177 11198 := mixed_join (b:=11178) h30_31 h31_33
private theorem h33_34 : Mixed 11198 11213 := g11197
private theorem h34_35 : Mixed 11213 11214 := r11213
private theorem h35_36 : Mixed 11214 11239 := g11213
private theorem h34_36 : Mixed 11213 11239 := mixed_join (b:=11214) h34_35 h35_36
private theorem h33_36 : Mixed 11198 11239 := mixed_join (b:=11213) h33_34 h34_36
private theorem h30_36 : Mixed 11177 11239 := mixed_join (b:=11198) h30_33 h33_36
private theorem h24_36 : Mixed 11161 11239 := mixed_join (b:=11177) h24_30 h30_36
private theorem h36_37 : Mixed 11239 11240 := r11239
private theorem h37_38 : Mixed 11240 11243 := g11239
private theorem h38_39 : Mixed 11243 11244 := r11243
private theorem h37_39 : Mixed 11240 11244 := mixed_join (b:=11243) h37_38 h38_39
private theorem h36_39 : Mixed 11239 11244 := mixed_join (b:=11240) h36_37 h37_39
private theorem h39_40 : Mixed 11244 11251 := g11243
private theorem h40_41 : Mixed 11251 11252 := r11251
private theorem h41_42 : Mixed 11252 11257 := g11251
private theorem h40_42 : Mixed 11251 11257 := mixed_join (b:=11252) h40_41 h41_42
private theorem h39_42 : Mixed 11244 11257 := mixed_join (b:=11251) h39_40 h40_42
private theorem h36_42 : Mixed 11239 11257 := mixed_join (b:=11244) h36_39 h39_42
private theorem h42_43 : Mixed 11257 11258 := r11257
private theorem h43_44 : Mixed 11258 11261 := g11257
private theorem h44_45 : Mixed 11261 11262 := r11261
private theorem h43_45 : Mixed 11258 11262 := mixed_join (b:=11261) h43_44 h44_45
private theorem h42_45 : Mixed 11257 11262 := mixed_join (b:=11258) h42_43 h43_45
private theorem h45_46 : Mixed 11262 11273 := g11261
private theorem h46_47 : Mixed 11273 11274 := r11273
private theorem h47_48 : Mixed 11274 11279 := g11273
private theorem h46_48 : Mixed 11273 11279 := mixed_join (b:=11274) h46_47 h47_48
private theorem h45_48 : Mixed 11262 11279 := mixed_join (b:=11273) h45_46 h46_48
private theorem h42_48 : Mixed 11257 11279 := mixed_join (b:=11262) h42_45 h45_48
private theorem h36_48 : Mixed 11239 11279 := mixed_join (b:=11257) h36_42 h42_48
private theorem h24_48 : Mixed 11161 11279 := mixed_join (b:=11239) h24_36 h36_48
private theorem h0_48 : Mixed 11059 11279 := mixed_join (b:=11161) h0_24 h24_48
private theorem h48_49 : Mixed 11279 11280 := r11279
private theorem h49_50 : Mixed 11280 11287 := g11279
private theorem h50_51 : Mixed 11287 11288 := r11287
private theorem h49_51 : Mixed 11280 11288 := mixed_join (b:=11287) h49_50 h50_51
private theorem h48_51 : Mixed 11279 11288 := mixed_join (b:=11280) h48_49 h49_51
private theorem h51_52 : Mixed 11288 11299 := g11287
private theorem h52_53 : Mixed 11299 11300 := r11299
private theorem h53_54 : Mixed 11300 11311 := g11299
private theorem h52_54 : Mixed 11299 11311 := mixed_join (b:=11300) h52_53 h53_54
private theorem h51_54 : Mixed 11288 11311 := mixed_join (b:=11299) h51_52 h52_54
private theorem h48_54 : Mixed 11279 11311 := mixed_join (b:=11288) h48_51 h51_54
private theorem h54_55 : Mixed 11311 11312 := r11311
private theorem h55_56 : Mixed 11312 11317 := g11311
private theorem h56_57 : Mixed 11317 11318 := r11317
private theorem h55_57 : Mixed 11312 11318 := mixed_join (b:=11317) h55_56 h56_57
private theorem h54_57 : Mixed 11311 11318 := mixed_join (b:=11312) h54_55 h55_57
private theorem h57_58 : Mixed 11318 11321 := g11317
private theorem h58_59 : Mixed 11321 11322 := r11321
private theorem h59_60 : Mixed 11322 11329 := g11321
private theorem h58_60 : Mixed 11321 11329 := mixed_join (b:=11322) h58_59 h59_60
private theorem h57_60 : Mixed 11318 11329 := mixed_join (b:=11321) h57_58 h58_60
private theorem h54_60 : Mixed 11311 11329 := mixed_join (b:=11318) h54_57 h57_60
private theorem h48_60 : Mixed 11279 11329 := mixed_join (b:=11311) h48_54 h54_60
private theorem h60_61 : Mixed 11329 11330 := r11329
private theorem h61_62 : Mixed 11330 11351 := g11329
private theorem h62_63 : Mixed 11351 11352 := r11351
private theorem h61_63 : Mixed 11330 11352 := mixed_join (b:=11351) h61_62 h62_63
private theorem h60_63 : Mixed 11329 11352 := mixed_join (b:=11330) h60_61 h61_63
private theorem h63_64 : Mixed 11352 11353 := g11351
private theorem h64_65 : Mixed 11353 11354 := r11353
private theorem h65_66 : Mixed 11354 11369 := g11353
private theorem h64_66 : Mixed 11353 11369 := mixed_join (b:=11354) h64_65 h65_66
private theorem h63_66 : Mixed 11352 11369 := mixed_join (b:=11353) h63_64 h64_66
private theorem h60_66 : Mixed 11329 11369 := mixed_join (b:=11352) h60_63 h63_66
private theorem h66_67 : Mixed 11369 11370 := r11369
private theorem h67_68 : Mixed 11370 11383 := g11369
private theorem h68_69 : Mixed 11383 11384 := r11383
private theorem h67_69 : Mixed 11370 11384 := mixed_join (b:=11383) h67_68 h68_69
private theorem h66_69 : Mixed 11369 11384 := mixed_join (b:=11370) h66_67 h67_69
private theorem h69_70 : Mixed 11384 11393 := g11383
private theorem h70_71 : Mixed 11393 11394 := r11393
private theorem h71_72 : Mixed 11394 11399 := g11393
private theorem h70_72 : Mixed 11393 11399 := mixed_join (b:=11394) h70_71 h71_72
private theorem h69_72 : Mixed 11384 11399 := mixed_join (b:=11393) h69_70 h70_72
private theorem h66_72 : Mixed 11369 11399 := mixed_join (b:=11384) h66_69 h69_72
private theorem h60_72 : Mixed 11329 11399 := mixed_join (b:=11369) h60_66 h66_72
private theorem h48_72 : Mixed 11279 11399 := mixed_join (b:=11329) h48_60 h60_72
private theorem h72_73 : Mixed 11399 11400 := r11399
private theorem h73_74 : Mixed 11400 11411 := g11399
private theorem h74_75 : Mixed 11411 11412 := r11411
private theorem h73_75 : Mixed 11400 11412 := mixed_join (b:=11411) h73_74 h74_75
private theorem h72_75 : Mixed 11399 11412 := mixed_join (b:=11400) h72_73 h73_75
private theorem h75_76 : Mixed 11412 11423 := g11411
private theorem h76_77 : Mixed 11423 11424 := r11423
private theorem h77_78 : Mixed 11424 11437 := g11423
private theorem h76_78 : Mixed 11423 11437 := mixed_join (b:=11424) h76_77 h77_78
private theorem h75_78 : Mixed 11412 11437 := mixed_join (b:=11423) h75_76 h76_78
private theorem h72_78 : Mixed 11399 11437 := mixed_join (b:=11412) h72_75 h75_78
private theorem h78_79 : Mixed 11437 11438 := r11437
private theorem h79_80 : Mixed 11438 11443 := g11437
private theorem h80_81 : Mixed 11443 11444 := r11443
private theorem h79_81 : Mixed 11438 11444 := mixed_join (b:=11443) h79_80 h80_81
private theorem h78_81 : Mixed 11437 11444 := mixed_join (b:=11438) h78_79 h79_81
private theorem h81_82 : Mixed 11444 11447 := g11443
private theorem h82_83 : Mixed 11447 11448 := r11447
private theorem h83_84 : Mixed 11448 11449 := g11447
private theorem h82_84 : Mixed 11447 11449 := mixed_join (b:=11448) h82_83 h83_84
private theorem h81_84 : Mixed 11444 11449 := mixed_join (b:=11447) h81_82 h82_84
private theorem h78_84 : Mixed 11437 11449 := mixed_join (b:=11444) h78_81 h81_84
private theorem h72_84 : Mixed 11399 11449 := mixed_join (b:=11437) h72_78 h78_84
private theorem h84_85 : Mixed 11449 11450 := r11449
private theorem h85_86 : Mixed 11450 11467 := g11449
private theorem h86_87 : Mixed 11467 11468 := r11467
private theorem h85_87 : Mixed 11450 11468 := mixed_join (b:=11467) h85_86 h86_87
private theorem h84_87 : Mixed 11449 11468 := mixed_join (b:=11450) h84_85 h85_87
private theorem h87_88 : Mixed 11468 11471 := g11467
private theorem h88_89 : Mixed 11471 11472 := r11471
private theorem h89_90 : Mixed 11472 11483 := g11471
private theorem h88_90 : Mixed 11471 11483 := mixed_join (b:=11472) h88_89 h89_90
private theorem h87_90 : Mixed 11468 11483 := mixed_join (b:=11471) h87_88 h88_90
private theorem h84_90 : Mixed 11449 11483 := mixed_join (b:=11468) h84_87 h87_90
private theorem h90_91 : Mixed 11483 11484 := r11483
private theorem h91_92 : Mixed 11484 11489 := g11483
private theorem h92_93 : Mixed 11489 11490 := r11489
private theorem h91_93 : Mixed 11484 11490 := mixed_join (b:=11489) h91_92 h92_93
private theorem h90_93 : Mixed 11483 11490 := mixed_join (b:=11484) h90_91 h91_93
private theorem h93_94 : Mixed 11490 11491 := g11489
private theorem h94_95 : Mixed 11491 11492 := r11491
private theorem h95_96 : Mixed 11492 11497 := g11491
private theorem h94_96 : Mixed 11491 11497 := mixed_join (b:=11492) h94_95 h95_96
private theorem h93_96 : Mixed 11490 11497 := mixed_join (b:=11491) h93_94 h94_96
private theorem h90_96 : Mixed 11483 11497 := mixed_join (b:=11490) h90_93 h93_96
private theorem h84_96 : Mixed 11449 11497 := mixed_join (b:=11483) h84_90 h90_96
private theorem h72_96 : Mixed 11399 11497 := mixed_join (b:=11449) h72_84 h84_96
private theorem h48_96 : Mixed 11279 11497 := mixed_join (b:=11399) h48_72 h72_96
private theorem h0_96 : Mixed 11059 11497 := mixed_join (b:=11279) h0_48 h48_96
public theorem rows : Mixed 11059 11497 := h0_96
end ButheNumeric.Rect.RectGroup029
