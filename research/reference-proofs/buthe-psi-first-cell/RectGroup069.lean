module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup069
private theorem s29917x0_1 : Sum (candidate 29917) 1 192 200 := checked (by decide +kernel)
private theorem s29917x1_2 : Sum (candidate 29917) 193 48 (-1498) := checked (by decide +kernel)
private theorem s29917x0_2 : Sum (candidate 29917) 1 240 (-1298) := join (a:=1) (n:=192) (m:=48) (z:=200) (w:=(-1498)) s29917x0_1 s29917x1_2
private theorem p29917x0_1 : Sum (page 29917) 0 32 30771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29917x1_2 : Sum (page 29917) 32 32 (-24798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29917x0_2 : Sum (page 29917) 0 64 5973 := join (a:=0) (n:=32) (m:=32) (z:=30771) (w:=(-24798)) p29917x0_1 p29917x1_2
private theorem p29917x2_3 : Sum (page 29917) 64 32 (-31678) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29917x3_4 : Sum (page 29917) 96 32 22406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29917x4_5 : Sum (page 29917) 128 8 (-18202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29917x3_5 : Sum (page 29917) 96 40 4204 := join (a:=96) (n:=32) (m:=8) (z:=22406) (w:=(-18202)) p29917x3_4 p29917x4_5
private theorem p29917x2_5 : Sum (page 29917) 64 72 (-27474) := join (a:=64) (n:=32) (m:=40) (z:=(-31678)) (w:=4204) p29917x2_3 p29917x3_5
private theorem p29917x0_5 : Sum (page 29917) 0 136 (-21501) := join (a:=0) (n:=64) (m:=72) (z:=5973) (w:=(-27474)) p29917x0_2 p29917x2_5
private theorem r29917 : Mixed 29917 29918 := rect_one (certify (K:=240) (blocks:=136) (s:=(-1298)) (t:=(-21501)) (by decide +kernel) s29917x0_2 p29917x0_5 (by decide +kernel))
private theorem g29917 : Mixed 29918 29921 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s29921x0_1 : Sum (candidate 29921) 1 192 151 := checked (by decide +kernel)
private theorem s29921x1_2 : Sum (candidate 29921) 193 47 (-1408) := checked (by decide +kernel)
private theorem s29921x0_2 : Sum (candidate 29921) 1 239 (-1257) := join (a:=1) (n:=192) (m:=47) (z:=151) (w:=(-1408)) s29921x0_1 s29921x1_2
private theorem p29921x0_1 : Sum (page 29921) 0 32 30769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29921x1_2 : Sum (page 29921) 32 32 (-24769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29921x0_2 : Sum (page 29921) 0 64 6000 := join (a:=0) (n:=32) (m:=32) (z:=30769) (w:=(-24769)) p29921x0_1 p29921x1_2
private theorem p29921x2_3 : Sum (page 29921) 64 32 (-31670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29921x3_4 : Sum (page 29921) 96 32 22419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29921x4_5 : Sum (page 29921) 128 8 (-18196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29921x3_5 : Sum (page 29921) 96 40 4223 := join (a:=96) (n:=32) (m:=8) (z:=22419) (w:=(-18196)) p29921x3_4 p29921x4_5
private theorem p29921x2_5 : Sum (page 29921) 64 72 (-27447) := join (a:=64) (n:=32) (m:=40) (z:=(-31670)) (w:=4223) p29921x2_3 p29921x3_5
private theorem p29921x0_5 : Sum (page 29921) 0 136 (-21447) := join (a:=0) (n:=64) (m:=72) (z:=6000) (w:=(-27447)) p29921x0_2 p29921x2_5
private theorem r29921 : Mixed 29921 29922 := rect_one (certify (K:=239) (blocks:=136) (s:=(-1257)) (t:=(-21447)) (by decide +kernel) s29921x0_2 p29921x0_5 (by decide +kernel))
private theorem g29921 : Mixed 29922 29927 := from_sparse (skip_interval (n:=5) (w:=0x2048102e02) (by decide +kernel))
private theorem s29927x0_1 : Sum (candidate 29927) 1 192 109 := checked (by decide +kernel)
private theorem s29927x1_2 : Sum (candidate 29927) 193 47 (-1408) := checked (by decide +kernel)
private theorem s29927x0_2 : Sum (candidate 29927) 1 239 (-1299) := join (a:=1) (n:=192) (m:=47) (z:=109) (w:=(-1408)) s29927x0_1 s29927x1_2
private theorem p29927x0_1 : Sum (page 29927) 0 32 30806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29927x1_2 : Sum (page 29927) 32 32 (-24807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29927x0_2 : Sum (page 29927) 0 64 5999 := join (a:=0) (n:=32) (m:=32) (z:=30806) (w:=(-24807)) p29927x0_1 p29927x1_2
private theorem p29927x2_3 : Sum (page 29927) 64 32 (-31639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29927x3_4 : Sum (page 29927) 96 32 22440 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29927x4_5 : Sum (page 29927) 128 8 (-18205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29927x3_5 : Sum (page 29927) 96 40 4235 := join (a:=96) (n:=32) (m:=8) (z:=22440) (w:=(-18205)) p29927x3_4 p29927x4_5
private theorem p29927x2_5 : Sum (page 29927) 64 72 (-27404) := join (a:=64) (n:=32) (m:=40) (z:=(-31639)) (w:=4235) p29927x2_3 p29927x3_5
private theorem p29927x0_5 : Sum (page 29927) 0 136 (-21405) := join (a:=0) (n:=64) (m:=72) (z:=5999) (w:=(-27404)) p29927x0_2 p29927x2_5
private theorem r29927 : Mixed 29927 29928 := rect_one (certify (K:=239) (blocks:=136) (s:=(-1299)) (t:=(-21405)) (by decide +kernel) s29927x0_2 p29927x0_5 (by decide +kernel))
private theorem g29927 : Mixed 29928 29929 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s29929x0_1 : Sum (candidate 29929) 1 192 78 := checked (by decide +kernel)
private theorem s29929x1_2 : Sum (candidate 29929) 193 47 (-1430) := checked (by decide +kernel)
private theorem s29929x0_2 : Sum (candidate 29929) 1 239 (-1352) := join (a:=1) (n:=192) (m:=47) (z:=78) (w:=(-1430)) s29929x0_1 s29929x1_2
private theorem p29929x0_1 : Sum (page 29929) 0 32 30795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29929x1_2 : Sum (page 29929) 32 32 (-24801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29929x0_2 : Sum (page 29929) 0 64 5994 := join (a:=0) (n:=32) (m:=32) (z:=30795) (w:=(-24801)) p29929x0_1 p29929x1_2
private theorem p29929x2_3 : Sum (page 29929) 64 32 (-31622) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29929x3_4 : Sum (page 29929) 96 32 22468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29929x4_5 : Sum (page 29929) 128 8 (-18192) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29929x3_5 : Sum (page 29929) 96 40 4276 := join (a:=96) (n:=32) (m:=8) (z:=22468) (w:=(-18192)) p29929x3_4 p29929x4_5
private theorem p29929x2_5 : Sum (page 29929) 64 72 (-27346) := join (a:=64) (n:=32) (m:=40) (z:=(-31622)) (w:=4276) p29929x2_3 p29929x3_5
private theorem p29929x0_5 : Sum (page 29929) 0 136 (-21352) := join (a:=0) (n:=64) (m:=72) (z:=5994) (w:=(-27346)) p29929x0_2 p29929x2_5
private theorem r29929 : Mixed 29929 29930 := rect_one (certify (K:=239) (blocks:=136) (s:=(-1352)) (t:=(-21352)) (by decide +kernel) s29929x0_2 p29929x0_5 (by decide +kernel))
private theorem g29929 : Mixed 29930 29947 := from_sparse (skip_interval (n:=17) (w:=0x2028203602278106202018400a02128100602) (by decide +kernel))
private theorem s29947x0_1 : Sum (candidate 29947) 1 192 134 := checked (by decide +kernel)
private theorem s29947x1_2 : Sum (candidate 29947) 193 47 (-1535) := checked (by decide +kernel)
private theorem s29947x0_2 : Sum (candidate 29947) 1 239 (-1401) := join (a:=1) (n:=192) (m:=47) (z:=134) (w:=(-1535)) s29947x0_1 s29947x1_2
private theorem p29947x0_1 : Sum (page 29947) 0 32 30761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29947x1_2 : Sum (page 29947) 32 32 (-24782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29947x0_2 : Sum (page 29947) 0 64 5979 := join (a:=0) (n:=32) (m:=32) (z:=30761) (w:=(-24782)) p29947x0_1 p29947x1_2
private theorem p29947x2_3 : Sum (page 29947) 64 32 (-31658) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29947x3_4 : Sum (page 29947) 96 32 22503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29947x4_5 : Sum (page 29947) 128 8 (-18127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29947x3_5 : Sum (page 29947) 96 40 4376 := join (a:=96) (n:=32) (m:=8) (z:=22503) (w:=(-18127)) p29947x3_4 p29947x4_5
private theorem p29947x2_5 : Sum (page 29947) 64 72 (-27282) := join (a:=64) (n:=32) (m:=40) (z:=(-31658)) (w:=4376) p29947x2_3 p29947x3_5
private theorem p29947x0_5 : Sum (page 29947) 0 136 (-21303) := join (a:=0) (n:=64) (m:=72) (z:=5979) (w:=(-27282)) p29947x0_2 p29947x2_5
private theorem r29947 : Mixed 29947 29948 := rect_one (certify (K:=239) (blocks:=136) (s:=(-1401)) (t:=(-21303)) (by decide +kernel) s29947x0_2 p29947x0_5 (by decide +kernel))
private theorem g29947 : Mixed 29948 29959 := from_sparse (skip_interval (n:=11) (w:=0x83a04018080e751e8080604) (by decide +kernel))
private theorem s29959x0_1 : Sum (candidate 29959) 1 192 164 := checked (by decide +kernel)
private theorem s29959x1_2 : Sum (candidate 29959) 193 47 (-1557) := checked (by decide +kernel)
private theorem s29959x0_2 : Sum (candidate 29959) 1 239 (-1393) := join (a:=1) (n:=192) (m:=47) (z:=164) (w:=(-1557)) s29959x0_1 s29959x1_2
private theorem p29959x0_1 : Sum (page 29959) 0 32 30712 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29959x1_2 : Sum (page 29959) 32 32 (-24775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29959x0_2 : Sum (page 29959) 0 64 5937 := join (a:=0) (n:=32) (m:=32) (z:=30712) (w:=(-24775)) p29959x0_1 p29959x1_2
private theorem p29959x2_3 : Sum (page 29959) 64 32 (-31649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29959x3_4 : Sum (page 29959) 96 32 22515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29959x4_5 : Sum (page 29959) 128 8 (-18114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29959x3_5 : Sum (page 29959) 96 40 4401 := join (a:=96) (n:=32) (m:=8) (z:=22515) (w:=(-18114)) p29959x3_4 p29959x4_5
private theorem p29959x2_5 : Sum (page 29959) 64 72 (-27248) := join (a:=64) (n:=32) (m:=40) (z:=(-31649)) (w:=4401) p29959x2_3 p29959x3_5
private theorem p29959x0_5 : Sum (page 29959) 0 136 (-21311) := join (a:=0) (n:=64) (m:=72) (z:=5937) (w:=(-27248)) p29959x0_2 p29959x2_5
private theorem r29959 : Mixed 29959 29960 := rect_one (certify (K:=239) (blocks:=136) (s:=(-1393)) (t:=(-21311)) (by decide +kernel) s29959x0_2 p29959x0_5 (by decide +kernel))
private theorem g29959 : Mixed 29960 29983 := from_sparse (skip_interval (n:=23) (w:=0x80e04048083e080c8080604088082e10018080a04298081208) (by decide +kernel))
private theorem s29983x0_1 : Sum (candidate 29983) 1 192 175 := checked (by decide +kernel)
private theorem s29983x1_2 : Sum (candidate 29983) 193 47 (-1568) := checked (by decide +kernel)
private theorem s29983x0_2 : Sum (candidate 29983) 1 239 (-1393) := join (a:=1) (n:=192) (m:=47) (z:=175) (w:=(-1568)) s29983x0_1 s29983x1_2
private theorem p29983x0_1 : Sum (page 29983) 0 32 30653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29983x1_2 : Sum (page 29983) 32 32 (-24691) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29983x0_2 : Sum (page 29983) 0 64 5962 := join (a:=0) (n:=32) (m:=32) (z:=30653) (w:=(-24691)) p29983x0_1 p29983x1_2
private theorem p29983x2_3 : Sum (page 29983) 64 32 (-31569) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29983x3_4 : Sum (page 29983) 96 32 22400 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29983x4_5 : Sum (page 29983) 128 8 (-18104) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29983x3_5 : Sum (page 29983) 96 40 4296 := join (a:=96) (n:=32) (m:=8) (z:=22400) (w:=(-18104)) p29983x3_4 p29983x4_5
private theorem p29983x2_5 : Sum (page 29983) 64 72 (-27273) := join (a:=64) (n:=32) (m:=40) (z:=(-31569)) (w:=4296) p29983x2_3 p29983x3_5
private theorem p29983x0_5 : Sum (page 29983) 0 136 (-21311) := join (a:=0) (n:=64) (m:=72) (z:=5962) (w:=(-27273)) p29983x0_2 p29983x2_5
private theorem r29983 : Mixed 29983 29984 := rect_one (certify (K:=239) (blocks:=136) (s:=(-1393)) (t:=(-21311)) (by decide +kernel) s29983x0_2 p29983x0_5 (by decide +kernel))
private theorem g29983 : Mixed 29984 29989 := from_sparse (skip_interval (n:=5) (w:=0x44e8080620) (by decide +kernel))
private theorem s29989x0_1 : Sum (candidate 29989) 1 192 207 := checked (by decide +kernel)
private theorem s29989x1_2 : Sum (candidate 29989) 193 47 (-1585) := checked (by decide +kernel)
private theorem s29989x0_2 : Sum (candidate 29989) 1 239 (-1378) := join (a:=1) (n:=192) (m:=47) (z:=207) (w:=(-1585)) s29989x0_1 s29989x1_2
private theorem p29989x0_1 : Sum (page 29989) 0 32 30695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29989x1_2 : Sum (page 29989) 32 32 (-24743) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29989x0_2 : Sum (page 29989) 0 64 5952 := join (a:=0) (n:=32) (m:=32) (z:=30695) (w:=(-24743)) p29989x0_1 p29989x1_2
private theorem p29989x2_3 : Sum (page 29989) 64 32 (-31531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29989x3_4 : Sum (page 29989) 96 32 22366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29989x4_5 : Sum (page 29989) 128 8 (-18113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p29989x3_5 : Sum (page 29989) 96 40 4253 := join (a:=96) (n:=32) (m:=8) (z:=22366) (w:=(-18113)) p29989x3_4 p29989x4_5
private theorem p29989x2_5 : Sum (page 29989) 64 72 (-27278) := join (a:=64) (n:=32) (m:=40) (z:=(-31531)) (w:=4253) p29989x2_3 p29989x3_5
private theorem p29989x0_5 : Sum (page 29989) 0 136 (-21326) := join (a:=0) (n:=64) (m:=72) (z:=5952) (w:=(-27278)) p29989x0_2 p29989x2_5
private theorem r29989 : Mixed 29989 29990 := rect_one (certify (K:=239) (blocks:=136) (s:=(-1378)) (t:=(-21326)) (by decide +kernel) s29989x0_2 p29989x0_5 (by decide +kernel))
private theorem g29989 : Mixed 29990 30011 := from_sparse (skip_interval (n:=21) (w:=0x2018204a020281006020984106020d8100a022c8200602) (by decide +kernel))
private theorem s30011x0_1 : Sum (candidate 30011) 1 192 270 := checked (by decide +kernel)
private theorem s30011x1_2 : Sum (candidate 30011) 193 47 (-1541) := checked (by decide +kernel)
private theorem s30011x0_2 : Sum (candidate 30011) 1 239 (-1271) := join (a:=1) (n:=192) (m:=47) (z:=270) (w:=(-1541)) s30011x0_1 s30011x1_2
private theorem p30011x0_1 : Sum (page 30011) 0 32 30684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30011x1_2 : Sum (page 30011) 32 32 (-24759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30011x0_2 : Sum (page 30011) 0 64 5925 := join (a:=0) (n:=32) (m:=32) (z:=30684) (w:=(-24759)) p30011x0_1 p30011x1_2
private theorem p30011x2_3 : Sum (page 30011) 64 32 (-31574) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30011x3_4 : Sum (page 30011) 96 32 22342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30011x4_5 : Sum (page 30011) 128 8 (-18126) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30011x3_5 : Sum (page 30011) 96 40 4216 := join (a:=96) (n:=32) (m:=8) (z:=22342) (w:=(-18126)) p30011x3_4 p30011x4_5
private theorem p30011x2_5 : Sum (page 30011) 64 72 (-27358) := join (a:=64) (n:=32) (m:=40) (z:=(-31574)) (w:=4216) p30011x2_3 p30011x3_5
private theorem p30011x0_5 : Sum (page 30011) 0 136 (-21433) := join (a:=0) (n:=64) (m:=72) (z:=5925) (w:=(-27358)) p30011x0_2 p30011x2_5
private theorem r30011 : Mixed 30011 30012 := rect_one (certify (K:=239) (blocks:=136) (s:=(-1271)) (t:=(-21433)) (by decide +kernel) s30011x0_2 p30011x0_5 (by decide +kernel))
private theorem g30011 : Mixed 30012 30013 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s30013x0_1 : Sum (candidate 30013) 1 192 314 := checked (by decide +kernel)
private theorem s30013x1_2 : Sum (candidate 30013) 193 47 (-1557) := checked (by decide +kernel)
private theorem s30013x0_2 : Sum (candidate 30013) 1 239 (-1243) := join (a:=1) (n:=192) (m:=47) (z:=314) (w:=(-1557)) s30013x0_1 s30013x1_2
private theorem p30013x0_1 : Sum (page 30013) 0 32 30656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30013x1_2 : Sum (page 30013) 32 32 (-24725) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30013x0_2 : Sum (page 30013) 0 64 5931 := join (a:=0) (n:=32) (m:=32) (z:=30656) (w:=(-24725)) p30013x0_1 p30013x1_2
private theorem p30013x2_3 : Sum (page 30013) 64 32 (-31580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30013x3_4 : Sum (page 30013) 96 32 22315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30013x4_5 : Sum (page 30013) 128 8 (-18127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30013x3_5 : Sum (page 30013) 96 40 4188 := join (a:=96) (n:=32) (m:=8) (z:=22315) (w:=(-18127)) p30013x3_4 p30013x4_5
private theorem p30013x2_5 : Sum (page 30013) 64 72 (-27392) := join (a:=64) (n:=32) (m:=40) (z:=(-31580)) (w:=4188) p30013x2_3 p30013x3_5
private theorem p30013x0_5 : Sum (page 30013) 0 136 (-21461) := join (a:=0) (n:=64) (m:=72) (z:=5931) (w:=(-27392)) p30013x0_2 p30013x2_5
private theorem r30013 : Mixed 30013 30014 := rect_one (certify (K:=239) (blocks:=136) (s:=(-1243)) (t:=(-21461)) (by decide +kernel) s30013x0_2 p30013x0_5 (by decide +kernel))
private theorem g30013 : Mixed 30014 30029 := from_sparse (skip_interval (n:=15) (w:=0x1006020c8200e02018101602069001202) (by decide +kernel))
private theorem s30029x0_1 : Sum (candidate 30029) 1 192 262 := checked (by decide +kernel)
private theorem s30029x1_2 : Sum (candidate 30029) 193 47 (-1543) := checked (by decide +kernel)
private theorem s30029x0_2 : Sum (candidate 30029) 1 239 (-1281) := join (a:=1) (n:=192) (m:=47) (z:=262) (w:=(-1543)) s30029x0_1 s30029x1_2
private theorem p30029x0_1 : Sum (page 30029) 0 32 30658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30029x1_2 : Sum (page 30029) 32 32 (-24719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30029x0_2 : Sum (page 30029) 0 64 5939 := join (a:=0) (n:=32) (m:=32) (z:=30658) (w:=(-24719)) p30029x0_1 p30029x1_2
private theorem p30029x2_3 : Sum (page 30029) 64 32 (-31572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30029x3_4 : Sum (page 30029) 96 32 22346 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30029x4_5 : Sum (page 30029) 128 8 (-18136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30029x3_5 : Sum (page 30029) 96 40 4210 := join (a:=96) (n:=32) (m:=8) (z:=22346) (w:=(-18136)) p30029x3_4 p30029x4_5
private theorem p30029x2_5 : Sum (page 30029) 64 72 (-27362) := join (a:=64) (n:=32) (m:=40) (z:=(-31572)) (w:=4210) p30029x2_3 p30029x3_5
private theorem p30029x0_5 : Sum (page 30029) 0 136 (-21423) := join (a:=0) (n:=64) (m:=72) (z:=5939) (w:=(-27362)) p30029x0_2 p30029x2_5
private theorem r30029 : Mixed 30029 30030 := rect_one (certify (K:=239) (blocks:=136) (s:=(-1281)) (t:=(-21423)) (by decide +kernel) s30029x0_2 p30029x0_5 (by decide +kernel))
private theorem g30029 : Mixed 30030 30047 := from_sparse (skip_interval (n:=17) (w:=0x2018101a02058200602188100a02048407602) (by decide +kernel))
private theorem s30047x0_1 : Sum (candidate 30047) 1 192 135 := checked (by decide +kernel)
private theorem s30047x1_2 : Sum (candidate 30047) 193 46 (-1455) := checked (by decide +kernel)
private theorem s30047x0_2 : Sum (candidate 30047) 1 238 (-1320) := join (a:=1) (n:=192) (m:=46) (z:=135) (w:=(-1455)) s30047x0_1 s30047x1_2
private theorem p30047x0_1 : Sum (page 30047) 0 32 30590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30047x1_2 : Sum (page 30047) 32 32 (-24661) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30047x0_2 : Sum (page 30047) 0 64 5929 := join (a:=0) (n:=32) (m:=32) (z:=30590) (w:=(-24661)) p30047x0_1 p30047x1_2
private theorem p30047x2_3 : Sum (page 30047) 64 32 (-31503) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30047x3_4 : Sum (page 30047) 96 32 22415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30047x4_5 : Sum (page 30047) 128 8 (-18130) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30047x3_5 : Sum (page 30047) 96 40 4285 := join (a:=96) (n:=32) (m:=8) (z:=22415) (w:=(-18130)) p30047x3_4 p30047x4_5
private theorem p30047x2_5 : Sum (page 30047) 64 72 (-27218) := join (a:=64) (n:=32) (m:=40) (z:=(-31503)) (w:=4285) p30047x2_3 p30047x3_5
private theorem p30047x0_5 : Sum (page 30047) 0 136 (-21289) := join (a:=0) (n:=64) (m:=72) (z:=5929) (w:=(-27218)) p30047x0_2 p30047x2_5
private theorem r30047 : Mixed 30047 30048 := rect_one (certify (K:=238) (blocks:=136) (s:=(-1320)) (t:=(-21289)) (by decide +kernel) s30047x0_2 p30047x0_5 (by decide +kernel))
private theorem g30047 : Mixed 30048 30059 := from_sparse (skip_interval (n:=11) (w:=0x80608028085204288092e20) (by decide +kernel))
private theorem s30059x0_1 : Sum (candidate 30059) 1 192 59 := checked (by decide +kernel)
private theorem s30059x1_2 : Sum (candidate 30059) 193 46 (-1487) := checked (by decide +kernel)
private theorem s30059x0_2 : Sum (candidate 30059) 1 238 (-1428) := join (a:=1) (n:=192) (m:=46) (z:=59) (w:=(-1487)) s30059x0_1 s30059x1_2
private theorem p30059x0_1 : Sum (page 30059) 0 32 30690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30059x1_2 : Sum (page 30059) 32 32 (-24749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30059x0_2 : Sum (page 30059) 0 64 5941 := join (a:=0) (n:=32) (m:=32) (z:=30690) (w:=(-24749)) p30059x0_1 p30059x1_2
private theorem p30059x2_3 : Sum (page 30059) 64 32 (-31446) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30059x3_4 : Sum (page 30059) 96 32 22407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30059x4_5 : Sum (page 30059) 128 8 (-18083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30059x3_5 : Sum (page 30059) 96 40 4324 := join (a:=96) (n:=32) (m:=8) (z:=22407) (w:=(-18083)) p30059x3_4 p30059x4_5
private theorem p30059x2_5 : Sum (page 30059) 64 72 (-27122) := join (a:=64) (n:=32) (m:=40) (z:=(-31446)) (w:=4324) p30059x2_3 p30059x3_5
private theorem p30059x0_5 : Sum (page 30059) 0 136 (-21181) := join (a:=0) (n:=64) (m:=72) (z:=5941) (w:=(-27122)) p30059x0_2 p30059x2_5
private theorem r30059 : Mixed 30059 30060 := rect_one (certify (K:=238) (blocks:=136) (s:=(-1428)) (t:=(-21181)) (by decide +kernel) s30059x0_2 p30059x0_5 (by decide +kernel))
private theorem g30059 : Mixed 30060 30071 := from_sparse (skip_interval (n:=11) (w:=0x81204358080a10018082e04) (by decide +kernel))
private theorem s30071x0_1 : Sum (candidate 30071) 1 192 182 := checked (by decide +kernel)
private theorem s30071x1_2 : Sum (candidate 30071) 193 46 (-1499) := checked (by decide +kernel)
private theorem s30071x0_2 : Sum (candidate 30071) 1 238 (-1317) := join (a:=1) (n:=192) (m:=46) (z:=182) (w:=(-1499)) s30071x0_1 s30071x1_2
private theorem p30071x0_1 : Sum (page 30071) 0 32 30582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30071x1_2 : Sum (page 30071) 32 32 (-24731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30071x0_2 : Sum (page 30071) 0 64 5851 := join (a:=0) (n:=32) (m:=32) (z:=30582) (w:=(-24731)) p30071x0_1 p30071x1_2
private theorem p30071x2_3 : Sum (page 30071) 64 32 (-31494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30071x3_4 : Sum (page 30071) 96 32 22421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30071x4_5 : Sum (page 30071) 128 8 (-18070) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30071x3_5 : Sum (page 30071) 96 40 4351 := join (a:=96) (n:=32) (m:=8) (z:=22421) (w:=(-18070)) p30071x3_4 p30071x4_5
private theorem p30071x2_5 : Sum (page 30071) 64 72 (-27143) := join (a:=64) (n:=32) (m:=40) (z:=(-31494)) (w:=4351) p30071x2_3 p30071x3_5
private theorem p30071x0_5 : Sum (page 30071) 0 136 (-21292) := join (a:=0) (n:=64) (m:=72) (z:=5851) (w:=(-27143)) p30071x0_2 p30071x2_5
private theorem r30071 : Mixed 30071 30072 := rect_one (certify (K:=238) (blocks:=136) (s:=(-1317)) (t:=(-21292)) (by decide +kernel) s30071x0_2 p30071x0_5 (by decide +kernel))
private theorem g30071 : Mixed 30072 30089 := from_sparse (skip_interval (n:=17) (w:=0x8048080a04218080680038082604018082208) (by decide +kernel))
private theorem s30089x0_1 : Sum (candidate 30089) 1 192 268 := checked (by decide +kernel)
private theorem s30089x1_2 : Sum (candidate 30089) 193 46 (-1623) := checked (by decide +kernel)
private theorem s30089x0_2 : Sum (candidate 30089) 1 238 (-1355) := join (a:=1) (n:=192) (m:=46) (z:=268) (w:=(-1623)) s30089x0_1 s30089x1_2
private theorem p30089x0_1 : Sum (page 30089) 0 32 30613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30089x1_2 : Sum (page 30089) 32 32 (-24653) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30089x0_2 : Sum (page 30089) 0 64 5960 := join (a:=0) (n:=32) (m:=32) (z:=30613) (w:=(-24653)) p30089x0_1 p30089x1_2
private theorem p30089x2_3 : Sum (page 30089) 64 32 (-31507) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30089x3_4 : Sum (page 30089) 96 32 22323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30089x4_5 : Sum (page 30089) 128 8 (-18030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30089x3_5 : Sum (page 30089) 96 40 4293 := join (a:=96) (n:=32) (m:=8) (z:=22323) (w:=(-18030)) p30089x3_4 p30089x4_5
private theorem p30089x2_5 : Sum (page 30089) 64 72 (-27214) := join (a:=64) (n:=32) (m:=40) (z:=(-31507)) (w:=4293) p30089x2_3 p30089x3_5
private theorem p30089x0_5 : Sum (page 30089) 0 136 (-21254) := join (a:=0) (n:=64) (m:=72) (z:=5960) (w:=(-27214)) p30089x0_2 p30089x2_5
private theorem r30089 : Mixed 30089 30090 := rect_one (certify (K:=238) (blocks:=136) (s:=(-1355)) (t:=(-21254)) (by decide +kernel) s30089x0_2 p30089x0_5 (by decide +kernel))
private theorem g30089 : Mixed 30090 30091 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s30091x0_1 : Sum (candidate 30091) 1 192 294 := checked (by decide +kernel)
private theorem s30091x1_2 : Sum (candidate 30091) 193 46 (-1641) := checked (by decide +kernel)
private theorem s30091x0_2 : Sum (candidate 30091) 1 238 (-1347) := join (a:=1) (n:=192) (m:=46) (z:=294) (w:=(-1641)) s30091x0_1 s30091x1_2
private theorem p30091x0_1 : Sum (page 30091) 0 32 30617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30091x1_2 : Sum (page 30091) 32 32 (-24652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30091x0_2 : Sum (page 30091) 0 64 5965 := join (a:=0) (n:=32) (m:=32) (z:=30617) (w:=(-24652)) p30091x0_1 p30091x1_2
private theorem p30091x2_3 : Sum (page 30091) 64 32 (-31480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30091x3_4 : Sum (page 30091) 96 32 22299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30091x4_5 : Sum (page 30091) 128 8 (-18046) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30091x3_5 : Sum (page 30091) 96 40 4253 := join (a:=96) (n:=32) (m:=8) (z:=22299) (w:=(-18046)) p30091x3_4 p30091x4_5
private theorem p30091x2_5 : Sum (page 30091) 64 72 (-27227) := join (a:=64) (n:=32) (m:=40) (z:=(-31480)) (w:=4253) p30091x2_3 p30091x3_5
private theorem p30091x0_5 : Sum (page 30091) 0 136 (-21262) := join (a:=0) (n:=64) (m:=72) (z:=5965) (w:=(-27227)) p30091x0_2 p30091x2_5
private theorem r30091 : Mixed 30091 30092 := rect_one (certify (K:=238) (blocks:=136) (s:=(-1347)) (t:=(-21262)) (by decide +kernel) s30091x0_2 p30091x0_5 (by decide +kernel))
private theorem g30091 : Mixed 30092 30097 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s30097x0_1 : Sum (candidate 30097) 1 192 340 := checked (by decide +kernel)
private theorem s30097x1_2 : Sum (candidate 30097) 193 46 (-1649) := checked (by decide +kernel)
private theorem s30097x0_2 : Sum (candidate 30097) 1 238 (-1309) := join (a:=1) (n:=192) (m:=46) (z:=340) (w:=(-1649)) s30097x0_1 s30097x1_2
private theorem p30097x0_1 : Sum (page 30097) 0 32 30578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30097x1_2 : Sum (page 30097) 32 32 (-24640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30097x0_2 : Sum (page 30097) 0 64 5938 := join (a:=0) (n:=32) (m:=32) (z:=30578) (w:=(-24640)) p30097x0_1 p30097x1_2
private theorem p30097x2_3 : Sum (page 30097) 64 32 (-31493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30097x3_4 : Sum (page 30097) 96 32 22296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30097x4_5 : Sum (page 30097) 128 8 (-18041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30097x3_5 : Sum (page 30097) 96 40 4255 := join (a:=96) (n:=32) (m:=8) (z:=22296) (w:=(-18041)) p30097x3_4 p30097x4_5
private theorem p30097x2_5 : Sum (page 30097) 64 72 (-27238) := join (a:=64) (n:=32) (m:=40) (z:=(-31493)) (w:=4255) p30097x2_3 p30097x3_5
private theorem p30097x0_5 : Sum (page 30097) 0 136 (-21300) := join (a:=0) (n:=64) (m:=72) (z:=5938) (w:=(-27238)) p30097x0_2 p30097x2_5
private theorem r30097 : Mixed 30097 30098 := rect_one (certify (K:=238) (blocks:=136) (s:=(-1309)) (t:=(-21300)) (by decide +kernel) s30097x0_2 p30097x0_5 (by decide +kernel))
private theorem g30097 : Mixed 30098 30103 := from_sparse (skip_interval (n:=5) (w:=0x20f8100602) (by decide +kernel))
private theorem s30103x0_1 : Sum (candidate 30103) 1 192 341 := checked (by decide +kernel)
private theorem s30103x1_2 : Sum (candidate 30103) 193 46 (-1637) := checked (by decide +kernel)
private theorem s30103x0_2 : Sum (candidate 30103) 1 238 (-1296) := join (a:=1) (n:=192) (m:=46) (z:=341) (w:=(-1637)) s30103x0_1 s30103x1_2
private theorem p30103x0_1 : Sum (page 30103) 0 32 30556 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30103x1_2 : Sum (page 30103) 32 32 (-24663) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30103x0_2 : Sum (page 30103) 0 64 5893 := join (a:=0) (n:=32) (m:=32) (z:=30556) (w:=(-24663)) p30103x0_1 p30103x1_2
private theorem p30103x2_3 : Sum (page 30103) 64 32 (-31502) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30103x3_4 : Sum (page 30103) 96 32 22332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30103x4_5 : Sum (page 30103) 128 8 (-18036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30103x3_5 : Sum (page 30103) 96 40 4296 := join (a:=96) (n:=32) (m:=8) (z:=22332) (w:=(-18036)) p30103x3_4 p30103x4_5
private theorem p30103x2_5 : Sum (page 30103) 64 72 (-27206) := join (a:=64) (n:=32) (m:=40) (z:=(-31502)) (w:=4296) p30103x2_3 p30103x3_5
private theorem p30103x0_5 : Sum (page 30103) 0 136 (-21313) := join (a:=0) (n:=64) (m:=72) (z:=5893) (w:=(-27206)) p30103x0_2 p30103x2_5
private theorem r30103 : Mixed 30103 30104 := rect_one (certify (K:=238) (blocks:=136) (s:=(-1296)) (t:=(-21313)) (by decide +kernel) s30103x0_2 p30103x0_5 (by decide +kernel))
private theorem g30103 : Mixed 30104 30109 := from_sparse (skip_interval (n:=5) (w:=0x4038083608) (by decide +kernel))
private theorem s30109x0_1 : Sum (candidate 30109) 1 192 313 := checked (by decide +kernel)
private theorem s30109x1_2 : Sum (candidate 30109) 193 46 (-1602) := checked (by decide +kernel)
private theorem s30109x0_2 : Sum (candidate 30109) 1 238 (-1289) := join (a:=1) (n:=192) (m:=46) (z:=313) (w:=(-1602)) s30109x0_1 s30109x1_2
private theorem p30109x0_1 : Sum (page 30109) 0 32 30606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30109x1_2 : Sum (page 30109) 32 32 (-24728) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30109x0_2 : Sum (page 30109) 0 64 5878 := join (a:=0) (n:=32) (m:=32) (z:=30606) (w:=(-24728)) p30109x0_1 p30109x1_2
private theorem p30109x2_3 : Sum (page 30109) 64 32 (-31463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30109x3_4 : Sum (page 30109) 96 32 22296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30109x4_5 : Sum (page 30109) 128 8 (-18031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30109x3_5 : Sum (page 30109) 96 40 4265 := join (a:=96) (n:=32) (m:=8) (z:=22296) (w:=(-18031)) p30109x3_4 p30109x4_5
private theorem p30109x2_5 : Sum (page 30109) 64 72 (-27198) := join (a:=64) (n:=32) (m:=40) (z:=(-31463)) (w:=4265) p30109x2_3 p30109x3_5
private theorem p30109x0_5 : Sum (page 30109) 0 136 (-21320) := join (a:=0) (n:=64) (m:=72) (z:=5878) (w:=(-27198)) p30109x0_2 p30109x2_5
private theorem r30109 : Mixed 30109 30110 := rect_one (certify (K:=238) (blocks:=136) (s:=(-1289)) (t:=(-21320)) (by decide +kernel) s30109x0_2 p30109x0_5 (by decide +kernel))
private theorem g30109 : Mixed 30110 30113 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s30113x0_1 : Sum (candidate 30113) 1 192 390 := checked (by decide +kernel)
private theorem s30113x1_2 : Sum (candidate 30113) 193 46 (-1657) := checked (by decide +kernel)
private theorem s30113x0_2 : Sum (candidate 30113) 1 238 (-1267) := join (a:=1) (n:=192) (m:=46) (z:=390) (w:=(-1657)) s30113x0_1 s30113x1_2
private theorem p30113x0_1 : Sum (page 30113) 0 32 30556 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30113x1_2 : Sum (page 30113) 32 32 (-24710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30113x0_2 : Sum (page 30113) 0 64 5846 := join (a:=0) (n:=32) (m:=32) (z:=30556) (w:=(-24710)) p30113x0_1 p30113x1_2
private theorem p30113x2_3 : Sum (page 30113) 64 32 (-31443) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30113x3_4 : Sum (page 30113) 96 32 22300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30113x4_5 : Sum (page 30113) 128 8 (-18045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30113x3_5 : Sum (page 30113) 96 40 4255 := join (a:=96) (n:=32) (m:=8) (z:=22300) (w:=(-18045)) p30113x3_4 p30113x4_5
private theorem p30113x2_5 : Sum (page 30113) 64 72 (-27188) := join (a:=64) (n:=32) (m:=40) (z:=(-31443)) (w:=4255) p30113x2_3 p30113x3_5
private theorem p30113x0_5 : Sum (page 30113) 0 136 (-21342) := join (a:=0) (n:=64) (m:=72) (z:=5846) (w:=(-27188)) p30113x0_2 p30113x2_5
private theorem r30113 : Mixed 30113 30114 := rect_one (certify (K:=238) (blocks:=136) (s:=(-1267)) (t:=(-21342)) (by decide +kernel) s30113x0_2 p30113x0_5 (by decide +kernel))
private theorem g30113 : Mixed 30114 30119 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s30119x0_1 : Sum (candidate 30119) 1 192 449 := checked (by decide +kernel)
private theorem s30119x1_2 : Sum (candidate 30119) 193 46 (-1704) := checked (by decide +kernel)
private theorem s30119x0_2 : Sum (candidate 30119) 1 238 (-1255) := join (a:=1) (n:=192) (m:=46) (z:=449) (w:=(-1704)) s30119x0_1 s30119x1_2
private theorem p30119x0_1 : Sum (page 30119) 0 32 30583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30119x1_2 : Sum (page 30119) 32 32 (-24667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30119x0_2 : Sum (page 30119) 0 64 5916 := join (a:=0) (n:=32) (m:=32) (z:=30583) (w:=(-24667)) p30119x0_1 p30119x1_2
private theorem p30119x2_3 : Sum (page 30119) 64 32 (-31458) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30119x3_4 : Sum (page 30119) 96 32 22254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30119x4_5 : Sum (page 30119) 128 8 (-18066) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30119x3_5 : Sum (page 30119) 96 40 4188 := join (a:=96) (n:=32) (m:=8) (z:=22254) (w:=(-18066)) p30119x3_4 p30119x4_5
private theorem p30119x2_5 : Sum (page 30119) 64 72 (-27270) := join (a:=64) (n:=32) (m:=40) (z:=(-31458)) (w:=4188) p30119x2_3 p30119x3_5
private theorem p30119x0_5 : Sum (page 30119) 0 136 (-21354) := join (a:=0) (n:=64) (m:=72) (z:=5916) (w:=(-27270)) p30119x0_2 p30119x2_5
private theorem r30119 : Mixed 30119 30120 := rect_one (certify (K:=238) (blocks:=136) (s:=(-1255)) (t:=(-21354)) (by decide +kernel) s30119x0_2 p30119x0_5 (by decide +kernel))
private theorem g30119 : Mixed 30120 30133 := from_sparse (skip_interval (n:=13) (w:=0x40e808061017808fa04048080e08) (by decide +kernel))
private theorem s30133x0_1 : Sum (candidate 30133) 1 192 280 := checked (by decide +kernel)
private theorem s30133x1_2 : Sum (candidate 30133) 193 48 (-1818) := checked (by decide +kernel)
private theorem s30133x0_2 : Sum (candidate 30133) 1 240 (-1538) := join (a:=1) (n:=192) (m:=48) (z:=280) (w:=(-1818)) s30133x0_1 s30133x1_2
private theorem p30133x0_1 : Sum (page 30133) 0 32 30580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30133x1_2 : Sum (page 30133) 32 32 (-24605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30133x0_2 : Sum (page 30133) 0 64 5975 := join (a:=0) (n:=32) (m:=32) (z:=30580) (w:=(-24605)) p30133x0_1 p30133x1_2
private theorem p30133x2_3 : Sum (page 30133) 64 32 (-31431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30133x3_4 : Sum (page 30133) 96 32 22247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30133x4_5 : Sum (page 30133) 128 7 (-16132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30133x3_5 : Sum (page 30133) 96 39 6115 := join (a:=96) (n:=32) (m:=7) (z:=22247) (w:=(-16132)) p30133x3_4 p30133x4_5
private theorem p30133x2_5 : Sum (page 30133) 64 71 (-25316) := join (a:=64) (n:=32) (m:=39) (z:=(-31431)) (w:=6115) p30133x2_3 p30133x3_5
private theorem p30133x0_5 : Sum (page 30133) 0 135 (-19341) := join (a:=0) (n:=64) (m:=71) (z:=5975) (w:=(-25316)) p30133x0_2 p30133x2_5
private theorem r30133 : Mixed 30133 30134 := rect_one (certify (K:=240) (blocks:=135) (s:=(-1538)) (t:=(-19341)) (by decide +kernel) s30133x0_2 p30133x0_5 (by decide +kernel))
private theorem g30133 : Mixed 30134 30137 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s30137x0_1 : Sum (candidate 30137) 1 192 278 := checked (by decide +kernel)
private theorem s30137x1_2 : Sum (candidate 30137) 193 48 (-1800) := checked (by decide +kernel)
private theorem s30137x0_2 : Sum (candidate 30137) 1 240 (-1522) := join (a:=1) (n:=192) (m:=48) (z:=278) (w:=(-1800)) s30137x0_1 s30137x1_2
private theorem p30137x0_1 : Sum (page 30137) 0 32 30539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30137x1_2 : Sum (page 30137) 32 32 (-24569) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30137x0_2 : Sum (page 30137) 0 64 5970 := join (a:=0) (n:=32) (m:=32) (z:=30539) (w:=(-24569)) p30137x0_1 p30137x1_2
private theorem p30137x2_3 : Sum (page 30137) 64 32 (-31457) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30137x3_4 : Sum (page 30137) 96 32 22249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30137x4_5 : Sum (page 30137) 128 7 (-16119) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30137x3_5 : Sum (page 30137) 96 39 6130 := join (a:=96) (n:=32) (m:=7) (z:=22249) (w:=(-16119)) p30137x3_4 p30137x4_5
private theorem p30137x2_5 : Sum (page 30137) 64 71 (-25327) := join (a:=64) (n:=32) (m:=39) (z:=(-31457)) (w:=6130) p30137x2_3 p30137x3_5
private theorem p30137x0_5 : Sum (page 30137) 0 135 (-19357) := join (a:=0) (n:=64) (m:=71) (z:=5970) (w:=(-25327)) p30137x0_2 p30137x2_5
private theorem r30137 : Mixed 30137 30138 := rect_one (certify (K:=240) (blocks:=135) (s:=(-1522)) (t:=(-19357)) (by decide +kernel) s30137x0_2 p30137x0_5 (by decide +kernel))
private theorem g30137 : Mixed 30138 30139 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s30139x0_1 : Sum (candidate 30139) 1 192 295 := checked (by decide +kernel)
private theorem s30139x1_2 : Sum (candidate 30139) 193 48 (-1811) := checked (by decide +kernel)
private theorem s30139x0_2 : Sum (candidate 30139) 1 240 (-1516) := join (a:=1) (n:=192) (m:=48) (z:=295) (w:=(-1811)) s30139x0_1 s30139x1_2
private theorem p30139x0_1 : Sum (page 30139) 0 32 30501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30139x1_2 : Sum (page 30139) 32 32 (-24577) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30139x0_2 : Sum (page 30139) 0 64 5924 := join (a:=0) (n:=32) (m:=32) (z:=30501) (w:=(-24577)) p30139x0_1 p30139x1_2
private theorem p30139x2_3 : Sum (page 30139) 64 32 (-31448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30139x3_4 : Sum (page 30139) 96 32 22285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30139x4_5 : Sum (page 30139) 128 7 (-16124) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30139x3_5 : Sum (page 30139) 96 39 6161 := join (a:=96) (n:=32) (m:=7) (z:=22285) (w:=(-16124)) p30139x3_4 p30139x4_5
private theorem p30139x2_5 : Sum (page 30139) 64 71 (-25287) := join (a:=64) (n:=32) (m:=39) (z:=(-31448)) (w:=6161) p30139x2_3 p30139x3_5
private theorem p30139x0_5 : Sum (page 30139) 0 135 (-19363) := join (a:=0) (n:=64) (m:=71) (z:=5924) (w:=(-25287)) p30139x0_2 p30139x2_5
private theorem r30139 : Mixed 30139 30140 := rect_one (certify (K:=240) (blocks:=135) (s:=(-1516)) (t:=(-19363)) (by decide +kernel) s30139x0_2 p30139x0_5 (by decide +kernel))
private theorem g30139 : Mixed 30140 30161 := from_sparse (skip_interval (n:=21) (w:=0x100d8086a04028080608058080e04018080a40158081204) (by decide +kernel))
private theorem s30161x0_1 : Sum (candidate 30161) 1 192 235 := checked (by decide +kernel)
private theorem s30161x1_2 : Sum (candidate 30161) 193 47 (-1744) := checked (by decide +kernel)
private theorem s30161x0_2 : Sum (candidate 30161) 1 239 (-1509) := join (a:=1) (n:=192) (m:=47) (z:=235) (w:=(-1744)) s30161x0_1 s30161x1_2
private theorem p30161x0_1 : Sum (page 30161) 0 32 30474 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30161x1_2 : Sum (page 30161) 32 32 (-24580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30161x0_2 : Sum (page 30161) 0 64 5894 := join (a:=0) (n:=32) (m:=32) (z:=30474) (w:=(-24580)) p30161x0_1 p30161x1_2
private theorem p30161x2_3 : Sum (page 30161) 64 32 (-31406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30161x3_4 : Sum (page 30161) 96 32 22343 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30161x4_5 : Sum (page 30161) 128 7 (-16114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30161x3_5 : Sum (page 30161) 96 39 6229 := join (a:=96) (n:=32) (m:=7) (z:=22343) (w:=(-16114)) p30161x3_4 p30161x4_5
private theorem p30161x2_5 : Sum (page 30161) 64 71 (-25177) := join (a:=64) (n:=32) (m:=39) (z:=(-31406)) (w:=6229) p30161x2_3 p30161x3_5
private theorem p30161x0_5 : Sum (page 30161) 0 135 (-19283) := join (a:=0) (n:=64) (m:=71) (z:=5894) (w:=(-25177)) p30161x0_2 p30161x2_5
private theorem r30161 : Mixed 30161 30162 := rect_one (certify (K:=239) (blocks:=135) (s:=(-1509)) (t:=(-19283)) (by decide +kernel) s30161x0_2 p30161x0_5 (by decide +kernel))
private theorem g30161 : Mixed 30162 30169 := from_sparse (skip_interval (n:=7) (w:=0x20c202018100e02) (by decide +kernel))
private theorem s30169x0_1 : Sum (candidate 30169) 1 192 270 := checked (by decide +kernel)
private theorem s30169x1_2 : Sum (candidate 30169) 193 47 (-1725) := checked (by decide +kernel)
private theorem s30169x0_2 : Sum (candidate 30169) 1 239 (-1455) := join (a:=1) (n:=192) (m:=47) (z:=270) (w:=(-1725)) s30169x0_1 s30169x1_2
private theorem p30169x0_1 : Sum (page 30169) 0 32 30512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30169x1_2 : Sum (page 30169) 32 32 (-24534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30169x0_2 : Sum (page 30169) 0 64 5978 := join (a:=0) (n:=32) (m:=32) (z:=30512) (w:=(-24534)) p30169x0_1 p30169x1_2
private theorem p30169x2_3 : Sum (page 30169) 64 32 (-31449) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30169x3_4 : Sum (page 30169) 96 32 22265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30169x4_5 : Sum (page 30169) 128 7 (-16131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30169x3_5 : Sum (page 30169) 96 39 6134 := join (a:=96) (n:=32) (m:=7) (z:=22265) (w:=(-16131)) p30169x3_4 p30169x4_5
private theorem p30169x2_5 : Sum (page 30169) 64 71 (-25315) := join (a:=64) (n:=32) (m:=39) (z:=(-31449)) (w:=6134) p30169x2_3 p30169x3_5
private theorem p30169x0_5 : Sum (page 30169) 0 135 (-19337) := join (a:=0) (n:=64) (m:=71) (z:=5978) (w:=(-25315)) p30169x0_2 p30169x2_5
private theorem r30169 : Mixed 30169 30170 := rect_one (certify (K:=239) (blocks:=135) (s:=(-1455)) (t:=(-19337)) (by decide +kernel) s30169x0_2 p30169x0_5 (by decide +kernel))
private theorem g30169 : Mixed 30170 30181 := from_sparse (skip_interval (n:=11) (w:=0x10ce02048803202058100602) (by decide +kernel))
private theorem s30181x0_1 : Sum (candidate 30181) 1 192 194 := checked (by decide +kernel)
private theorem s30181x1_2 : Sum (candidate 30181) 193 47 (-1720) := checked (by decide +kernel)
private theorem s30181x0_2 : Sum (candidate 30181) 1 239 (-1526) := join (a:=1) (n:=192) (m:=47) (z:=194) (w:=(-1720)) s30181x0_1 s30181x1_2
private theorem p30181x0_1 : Sum (page 30181) 0 32 30533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30181x1_2 : Sum (page 30181) 32 32 (-24631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30181x0_2 : Sum (page 30181) 0 64 5902 := join (a:=0) (n:=32) (m:=32) (z:=30533) (w:=(-24631)) p30181x0_1 p30181x1_2
private theorem p30181x2_3 : Sum (page 30181) 64 32 (-31410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30181x3_4 : Sum (page 30181) 96 32 22329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30181x4_5 : Sum (page 30181) 128 7 (-16087) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30181x3_5 : Sum (page 30181) 96 39 6242 := join (a:=96) (n:=32) (m:=7) (z:=22329) (w:=(-16087)) p30181x3_4 p30181x4_5
private theorem p30181x2_5 : Sum (page 30181) 64 71 (-25168) := join (a:=64) (n:=32) (m:=39) (z:=(-31410)) (w:=6242) p30181x2_3 p30181x3_5
private theorem p30181x0_5 : Sum (page 30181) 0 135 (-19266) := join (a:=0) (n:=64) (m:=71) (z:=5902) (w:=(-25168)) p30181x0_2 p30181x2_5
private theorem r30181 : Mixed 30181 30182 := rect_one (certify (K:=239) (blocks:=135) (s:=(-1526)) (t:=(-19266)) (by decide +kernel) s30181x0_2 p30181x0_5 (by decide +kernel))
private theorem g30181 : Mixed 30182 30187 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s30187x0_1 : Sum (candidate 30187) 1 192 239 := checked (by decide +kernel)
private theorem s30187x1_2 : Sum (candidate 30187) 193 47 (-1745) := checked (by decide +kernel)
private theorem s30187x0_2 : Sum (candidate 30187) 1 239 (-1506) := join (a:=1) (n:=192) (m:=47) (z:=239) (w:=(-1745)) s30187x0_1 s30187x1_2
private theorem p30187x0_1 : Sum (page 30187) 0 32 30461 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30187x1_2 : Sum (page 30187) 32 32 (-24587) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30187x0_2 : Sum (page 30187) 0 64 5874 := join (a:=0) (n:=32) (m:=32) (z:=30461) (w:=(-24587)) p30187x0_1 p30187x1_2
private theorem p30187x2_3 : Sum (page 30187) 64 32 (-31330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30187x3_4 : Sum (page 30187) 96 32 22268 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30187x4_5 : Sum (page 30187) 128 7 (-16098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30187x3_5 : Sum (page 30187) 96 39 6170 := join (a:=96) (n:=32) (m:=7) (z:=22268) (w:=(-16098)) p30187x3_4 p30187x4_5
private theorem p30187x2_5 : Sum (page 30187) 64 71 (-25160) := join (a:=64) (n:=32) (m:=39) (z:=(-31330)) (w:=6170) p30187x2_3 p30187x3_5
private theorem p30187x0_5 : Sum (page 30187) 0 135 (-19286) := join (a:=0) (n:=64) (m:=71) (z:=5874) (w:=(-25160)) p30187x0_2 p30187x2_5
private theorem r30187 : Mixed 30187 30188 := rect_one (certify (K:=239) (blocks:=135) (s:=(-1506)) (t:=(-19286)) (by decide +kernel) s30187x0_2 p30187x0_5 (by decide +kernel))
private theorem g30187 : Mixed 30188 30197 := from_sparse (skip_interval (n:=9) (w:=0x404808da10038080604) (by decide +kernel))
private theorem s30197x0_1 : Sum (candidate 30197) 1 192 211 := checked (by decide +kernel)
private theorem s30197x1_2 : Sum (candidate 30197) 193 47 (-1743) := checked (by decide +kernel)
private theorem s30197x0_2 : Sum (candidate 30197) 1 239 (-1532) := join (a:=1) (n:=192) (m:=47) (z:=211) (w:=(-1743)) s30197x0_1 s30197x1_2
private theorem p30197x0_1 : Sum (page 30197) 0 32 30501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30197x1_2 : Sum (page 30197) 32 32 (-24578) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30197x0_2 : Sum (page 30197) 0 64 5923 := join (a:=0) (n:=32) (m:=32) (z:=30501) (w:=(-24578)) p30197x0_1 p30197x1_2
private theorem p30197x2_3 : Sum (page 30197) 64 32 (-31345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30197x3_4 : Sum (page 30197) 96 32 22242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30197x4_5 : Sum (page 30197) 128 7 (-16080) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30197x3_5 : Sum (page 30197) 96 39 6162 := join (a:=96) (n:=32) (m:=7) (z:=22242) (w:=(-16080)) p30197x3_4 p30197x4_5
private theorem p30197x2_5 : Sum (page 30197) 64 71 (-25183) := join (a:=64) (n:=32) (m:=39) (z:=(-31345)) (w:=6162) p30197x2_3 p30197x3_5
private theorem p30197x0_5 : Sum (page 30197) 0 135 (-19260) := join (a:=0) (n:=64) (m:=71) (z:=5923) (w:=(-25183)) p30197x0_2 p30197x2_5
private theorem r30197 : Mixed 30197 30198 := rect_one (certify (K:=239) (blocks:=135) (s:=(-1532)) (t:=(-19260)) (by decide +kernel) s30197x0_2 p30197x0_5 (by decide +kernel))
private theorem g30197 : Mixed 30198 30203 := from_sparse (skip_interval (n:=5) (w:=0x2018201a02) (by decide +kernel))
private theorem s30203x0_1 : Sum (candidate 30203) 1 192 221 := checked (by decide +kernel)
private theorem s30203x1_2 : Sum (candidate 30203) 193 47 (-1736) := checked (by decide +kernel)
private theorem s30203x0_2 : Sum (candidate 30203) 1 239 (-1515) := join (a:=1) (n:=192) (m:=47) (z:=221) (w:=(-1736)) s30203x0_1 s30203x1_2
private theorem p30203x0_1 : Sum (page 30203) 0 32 30535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30203x1_2 : Sum (page 30203) 32 32 (-24596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30203x0_2 : Sum (page 30203) 0 64 5939 := join (a:=0) (n:=32) (m:=32) (z:=30535) (w:=(-24596)) p30203x0_1 p30203x1_2
private theorem p30203x2_3 : Sum (page 30203) 64 32 (-31409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30203x3_4 : Sum (page 30203) 96 32 22256 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30203x4_5 : Sum (page 30203) 128 7 (-16063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30203x3_5 : Sum (page 30203) 96 39 6193 := join (a:=96) (n:=32) (m:=7) (z:=22256) (w:=(-16063)) p30203x3_4 p30203x4_5
private theorem p30203x2_5 : Sum (page 30203) 64 71 (-25216) := join (a:=64) (n:=32) (m:=39) (z:=(-31409)) (w:=6193) p30203x2_3 p30203x3_5
private theorem p30203x0_5 : Sum (page 30203) 0 135 (-19277) := join (a:=0) (n:=64) (m:=71) (z:=5939) (w:=(-25216)) p30203x0_2 p30203x2_5
private theorem r30203 : Mixed 30203 30204 := rect_one (certify (K:=239) (blocks:=135) (s:=(-1515)) (t:=(-19277)) (by decide +kernel) s30203x0_2 p30203x0_5 (by decide +kernel))
private theorem g30203 : Mixed 30204 30211 := from_sparse (skip_interval (n:=7) (w:=0x8223b018080a04) (by decide +kernel))
private theorem s30211x0_1 : Sum (candidate 30211) 1 192 289 := checked (by decide +kernel)
private theorem s30211x1_2 : Sum (candidate 30211) 193 47 (-1789) := checked (by decide +kernel)
private theorem s30211x0_2 : Sum (candidate 30211) 1 239 (-1500) := join (a:=1) (n:=192) (m:=47) (z:=289) (w:=(-1789)) s30211x0_1 s30211x1_2
private theorem p30211x0_1 : Sum (page 30211) 0 32 30459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30211x1_2 : Sum (page 30211) 32 32 (-24553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30211x0_2 : Sum (page 30211) 0 64 5906 := join (a:=0) (n:=32) (m:=32) (z:=30459) (w:=(-24553)) p30211x0_1 p30211x1_2
private theorem p30211x2_3 : Sum (page 30211) 64 32 (-31413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30211x3_4 : Sum (page 30211) 96 32 22272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30211x4_5 : Sum (page 30211) 128 7 (-16057) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30211x3_5 : Sum (page 30211) 96 39 6215 := join (a:=96) (n:=32) (m:=7) (z:=22272) (w:=(-16057)) p30211x3_4 p30211x4_5
private theorem p30211x2_5 : Sum (page 30211) 64 71 (-25198) := join (a:=64) (n:=32) (m:=39) (z:=(-31413)) (w:=6215) p30211x2_3 p30211x3_5
private theorem p30211x0_5 : Sum (page 30211) 0 135 (-19292) := join (a:=0) (n:=64) (m:=71) (z:=5906) (w:=(-25198)) p30211x0_2 p30211x2_5
private theorem r30211 : Mixed 30211 30212 := rect_one (certify (K:=239) (blocks:=135) (s:=(-1500)) (t:=(-19292)) (by decide +kernel) s30211x0_2 p30211x0_5 (by decide +kernel))
private theorem g30211 : Mixed 30212 30223 := from_sparse (skip_interval (n:=11) (w:=0x85e0401808160802808a204) (by decide +kernel))
private theorem s30223x0_1 : Sum (candidate 30223) 1 192 301 := checked (by decide +kernel)
private theorem s30223x1_2 : Sum (candidate 30223) 193 47 (-1857) := checked (by decide +kernel)
private theorem s30223x0_2 : Sum (candidate 30223) 1 239 (-1556) := join (a:=1) (n:=192) (m:=47) (z:=301) (w:=(-1857)) s30223x0_1 s30223x1_2
private theorem p30223x0_1 : Sum (page 30223) 0 32 30456 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30223x1_2 : Sum (page 30223) 32 32 (-24514) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30223x0_2 : Sum (page 30223) 0 64 5942 := join (a:=0) (n:=32) (m:=32) (z:=30456) (w:=(-24514)) p30223x0_1 p30223x1_2
private theorem p30223x2_3 : Sum (page 30223) 64 32 (-31294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30223x3_4 : Sum (page 30223) 96 32 22177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30223x4_5 : Sum (page 30223) 128 7 (-16061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30223x3_5 : Sum (page 30223) 96 39 6116 := join (a:=96) (n:=32) (m:=7) (z:=22177) (w:=(-16061)) p30223x3_4 p30223x4_5
private theorem p30223x2_5 : Sum (page 30223) 64 71 (-25178) := join (a:=64) (n:=32) (m:=39) (z:=(-31294)) (w:=6116) p30223x2_3 p30223x3_5
private theorem p30223x0_5 : Sum (page 30223) 0 135 (-19236) := join (a:=0) (n:=64) (m:=71) (z:=5942) (w:=(-25178)) p30223x0_2 p30223x2_5
private theorem r30223 : Mixed 30223 30224 := rect_one (certify (K:=239) (blocks:=135) (s:=(-1556)) (t:=(-19236)) (by decide +kernel) s30223x0_2 p30223x0_5 (by decide +kernel))
private theorem g30223 : Mixed 30224 30241 := from_sparse (skip_interval (n:=17) (w:=0x20058080604028086208048082604538080610) (by decide +kernel))
private theorem s30241x0_1 : Sum (candidate 30241) 1 192 414 := checked (by decide +kernel)
private theorem s30241x1_2 : Sum (candidate 30241) 193 47 (-1864) := checked (by decide +kernel)
private theorem s30241x0_2 : Sum (candidate 30241) 1 239 (-1450) := join (a:=1) (n:=192) (m:=47) (z:=414) (w:=(-1864)) s30241x0_1 s30241x1_2
private theorem p30241x0_1 : Sum (page 30241) 0 32 30450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30241x1_2 : Sum (page 30241) 32 32 (-24585) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30241x0_2 : Sum (page 30241) 0 64 5865 := join (a:=0) (n:=32) (m:=32) (z:=30450) (w:=(-24585)) p30241x0_1 p30241x1_2
private theorem p30241x2_3 : Sum (page 30241) 64 32 (-31326) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30241x3_4 : Sum (page 30241) 96 32 22208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30241x4_5 : Sum (page 30241) 128 7 (-16089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30241x3_5 : Sum (page 30241) 96 39 6119 := join (a:=96) (n:=32) (m:=7) (z:=22208) (w:=(-16089)) p30241x3_4 p30241x4_5
private theorem p30241x2_5 : Sum (page 30241) 64 71 (-25207) := join (a:=64) (n:=32) (m:=39) (z:=(-31326)) (w:=6119) p30241x2_3 p30241x3_5
private theorem p30241x0_5 : Sum (page 30241) 0 135 (-19342) := join (a:=0) (n:=64) (m:=71) (z:=5865) (w:=(-25207)) p30241x0_2 p30241x2_5
private theorem r30241 : Mixed 30241 30242 := rect_one (certify (K:=239) (blocks:=135) (s:=(-1450)) (t:=(-19342)) (by decide +kernel) s30241x0_2 p30241x0_5 (by decide +kernel))
private theorem g30241 : Mixed 30242 30253 := from_sparse (skip_interval (n:=11) (w:=0x115202048200e02028100602) (by decide +kernel))
private theorem s30253x0_1 : Sum (candidate 30253) 1 192 436 := checked (by decide +kernel)
private theorem s30253x1_2 : Sum (candidate 30253) 193 47 (-1951) := checked (by decide +kernel)
private theorem s30253x0_2 : Sum (candidate 30253) 1 239 (-1515) := join (a:=1) (n:=192) (m:=47) (z:=436) (w:=(-1951)) s30253x0_1 s30253x1_2
private theorem p30253x0_1 : Sum (page 30253) 0 32 30415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30253x1_2 : Sum (page 30253) 32 32 (-24502) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30253x0_2 : Sum (page 30253) 0 64 5913 := join (a:=0) (n:=32) (m:=32) (z:=30415) (w:=(-24502)) p30253x0_1 p30253x1_2
private theorem p30253x2_3 : Sum (page 30253) 64 32 (-31331) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30253x3_4 : Sum (page 30253) 96 32 22216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30253x4_5 : Sum (page 30253) 128 7 (-16075) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30253x3_5 : Sum (page 30253) 96 39 6141 := join (a:=96) (n:=32) (m:=7) (z:=22216) (w:=(-16075)) p30253x3_4 p30253x4_5
private theorem p30253x2_5 : Sum (page 30253) 64 71 (-25190) := join (a:=64) (n:=32) (m:=39) (z:=(-31331)) (w:=6141) p30253x2_3 p30253x3_5
private theorem p30253x0_5 : Sum (page 30253) 0 135 (-19277) := join (a:=0) (n:=64) (m:=71) (z:=5913) (w:=(-25190)) p30253x0_2 p30253x2_5
private theorem r30253 : Mixed 30253 30254 := rect_one (certify (K:=239) (blocks:=135) (s:=(-1515)) (t:=(-19277)) (by decide +kernel) s30253x0_2 p30253x0_5 (by decide +kernel))
private theorem g30253 : Mixed 30254 30259 := from_sparse (skip_interval (n:=5) (w:=0x2278400602) (by decide +kernel))
private theorem s30259x0_1 : Sum (candidate 30259) 1 192 361 := checked (by decide +kernel)
private theorem s30259x1_2 : Sum (candidate 30259) 193 47 (-1917) := checked (by decide +kernel)
private theorem s30259x0_2 : Sum (candidate 30259) 1 239 (-1556) := join (a:=1) (n:=192) (m:=47) (z:=361) (w:=(-1917)) s30259x0_1 s30259x1_2
private theorem p30259x0_1 : Sum (page 30259) 0 32 30458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30259x1_2 : Sum (page 30259) 32 32 (-24544) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30259x0_2 : Sum (page 30259) 0 64 5914 := join (a:=0) (n:=32) (m:=32) (z:=30458) (w:=(-24544)) p30259x0_1 p30259x1_2
private theorem p30259x2_3 : Sum (page 30259) 64 32 (-31338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30259x3_4 : Sum (page 30259) 96 32 22249 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30259x4_5 : Sum (page 30259) 128 7 (-16061) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30259x3_5 : Sum (page 30259) 96 39 6188 := join (a:=96) (n:=32) (m:=7) (z:=22249) (w:=(-16061)) p30259x3_4 p30259x4_5
private theorem p30259x2_5 : Sum (page 30259) 64 71 (-25150) := join (a:=64) (n:=32) (m:=39) (z:=(-31338)) (w:=6188) p30259x2_3 p30259x3_5
private theorem p30259x0_5 : Sum (page 30259) 0 135 (-19236) := join (a:=0) (n:=64) (m:=71) (z:=5914) (w:=(-25150)) p30259x0_2 p30259x2_5
private theorem r30259 : Mixed 30259 30260 := rect_one (certify (K:=239) (blocks:=135) (s:=(-1556)) (t:=(-19236)) (by decide +kernel) s30259x0_2 p30259x0_5 (by decide +kernel))
private theorem g30259 : Mixed 30260 30269 := from_sparse (skip_interval (n:=9) (w:=0x40d8080a081a8080604) (by decide +kernel))
private theorem s30269x0_1 : Sum (candidate 30269) 1 192 414 := checked (by decide +kernel)
private theorem s30269x1_2 : Sum (candidate 30269) 193 46 (-1824) := checked (by decide +kernel)
private theorem s30269x0_2 : Sum (candidate 30269) 1 238 (-1410) := join (a:=1) (n:=192) (m:=46) (z:=414) (w:=(-1824)) s30269x0_1 s30269x1_2
private theorem p30269x0_1 : Sum (page 30269) 0 32 30397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30269x1_2 : Sum (page 30269) 32 32 (-24496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30269x0_2 : Sum (page 30269) 0 64 5901 := join (a:=0) (n:=32) (m:=32) (z:=30397) (w:=(-24496)) p30269x0_1 p30269x1_2
private theorem p30269x2_3 : Sum (page 30269) 64 32 (-31316) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30269x3_4 : Sum (page 30269) 96 32 22184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30269x4_5 : Sum (page 30269) 128 7 (-16064) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30269x3_5 : Sum (page 30269) 96 39 6120 := join (a:=96) (n:=32) (m:=7) (z:=22184) (w:=(-16064)) p30269x3_4 p30269x4_5
private theorem p30269x2_5 : Sum (page 30269) 64 71 (-25196) := join (a:=64) (n:=32) (m:=39) (z:=(-31316)) (w:=6120) p30269x2_3 p30269x3_5
private theorem p30269x0_5 : Sum (page 30269) 0 135 (-19295) := join (a:=0) (n:=64) (m:=71) (z:=5901) (w:=(-25196)) p30269x0_2 p30269x2_5
private theorem r30269 : Mixed 30269 30270 := rect_one (certify (K:=238) (blocks:=135) (s:=(-1410)) (t:=(-19295)) (by decide +kernel) s30269x0_2 p30269x0_5 (by decide +kernel))
private theorem g30269 : Mixed 30270 30271 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s30271x0_1 : Sum (candidate 30271) 1 192 446 := checked (by decide +kernel)
private theorem s30271x1_2 : Sum (candidate 30271) 193 46 (-1826) := checked (by decide +kernel)
private theorem s30271x0_2 : Sum (candidate 30271) 1 238 (-1380) := join (a:=1) (n:=192) (m:=46) (z:=446) (w:=(-1826)) s30271x0_1 s30271x1_2
private theorem p30271x0_1 : Sum (page 30271) 0 32 30400 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30271x1_2 : Sum (page 30271) 32 32 (-24512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30271x0_2 : Sum (page 30271) 0 64 5888 := join (a:=0) (n:=32) (m:=32) (z:=30400) (w:=(-24512)) p30271x0_1 p30271x1_2
private theorem p30271x2_3 : Sum (page 30271) 64 32 (-31334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30271x3_4 : Sum (page 30271) 96 32 22186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30271x4_5 : Sum (page 30271) 128 7 (-16065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30271x3_5 : Sum (page 30271) 96 39 6121 := join (a:=96) (n:=32) (m:=7) (z:=22186) (w:=(-16065)) p30271x3_4 p30271x4_5
private theorem p30271x2_5 : Sum (page 30271) 64 71 (-25213) := join (a:=64) (n:=32) (m:=39) (z:=(-31334)) (w:=6121) p30271x2_3 p30271x3_5
private theorem p30271x0_5 : Sum (page 30271) 0 135 (-19325) := join (a:=0) (n:=64) (m:=71) (z:=5888) (w:=(-25213)) p30271x0_2 p30271x2_5
private theorem r30271 : Mixed 30271 30272 := rect_one (certify (K:=238) (blocks:=135) (s:=(-1380)) (t:=(-19325)) (by decide +kernel) s30271x0_2 p30271x0_5 (by decide +kernel))
private theorem g30271 : Mixed 30272 30293 := from_sparse (skip_interval (n:=21) (w:=0x4018080e100f808120405808d608018081a040c8080640) (by decide +kernel))
private theorem s30293x0_1 : Sum (candidate 30293) 1 192 382 := checked (by decide +kernel)
private theorem s30293x1_2 : Sum (candidate 30293) 193 46 (-1822) := checked (by decide +kernel)
private theorem s30293x0_2 : Sum (candidate 30293) 1 238 (-1440) := join (a:=1) (n:=192) (m:=46) (z:=382) (w:=(-1822)) s30293x0_1 s30293x1_2
private theorem p30293x0_1 : Sum (page 30293) 0 32 30399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30293x1_2 : Sum (page 30293) 32 32 (-24531) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30293x0_2 : Sum (page 30293) 0 64 5868 := join (a:=0) (n:=32) (m:=32) (z:=30399) (w:=(-24531)) p30293x0_1 p30293x1_2
private theorem p30293x2_3 : Sum (page 30293) 64 32 (-31273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30293x3_4 : Sum (page 30293) 96 32 22200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30293x4_5 : Sum (page 30293) 128 7 (-16060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30293x3_5 : Sum (page 30293) 96 39 6140 := join (a:=96) (n:=32) (m:=7) (z:=22200) (w:=(-16060)) p30293x3_4 p30293x4_5
private theorem p30293x2_5 : Sum (page 30293) 64 71 (-25133) := join (a:=64) (n:=32) (m:=39) (z:=(-31273)) (w:=6140) p30293x2_3 p30293x3_5
private theorem p30293x0_5 : Sum (page 30293) 0 135 (-19265) := join (a:=0) (n:=64) (m:=71) (z:=5868) (w:=(-25133)) p30293x0_2 p30293x2_5
private theorem r30293 : Mixed 30293 30294 := rect_one (certify (K:=238) (blocks:=135) (s:=(-1440)) (t:=(-19265)) (by decide +kernel) s30293x0_2 p30293x0_5 (by decide +kernel))
private theorem g30293 : Mixed 30294 30307 := from_sparse (skip_interval (n:=13) (w:=0x20288012024e8105202018200a02) (by decide +kernel))
private theorem s30307x0_1 : Sum (candidate 30307) 1 192 272 := checked (by decide +kernel)
private theorem s30307x1_2 : Sum (candidate 30307) 193 46 (-1802) := checked (by decide +kernel)
private theorem s30307x0_2 : Sum (candidate 30307) 1 238 (-1530) := join (a:=1) (n:=192) (m:=46) (z:=272) (w:=(-1802)) s30307x0_1 s30307x1_2
private theorem p30307x0_1 : Sum (page 30307) 0 32 30436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30307x1_2 : Sum (page 30307) 32 32 (-24535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30307x0_2 : Sum (page 30307) 0 64 5901 := join (a:=0) (n:=32) (m:=32) (z:=30436) (w:=(-24535)) p30307x0_1 p30307x1_2
private theorem p30307x2_3 : Sum (page 30307) 64 32 (-31206) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30307x3_4 : Sum (page 30307) 96 32 22148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30307x4_5 : Sum (page 30307) 128 7 (-16018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30307x3_5 : Sum (page 30307) 96 39 6130 := join (a:=96) (n:=32) (m:=7) (z:=22148) (w:=(-16018)) p30307x3_4 p30307x4_5
private theorem p30307x2_5 : Sum (page 30307) 64 71 (-25076) := join (a:=64) (n:=32) (m:=39) (z:=(-31206)) (w:=6130) p30307x2_3 p30307x3_5
private theorem p30307x0_5 : Sum (page 30307) 0 135 (-19175) := join (a:=0) (n:=64) (m:=71) (z:=5901) (w:=(-25076)) p30307x0_2 p30307x2_5
private theorem r30307 : Mixed 30307 30308 := rect_one (certify (K:=238) (blocks:=135) (s:=(-1530)) (t:=(-19175)) (by decide +kernel) s30307x0_2 p30307x0_5 (by decide +kernel))
private theorem g30307 : Mixed 30308 30313 := from_sparse (skip_interval (n:=5) (w:=0x8088080604) (by decide +kernel))
private theorem s30313x0_1 : Sum (candidate 30313) 1 192 290 := checked (by decide +kernel)
private theorem s30313x1_2 : Sum (candidate 30313) 193 46 (-1792) := checked (by decide +kernel)
private theorem s30313x0_2 : Sum (candidate 30313) 1 238 (-1502) := join (a:=1) (n:=192) (m:=46) (z:=290) (w:=(-1792)) s30313x0_1 s30313x1_2
private theorem p30313x0_1 : Sum (page 30313) 0 32 30369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30313x1_2 : Sum (page 30313) 32 32 (-24501) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30313x0_2 : Sum (page 30313) 0 64 5868 := join (a:=0) (n:=32) (m:=32) (z:=30369) (w:=(-24501)) p30313x0_1 p30313x1_2
private theorem p30313x2_3 : Sum (page 30313) 64 32 (-31225) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30313x3_4 : Sum (page 30313) 96 32 22191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30313x4_5 : Sum (page 30313) 128 7 (-16037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30313x3_5 : Sum (page 30313) 96 39 6154 := join (a:=96) (n:=32) (m:=7) (z:=22191) (w:=(-16037)) p30313x3_4 p30313x4_5
private theorem p30313x2_5 : Sum (page 30313) 64 71 (-25071) := join (a:=64) (n:=32) (m:=39) (z:=(-31225)) (w:=6154) p30313x2_3 p30313x3_5
private theorem p30313x0_5 : Sum (page 30313) 0 135 (-19203) := join (a:=0) (n:=64) (m:=71) (z:=5868) (w:=(-25071)) p30313x0_2 p30313x2_5
private theorem r30313 : Mixed 30313 30314 := rect_one (certify (K:=238) (blocks:=135) (s:=(-1502)) (t:=(-19203)) (by decide +kernel) s30313x0_2 p30313x0_5 (by decide +kernel))
private theorem g30313 : Mixed 30314 30319 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s30319x0_1 : Sum (candidate 30319) 1 192 247 := checked (by decide +kernel)
private theorem s30319x1_2 : Sum (candidate 30319) 193 46 (-1804) := checked (by decide +kernel)
private theorem s30319x0_2 : Sum (candidate 30319) 1 238 (-1557) := join (a:=1) (n:=192) (m:=46) (z:=247) (w:=(-1804)) s30319x0_1 s30319x1_2
private theorem p30319x0_1 : Sum (page 30319) 0 32 30387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30319x1_2 : Sum (page 30319) 32 32 (-24465) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30319x0_2 : Sum (page 30319) 0 64 5922 := join (a:=0) (n:=32) (m:=32) (z:=30387) (w:=(-24465)) p30319x0_1 p30319x1_2
private theorem p30319x2_3 : Sum (page 30319) 64 32 (-31221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30319x3_4 : Sum (page 30319) 96 32 22168 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30319x4_5 : Sum (page 30319) 128 7 (-16017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30319x3_5 : Sum (page 30319) 96 39 6151 := join (a:=96) (n:=32) (m:=7) (z:=22168) (w:=(-16017)) p30319x3_4 p30319x4_5
private theorem p30319x2_5 : Sum (page 30319) 64 71 (-25070) := join (a:=64) (n:=32) (m:=39) (z:=(-31221)) (w:=6151) p30319x2_3 p30319x3_5
private theorem p30319x0_5 : Sum (page 30319) 0 135 (-19148) := join (a:=0) (n:=64) (m:=71) (z:=5922) (w:=(-25070)) p30319x0_2 p30319x2_5
private theorem r30319 : Mixed 30319 30320 := rect_one (certify (K:=238) (blocks:=135) (s:=(-1557)) (t:=(-19148)) (by decide +kernel) s30319x0_2 p30319x0_5 (by decide +kernel))
private theorem g30319 : Mixed 30320 30323 := from_sparse (skip_interval (n:=3) (w:=0x83610) (by decide +kernel))
private theorem s30323x0_1 : Sum (candidate 30323) 1 192 235 := checked (by decide +kernel)
private theorem s30323x1_2 : Sum (candidate 30323) 193 46 (-1787) := checked (by decide +kernel)
private theorem s30323x0_2 : Sum (candidate 30323) 1 238 (-1552) := join (a:=1) (n:=192) (m:=46) (z:=235) (w:=(-1787)) s30323x0_1 s30323x1_2
private theorem p30323x0_1 : Sum (page 30323) 0 32 30360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30323x1_2 : Sum (page 30323) 32 32 (-24469) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30323x0_2 : Sum (page 30323) 0 64 5891 := join (a:=0) (n:=32) (m:=32) (z:=30360) (w:=(-24469)) p30323x0_1 p30323x1_2
private theorem p30323x2_3 : Sum (page 30323) 64 32 (-31224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30323x3_4 : Sum (page 30323) 96 32 22193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30323x4_5 : Sum (page 30323) 128 7 (-16013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30323x3_5 : Sum (page 30323) 96 39 6180 := join (a:=96) (n:=32) (m:=7) (z:=22193) (w:=(-16013)) p30323x3_4 p30323x4_5
private theorem p30323x2_5 : Sum (page 30323) 64 71 (-25044) := join (a:=64) (n:=32) (m:=39) (z:=(-31224)) (w:=6180) p30323x2_3 p30323x3_5
private theorem p30323x0_5 : Sum (page 30323) 0 135 (-19153) := join (a:=0) (n:=64) (m:=71) (z:=5891) (w:=(-25044)) p30323x0_2 p30323x2_5
private theorem r30323 : Mixed 30323 30324 := rect_one (certify (K:=238) (blocks:=135) (s:=(-1552)) (t:=(-19153)) (by decide +kernel) s30323x0_2 p30323x0_5 (by decide +kernel))
private theorem g30323 : Mixed 30324 30341 := from_sparse (skip_interval (n:=17) (w:=0x4048082e80028080604188081a08018083204) (by decide +kernel))
private theorem s30341x0_1 : Sum (candidate 30341) 1 192 375 := checked (by decide +kernel)
private theorem s30341x1_2 : Sum (candidate 30341) 193 46 (-1804) := checked (by decide +kernel)
private theorem s30341x0_2 : Sum (candidate 30341) 1 238 (-1429) := join (a:=1) (n:=192) (m:=46) (z:=375) (w:=(-1804)) s30341x0_1 s30341x1_2
private theorem p30341x0_1 : Sum (page 30341) 0 32 30297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30341x1_2 : Sum (page 30341) 32 32 (-24475) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30341x0_2 : Sum (page 30341) 0 64 5822 := join (a:=0) (n:=32) (m:=32) (z:=30297) (w:=(-24475)) p30341x0_1 p30341x1_2
private theorem p30341x2_3 : Sum (page 30341) 64 32 (-31212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30341x3_4 : Sum (page 30341) 96 32 22108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30341x4_5 : Sum (page 30341) 128 7 (-15994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30341x3_5 : Sum (page 30341) 96 39 6114 := join (a:=96) (n:=32) (m:=7) (z:=22108) (w:=(-15994)) p30341x3_4 p30341x4_5
private theorem p30341x2_5 : Sum (page 30341) 64 71 (-25098) := join (a:=64) (n:=32) (m:=39) (z:=(-31212)) (w:=6114) p30341x2_3 p30341x3_5
private theorem p30341x0_5 : Sum (page 30341) 0 135 (-19276) := join (a:=0) (n:=64) (m:=71) (z:=5822) (w:=(-25098)) p30341x0_2 p30341x2_5
private theorem r30341 : Mixed 30341 30342 := rect_one (certify (K:=238) (blocks:=135) (s:=(-1429)) (t:=(-19276)) (by decide +kernel) s30341x0_2 p30341x0_5 (by decide +kernel))
private theorem g30341 : Mixed 30342 30347 := from_sparse (skip_interval (n:=5) (w:=0x2018202602) (by decide +kernel))
private theorem s30347x0_1 : Sum (candidate 30347) 1 192 382 := checked (by decide +kernel)
private theorem s30347x1_2 : Sum (candidate 30347) 193 46 (-1858) := checked (by decide +kernel)
private theorem s30347x0_2 : Sum (candidate 30347) 1 238 (-1476) := join (a:=1) (n:=192) (m:=46) (z:=382) (w:=(-1858)) s30347x0_1 s30347x1_2
private theorem p30347x0_1 : Sum (page 30347) 0 32 30363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30347x1_2 : Sum (page 30347) 32 32 (-24555) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30347x0_2 : Sum (page 30347) 0 64 5808 := join (a:=0) (n:=32) (m:=32) (z:=30363) (w:=(-24555)) p30347x0_1 p30347x1_2
private theorem p30347x2_3 : Sum (page 30347) 64 32 (-31210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30347x3_4 : Sum (page 30347) 96 32 22174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30347x4_5 : Sum (page 30347) 128 7 (-16001) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30347x3_5 : Sum (page 30347) 96 39 6173 := join (a:=96) (n:=32) (m:=7) (z:=22174) (w:=(-16001)) p30347x3_4 p30347x4_5
private theorem p30347x2_5 : Sum (page 30347) 64 71 (-25037) := join (a:=64) (n:=32) (m:=39) (z:=(-31210)) (w:=6173) p30347x2_3 p30347x3_5
private theorem p30347x0_5 : Sum (page 30347) 0 135 (-19229) := join (a:=0) (n:=64) (m:=71) (z:=5808) (w:=(-25037)) p30347x0_2 p30347x2_5
private theorem r30347 : Mixed 30347 30348 := rect_one (certify (K:=238) (blocks:=135) (s:=(-1476)) (t:=(-19229)) (by decide +kernel) s30347x0_2 p30347x0_5 (by decide +kernel))
private theorem g30347 : Mixed 30348 30367 := from_sparse (skip_interval (n:=19) (w:=0x80a0401808c20803808120402808fe10018081604) (by decide +kernel))
private theorem s30367x0_1 : Sum (candidate 30367) 1 192 396 := checked (by decide +kernel)
private theorem s30367x1_2 : Sum (candidate 30367) 193 46 (-1976) := checked (by decide +kernel)
private theorem s30367x0_2 : Sum (candidate 30367) 1 238 (-1580) := join (a:=1) (n:=192) (m:=46) (z:=396) (w:=(-1976)) s30367x0_1 s30367x1_2
private theorem p30367x0_1 : Sum (page 30367) 0 32 30359 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30367x1_2 : Sum (page 30367) 32 32 (-24418) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30367x0_2 : Sum (page 30367) 0 64 5941 := join (a:=0) (n:=32) (m:=32) (z:=30359) (w:=(-24418)) p30367x0_1 p30367x1_2
private theorem p30367x2_3 : Sum (page 30367) 64 32 (-31168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30367x3_4 : Sum (page 30367) 96 32 22129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30367x4_5 : Sum (page 30367) 128 7 (-16027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30367x3_5 : Sum (page 30367) 96 39 6102 := join (a:=96) (n:=32) (m:=7) (z:=22129) (w:=(-16027)) p30367x3_4 p30367x4_5
private theorem p30367x2_5 : Sum (page 30367) 64 71 (-25066) := join (a:=64) (n:=32) (m:=39) (z:=(-31168)) (w:=6102) p30367x2_3 p30367x3_5
private theorem p30367x0_5 : Sum (page 30367) 0 135 (-19125) := join (a:=0) (n:=64) (m:=71) (z:=5941) (w:=(-25066)) p30367x0_2 p30367x2_5
private theorem r30367 : Mixed 30367 30368 := rect_one (certify (K:=238) (blocks:=135) (s:=(-1580)) (t:=(-19125)) (by decide +kernel) s30367x0_2 p30367x0_5 (by decide +kernel))
private theorem g30367 : Mixed 30368 30389 := from_sparse (skip_interval (n:=21) (w:=0x4018080a100b8080604088084a083e8080e043c8080620) (by decide +kernel))
private theorem s30389x0_1 : Sum (candidate 30389) 1 192 496 := checked (by decide +kernel)
private theorem s30389x1_2 : Sum (candidate 30389) 193 46 (-2029) := checked (by decide +kernel)
private theorem s30389x0_2 : Sum (candidate 30389) 1 238 (-1533) := join (a:=1) (n:=192) (m:=46) (z:=496) (w:=(-2029)) s30389x0_1 s30389x1_2
private theorem p30389x0_1 : Sum (page 30389) 0 32 30294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30389x1_2 : Sum (page 30389) 32 32 (-24444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30389x0_2 : Sum (page 30389) 0 64 5850 := join (a:=0) (n:=32) (m:=32) (z:=30294) (w:=(-24444)) p30389x0_1 p30389x1_2
private theorem p30389x2_3 : Sum (page 30389) 64 32 (-31161) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30389x3_4 : Sum (page 30389) 96 32 22128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30389x4_5 : Sum (page 30389) 128 7 (-15989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30389x3_5 : Sum (page 30389) 96 39 6139 := join (a:=96) (n:=32) (m:=7) (z:=22128) (w:=(-15989)) p30389x3_4 p30389x4_5
private theorem p30389x2_5 : Sum (page 30389) 64 71 (-25022) := join (a:=64) (n:=32) (m:=39) (z:=(-31161)) (w:=6139) p30389x2_3 p30389x3_5
private theorem p30389x0_5 : Sum (page 30389) 0 135 (-19172) := join (a:=0) (n:=64) (m:=71) (z:=5850) (w:=(-25022)) p30389x0_2 p30389x2_5
private theorem r30389 : Mixed 30389 30390 := rect_one (certify (K:=238) (blocks:=135) (s:=(-1533)) (t:=(-19172)) (by decide +kernel) s30389x0_2 p30389x0_5 (by decide +kernel))
private theorem g30389 : Mixed 30390 30391 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s30391x0_1 : Sum (candidate 30391) 1 192 502 := checked (by decide +kernel)
private theorem s30391x1_2 : Sum (candidate 30391) 193 46 (-2010) := checked (by decide +kernel)
private theorem s30391x0_2 : Sum (candidate 30391) 1 238 (-1508) := join (a:=1) (n:=192) (m:=46) (z:=502) (w:=(-2010)) s30391x0_1 s30391x1_2
private theorem p30391x0_1 : Sum (page 30391) 0 32 30260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30391x1_2 : Sum (page 30391) 32 32 (-24410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30391x0_2 : Sum (page 30391) 0 64 5850 := join (a:=0) (n:=32) (m:=32) (z:=30260) (w:=(-24410)) p30391x0_1 p30391x1_2
private theorem p30391x2_3 : Sum (page 30391) 64 32 (-31162) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30391x3_4 : Sum (page 30391) 96 32 22118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30391x4_5 : Sum (page 30391) 128 7 (-16003) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30391x3_5 : Sum (page 30391) 96 39 6115 := join (a:=96) (n:=32) (m:=7) (z:=22118) (w:=(-16003)) p30391x3_4 p30391x4_5
private theorem p30391x2_5 : Sum (page 30391) 64 71 (-25047) := join (a:=64) (n:=32) (m:=39) (z:=(-31162)) (w:=6115) p30391x2_3 p30391x3_5
private theorem p30391x0_5 : Sum (page 30391) 0 135 (-19197) := join (a:=0) (n:=64) (m:=71) (z:=5850) (w:=(-25047)) p30391x0_2 p30391x2_5
private theorem r30391 : Mixed 30391 30392 := rect_one (certify (K:=238) (blocks:=135) (s:=(-1508)) (t:=(-19197)) (by decide +kernel) s30391x0_2 p30391x0_5 (by decide +kernel))
private theorem g30391 : Mixed 30392 30403 := from_sparse (skip_interval (n:=11) (w:=0x80e4001808e204028081208) (by decide +kernel))
private theorem s30403x0_1 : Sum (candidate 30403) 1 192 456 := checked (by decide +kernel)
private theorem s30403x1_2 : Sum (candidate 30403) 193 45 (-1896) := checked (by decide +kernel)
private theorem s30403x0_2 : Sum (candidate 30403) 1 237 (-1440) := join (a:=1) (n:=192) (m:=45) (z:=456) (w:=(-1896)) s30403x0_1 s30403x1_2
private theorem p30403x0_1 : Sum (page 30403) 0 32 30312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30403x1_2 : Sum (page 30403) 32 32 (-24375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30403x0_2 : Sum (page 30403) 0 64 5937 := join (a:=0) (n:=32) (m:=32) (z:=30312) (w:=(-24375)) p30403x0_1 p30403x1_2
private theorem p30403x2_3 : Sum (page 30403) 64 32 (-31160) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30403x3_4 : Sum (page 30403) 96 32 22034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30403x4_5 : Sum (page 30403) 128 7 (-15989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p30403x3_5 : Sum (page 30403) 96 39 6045 := join (a:=96) (n:=32) (m:=7) (z:=22034) (w:=(-15989)) p30403x3_4 p30403x4_5
private theorem p30403x2_5 : Sum (page 30403) 64 71 (-25115) := join (a:=64) (n:=32) (m:=39) (z:=(-31160)) (w:=6045) p30403x2_3 p30403x3_5
private theorem p30403x0_5 : Sum (page 30403) 0 135 (-19178) := join (a:=0) (n:=64) (m:=71) (z:=5937) (w:=(-25115)) p30403x0_2 p30403x2_5
private theorem r30403 : Mixed 30403 30404 := rect_one (certify (K:=237) (blocks:=135) (s:=(-1440)) (t:=(-19178)) (by decide +kernel) s30403x0_2 p30403x0_5 (by decide +kernel))
private theorem g30403 : Mixed 30404 30427 := from_sparse (skip_interval (n:=23) (w:=0x83208018083a04098080610028082204048085e08068080604) (by decide +kernel))
private theorem h0_1 : Mixed 29917 29918 := r29917
private theorem h1_2 : Mixed 29918 29921 := g29917
private theorem h2_3 : Mixed 29921 29922 := r29921
private theorem h1_3 : Mixed 29918 29922 := mixed_join (b:=29921) h1_2 h2_3
private theorem h0_3 : Mixed 29917 29922 := mixed_join (b:=29918) h0_1 h1_3
private theorem h3_4 : Mixed 29922 29927 := g29921
private theorem h4_5 : Mixed 29927 29928 := r29927
private theorem h5_6 : Mixed 29928 29929 := g29927
private theorem h4_6 : Mixed 29927 29929 := mixed_join (b:=29928) h4_5 h5_6
private theorem h3_6 : Mixed 29922 29929 := mixed_join (b:=29927) h3_4 h4_6
private theorem h0_6 : Mixed 29917 29929 := mixed_join (b:=29922) h0_3 h3_6
private theorem h6_7 : Mixed 29929 29930 := r29929
private theorem h7_8 : Mixed 29930 29947 := g29929
private theorem h8_9 : Mixed 29947 29948 := r29947
private theorem h7_9 : Mixed 29930 29948 := mixed_join (b:=29947) h7_8 h8_9
private theorem h6_9 : Mixed 29929 29948 := mixed_join (b:=29930) h6_7 h7_9
private theorem h9_10 : Mixed 29948 29959 := g29947
private theorem h10_11 : Mixed 29959 29960 := r29959
private theorem h11_12 : Mixed 29960 29983 := g29959
private theorem h10_12 : Mixed 29959 29983 := mixed_join (b:=29960) h10_11 h11_12
private theorem h9_12 : Mixed 29948 29983 := mixed_join (b:=29959) h9_10 h10_12
private theorem h6_12 : Mixed 29929 29983 := mixed_join (b:=29948) h6_9 h9_12
private theorem h0_12 : Mixed 29917 29983 := mixed_join (b:=29929) h0_6 h6_12
private theorem h12_13 : Mixed 29983 29984 := r29983
private theorem h13_14 : Mixed 29984 29989 := g29983
private theorem h14_15 : Mixed 29989 29990 := r29989
private theorem h13_15 : Mixed 29984 29990 := mixed_join (b:=29989) h13_14 h14_15
private theorem h12_15 : Mixed 29983 29990 := mixed_join (b:=29984) h12_13 h13_15
private theorem h15_16 : Mixed 29990 30011 := g29989
private theorem h16_17 : Mixed 30011 30012 := r30011
private theorem h17_18 : Mixed 30012 30013 := g30011
private theorem h16_18 : Mixed 30011 30013 := mixed_join (b:=30012) h16_17 h17_18
private theorem h15_18 : Mixed 29990 30013 := mixed_join (b:=30011) h15_16 h16_18
private theorem h12_18 : Mixed 29983 30013 := mixed_join (b:=29990) h12_15 h15_18
private theorem h18_19 : Mixed 30013 30014 := r30013
private theorem h19_20 : Mixed 30014 30029 := g30013
private theorem h20_21 : Mixed 30029 30030 := r30029
private theorem h19_21 : Mixed 30014 30030 := mixed_join (b:=30029) h19_20 h20_21
private theorem h18_21 : Mixed 30013 30030 := mixed_join (b:=30014) h18_19 h19_21
private theorem h21_22 : Mixed 30030 30047 := g30029
private theorem h22_23 : Mixed 30047 30048 := r30047
private theorem h23_24 : Mixed 30048 30059 := g30047
private theorem h22_24 : Mixed 30047 30059 := mixed_join (b:=30048) h22_23 h23_24
private theorem h21_24 : Mixed 30030 30059 := mixed_join (b:=30047) h21_22 h22_24
private theorem h18_24 : Mixed 30013 30059 := mixed_join (b:=30030) h18_21 h21_24
private theorem h12_24 : Mixed 29983 30059 := mixed_join (b:=30013) h12_18 h18_24
private theorem h0_24 : Mixed 29917 30059 := mixed_join (b:=29983) h0_12 h12_24
private theorem h24_25 : Mixed 30059 30060 := r30059
private theorem h25_26 : Mixed 30060 30071 := g30059
private theorem h26_27 : Mixed 30071 30072 := r30071
private theorem h25_27 : Mixed 30060 30072 := mixed_join (b:=30071) h25_26 h26_27
private theorem h24_27 : Mixed 30059 30072 := mixed_join (b:=30060) h24_25 h25_27
private theorem h27_28 : Mixed 30072 30089 := g30071
private theorem h28_29 : Mixed 30089 30090 := r30089
private theorem h29_30 : Mixed 30090 30091 := g30089
private theorem h28_30 : Mixed 30089 30091 := mixed_join (b:=30090) h28_29 h29_30
private theorem h27_30 : Mixed 30072 30091 := mixed_join (b:=30089) h27_28 h28_30
private theorem h24_30 : Mixed 30059 30091 := mixed_join (b:=30072) h24_27 h27_30
private theorem h30_31 : Mixed 30091 30092 := r30091
private theorem h31_32 : Mixed 30092 30097 := g30091
private theorem h32_33 : Mixed 30097 30098 := r30097
private theorem h31_33 : Mixed 30092 30098 := mixed_join (b:=30097) h31_32 h32_33
private theorem h30_33 : Mixed 30091 30098 := mixed_join (b:=30092) h30_31 h31_33
private theorem h33_34 : Mixed 30098 30103 := g30097
private theorem h34_35 : Mixed 30103 30104 := r30103
private theorem h35_36 : Mixed 30104 30109 := g30103
private theorem h34_36 : Mixed 30103 30109 := mixed_join (b:=30104) h34_35 h35_36
private theorem h33_36 : Mixed 30098 30109 := mixed_join (b:=30103) h33_34 h34_36
private theorem h30_36 : Mixed 30091 30109 := mixed_join (b:=30098) h30_33 h33_36
private theorem h24_36 : Mixed 30059 30109 := mixed_join (b:=30091) h24_30 h30_36
private theorem h36_37 : Mixed 30109 30110 := r30109
private theorem h37_38 : Mixed 30110 30113 := g30109
private theorem h38_39 : Mixed 30113 30114 := r30113
private theorem h37_39 : Mixed 30110 30114 := mixed_join (b:=30113) h37_38 h38_39
private theorem h36_39 : Mixed 30109 30114 := mixed_join (b:=30110) h36_37 h37_39
private theorem h39_40 : Mixed 30114 30119 := g30113
private theorem h40_41 : Mixed 30119 30120 := r30119
private theorem h41_42 : Mixed 30120 30133 := g30119
private theorem h40_42 : Mixed 30119 30133 := mixed_join (b:=30120) h40_41 h41_42
private theorem h39_42 : Mixed 30114 30133 := mixed_join (b:=30119) h39_40 h40_42
private theorem h36_42 : Mixed 30109 30133 := mixed_join (b:=30114) h36_39 h39_42
private theorem h42_43 : Mixed 30133 30134 := r30133
private theorem h43_44 : Mixed 30134 30137 := g30133
private theorem h44_45 : Mixed 30137 30138 := r30137
private theorem h43_45 : Mixed 30134 30138 := mixed_join (b:=30137) h43_44 h44_45
private theorem h42_45 : Mixed 30133 30138 := mixed_join (b:=30134) h42_43 h43_45
private theorem h45_46 : Mixed 30138 30139 := g30137
private theorem h46_47 : Mixed 30139 30140 := r30139
private theorem h47_48 : Mixed 30140 30161 := g30139
private theorem h46_48 : Mixed 30139 30161 := mixed_join (b:=30140) h46_47 h47_48
private theorem h45_48 : Mixed 30138 30161 := mixed_join (b:=30139) h45_46 h46_48
private theorem h42_48 : Mixed 30133 30161 := mixed_join (b:=30138) h42_45 h45_48
private theorem h36_48 : Mixed 30109 30161 := mixed_join (b:=30133) h36_42 h42_48
private theorem h24_48 : Mixed 30059 30161 := mixed_join (b:=30109) h24_36 h36_48
private theorem h0_48 : Mixed 29917 30161 := mixed_join (b:=30059) h0_24 h24_48
private theorem h48_49 : Mixed 30161 30162 := r30161
private theorem h49_50 : Mixed 30162 30169 := g30161
private theorem h50_51 : Mixed 30169 30170 := r30169
private theorem h49_51 : Mixed 30162 30170 := mixed_join (b:=30169) h49_50 h50_51
private theorem h48_51 : Mixed 30161 30170 := mixed_join (b:=30162) h48_49 h49_51
private theorem h51_52 : Mixed 30170 30181 := g30169
private theorem h52_53 : Mixed 30181 30182 := r30181
private theorem h53_54 : Mixed 30182 30187 := g30181
private theorem h52_54 : Mixed 30181 30187 := mixed_join (b:=30182) h52_53 h53_54
private theorem h51_54 : Mixed 30170 30187 := mixed_join (b:=30181) h51_52 h52_54
private theorem h48_54 : Mixed 30161 30187 := mixed_join (b:=30170) h48_51 h51_54
private theorem h54_55 : Mixed 30187 30188 := r30187
private theorem h55_56 : Mixed 30188 30197 := g30187
private theorem h56_57 : Mixed 30197 30198 := r30197
private theorem h55_57 : Mixed 30188 30198 := mixed_join (b:=30197) h55_56 h56_57
private theorem h54_57 : Mixed 30187 30198 := mixed_join (b:=30188) h54_55 h55_57
private theorem h57_58 : Mixed 30198 30203 := g30197
private theorem h58_59 : Mixed 30203 30204 := r30203
private theorem h59_60 : Mixed 30204 30211 := g30203
private theorem h58_60 : Mixed 30203 30211 := mixed_join (b:=30204) h58_59 h59_60
private theorem h57_60 : Mixed 30198 30211 := mixed_join (b:=30203) h57_58 h58_60
private theorem h54_60 : Mixed 30187 30211 := mixed_join (b:=30198) h54_57 h57_60
private theorem h48_60 : Mixed 30161 30211 := mixed_join (b:=30187) h48_54 h54_60
private theorem h60_61 : Mixed 30211 30212 := r30211
private theorem h61_62 : Mixed 30212 30223 := g30211
private theorem h62_63 : Mixed 30223 30224 := r30223
private theorem h61_63 : Mixed 30212 30224 := mixed_join (b:=30223) h61_62 h62_63
private theorem h60_63 : Mixed 30211 30224 := mixed_join (b:=30212) h60_61 h61_63
private theorem h63_64 : Mixed 30224 30241 := g30223
private theorem h64_65 : Mixed 30241 30242 := r30241
private theorem h65_66 : Mixed 30242 30253 := g30241
private theorem h64_66 : Mixed 30241 30253 := mixed_join (b:=30242) h64_65 h65_66
private theorem h63_66 : Mixed 30224 30253 := mixed_join (b:=30241) h63_64 h64_66
private theorem h60_66 : Mixed 30211 30253 := mixed_join (b:=30224) h60_63 h63_66
private theorem h66_67 : Mixed 30253 30254 := r30253
private theorem h67_68 : Mixed 30254 30259 := g30253
private theorem h68_69 : Mixed 30259 30260 := r30259
private theorem h67_69 : Mixed 30254 30260 := mixed_join (b:=30259) h67_68 h68_69
private theorem h66_69 : Mixed 30253 30260 := mixed_join (b:=30254) h66_67 h67_69
private theorem h69_70 : Mixed 30260 30269 := g30259
private theorem h70_71 : Mixed 30269 30270 := r30269
private theorem h71_72 : Mixed 30270 30271 := g30269
private theorem h70_72 : Mixed 30269 30271 := mixed_join (b:=30270) h70_71 h71_72
private theorem h69_72 : Mixed 30260 30271 := mixed_join (b:=30269) h69_70 h70_72
private theorem h66_72 : Mixed 30253 30271 := mixed_join (b:=30260) h66_69 h69_72
private theorem h60_72 : Mixed 30211 30271 := mixed_join (b:=30253) h60_66 h66_72
private theorem h48_72 : Mixed 30161 30271 := mixed_join (b:=30211) h48_60 h60_72
private theorem h72_73 : Mixed 30271 30272 := r30271
private theorem h73_74 : Mixed 30272 30293 := g30271
private theorem h74_75 : Mixed 30293 30294 := r30293
private theorem h73_75 : Mixed 30272 30294 := mixed_join (b:=30293) h73_74 h74_75
private theorem h72_75 : Mixed 30271 30294 := mixed_join (b:=30272) h72_73 h73_75
private theorem h75_76 : Mixed 30294 30307 := g30293
private theorem h76_77 : Mixed 30307 30308 := r30307
private theorem h77_78 : Mixed 30308 30313 := g30307
private theorem h76_78 : Mixed 30307 30313 := mixed_join (b:=30308) h76_77 h77_78
private theorem h75_78 : Mixed 30294 30313 := mixed_join (b:=30307) h75_76 h76_78
private theorem h72_78 : Mixed 30271 30313 := mixed_join (b:=30294) h72_75 h75_78
private theorem h78_79 : Mixed 30313 30314 := r30313
private theorem h79_80 : Mixed 30314 30319 := g30313
private theorem h80_81 : Mixed 30319 30320 := r30319
private theorem h79_81 : Mixed 30314 30320 := mixed_join (b:=30319) h79_80 h80_81
private theorem h78_81 : Mixed 30313 30320 := mixed_join (b:=30314) h78_79 h79_81
private theorem h81_82 : Mixed 30320 30323 := g30319
private theorem h82_83 : Mixed 30323 30324 := r30323
private theorem h83_84 : Mixed 30324 30341 := g30323
private theorem h82_84 : Mixed 30323 30341 := mixed_join (b:=30324) h82_83 h83_84
private theorem h81_84 : Mixed 30320 30341 := mixed_join (b:=30323) h81_82 h82_84
private theorem h78_84 : Mixed 30313 30341 := mixed_join (b:=30320) h78_81 h81_84
private theorem h72_84 : Mixed 30271 30341 := mixed_join (b:=30313) h72_78 h78_84
private theorem h84_85 : Mixed 30341 30342 := r30341
private theorem h85_86 : Mixed 30342 30347 := g30341
private theorem h86_87 : Mixed 30347 30348 := r30347
private theorem h85_87 : Mixed 30342 30348 := mixed_join (b:=30347) h85_86 h86_87
private theorem h84_87 : Mixed 30341 30348 := mixed_join (b:=30342) h84_85 h85_87
private theorem h87_88 : Mixed 30348 30367 := g30347
private theorem h88_89 : Mixed 30367 30368 := r30367
private theorem h89_90 : Mixed 30368 30389 := g30367
private theorem h88_90 : Mixed 30367 30389 := mixed_join (b:=30368) h88_89 h89_90
private theorem h87_90 : Mixed 30348 30389 := mixed_join (b:=30367) h87_88 h88_90
private theorem h84_90 : Mixed 30341 30389 := mixed_join (b:=30348) h84_87 h87_90
private theorem h90_91 : Mixed 30389 30390 := r30389
private theorem h91_92 : Mixed 30390 30391 := g30389
private theorem h92_93 : Mixed 30391 30392 := r30391
private theorem h91_93 : Mixed 30390 30392 := mixed_join (b:=30391) h91_92 h92_93
private theorem h90_93 : Mixed 30389 30392 := mixed_join (b:=30390) h90_91 h91_93
private theorem h93_94 : Mixed 30392 30403 := g30391
private theorem h94_95 : Mixed 30403 30404 := r30403
private theorem h95_96 : Mixed 30404 30427 := g30403
private theorem h94_96 : Mixed 30403 30427 := mixed_join (b:=30404) h94_95 h95_96
private theorem h93_96 : Mixed 30392 30427 := mixed_join (b:=30403) h93_94 h94_96
private theorem h90_96 : Mixed 30389 30427 := mixed_join (b:=30392) h90_93 h93_96
private theorem h84_96 : Mixed 30341 30427 := mixed_join (b:=30389) h84_90 h90_96
private theorem h72_96 : Mixed 30271 30427 := mixed_join (b:=30341) h72_84 h84_96
private theorem h48_96 : Mixed 30161 30427 := mixed_join (b:=30271) h48_72 h72_96
private theorem h0_96 : Mixed 29917 30427 := mixed_join (b:=30161) h0_48 h48_96
public theorem rows : Mixed 29917 30427 := h0_96
end ButheNumeric.Rect.RectGroup069
