module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup025
private theorem s9293x0_1 : Sum (candidate 9293) 1 192 (-475) := checked (by decide +kernel)
private theorem s9293x1_2 : Sum (candidate 9293) 193 192 1873 := checked (by decide +kernel)
private theorem s9293x2_3 : Sum (candidate 9293) 385 46 (-857) := checked (by decide +kernel)
private theorem s9293x1_3 : Sum (candidate 9293) 193 238 1016 := join (a:=193) (n:=192) (m:=46) (z:=1873) (w:=(-857)) s9293x1_2 s9293x2_3
private theorem s9293x0_3 : Sum (candidate 9293) 1 430 541 := join (a:=1) (n:=192) (m:=238) (z:=(-475)) (w:=1016) s9293x0_1 s9293x1_3
private theorem p9293x0_1 : Sum (page 9293) 0 32 99046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9293x1_2 : Sum (page 9293) 32 32 (-79829) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9293x0_2 : Sum (page 9293) 0 64 19217 := join (a:=0) (n:=32) (m:=32) (z:=99046) (w:=(-79829)) p9293x0_1 p9293x1_2
private theorem p9293x2_3 : Sum (page 9293) 64 32 (-101991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9293x3_4 : Sum (page 9293) 96 32 72394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9293x2_4 : Sum (page 9293) 64 64 (-29597) := join (a:=64) (n:=32) (m:=32) (z:=(-101991)) (w:=72394) p9293x2_3 p9293x3_4
private theorem p9293x0_4 : Sum (page 9293) 0 128 (-10380) := join (a:=0) (n:=64) (m:=64) (z:=19217) (w:=(-29597)) p9293x0_2 p9293x2_4
private theorem p9293x4_5 : Sum (page 9293) 128 32 10765 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9293x5_6 : Sum (page 9293) 160 32 3528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9293x4_6 : Sum (page 9293) 128 64 14293 := join (a:=128) (n:=32) (m:=32) (z:=10765) (w:=3528) p9293x4_5 p9293x5_6
private theorem p9293x6_7 : Sum (page 9293) 192 32 (-47149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9293x7_8 : Sum (page 9293) 224 20 28936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9293x6_8 : Sum (page 9293) 192 52 (-18213) := join (a:=192) (n:=32) (m:=20) (z:=(-47149)) (w:=28936) p9293x6_7 p9293x7_8
private theorem p9293x4_8 : Sum (page 9293) 128 116 (-3920) := join (a:=128) (n:=64) (m:=52) (z:=14293) (w:=(-18213)) p9293x4_6 p9293x6_8
private theorem p9293x0_8 : Sum (page 9293) 0 244 (-14300) := join (a:=0) (n:=128) (m:=116) (z:=(-10380)) (w:=(-3920)) p9293x0_4 p9293x4_8
private theorem r9293 : Mixed 9293 9294 := rect_one (certify (K:=430) (blocks:=244) (s:=541) (t:=(-14300)) (by decide +kernel) s9293x0_3 p9293x0_8 (by decide +kernel))
private theorem g9293 : Mixed 9294 9311 := from_sparse (skip_interval (n:=17) (w:=0x2018105202028200602238102202048400a02) (by decide +kernel))
private theorem s9311x0_1 : Sum (candidate 9311) 1 192 (-670) := checked (by decide +kernel)
private theorem s9311x1_2 : Sum (candidate 9311) 193 192 2214 := checked (by decide +kernel)
private theorem s9311x2_3 : Sum (candidate 9311) 385 47 (-844) := checked (by decide +kernel)
private theorem s9311x1_3 : Sum (candidate 9311) 193 239 1370 := join (a:=193) (n:=192) (m:=47) (z:=2214) (w:=(-844)) s9311x1_2 s9311x2_3
private theorem s9311x0_3 : Sum (candidate 9311) 1 431 700 := join (a:=1) (n:=192) (m:=239) (z:=(-670)) (w:=1370) s9311x0_1 s9311x1_3
private theorem p9311x0_1 : Sum (page 9311) 0 32 98969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9311x1_2 : Sum (page 9311) 32 32 (-79702) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9311x0_2 : Sum (page 9311) 0 64 19267 := join (a:=0) (n:=32) (m:=32) (z:=98969) (w:=(-79702)) p9311x0_1 p9311x1_2
private theorem p9311x2_3 : Sum (page 9311) 64 32 (-101891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9311x3_4 : Sum (page 9311) 96 32 72181 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9311x2_4 : Sum (page 9311) 64 64 (-29710) := join (a:=64) (n:=32) (m:=32) (z:=(-101891)) (w:=72181) p9311x2_3 p9311x3_4
private theorem p9311x0_4 : Sum (page 9311) 0 128 (-10443) := join (a:=0) (n:=64) (m:=64) (z:=19267) (w:=(-29710)) p9311x0_2 p9311x2_4
private theorem p9311x4_5 : Sum (page 9311) 128 32 10686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9311x5_6 : Sum (page 9311) 160 32 3458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9311x4_6 : Sum (page 9311) 128 64 14144 := join (a:=128) (n:=32) (m:=32) (z:=10686) (w:=3458) p9311x4_5 p9311x5_6
private theorem p9311x6_7 : Sum (page 9311) 192 32 (-47021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9311x7_8 : Sum (page 9311) 224 19 34863 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9311x6_8 : Sum (page 9311) 192 51 (-12158) := join (a:=192) (n:=32) (m:=19) (z:=(-47021)) (w:=34863) p9311x6_7 p9311x7_8
private theorem p9311x4_8 : Sum (page 9311) 128 115 1986 := join (a:=128) (n:=64) (m:=51) (z:=14144) (w:=(-12158)) p9311x4_6 p9311x6_8
private theorem p9311x0_8 : Sum (page 9311) 0 243 (-8457) := join (a:=0) (n:=128) (m:=115) (z:=(-10443)) (w:=1986) p9311x0_4 p9311x4_8
private theorem r9311 : Mixed 9311 9312 := rect_one (certify (K:=431) (blocks:=243) (s:=700) (t:=(-8457)) (by decide +kernel) s9311x0_3 p9311x0_8 (by decide +kernel))
private theorem g9311 : Mixed 9312 9319 := from_sparse (skip_interval (n:=7) (w:=0x80e04288088620) (by decide +kernel))
private theorem s9319x0_1 : Sum (candidate 9319) 1 192 (-764) := checked (by decide +kernel)
private theorem s9319x1_2 : Sum (candidate 9319) 193 192 2206 := checked (by decide +kernel)
private theorem s9319x2_3 : Sum (candidate 9319) 385 47 (-908) := checked (by decide +kernel)
private theorem s9319x1_3 : Sum (candidate 9319) 193 239 1298 := join (a:=193) (n:=192) (m:=47) (z:=2206) (w:=(-908)) s9319x1_2 s9319x2_3
private theorem s9319x0_3 : Sum (candidate 9319) 1 431 534 := join (a:=1) (n:=192) (m:=239) (z:=(-764)) (w:=1298) s9319x0_1 s9319x1_3
private theorem p9319x0_1 : Sum (page 9319) 0 32 98781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9319x1_2 : Sum (page 9319) 32 32 (-79611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9319x0_2 : Sum (page 9319) 0 64 19170 := join (a:=0) (n:=32) (m:=32) (z:=98781) (w:=(-79611)) p9319x0_1 p9319x1_2
private theorem p9319x2_3 : Sum (page 9319) 64 32 (-101806) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9319x3_4 : Sum (page 9319) 96 32 72160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9319x2_4 : Sum (page 9319) 64 64 (-29646) := join (a:=64) (n:=32) (m:=32) (z:=(-101806)) (w:=72160) p9319x2_3 p9319x3_4
private theorem p9319x0_4 : Sum (page 9319) 0 128 (-10476) := join (a:=0) (n:=64) (m:=64) (z:=19170) (w:=(-29646)) p9319x0_2 p9319x2_4
private theorem p9319x4_5 : Sum (page 9319) 128 32 10783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9319x5_6 : Sum (page 9319) 160 32 3519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9319x4_6 : Sum (page 9319) 128 64 14302 := join (a:=128) (n:=32) (m:=32) (z:=10783) (w:=3519) p9319x4_5 p9319x5_6
private theorem p9319x6_7 : Sum (page 9319) 192 32 (-46977) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9319x7_8 : Sum (page 9319) 224 19 34860 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9319x6_8 : Sum (page 9319) 192 51 (-12117) := join (a:=192) (n:=32) (m:=19) (z:=(-46977)) (w:=34860) p9319x6_7 p9319x7_8
private theorem p9319x4_8 : Sum (page 9319) 128 115 2185 := join (a:=128) (n:=64) (m:=51) (z:=14302) (w:=(-12117)) p9319x4_6 p9319x6_8
private theorem p9319x0_8 : Sum (page 9319) 0 243 (-8291) := join (a:=0) (n:=128) (m:=115) (z:=(-10476)) (w:=2185) p9319x0_4 p9319x4_8
private theorem r9319 : Mixed 9319 9320 := rect_one (certify (K:=431) (blocks:=243) (s:=534) (t:=(-8291)) (by decide +kernel) s9319x0_3 p9319x0_8 (by decide +kernel))
private theorem g9319 : Mixed 9320 9323 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s9323x0_1 : Sum (candidate 9323) 1 192 (-892) := checked (by decide +kernel)
private theorem s9323x1_2 : Sum (candidate 9323) 193 192 2273 := checked (by decide +kernel)
private theorem s9323x2_3 : Sum (candidate 9323) 385 47 (-856) := checked (by decide +kernel)
private theorem s9323x1_3 : Sum (candidate 9323) 193 239 1417 := join (a:=193) (n:=192) (m:=47) (z:=2273) (w:=(-856)) s9323x1_2 s9323x2_3
private theorem s9323x0_3 : Sum (candidate 9323) 1 431 525 := join (a:=1) (n:=192) (m:=239) (z:=(-892)) (w:=1417) s9323x0_1 s9323x1_3
private theorem p9323x0_1 : Sum (page 9323) 0 32 98786 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9323x1_2 : Sum (page 9323) 32 32 (-79649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9323x0_2 : Sum (page 9323) 0 64 19137 := join (a:=0) (n:=32) (m:=32) (z:=98786) (w:=(-79649)) p9323x0_1 p9323x1_2
private theorem p9323x2_3 : Sum (page 9323) 64 32 (-101674) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9323x3_4 : Sum (page 9323) 96 32 72155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9323x2_4 : Sum (page 9323) 64 64 (-29519) := join (a:=64) (n:=32) (m:=32) (z:=(-101674)) (w:=72155) p9323x2_3 p9323x3_4
private theorem p9323x0_4 : Sum (page 9323) 0 128 (-10382) := join (a:=0) (n:=64) (m:=64) (z:=19137) (w:=(-29519)) p9323x0_2 p9323x2_4
private theorem p9323x4_5 : Sum (page 9323) 128 32 10650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9323x5_6 : Sum (page 9323) 160 32 3540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9323x4_6 : Sum (page 9323) 128 64 14190 := join (a:=128) (n:=32) (m:=32) (z:=10650) (w:=3540) p9323x4_5 p9323x5_6
private theorem p9323x6_7 : Sum (page 9323) 192 32 (-46933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9323x7_8 : Sum (page 9323) 224 19 34843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9323x6_8 : Sum (page 9323) 192 51 (-12090) := join (a:=192) (n:=32) (m:=19) (z:=(-46933)) (w:=34843) p9323x6_7 p9323x7_8
private theorem p9323x4_8 : Sum (page 9323) 128 115 2100 := join (a:=128) (n:=64) (m:=51) (z:=14190) (w:=(-12090)) p9323x4_6 p9323x6_8
private theorem p9323x0_8 : Sum (page 9323) 0 243 (-8282) := join (a:=0) (n:=128) (m:=115) (z:=(-10382)) (w:=2100) p9323x0_4 p9323x4_8
private theorem r9323 : Mixed 9323 9324 := rect_one (certify (K:=431) (blocks:=243) (s:=525) (t:=(-8282)) (by decide +kernel) s9323x0_3 p9323x0_8 (by decide +kernel))
private theorem g9323 : Mixed 9324 9337 := from_sparse (skip_interval (n:=13) (w:=0x8028081204038082610018083204) (by decide +kernel))
private theorem s9337x0_1 : Sum (candidate 9337) 1 192 (-361) := checked (by decide +kernel)
private theorem s9337x1_2 : Sum (candidate 9337) 193 192 1933 := checked (by decide +kernel)
private theorem s9337x2_3 : Sum (candidate 9337) 385 46 (-912) := checked (by decide +kernel)
private theorem s9337x1_3 : Sum (candidate 9337) 193 238 1021 := join (a:=193) (n:=192) (m:=46) (z:=1933) (w:=(-912)) s9337x1_2 s9337x2_3
private theorem s9337x0_3 : Sum (candidate 9337) 1 430 660 := join (a:=1) (n:=192) (m:=238) (z:=(-361)) (w:=1021) s9337x0_1 s9337x1_3
private theorem p9337x0_1 : Sum (page 9337) 0 32 98639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9337x1_2 : Sum (page 9337) 32 32 (-79459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9337x0_2 : Sum (page 9337) 0 64 19180 := join (a:=0) (n:=32) (m:=32) (z:=98639) (w:=(-79459)) p9337x0_1 p9337x1_2
private theorem p9337x2_3 : Sum (page 9337) 64 32 (-101548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9337x3_4 : Sum (page 9337) 96 32 72025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9337x2_4 : Sum (page 9337) 64 64 (-29523) := join (a:=64) (n:=32) (m:=32) (z:=(-101548)) (w:=72025) p9337x2_3 p9337x3_4
private theorem p9337x0_4 : Sum (page 9337) 0 128 (-10343) := join (a:=0) (n:=64) (m:=64) (z:=19180) (w:=(-29523)) p9337x0_2 p9337x2_4
private theorem p9337x4_5 : Sum (page 9337) 128 32 10594 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9337x5_6 : Sum (page 9337) 160 32 3469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9337x4_6 : Sum (page 9337) 128 64 14063 := join (a:=128) (n:=32) (m:=32) (z:=10594) (w:=3469) p9337x4_5 p9337x5_6
private theorem p9337x6_7 : Sum (page 9337) 192 32 (-46918) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9337x7_8 : Sum (page 9337) 224 19 34799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9337x6_8 : Sum (page 9337) 192 51 (-12119) := join (a:=192) (n:=32) (m:=19) (z:=(-46918)) (w:=34799) p9337x6_7 p9337x7_8
private theorem p9337x4_8 : Sum (page 9337) 128 115 1944 := join (a:=128) (n:=64) (m:=51) (z:=14063) (w:=(-12119)) p9337x4_6 p9337x6_8
private theorem p9337x0_8 : Sum (page 9337) 0 243 (-8399) := join (a:=0) (n:=128) (m:=115) (z:=(-10343)) (w:=1944) p9337x0_4 p9337x4_8
private theorem r9337 : Mixed 9337 9338 := rect_one (certify (K:=430) (blocks:=243) (s:=660) (t:=(-8399)) (by decide +kernel) s9337x0_3 p9337x0_8 (by decide +kernel))
private theorem g9337 : Mixed 9338 9341 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s9341x0_1 : Sum (candidate 9341) 1 192 (-429) := checked (by decide +kernel)
private theorem s9341x1_2 : Sum (candidate 9341) 193 192 2028 := checked (by decide +kernel)
private theorem s9341x2_3 : Sum (candidate 9341) 385 46 (-945) := checked (by decide +kernel)
private theorem s9341x1_3 : Sum (candidate 9341) 193 238 1083 := join (a:=193) (n:=192) (m:=46) (z:=2028) (w:=(-945)) s9341x1_2 s9341x2_3
private theorem s9341x0_3 : Sum (candidate 9341) 1 430 654 := join (a:=1) (n:=192) (m:=238) (z:=(-429)) (w:=1083) s9341x0_1 s9341x1_3
private theorem p9341x0_1 : Sum (page 9341) 0 32 98618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9341x1_2 : Sum (page 9341) 32 32 (-79450) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9341x0_2 : Sum (page 9341) 0 64 19168 := join (a:=0) (n:=32) (m:=32) (z:=98618) (w:=(-79450)) p9341x0_1 p9341x1_2
private theorem p9341x2_3 : Sum (page 9341) 64 32 (-101520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9341x3_4 : Sum (page 9341) 96 32 71956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9341x2_4 : Sum (page 9341) 64 64 (-29564) := join (a:=64) (n:=32) (m:=32) (z:=(-101520)) (w:=71956) p9341x2_3 p9341x3_4
private theorem p9341x0_4 : Sum (page 9341) 0 128 (-10396) := join (a:=0) (n:=64) (m:=64) (z:=19168) (w:=(-29564)) p9341x0_2 p9341x2_4
private theorem p9341x4_5 : Sum (page 9341) 128 32 10629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9341x5_6 : Sum (page 9341) 160 32 3445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9341x4_6 : Sum (page 9341) 128 64 14074 := join (a:=128) (n:=32) (m:=32) (z:=10629) (w:=3445) p9341x4_5 p9341x5_6
private theorem p9341x6_7 : Sum (page 9341) 192 32 (-46844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9341x7_8 : Sum (page 9341) 224 19 34773 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9341x6_8 : Sum (page 9341) 192 51 (-12071) := join (a:=192) (n:=32) (m:=19) (z:=(-46844)) (w:=34773) p9341x6_7 p9341x7_8
private theorem p9341x4_8 : Sum (page 9341) 128 115 2003 := join (a:=128) (n:=64) (m:=51) (z:=14074) (w:=(-12071)) p9341x4_6 p9341x6_8
private theorem p9341x0_8 : Sum (page 9341) 0 243 (-8393) := join (a:=0) (n:=128) (m:=115) (z:=(-10396)) (w:=2003) p9341x0_4 p9341x4_8
private theorem r9341 : Mixed 9341 9342 := rect_one (certify (K:=430) (blocks:=243) (s:=654) (t:=(-8393)) (by decide +kernel) s9341x0_3 p9341x0_8 (by decide +kernel))
private theorem g9341 : Mixed 9342 9343 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s9343x0_1 : Sum (candidate 9343) 1 192 (-568) := checked (by decide +kernel)
private theorem s9343x1_2 : Sum (candidate 9343) 193 192 2041 := checked (by decide +kernel)
private theorem s9343x2_3 : Sum (candidate 9343) 385 46 (-904) := checked (by decide +kernel)
private theorem s9343x1_3 : Sum (candidate 9343) 193 238 1137 := join (a:=193) (n:=192) (m:=46) (z:=2041) (w:=(-904)) s9343x1_2 s9343x2_3
private theorem s9343x0_3 : Sum (candidate 9343) 1 430 569 := join (a:=1) (n:=192) (m:=238) (z:=(-568)) (w:=1137) s9343x0_1 s9343x1_3
private theorem p9343x0_1 : Sum (page 9343) 0 32 98602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9343x1_2 : Sum (page 9343) 32 32 (-79438) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9343x0_2 : Sum (page 9343) 0 64 19164 := join (a:=0) (n:=32) (m:=32) (z:=98602) (w:=(-79438)) p9343x0_1 p9343x1_2
private theorem p9343x2_3 : Sum (page 9343) 64 32 (-101557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9343x3_4 : Sum (page 9343) 96 32 71955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9343x2_4 : Sum (page 9343) 64 64 (-29602) := join (a:=64) (n:=32) (m:=32) (z:=(-101557)) (w:=71955) p9343x2_3 p9343x3_4
private theorem p9343x0_4 : Sum (page 9343) 0 128 (-10438) := join (a:=0) (n:=64) (m:=64) (z:=19164) (w:=(-29602)) p9343x0_2 p9343x2_4
private theorem p9343x4_5 : Sum (page 9343) 128 32 10759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9343x5_6 : Sum (page 9343) 160 32 3463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9343x4_6 : Sum (page 9343) 128 64 14222 := join (a:=128) (n:=32) (m:=32) (z:=10759) (w:=3463) p9343x4_5 p9343x5_6
private theorem p9343x6_7 : Sum (page 9343) 192 32 (-46846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9343x7_8 : Sum (page 9343) 224 19 34754 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9343x6_8 : Sum (page 9343) 192 51 (-12092) := join (a:=192) (n:=32) (m:=19) (z:=(-46846)) (w:=34754) p9343x6_7 p9343x7_8
private theorem p9343x4_8 : Sum (page 9343) 128 115 2130 := join (a:=128) (n:=64) (m:=51) (z:=14222) (w:=(-12092)) p9343x4_6 p9343x6_8
private theorem p9343x0_8 : Sum (page 9343) 0 243 (-8308) := join (a:=0) (n:=128) (m:=115) (z:=(-10438)) (w:=2130) p9343x0_4 p9343x4_8
private theorem r9343 : Mixed 9343 9344 := rect_one (certify (K:=430) (blocks:=243) (s:=569) (t:=(-8308)) (by decide +kernel) s9343x0_3 p9343x0_8 (by decide +kernel))
private theorem g9343 : Mixed 9344 9349 := from_sparse (skip_interval (n:=5) (w:=0x4068080649) (by decide +kernel))
private theorem s9349x0_1 : Sum (candidate 9349) 1 192 (-551) := checked (by decide +kernel)
private theorem s9349x1_2 : Sum (candidate 9349) 193 192 2072 := checked (by decide +kernel)
private theorem s9349x2_3 : Sum (candidate 9349) 385 45 (-882) := checked (by decide +kernel)
private theorem s9349x1_3 : Sum (candidate 9349) 193 237 1190 := join (a:=193) (n:=192) (m:=45) (z:=2072) (w:=(-882)) s9349x1_2 s9349x2_3
private theorem s9349x0_3 : Sum (candidate 9349) 1 429 639 := join (a:=1) (n:=192) (m:=237) (z:=(-551)) (w:=1190) s9349x0_1 s9349x1_3
private theorem p9349x0_1 : Sum (page 9349) 0 32 98495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9349x1_2 : Sum (page 9349) 32 32 (-79382) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9349x0_2 : Sum (page 9349) 0 64 19113 := join (a:=0) (n:=32) (m:=32) (z:=98495) (w:=(-79382)) p9349x0_1 p9349x1_2
private theorem p9349x2_3 : Sum (page 9349) 64 32 (-101467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9349x3_4 : Sum (page 9349) 96 32 71979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9349x2_4 : Sum (page 9349) 64 64 (-29488) := join (a:=64) (n:=32) (m:=32) (z:=(-101467)) (w:=71979) p9349x2_3 p9349x3_4
private theorem p9349x0_4 : Sum (page 9349) 0 128 (-10375) := join (a:=0) (n:=64) (m:=64) (z:=19113) (w:=(-29488)) p9349x0_2 p9349x2_4
private theorem p9349x4_5 : Sum (page 9349) 128 32 10621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9349x5_6 : Sum (page 9349) 160 32 3516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9349x4_6 : Sum (page 9349) 128 64 14137 := join (a:=128) (n:=32) (m:=32) (z:=10621) (w:=3516) p9349x4_5 p9349x5_6
private theorem p9349x6_7 : Sum (page 9349) 192 32 (-46875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9349x7_8 : Sum (page 9349) 224 19 34753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9349x6_8 : Sum (page 9349) 192 51 (-12122) := join (a:=192) (n:=32) (m:=19) (z:=(-46875)) (w:=34753) p9349x6_7 p9349x7_8
private theorem p9349x4_8 : Sum (page 9349) 128 115 2015 := join (a:=128) (n:=64) (m:=51) (z:=14137) (w:=(-12122)) p9349x4_6 p9349x6_8
private theorem p9349x0_8 : Sum (page 9349) 0 243 (-8360) := join (a:=0) (n:=128) (m:=115) (z:=(-10375)) (w:=2015) p9349x0_4 p9349x4_8
private theorem r9349 : Mixed 9349 9350 := rect_one (certify (K:=429) (blocks:=243) (s:=639) (t:=(-8360)) (by decide +kernel) s9349x0_3 p9349x0_8 (by decide +kernel))
private theorem g9349 : Mixed 9350 9371 := from_sparse (skip_interval (n:=21) (w:=0x20d8202202028100602058406202018100a02178201202) (by decide +kernel))
private theorem s9371x0_1 : Sum (candidate 9371) 1 192 (-678) := checked (by decide +kernel)
private theorem s9371x1_2 : Sum (candidate 9371) 193 192 2108 := checked (by decide +kernel)
private theorem s9371x2_3 : Sum (candidate 9371) 385 44 (-875) := checked (by decide +kernel)
private theorem s9371x1_3 : Sum (candidate 9371) 193 236 1233 := join (a:=193) (n:=192) (m:=44) (z:=2108) (w:=(-875)) s9371x1_2 s9371x2_3
private theorem s9371x0_3 : Sum (candidate 9371) 1 428 555 := join (a:=1) (n:=192) (m:=236) (z:=(-678)) (w:=1233) s9371x0_1 s9371x1_3
private theorem p9371x0_1 : Sum (page 9371) 0 32 98250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9371x1_2 : Sum (page 9371) 32 32 (-79149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9371x0_2 : Sum (page 9371) 0 64 19101 := join (a:=0) (n:=32) (m:=32) (z:=98250) (w:=(-79149)) p9371x0_1 p9371x1_2
private theorem p9371x2_3 : Sum (page 9371) 64 32 (-101137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9371x3_4 : Sum (page 9371) 96 32 71686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9371x2_4 : Sum (page 9371) 64 64 (-29451) := join (a:=64) (n:=32) (m:=32) (z:=(-101137)) (w:=71686) p9371x2_3 p9371x3_4
private theorem p9371x0_4 : Sum (page 9371) 0 128 (-10350) := join (a:=0) (n:=64) (m:=64) (z:=19101) (w:=(-29451)) p9371x0_2 p9371x2_4
private theorem p9371x4_5 : Sum (page 9371) 128 32 10715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9371x5_6 : Sum (page 9371) 160 32 3416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9371x4_6 : Sum (page 9371) 128 64 14131 := join (a:=128) (n:=32) (m:=32) (z:=10715) (w:=3416) p9371x4_5 p9371x5_6
private theorem p9371x6_7 : Sum (page 9371) 192 32 (-46713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9371x7_8 : Sum (page 9371) 224 19 34674 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9371x6_8 : Sum (page 9371) 192 51 (-12039) := join (a:=192) (n:=32) (m:=19) (z:=(-46713)) (w:=34674) p9371x6_7 p9371x7_8
private theorem p9371x4_8 : Sum (page 9371) 128 115 2092 := join (a:=128) (n:=64) (m:=51) (z:=14131) (w:=(-12039)) p9371x4_6 p9371x6_8
private theorem p9371x0_8 : Sum (page 9371) 0 243 (-8258) := join (a:=0) (n:=128) (m:=115) (z:=(-10350)) (w:=2092) p9371x0_4 p9371x4_8
private theorem r9371 : Mixed 9371 9372 := rect_one (certify (K:=428) (blocks:=243) (s:=555) (t:=(-8258)) (by decide +kernel) s9371x0_3 p9371x0_8 (by decide +kernel))
private theorem g9371 : Mixed 9372 9377 := from_sparse (skip_interval (n:=5) (w:=0x20018080e04) (by decide +kernel))
private theorem s9377x0_1 : Sum (candidate 9377) 1 192 (-503) := checked (by decide +kernel)
private theorem s9377x1_2 : Sum (candidate 9377) 193 192 1974 := checked (by decide +kernel)
private theorem s9377x2_3 : Sum (candidate 9377) 385 44 (-822) := checked (by decide +kernel)
private theorem s9377x1_3 : Sum (candidate 9377) 193 236 1152 := join (a:=193) (n:=192) (m:=44) (z:=1974) (w:=(-822)) s9377x1_2 s9377x2_3
private theorem s9377x0_3 : Sum (candidate 9377) 1 428 649 := join (a:=1) (n:=192) (m:=236) (z:=(-503)) (w:=1152) s9377x0_1 s9377x1_3
private theorem p9377x0_1 : Sum (page 9377) 0 32 98219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9377x1_2 : Sum (page 9377) 32 32 (-79157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9377x0_2 : Sum (page 9377) 0 64 19062 := join (a:=0) (n:=32) (m:=32) (z:=98219) (w:=(-79157)) p9377x0_1 p9377x1_2
private theorem p9377x2_3 : Sum (page 9377) 64 32 (-101140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9377x3_4 : Sum (page 9377) 96 32 71740 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9377x2_4 : Sum (page 9377) 64 64 (-29400) := join (a:=64) (n:=32) (m:=32) (z:=(-101140)) (w:=71740) p9377x2_3 p9377x3_4
private theorem p9377x0_4 : Sum (page 9377) 0 128 (-10338) := join (a:=0) (n:=64) (m:=64) (z:=19062) (w:=(-29400)) p9377x0_2 p9377x2_4
private theorem p9377x4_5 : Sum (page 9377) 128 32 10576 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9377x5_6 : Sum (page 9377) 160 32 3468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9377x4_6 : Sum (page 9377) 128 64 14044 := join (a:=128) (n:=32) (m:=32) (z:=10576) (w:=3468) p9377x4_5 p9377x5_6
private theorem p9377x6_7 : Sum (page 9377) 192 32 (-46666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9377x7_8 : Sum (page 9377) 224 19 34608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9377x6_8 : Sum (page 9377) 192 51 (-12058) := join (a:=192) (n:=32) (m:=19) (z:=(-46666)) (w:=34608) p9377x6_7 p9377x7_8
private theorem p9377x4_8 : Sum (page 9377) 128 115 1986 := join (a:=128) (n:=64) (m:=51) (z:=14044) (w:=(-12058)) p9377x4_6 p9377x6_8
private theorem p9377x0_8 : Sum (page 9377) 0 243 (-8352) := join (a:=0) (n:=128) (m:=115) (z:=(-10338)) (w:=1986) p9377x0_4 p9377x4_8
private theorem r9377 : Mixed 9377 9378 := rect_one (certify (K:=428) (blocks:=243) (s:=649) (t:=(-8352)) (by decide +kernel) s9377x0_3 p9377x0_8 (by decide +kernel))
private theorem g9377 : Mixed 9378 9391 := from_sparse (skip_interval (n:=13) (w:=0x214810120202820160201810a602) (by decide +kernel))
private theorem s9391x0_1 : Sum (candidate 9391) 1 192 (-553) := checked (by decide +kernel)
private theorem s9391x1_2 : Sum (candidate 9391) 193 192 2010 := checked (by decide +kernel)
private theorem s9391x2_3 : Sum (candidate 9391) 385 45 (-866) := checked (by decide +kernel)
private theorem s9391x1_3 : Sum (candidate 9391) 193 237 1144 := join (a:=193) (n:=192) (m:=45) (z:=2010) (w:=(-866)) s9391x1_2 s9391x2_3
private theorem s9391x0_3 : Sum (candidate 9391) 1 429 591 := join (a:=1) (n:=192) (m:=237) (z:=(-553)) (w:=1144) s9391x0_1 s9391x1_3
private theorem p9391x0_1 : Sum (page 9391) 0 32 98090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9391x1_2 : Sum (page 9391) 32 32 (-79003) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9391x0_2 : Sum (page 9391) 0 64 19087 := join (a:=0) (n:=32) (m:=32) (z:=98090) (w:=(-79003)) p9391x0_1 p9391x1_2
private theorem p9391x2_3 : Sum (page 9391) 64 32 (-101000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9391x3_4 : Sum (page 9391) 96 32 71625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9391x2_4 : Sum (page 9391) 64 64 (-29375) := join (a:=64) (n:=32) (m:=32) (z:=(-101000)) (w:=71625) p9391x2_3 p9391x3_4
private theorem p9391x0_4 : Sum (page 9391) 0 128 (-10288) := join (a:=0) (n:=64) (m:=64) (z:=19087) (w:=(-29375)) p9391x0_2 p9391x2_4
private theorem p9391x4_5 : Sum (page 9391) 128 32 10577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9391x5_6 : Sum (page 9391) 160 32 3448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9391x4_6 : Sum (page 9391) 128 64 14025 := join (a:=128) (n:=32) (m:=32) (z:=10577) (w:=3448) p9391x4_5 p9391x5_6
private theorem p9391x6_7 : Sum (page 9391) 192 32 (-46600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9391x7_8 : Sum (page 9391) 224 18 46134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9391x6_8 : Sum (page 9391) 192 50 (-466) := join (a:=192) (n:=32) (m:=18) (z:=(-46600)) (w:=46134) p9391x6_7 p9391x7_8
private theorem p9391x4_8 : Sum (page 9391) 128 114 13559 := join (a:=128) (n:=64) (m:=50) (z:=14025) (w:=(-466)) p9391x4_6 p9391x6_8
private theorem p9391x0_8 : Sum (page 9391) 0 242 3271 := join (a:=0) (n:=128) (m:=114) (z:=(-10288)) (w:=13559) p9391x0_4 p9391x4_8
private theorem r9391 : Mixed 9391 9392 := rect_one (certify (K:=429) (blocks:=242) (s:=591) (t:=3271) (by decide +kernel) s9391x0_3 p9391x0_8 (by decide +kernel))
private theorem g9391 : Mixed 9392 9397 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem s9397x0_1 : Sum (candidate 9397) 1 192 (-711) := checked (by decide +kernel)
private theorem s9397x1_2 : Sum (candidate 9397) 193 192 1923 := checked (by decide +kernel)
private theorem s9397x2_3 : Sum (candidate 9397) 385 45 (-788) := checked (by decide +kernel)
private theorem s9397x1_3 : Sum (candidate 9397) 193 237 1135 := join (a:=193) (n:=192) (m:=45) (z:=1923) (w:=(-788)) s9397x1_2 s9397x2_3
private theorem s9397x0_3 : Sum (candidate 9397) 1 429 424 := join (a:=1) (n:=192) (m:=237) (z:=(-711)) (w:=1135) s9397x0_1 s9397x1_3
private theorem p9397x0_1 : Sum (page 9397) 0 32 98014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9397x1_2 : Sum (page 9397) 32 32 (-79008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9397x0_2 : Sum (page 9397) 0 64 19006 := join (a:=0) (n:=32) (m:=32) (z:=98014) (w:=(-79008)) p9397x0_1 p9397x1_2
private theorem p9397x2_3 : Sum (page 9397) 64 32 (-100887) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9397x3_4 : Sum (page 9397) 96 32 71586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9397x2_4 : Sum (page 9397) 64 64 (-29301) := join (a:=64) (n:=32) (m:=32) (z:=(-100887)) (w:=71586) p9397x2_3 p9397x3_4
private theorem p9397x0_4 : Sum (page 9397) 0 128 (-10295) := join (a:=0) (n:=64) (m:=64) (z:=19006) (w:=(-29301)) p9397x0_2 p9397x2_4
private theorem p9397x4_5 : Sum (page 9397) 128 32 10643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9397x5_6 : Sum (page 9397) 160 32 3535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9397x4_6 : Sum (page 9397) 128 64 14178 := join (a:=128) (n:=32) (m:=32) (z:=10643) (w:=3535) p9397x4_5 p9397x5_6
private theorem p9397x6_7 : Sum (page 9397) 192 32 (-46609) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9397x7_8 : Sum (page 9397) 224 18 46164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9397x6_8 : Sum (page 9397) 192 50 (-445) := join (a:=192) (n:=32) (m:=18) (z:=(-46609)) (w:=46164) p9397x6_7 p9397x7_8
private theorem p9397x4_8 : Sum (page 9397) 128 114 13733 := join (a:=128) (n:=64) (m:=50) (z:=14178) (w:=(-445)) p9397x4_6 p9397x6_8
private theorem p9397x0_8 : Sum (page 9397) 0 242 3438 := join (a:=0) (n:=128) (m:=114) (z:=(-10295)) (w:=13733) p9397x0_4 p9397x4_8
private theorem r9397 : Mixed 9397 9398 := rect_one (certify (K:=429) (blocks:=242) (s:=424) (t:=3438) (by decide +kernel) s9397x0_3 p9397x0_8 (by decide +kernel))
private theorem g9397 : Mixed 9398 9403 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s9403x0_1 : Sum (candidate 9403) 1 192 (-615) := checked (by decide +kernel)
private theorem s9403x1_2 : Sum (candidate 9403) 193 192 2157 := checked (by decide +kernel)
private theorem s9403x2_3 : Sum (candidate 9403) 385 45 (-900) := checked (by decide +kernel)
private theorem s9403x1_3 : Sum (candidate 9403) 193 237 1257 := join (a:=193) (n:=192) (m:=45) (z:=2157) (w:=(-900)) s9403x1_2 s9403x2_3
private theorem s9403x0_3 : Sum (candidate 9403) 1 429 642 := join (a:=1) (n:=192) (m:=237) (z:=(-615)) (w:=1257) s9403x0_1 s9403x1_3
private theorem p9403x0_1 : Sum (page 9403) 0 32 98030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9403x1_2 : Sum (page 9403) 32 32 (-78969) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9403x0_2 : Sum (page 9403) 0 64 19061 := join (a:=0) (n:=32) (m:=32) (z:=98030) (w:=(-78969)) p9403x0_1 p9403x1_2
private theorem p9403x2_3 : Sum (page 9403) 64 32 (-100880) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9403x3_4 : Sum (page 9403) 96 32 71493 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9403x2_4 : Sum (page 9403) 64 64 (-29387) := join (a:=64) (n:=32) (m:=32) (z:=(-100880)) (w:=71493) p9403x2_3 p9403x3_4
private theorem p9403x0_4 : Sum (page 9403) 0 128 (-10326) := join (a:=0) (n:=64) (m:=64) (z:=19061) (w:=(-29387)) p9403x0_2 p9403x2_4
private theorem p9403x4_5 : Sum (page 9403) 128 32 10602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9403x5_6 : Sum (page 9403) 160 32 3386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9403x4_6 : Sum (page 9403) 128 64 13988 := join (a:=128) (n:=32) (m:=32) (z:=10602) (w:=3386) p9403x4_5 p9403x5_6
private theorem p9403x6_7 : Sum (page 9403) 192 32 (-46556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9403x7_8 : Sum (page 9403) 224 18 46114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9403x6_8 : Sum (page 9403) 192 50 (-442) := join (a:=192) (n:=32) (m:=18) (z:=(-46556)) (w:=46114) p9403x6_7 p9403x7_8
private theorem p9403x4_8 : Sum (page 9403) 128 114 13546 := join (a:=128) (n:=64) (m:=50) (z:=13988) (w:=(-442)) p9403x4_6 p9403x6_8
private theorem p9403x0_8 : Sum (page 9403) 0 242 3220 := join (a:=0) (n:=128) (m:=114) (z:=(-10326)) (w:=13546) p9403x0_4 p9403x4_8
private theorem r9403 : Mixed 9403 9404 := rect_one (certify (K:=429) (blocks:=242) (s:=642) (t:=3220) (by decide +kernel) s9403x0_3 p9403x0_8 (by decide +kernel))
private theorem g9403 : Mixed 9404 9409 := from_sparse (skip_interval (n:=5) (w:=0x400b8081204) (by decide +kernel))
private theorem s9409x0_1 : Sum (candidate 9409) 1 192 (-593) := checked (by decide +kernel)
private theorem s9409x1_2 : Sum (candidate 9409) 193 192 2096 := checked (by decide +kernel)
private theorem s9409x2_3 : Sum (candidate 9409) 385 44 (-919) := checked (by decide +kernel)
private theorem s9409x1_3 : Sum (candidate 9409) 193 236 1177 := join (a:=193) (n:=192) (m:=44) (z:=2096) (w:=(-919)) s9409x1_2 s9409x2_3
private theorem s9409x0_3 : Sum (candidate 9409) 1 428 584 := join (a:=1) (n:=192) (m:=236) (z:=(-593)) (w:=1177) s9409x0_1 s9409x1_3
private theorem p9409x0_1 : Sum (page 9409) 0 32 97900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9409x1_2 : Sum (page 9409) 32 32 (-78862) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9409x0_2 : Sum (page 9409) 0 64 19038 := join (a:=0) (n:=32) (m:=32) (z:=97900) (w:=(-78862)) p9409x0_1 p9409x1_2
private theorem p9409x2_3 : Sum (page 9409) 64 32 (-100743) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9409x3_4 : Sum (page 9409) 96 32 71476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9409x2_4 : Sum (page 9409) 64 64 (-29267) := join (a:=64) (n:=32) (m:=32) (z:=(-100743)) (w:=71476) p9409x2_3 p9409x3_4
private theorem p9409x0_4 : Sum (page 9409) 0 128 (-10229) := join (a:=0) (n:=64) (m:=64) (z:=19038) (w:=(-29267)) p9409x0_2 p9409x2_4
private theorem p9409x4_5 : Sum (page 9409) 128 32 10549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9409x5_6 : Sum (page 9409) 160 32 3408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9409x4_6 : Sum (page 9409) 128 64 13957 := join (a:=128) (n:=32) (m:=32) (z:=10549) (w:=3408) p9409x4_5 p9409x5_6
private theorem p9409x6_7 : Sum (page 9409) 192 32 (-46548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9409x7_8 : Sum (page 9409) 224 18 46089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9409x6_8 : Sum (page 9409) 192 50 (-459) := join (a:=192) (n:=32) (m:=18) (z:=(-46548)) (w:=46089) p9409x6_7 p9409x7_8
private theorem p9409x4_8 : Sum (page 9409) 128 114 13498 := join (a:=128) (n:=64) (m:=50) (z:=13957) (w:=(-459)) p9409x4_6 p9409x6_8
private theorem p9409x0_8 : Sum (page 9409) 0 242 3269 := join (a:=0) (n:=128) (m:=114) (z:=(-10229)) (w:=13498) p9409x0_4 p9409x4_8
private theorem r9409 : Mixed 9409 9410 := rect_one (certify (K:=428) (blocks:=242) (s:=584) (t:=3269) (by decide +kernel) s9409x0_3 p9409x0_8 (by decide +kernel))
private theorem g9409 : Mixed 9410 9413 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s9413x0_1 : Sum (candidate 9413) 1 192 (-634) := checked (by decide +kernel)
private theorem s9413x1_2 : Sum (candidate 9413) 193 192 1926 := checked (by decide +kernel)
private theorem s9413x2_3 : Sum (candidate 9413) 385 44 (-881) := checked (by decide +kernel)
private theorem s9413x1_3 : Sum (candidate 9413) 193 236 1045 := join (a:=193) (n:=192) (m:=44) (z:=1926) (w:=(-881)) s9413x1_2 s9413x2_3
private theorem s9413x0_3 : Sum (candidate 9413) 1 428 411 := join (a:=1) (n:=192) (m:=236) (z:=(-634)) (w:=1045) s9413x0_1 s9413x1_3
private theorem p9413x0_1 : Sum (page 9413) 0 32 97820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9413x1_2 : Sum (page 9413) 32 32 (-78842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9413x0_2 : Sum (page 9413) 0 64 18978 := join (a:=0) (n:=32) (m:=32) (z:=97820) (w:=(-78842)) p9413x0_1 p9413x1_2
private theorem p9413x2_3 : Sum (page 9413) 64 32 (-100614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9413x3_4 : Sum (page 9413) 96 32 71470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9413x2_4 : Sum (page 9413) 64 64 (-29144) := join (a:=64) (n:=32) (m:=32) (z:=(-100614)) (w:=71470) p9413x2_3 p9413x3_4
private theorem p9413x0_4 : Sum (page 9413) 0 128 (-10166) := join (a:=0) (n:=64) (m:=64) (z:=18978) (w:=(-29144)) p9413x0_2 p9413x2_4
private theorem p9413x4_5 : Sum (page 9413) 128 32 10613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9413x5_6 : Sum (page 9413) 160 32 3448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9413x4_6 : Sum (page 9413) 128 64 14061 := join (a:=128) (n:=32) (m:=32) (z:=10613) (w:=3448) p9413x4_5 p9413x5_6
private theorem p9413x6_7 : Sum (page 9413) 192 32 (-46508) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9413x7_8 : Sum (page 9413) 224 18 46055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9413x6_8 : Sum (page 9413) 192 50 (-453) := join (a:=192) (n:=32) (m:=18) (z:=(-46508)) (w:=46055) p9413x6_7 p9413x7_8
private theorem p9413x4_8 : Sum (page 9413) 128 114 13608 := join (a:=128) (n:=64) (m:=50) (z:=14061) (w:=(-453)) p9413x4_6 p9413x6_8
private theorem p9413x0_8 : Sum (page 9413) 0 242 3442 := join (a:=0) (n:=128) (m:=114) (z:=(-10166)) (w:=13608) p9413x0_4 p9413x4_8
private theorem r9413 : Mixed 9413 9414 := rect_one (certify (K:=428) (blocks:=242) (s:=411) (t:=3442) (by decide +kernel) s9413x0_3 p9413x0_8 (by decide +kernel))
private theorem g9413 : Mixed 9414 9419 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s9419x0_1 : Sum (candidate 9419) 1 192 (-549) := checked (by decide +kernel)
private theorem s9419x1_2 : Sum (candidate 9419) 193 192 2025 := checked (by decide +kernel)
private theorem s9419x2_3 : Sum (candidate 9419) 385 44 (-796) := checked (by decide +kernel)
private theorem s9419x1_3 : Sum (candidate 9419) 193 236 1229 := join (a:=193) (n:=192) (m:=44) (z:=2025) (w:=(-796)) s9419x1_2 s9419x2_3
private theorem s9419x0_3 : Sum (candidate 9419) 1 428 680 := join (a:=1) (n:=192) (m:=236) (z:=(-549)) (w:=1229) s9419x0_1 s9419x1_3
private theorem p9419x0_1 : Sum (page 9419) 0 32 97823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9419x1_2 : Sum (page 9419) 32 32 (-78851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9419x0_2 : Sum (page 9419) 0 64 18972 := join (a:=0) (n:=32) (m:=32) (z:=97823) (w:=(-78851)) p9419x0_1 p9419x1_2
private theorem p9419x2_3 : Sum (page 9419) 64 32 (-100627) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9419x3_4 : Sum (page 9419) 96 32 71357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9419x2_4 : Sum (page 9419) 64 64 (-29270) := join (a:=64) (n:=32) (m:=32) (z:=(-100627)) (w:=71357) p9419x2_3 p9419x3_4
private theorem p9419x0_4 : Sum (page 9419) 0 128 (-10298) := join (a:=0) (n:=64) (m:=64) (z:=18972) (w:=(-29270)) p9419x0_2 p9419x2_4
private theorem p9419x4_5 : Sum (page 9419) 128 32 10511 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9419x5_6 : Sum (page 9419) 160 32 3434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9419x4_6 : Sum (page 9419) 128 64 13945 := join (a:=128) (n:=32) (m:=32) (z:=10511) (w:=3434) p9419x4_5 p9419x5_6
private theorem p9419x6_7 : Sum (page 9419) 192 32 (-46494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9419x7_8 : Sum (page 9419) 224 18 46020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9419x6_8 : Sum (page 9419) 192 50 (-474) := join (a:=192) (n:=32) (m:=18) (z:=(-46494)) (w:=46020) p9419x6_7 p9419x7_8
private theorem p9419x4_8 : Sum (page 9419) 128 114 13471 := join (a:=128) (n:=64) (m:=50) (z:=13945) (w:=(-474)) p9419x4_6 p9419x6_8
private theorem p9419x0_8 : Sum (page 9419) 0 242 3173 := join (a:=0) (n:=128) (m:=114) (z:=(-10298)) (w:=13471) p9419x0_4 p9419x4_8
private theorem r9419 : Mixed 9419 9420 := rect_one (certify (K:=428) (blocks:=242) (s:=680) (t:=3173) (by decide +kernel) s9419x0_3 p9419x0_8 (by decide +kernel))
private theorem g9419 : Mixed 9420 9421 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s9421x0_1 : Sum (candidate 9421) 1 192 (-612) := checked (by decide +kernel)
private theorem s9421x1_2 : Sum (candidate 9421) 193 192 2055 := checked (by decide +kernel)
private theorem s9421x2_3 : Sum (candidate 9421) 385 44 (-766) := checked (by decide +kernel)
private theorem s9421x1_3 : Sum (candidate 9421) 193 236 1289 := join (a:=193) (n:=192) (m:=44) (z:=2055) (w:=(-766)) s9421x1_2 s9421x2_3
private theorem s9421x0_3 : Sum (candidate 9421) 1 428 677 := join (a:=1) (n:=192) (m:=236) (z:=(-612)) (w:=1289) s9421x0_1 s9421x1_3
private theorem p9421x0_1 : Sum (page 9421) 0 32 97783 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9421x1_2 : Sum (page 9421) 32 32 (-78770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9421x0_2 : Sum (page 9421) 0 64 19013 := join (a:=0) (n:=32) (m:=32) (z:=97783) (w:=(-78770)) p9421x0_1 p9421x1_2
private theorem p9421x2_3 : Sum (page 9421) 64 32 (-100613) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9421x3_4 : Sum (page 9421) 96 32 71385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9421x2_4 : Sum (page 9421) 64 64 (-29228) := join (a:=64) (n:=32) (m:=32) (z:=(-100613)) (w:=71385) p9421x2_3 p9421x3_4
private theorem p9421x0_4 : Sum (page 9421) 0 128 (-10215) := join (a:=0) (n:=64) (m:=64) (z:=19013) (w:=(-29228)) p9421x0_2 p9421x2_4
private theorem p9421x4_5 : Sum (page 9421) 128 32 10536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9421x5_6 : Sum (page 9421) 160 32 3363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9421x4_6 : Sum (page 9421) 128 64 13899 := join (a:=128) (n:=32) (m:=32) (z:=10536) (w:=3363) p9421x4_5 p9421x5_6
private theorem p9421x6_7 : Sum (page 9421) 192 32 (-46497) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9421x7_8 : Sum (page 9421) 224 18 45989 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9421x6_8 : Sum (page 9421) 192 50 (-508) := join (a:=192) (n:=32) (m:=18) (z:=(-46497)) (w:=45989) p9421x6_7 p9421x7_8
private theorem p9421x4_8 : Sum (page 9421) 128 114 13391 := join (a:=128) (n:=64) (m:=50) (z:=13899) (w:=(-508)) p9421x4_6 p9421x6_8
private theorem p9421x0_8 : Sum (page 9421) 0 242 3176 := join (a:=0) (n:=128) (m:=114) (z:=(-10215)) (w:=13391) p9421x0_4 p9421x4_8
private theorem r9421 : Mixed 9421 9422 := rect_one (certify (K:=428) (blocks:=242) (s:=677) (t:=3176) (by decide +kernel) s9421x0_3 p9421x0_8 (by decide +kernel))
private theorem g9421 : Mixed 9422 9431 := from_sparse (skip_interval (n:=9) (w:=0x20181016020c8403602) (by decide +kernel))
private theorem s9431x0_1 : Sum (candidate 9431) 1 192 (-520) := checked (by decide +kernel)
private theorem s9431x1_2 : Sum (candidate 9431) 193 192 2006 := checked (by decide +kernel)
private theorem s9431x2_3 : Sum (candidate 9431) 385 43 (-903) := checked (by decide +kernel)
private theorem s9431x1_3 : Sum (candidate 9431) 193 235 1103 := join (a:=193) (n:=192) (m:=43) (z:=2006) (w:=(-903)) s9431x1_2 s9431x2_3
private theorem s9431x0_3 : Sum (candidate 9431) 1 427 583 := join (a:=1) (n:=192) (m:=235) (z:=(-520)) (w:=1103) s9431x0_1 s9431x1_3
private theorem p9431x0_1 : Sum (page 9431) 0 32 97658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9431x1_2 : Sum (page 9431) 32 32 (-78754) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9431x0_2 : Sum (page 9431) 0 64 18904 := join (a:=0) (n:=32) (m:=32) (z:=97658) (w:=(-78754)) p9431x0_1 p9431x1_2
private theorem p9431x2_3 : Sum (page 9431) 64 32 (-100489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9431x3_4 : Sum (page 9431) 96 32 71307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9431x2_4 : Sum (page 9431) 64 64 (-29182) := join (a:=64) (n:=32) (m:=32) (z:=(-100489)) (w:=71307) p9431x2_3 p9431x3_4
private theorem p9431x0_4 : Sum (page 9431) 0 128 (-10278) := join (a:=0) (n:=64) (m:=64) (z:=18904) (w:=(-29182)) p9431x0_2 p9431x2_4
private theorem p9431x4_5 : Sum (page 9431) 128 32 10543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9431x5_6 : Sum (page 9431) 160 32 3444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9431x4_6 : Sum (page 9431) 128 64 13987 := join (a:=128) (n:=32) (m:=32) (z:=10543) (w:=3444) p9431x4_5 p9431x5_6
private theorem p9431x6_7 : Sum (page 9431) 192 32 (-46392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9431x7_8 : Sum (page 9431) 224 18 45944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9431x6_8 : Sum (page 9431) 192 50 (-448) := join (a:=192) (n:=32) (m:=18) (z:=(-46392)) (w:=45944) p9431x6_7 p9431x7_8
private theorem p9431x4_8 : Sum (page 9431) 128 114 13539 := join (a:=128) (n:=64) (m:=50) (z:=13987) (w:=(-448)) p9431x4_6 p9431x6_8
private theorem p9431x0_8 : Sum (page 9431) 0 242 3261 := join (a:=0) (n:=128) (m:=114) (z:=(-10278)) (w:=13539) p9431x0_4 p9431x4_8
private theorem r9431 : Mixed 9431 9432 := rect_one (certify (K:=427) (blocks:=242) (s:=583) (t:=3261) (by decide +kernel) s9431x0_3 p9431x0_8 (by decide +kernel))
private theorem g9431 : Mixed 9432 9433 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s9433x0_1 : Sum (candidate 9433) 1 192 (-531) := checked (by decide +kernel)
private theorem s9433x1_2 : Sum (candidate 9433) 193 192 1999 := checked (by decide +kernel)
private theorem s9433x2_3 : Sum (candidate 9433) 385 43 (-889) := checked (by decide +kernel)
private theorem s9433x1_3 : Sum (candidate 9433) 193 235 1110 := join (a:=193) (n:=192) (m:=43) (z:=1999) (w:=(-889)) s9433x1_2 s9433x2_3
private theorem s9433x0_3 : Sum (candidate 9433) 1 427 579 := join (a:=1) (n:=192) (m:=235) (z:=(-531)) (w:=1110) s9433x0_1 s9433x1_3
private theorem p9433x0_1 : Sum (page 9433) 0 32 97638 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9433x1_2 : Sum (page 9433) 32 32 (-78561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9433x0_2 : Sum (page 9433) 0 64 19077 := join (a:=0) (n:=32) (m:=32) (z:=97638) (w:=(-78561)) p9433x0_1 p9433x1_2
private theorem p9433x2_3 : Sum (page 9433) 64 32 (-100533) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9433x3_4 : Sum (page 9433) 96 32 71272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9433x2_4 : Sum (page 9433) 64 64 (-29261) := join (a:=64) (n:=32) (m:=32) (z:=(-100533)) (w:=71272) p9433x2_3 p9433x3_4
private theorem p9433x0_4 : Sum (page 9433) 0 128 (-10184) := join (a:=0) (n:=64) (m:=64) (z:=19077) (w:=(-29261)) p9433x0_2 p9433x2_4
private theorem p9433x4_5 : Sum (page 9433) 128 32 10505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9433x5_6 : Sum (page 9433) 160 32 3412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9433x4_6 : Sum (page 9433) 128 64 13917 := join (a:=128) (n:=32) (m:=32) (z:=10505) (w:=3412) p9433x4_5 p9433x5_6
private theorem p9433x6_7 : Sum (page 9433) 192 32 (-46400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9433x7_8 : Sum (page 9433) 224 18 45932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9433x6_8 : Sum (page 9433) 192 50 (-468) := join (a:=192) (n:=32) (m:=18) (z:=(-46400)) (w:=45932) p9433x6_7 p9433x7_8
private theorem p9433x4_8 : Sum (page 9433) 128 114 13449 := join (a:=128) (n:=64) (m:=50) (z:=13917) (w:=(-468)) p9433x4_6 p9433x6_8
private theorem p9433x0_8 : Sum (page 9433) 0 242 3265 := join (a:=0) (n:=128) (m:=114) (z:=(-10184)) (w:=13449) p9433x0_4 p9433x4_8
private theorem r9433 : Mixed 9433 9434 := rect_one (certify (K:=427) (blocks:=242) (s:=579) (t:=3265) (by decide +kernel) s9433x0_3 p9433x0_8 (by decide +kernel))
private theorem g9433 : Mixed 9434 9437 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s9437x0_1 : Sum (candidate 9437) 1 192 (-498) := checked (by decide +kernel)
private theorem s9437x1_2 : Sum (candidate 9437) 193 192 1883 := checked (by decide +kernel)
private theorem s9437x2_3 : Sum (candidate 9437) 385 43 (-868) := checked (by decide +kernel)
private theorem s9437x1_3 : Sum (candidate 9437) 193 235 1015 := join (a:=193) (n:=192) (m:=43) (z:=1883) (w:=(-868)) s9437x1_2 s9437x2_3
private theorem s9437x0_3 : Sum (candidate 9437) 1 427 517 := join (a:=1) (n:=192) (m:=235) (z:=(-498)) (w:=1015) s9437x0_1 s9437x1_3
private theorem p9437x0_1 : Sum (page 9437) 0 32 97607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9437x1_2 : Sum (page 9437) 32 32 (-78594) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9437x0_2 : Sum (page 9437) 0 64 19013 := join (a:=0) (n:=32) (m:=32) (z:=97607) (w:=(-78594)) p9437x0_1 p9437x1_2
private theorem p9437x2_3 : Sum (page 9437) 64 32 (-100483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9437x3_4 : Sum (page 9437) 96 32 71271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9437x2_4 : Sum (page 9437) 64 64 (-29212) := join (a:=64) (n:=32) (m:=32) (z:=(-100483)) (w:=71271) p9437x2_3 p9437x3_4
private theorem p9437x0_4 : Sum (page 9437) 0 128 (-10199) := join (a:=0) (n:=64) (m:=64) (z:=19013) (w:=(-29212)) p9437x0_2 p9437x2_4
private theorem p9437x4_5 : Sum (page 9437) 128 32 10592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9437x5_6 : Sum (page 9437) 160 32 3379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9437x4_6 : Sum (page 9437) 128 64 13971 := join (a:=128) (n:=32) (m:=32) (z:=10592) (w:=3379) p9437x4_5 p9437x5_6
private theorem p9437x6_7 : Sum (page 9437) 192 32 (-46420) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9437x7_8 : Sum (page 9437) 224 18 45975 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9437x6_8 : Sum (page 9437) 192 50 (-445) := join (a:=192) (n:=32) (m:=18) (z:=(-46420)) (w:=45975) p9437x6_7 p9437x7_8
private theorem p9437x4_8 : Sum (page 9437) 128 114 13526 := join (a:=128) (n:=64) (m:=50) (z:=13971) (w:=(-445)) p9437x4_6 p9437x6_8
private theorem p9437x0_8 : Sum (page 9437) 0 242 3327 := join (a:=0) (n:=128) (m:=114) (z:=(-10199)) (w:=13526) p9437x0_4 p9437x4_8
private theorem r9437 : Mixed 9437 9438 := rect_one (certify (K:=427) (blocks:=242) (s:=517) (t:=3327) (by decide +kernel) s9437x0_3 p9437x0_8 (by decide +kernel))
private theorem g9437 : Mixed 9438 9439 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s9439x0_1 : Sum (candidate 9439) 1 192 (-431) := checked (by decide +kernel)
private theorem s9439x1_2 : Sum (candidate 9439) 193 192 1888 := checked (by decide +kernel)
private theorem s9439x2_3 : Sum (candidate 9439) 385 43 (-870) := checked (by decide +kernel)
private theorem s9439x1_3 : Sum (candidate 9439) 193 235 1018 := join (a:=193) (n:=192) (m:=43) (z:=1888) (w:=(-870)) s9439x1_2 s9439x2_3
private theorem s9439x0_3 : Sum (candidate 9439) 1 427 587 := join (a:=1) (n:=192) (m:=235) (z:=(-431)) (w:=1018) s9439x0_1 s9439x1_3
private theorem p9439x0_1 : Sum (page 9439) 0 32 97613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9439x1_2 : Sum (page 9439) 32 32 (-78714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9439x0_2 : Sum (page 9439) 0 64 18899 := join (a:=0) (n:=32) (m:=32) (z:=97613) (w:=(-78714)) p9439x0_1 p9439x1_2
private theorem p9439x2_3 : Sum (page 9439) 64 32 (-100512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9439x3_4 : Sum (page 9439) 96 32 71220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9439x2_4 : Sum (page 9439) 64 64 (-29292) := join (a:=64) (n:=32) (m:=32) (z:=(-100512)) (w:=71220) p9439x2_3 p9439x3_4
private theorem p9439x0_4 : Sum (page 9439) 0 128 (-10393) := join (a:=0) (n:=64) (m:=64) (z:=18899) (w:=(-29292)) p9439x0_2 p9439x2_4
private theorem p9439x4_5 : Sum (page 9439) 128 32 10640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9439x5_6 : Sum (page 9439) 160 32 3425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9439x4_6 : Sum (page 9439) 128 64 14065 := join (a:=128) (n:=32) (m:=32) (z:=10640) (w:=3425) p9439x4_5 p9439x5_6
private theorem p9439x6_7 : Sum (page 9439) 192 32 (-46394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9439x7_8 : Sum (page 9439) 224 18 45979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9439x6_8 : Sum (page 9439) 192 50 (-415) := join (a:=192) (n:=32) (m:=18) (z:=(-46394)) (w:=45979) p9439x6_7 p9439x7_8
private theorem p9439x4_8 : Sum (page 9439) 128 114 13650 := join (a:=128) (n:=64) (m:=50) (z:=14065) (w:=(-415)) p9439x4_6 p9439x6_8
private theorem p9439x0_8 : Sum (page 9439) 0 242 3257 := join (a:=0) (n:=128) (m:=114) (z:=(-10393)) (w:=13650) p9439x0_4 p9439x4_8
private theorem r9439 : Mixed 9439 9440 := rect_one (certify (K:=427) (blocks:=242) (s:=587) (t:=3257) (by decide +kernel) s9439x0_3 p9439x0_8 (by decide +kernel))
private theorem g9439 : Mixed 9440 9461 := from_sparse (skip_interval (n:=21) (w:=0x4048086210028080604068081608018080a04038081220) (by decide +kernel))
private theorem s9461x0_1 : Sum (candidate 9461) 1 192 (-527) := checked (by decide +kernel)
private theorem s9461x1_2 : Sum (candidate 9461) 193 192 1945 := checked (by decide +kernel)
private theorem s9461x2_3 : Sum (candidate 9461) 385 44 (-878) := checked (by decide +kernel)
private theorem s9461x1_3 : Sum (candidate 9461) 193 236 1067 := join (a:=193) (n:=192) (m:=44) (z:=1945) (w:=(-878)) s9461x1_2 s9461x2_3
private theorem s9461x0_3 : Sum (candidate 9461) 1 428 540 := join (a:=1) (n:=192) (m:=236) (z:=(-527)) (w:=1067) s9461x0_1 s9461x1_3
private theorem p9461x0_1 : Sum (page 9461) 0 32 97365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9461x1_2 : Sum (page 9461) 32 32 (-78400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9461x0_2 : Sum (page 9461) 0 64 18965 := join (a:=0) (n:=32) (m:=32) (z:=97365) (w:=(-78400)) p9461x0_1 p9461x1_2
private theorem p9461x2_3 : Sum (page 9461) 64 32 (-100235) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9461x3_4 : Sum (page 9461) 96 32 71062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9461x2_4 : Sum (page 9461) 64 64 (-29173) := join (a:=64) (n:=32) (m:=32) (z:=(-100235)) (w:=71062) p9461x2_3 p9461x3_4
private theorem p9461x0_4 : Sum (page 9461) 0 128 (-10208) := join (a:=0) (n:=64) (m:=64) (z:=18965) (w:=(-29173)) p9461x0_2 p9461x2_4
private theorem p9461x4_5 : Sum (page 9461) 128 32 10525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9461x5_6 : Sum (page 9461) 160 32 3428 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9461x4_6 : Sum (page 9461) 128 64 13953 := join (a:=128) (n:=32) (m:=32) (z:=10525) (w:=3428) p9461x4_5 p9461x5_6
private theorem p9461x6_7 : Sum (page 9461) 192 32 (-46290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9461x7_8 : Sum (page 9461) 224 17 36014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9461x6_8 : Sum (page 9461) 192 49 (-10276) := join (a:=192) (n:=32) (m:=17) (z:=(-46290)) (w:=36014) p9461x6_7 p9461x7_8
private theorem p9461x4_8 : Sum (page 9461) 128 113 3677 := join (a:=128) (n:=64) (m:=49) (z:=13953) (w:=(-10276)) p9461x4_6 p9461x6_8
private theorem p9461x0_8 : Sum (page 9461) 0 241 (-6531) := join (a:=0) (n:=128) (m:=113) (z:=(-10208)) (w:=3677) p9461x0_4 p9461x4_8
private theorem r9461 : Mixed 9461 9462 := rect_one (certify (K:=428) (blocks:=241) (s:=540) (t:=(-6531)) (by decide +kernel) s9461x0_3 p9461x0_8 (by decide +kernel))
private theorem g9461 : Mixed 9462 9463 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s9463x0_1 : Sum (candidate 9463) 1 192 (-526) := checked (by decide +kernel)
private theorem s9463x1_2 : Sum (candidate 9463) 193 192 1889 := checked (by decide +kernel)
private theorem s9463x2_3 : Sum (candidate 9463) 385 44 (-838) := checked (by decide +kernel)
private theorem s9463x1_3 : Sum (candidate 9463) 193 236 1051 := join (a:=193) (n:=192) (m:=44) (z:=1889) (w:=(-838)) s9463x1_2 s9463x2_3
private theorem s9463x0_3 : Sum (candidate 9463) 1 428 525 := join (a:=1) (n:=192) (m:=236) (z:=(-526)) (w:=1051) s9463x0_1 s9463x1_3
private theorem p9463x0_1 : Sum (page 9463) 0 32 97391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9463x1_2 : Sum (page 9463) 32 32 (-78498) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9463x0_2 : Sum (page 9463) 0 64 18893 := join (a:=0) (n:=32) (m:=32) (z:=97391) (w:=(-78498)) p9463x0_1 p9463x1_2
private theorem p9463x2_3 : Sum (page 9463) 64 32 (-100222) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9463x3_4 : Sum (page 9463) 96 32 71055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9463x2_4 : Sum (page 9463) 64 64 (-29167) := join (a:=64) (n:=32) (m:=32) (z:=(-100222)) (w:=71055) p9463x2_3 p9463x3_4
private theorem p9463x0_4 : Sum (page 9463) 0 128 (-10274) := join (a:=0) (n:=64) (m:=64) (z:=18893) (w:=(-29167)) p9463x0_2 p9463x2_4
private theorem p9463x4_5 : Sum (page 9463) 128 32 10620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9463x5_6 : Sum (page 9463) 160 32 3423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9463x4_6 : Sum (page 9463) 128 64 14043 := join (a:=128) (n:=32) (m:=32) (z:=10620) (w:=3423) p9463x4_5 p9463x5_6
private theorem p9463x6_7 : Sum (page 9463) 192 32 (-46243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9463x7_8 : Sum (page 9463) 224 17 35958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9463x6_8 : Sum (page 9463) 192 49 (-10285) := join (a:=192) (n:=32) (m:=17) (z:=(-46243)) (w:=35958) p9463x6_7 p9463x7_8
private theorem p9463x4_8 : Sum (page 9463) 128 113 3758 := join (a:=128) (n:=64) (m:=49) (z:=14043) (w:=(-10285)) p9463x4_6 p9463x6_8
private theorem p9463x0_8 : Sum (page 9463) 0 241 (-6516) := join (a:=0) (n:=128) (m:=113) (z:=(-10274)) (w:=3758) p9463x0_4 p9463x4_8
private theorem r9463 : Mixed 9463 9464 := rect_one (certify (K:=428) (blocks:=241) (s:=525) (t:=(-6516)) (by decide +kernel) s9463x0_3 p9463x0_8 (by decide +kernel))
private theorem g9463 : Mixed 9464 9467 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s9467x0_1 : Sum (candidate 9467) 1 192 (-711) := checked (by decide +kernel)
private theorem s9467x1_2 : Sum (candidate 9467) 193 192 2121 := checked (by decide +kernel)
private theorem s9467x2_3 : Sum (candidate 9467) 385 44 (-812) := checked (by decide +kernel)
private theorem s9467x1_3 : Sum (candidate 9467) 193 236 1309 := join (a:=193) (n:=192) (m:=44) (z:=2121) (w:=(-812)) s9467x1_2 s9467x2_3
private theorem s9467x0_3 : Sum (candidate 9467) 1 428 598 := join (a:=1) (n:=192) (m:=236) (z:=(-711)) (w:=1309) s9467x0_1 s9467x1_3
private theorem p9467x0_1 : Sum (page 9467) 0 32 97300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9467x1_2 : Sum (page 9467) 32 32 (-78380) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9467x0_2 : Sum (page 9467) 0 64 18920 := join (a:=0) (n:=32) (m:=32) (z:=97300) (w:=(-78380)) p9467x0_1 p9467x1_2
private theorem p9467x2_3 : Sum (page 9467) 64 32 (-100182) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9467x3_4 : Sum (page 9467) 96 32 71073 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9467x2_4 : Sum (page 9467) 64 64 (-29109) := join (a:=64) (n:=32) (m:=32) (z:=(-100182)) (w:=71073) p9467x2_3 p9467x3_4
private theorem p9467x0_4 : Sum (page 9467) 0 128 (-10189) := join (a:=0) (n:=64) (m:=64) (z:=18920) (w:=(-29109)) p9467x0_2 p9467x2_4
private theorem p9467x4_5 : Sum (page 9467) 128 32 10519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9467x5_6 : Sum (page 9467) 160 32 3414 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9467x4_6 : Sum (page 9467) 128 64 13933 := join (a:=128) (n:=32) (m:=32) (z:=10519) (w:=3414) p9467x4_5 p9467x5_6
private theorem p9467x6_7 : Sum (page 9467) 192 32 (-46277) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9467x7_8 : Sum (page 9467) 224 17 35944 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9467x6_8 : Sum (page 9467) 192 49 (-10333) := join (a:=192) (n:=32) (m:=17) (z:=(-46277)) (w:=35944) p9467x6_7 p9467x7_8
private theorem p9467x4_8 : Sum (page 9467) 128 113 3600 := join (a:=128) (n:=64) (m:=49) (z:=13933) (w:=(-10333)) p9467x4_6 p9467x6_8
private theorem p9467x0_8 : Sum (page 9467) 0 241 (-6589) := join (a:=0) (n:=128) (m:=113) (z:=(-10189)) (w:=3600) p9467x0_4 p9467x4_8
private theorem r9467 : Mixed 9467 9468 := rect_one (certify (K:=428) (blocks:=241) (s:=598) (t:=(-6589)) (by decide +kernel) s9467x0_3 p9467x0_8 (by decide +kernel))
private theorem g9467 : Mixed 9468 9473 := from_sparse (skip_interval (n:=5) (w:=0x25018082204) (by decide +kernel))
private theorem s9473x0_1 : Sum (candidate 9473) 1 192 (-459) := checked (by decide +kernel)
private theorem s9473x1_2 : Sum (candidate 9473) 193 192 1919 := checked (by decide +kernel)
private theorem s9473x2_3 : Sum (candidate 9473) 385 43 (-857) := checked (by decide +kernel)
private theorem s9473x1_3 : Sum (candidate 9473) 193 235 1062 := join (a:=193) (n:=192) (m:=43) (z:=1919) (w:=(-857)) s9473x1_2 s9473x2_3
private theorem s9473x0_3 : Sum (candidate 9473) 1 427 603 := join (a:=1) (n:=192) (m:=235) (z:=(-459)) (w:=1062) s9473x0_1 s9473x1_3
private theorem p9473x0_1 : Sum (page 9473) 0 32 97285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9473x1_2 : Sum (page 9473) 32 32 (-78473) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9473x0_2 : Sum (page 9473) 0 64 18812 := join (a:=0) (n:=32) (m:=32) (z:=97285) (w:=(-78473)) p9473x0_1 p9473x1_2
private theorem p9473x2_3 : Sum (page 9473) 64 32 (-100142) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9473x3_4 : Sum (page 9473) 96 32 71042 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9473x2_4 : Sum (page 9473) 64 64 (-29100) := join (a:=64) (n:=32) (m:=32) (z:=(-100142)) (w:=71042) p9473x2_3 p9473x3_4
private theorem p9473x0_4 : Sum (page 9473) 0 128 (-10288) := join (a:=0) (n:=64) (m:=64) (z:=18812) (w:=(-29100)) p9473x0_2 p9473x2_4
private theorem p9473x4_5 : Sum (page 9473) 128 32 10526 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9473x5_6 : Sum (page 9473) 160 32 3434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9473x4_6 : Sum (page 9473) 128 64 13960 := join (a:=128) (n:=32) (m:=32) (z:=10526) (w:=3434) p9473x4_5 p9473x5_6
private theorem p9473x6_7 : Sum (page 9473) 192 32 (-46170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9473x7_8 : Sum (page 9473) 224 17 35918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9473x6_8 : Sum (page 9473) 192 49 (-10252) := join (a:=192) (n:=32) (m:=17) (z:=(-46170)) (w:=35918) p9473x6_7 p9473x7_8
private theorem p9473x4_8 : Sum (page 9473) 128 113 3708 := join (a:=128) (n:=64) (m:=49) (z:=13960) (w:=(-10252)) p9473x4_6 p9473x6_8
private theorem p9473x0_8 : Sum (page 9473) 0 241 (-6580) := join (a:=0) (n:=128) (m:=113) (z:=(-10288)) (w:=3708) p9473x0_4 p9473x4_8
private theorem r9473 : Mixed 9473 9474 := rect_one (certify (K:=427) (blocks:=241) (s:=603) (t:=(-6580)) (by decide +kernel) s9473x0_3 p9473x0_8 (by decide +kernel))
private theorem g9473 : Mixed 9474 9479 := from_sparse (skip_interval (n:=5) (w:=0x2068103202) (by decide +kernel))
private theorem s9479x0_1 : Sum (candidate 9479) 1 192 (-755) := checked (by decide +kernel)
private theorem s9479x1_2 : Sum (candidate 9479) 193 192 2164 := checked (by decide +kernel)
private theorem s9479x2_3 : Sum (candidate 9479) 385 43 (-908) := checked (by decide +kernel)
private theorem s9479x1_3 : Sum (candidate 9479) 193 235 1256 := join (a:=193) (n:=192) (m:=43) (z:=2164) (w:=(-908)) s9479x1_2 s9479x2_3
private theorem s9479x0_3 : Sum (candidate 9479) 1 427 501 := join (a:=1) (n:=192) (m:=235) (z:=(-755)) (w:=1256) s9479x0_1 s9479x1_3
private theorem p9479x0_1 : Sum (page 9479) 0 32 97184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9479x1_2 : Sum (page 9479) 32 32 (-78314) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9479x0_2 : Sum (page 9479) 0 64 18870 := join (a:=0) (n:=32) (m:=32) (z:=97184) (w:=(-78314)) p9479x0_1 p9479x1_2
private theorem p9479x2_3 : Sum (page 9479) 64 32 (-100038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9479x3_4 : Sum (page 9479) 96 32 70955 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9479x2_4 : Sum (page 9479) 64 64 (-29083) := join (a:=64) (n:=32) (m:=32) (z:=(-100038)) (w:=70955) p9479x2_3 p9479x3_4
private theorem p9479x0_4 : Sum (page 9479) 0 128 (-10213) := join (a:=0) (n:=64) (m:=64) (z:=18870) (w:=(-29083)) p9479x0_2 p9479x2_4
private theorem p9479x4_5 : Sum (page 9479) 128 32 10528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9479x5_6 : Sum (page 9479) 160 32 3417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9479x4_6 : Sum (page 9479) 128 64 13945 := join (a:=128) (n:=32) (m:=32) (z:=10528) (w:=3417) p9479x4_5 p9479x5_6
private theorem p9479x6_7 : Sum (page 9479) 192 32 (-46173) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9479x7_8 : Sum (page 9479) 224 17 35963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9479x6_8 : Sum (page 9479) 192 49 (-10210) := join (a:=192) (n:=32) (m:=17) (z:=(-46173)) (w:=35963) p9479x6_7 p9479x7_8
private theorem p9479x4_8 : Sum (page 9479) 128 113 3735 := join (a:=128) (n:=64) (m:=49) (z:=13945) (w:=(-10210)) p9479x4_6 p9479x6_8
private theorem p9479x0_8 : Sum (page 9479) 0 241 (-6478) := join (a:=0) (n:=128) (m:=113) (z:=(-10213)) (w:=3735) p9479x0_4 p9479x4_8
private theorem r9479 : Mixed 9479 9480 := rect_one (certify (K:=427) (blocks:=241) (s:=501) (t:=(-6478)) (by decide +kernel) s9479x0_3 p9479x0_8 (by decide +kernel))
private theorem g9479 : Mixed 9480 9491 := from_sparse (skip_interval (n:=11) (w:=0x806101a8080a04018082608) (by decide +kernel))
private theorem s9491x0_1 : Sum (candidate 9491) 1 192 (-531) := checked (by decide +kernel)
private theorem s9491x1_2 : Sum (candidate 9491) 193 192 1817 := checked (by decide +kernel)
private theorem s9491x2_3 : Sum (candidate 9491) 385 42 (-793) := checked (by decide +kernel)
private theorem s9491x1_3 : Sum (candidate 9491) 193 234 1024 := join (a:=193) (n:=192) (m:=42) (z:=1817) (w:=(-793)) s9491x1_2 s9491x2_3
private theorem s9491x0_3 : Sum (candidate 9491) 1 426 493 := join (a:=1) (n:=192) (m:=234) (z:=(-531)) (w:=1024) s9491x0_1 s9491x1_3
private theorem p9491x0_1 : Sum (page 9491) 0 32 97083 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9491x1_2 : Sum (page 9491) 32 32 (-78190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9491x0_2 : Sum (page 9491) 0 64 18893 := join (a:=0) (n:=32) (m:=32) (z:=97083) (w:=(-78190)) p9491x0_1 p9491x1_2
private theorem p9491x2_3 : Sum (page 9491) 64 32 (-99898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9491x3_4 : Sum (page 9491) 96 32 70832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9491x2_4 : Sum (page 9491) 64 64 (-29066) := join (a:=64) (n:=32) (m:=32) (z:=(-99898)) (w:=70832) p9491x2_3 p9491x3_4
private theorem p9491x0_4 : Sum (page 9491) 0 128 (-10173) := join (a:=0) (n:=64) (m:=64) (z:=18893) (w:=(-29066)) p9491x0_2 p9491x2_4
private theorem p9491x4_5 : Sum (page 9491) 128 32 10546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9491x5_6 : Sum (page 9491) 160 32 3389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9491x4_6 : Sum (page 9491) 128 64 13935 := join (a:=128) (n:=32) (m:=32) (z:=10546) (w:=3389) p9491x4_5 p9491x5_6
private theorem p9491x6_7 : Sum (page 9491) 192 32 (-46096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9491x7_8 : Sum (page 9491) 224 17 35878 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9491x6_8 : Sum (page 9491) 192 49 (-10218) := join (a:=192) (n:=32) (m:=17) (z:=(-46096)) (w:=35878) p9491x6_7 p9491x7_8
private theorem p9491x4_8 : Sum (page 9491) 128 113 3717 := join (a:=128) (n:=64) (m:=49) (z:=13935) (w:=(-10218)) p9491x4_6 p9491x6_8
private theorem p9491x0_8 : Sum (page 9491) 0 241 (-6456) := join (a:=0) (n:=128) (m:=113) (z:=(-10173)) (w:=3717) p9491x0_4 p9491x4_8
private theorem r9491 : Mixed 9491 9492 := rect_one (certify (K:=426) (blocks:=241) (s:=493) (t:=(-6456)) (by decide +kernel) s9491x0_3 p9491x0_8 (by decide +kernel))
private theorem g9491 : Mixed 9492 9497 := from_sparse (skip_interval (n:=5) (w:=0x8048081604) (by decide +kernel))
private theorem s9497x0_1 : Sum (candidate 9497) 1 192 (-550) := checked (by decide +kernel)
private theorem s9497x1_2 : Sum (candidate 9497) 193 192 1994 := checked (by decide +kernel)
private theorem s9497x2_3 : Sum (candidate 9497) 385 42 (-851) := checked (by decide +kernel)
private theorem s9497x1_3 : Sum (candidate 9497) 193 234 1143 := join (a:=193) (n:=192) (m:=42) (z:=1994) (w:=(-851)) s9497x1_2 s9497x2_3
private theorem s9497x0_3 : Sum (candidate 9497) 1 426 593 := join (a:=1) (n:=192) (m:=234) (z:=(-550)) (w:=1143) s9497x0_1 s9497x1_3
private theorem p9497x0_1 : Sum (page 9497) 0 32 97090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9497x1_2 : Sum (page 9497) 32 32 (-78207) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9497x0_2 : Sum (page 9497) 0 64 18883 := join (a:=0) (n:=32) (m:=32) (z:=97090) (w:=(-78207)) p9497x0_1 p9497x1_2
private theorem p9497x2_3 : Sum (page 9497) 64 32 (-99900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9497x3_4 : Sum (page 9497) 96 32 70821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9497x2_4 : Sum (page 9497) 64 64 (-29079) := join (a:=64) (n:=32) (m:=32) (z:=(-99900)) (w:=70821) p9497x2_3 p9497x3_4
private theorem p9497x0_4 : Sum (page 9497) 0 128 (-10196) := join (a:=0) (n:=64) (m:=64) (z:=18883) (w:=(-29079)) p9497x0_2 p9497x2_4
private theorem p9497x4_5 : Sum (page 9497) 128 32 10509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9497x5_6 : Sum (page 9497) 160 32 3420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9497x4_6 : Sum (page 9497) 128 64 13929 := join (a:=128) (n:=32) (m:=32) (z:=10509) (w:=3420) p9497x4_5 p9497x5_6
private theorem p9497x6_7 : Sum (page 9497) 192 32 (-46115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9497x7_8 : Sum (page 9497) 224 17 35826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9497x6_8 : Sum (page 9497) 192 49 (-10289) := join (a:=192) (n:=32) (m:=17) (z:=(-46115)) (w:=35826) p9497x6_7 p9497x7_8
private theorem p9497x4_8 : Sum (page 9497) 128 113 3640 := join (a:=128) (n:=64) (m:=49) (z:=13929) (w:=(-10289)) p9497x4_6 p9497x6_8
private theorem p9497x0_8 : Sum (page 9497) 0 241 (-6556) := join (a:=0) (n:=128) (m:=113) (z:=(-10196)) (w:=3640) p9497x0_4 p9497x4_8
private theorem r9497 : Mixed 9497 9498 := rect_one (certify (K:=426) (blocks:=241) (s:=593) (t:=(-6556)) (by decide +kernel) s9497x0_3 p9497x0_8 (by decide +kernel))
private theorem g9497 : Mixed 9498 9511 := from_sparse (skip_interval (n:=13) (w:=0x2128100602028801a02018100e02) (by decide +kernel))
private theorem s9511x0_1 : Sum (candidate 9511) 1 192 (-616) := checked (by decide +kernel)
private theorem s9511x1_2 : Sum (candidate 9511) 193 192 1989 := checked (by decide +kernel)
private theorem s9511x2_3 : Sum (candidate 9511) 385 42 (-806) := checked (by decide +kernel)
private theorem s9511x1_3 : Sum (candidate 9511) 193 234 1183 := join (a:=193) (n:=192) (m:=42) (z:=1989) (w:=(-806)) s9511x1_2 s9511x2_3
private theorem s9511x0_3 : Sum (candidate 9511) 1 426 567 := join (a:=1) (n:=192) (m:=234) (z:=(-616)) (w:=1183) s9511x0_1 s9511x1_3
private theorem p9511x0_1 : Sum (page 9511) 0 32 96857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9511x1_2 : Sum (page 9511) 32 32 (-78028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9511x0_2 : Sum (page 9511) 0 64 18829 := join (a:=0) (n:=32) (m:=32) (z:=96857) (w:=(-78028)) p9511x0_1 p9511x1_2
private theorem p9511x2_3 : Sum (page 9511) 64 32 (-99644) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9511x3_4 : Sum (page 9511) 96 32 70657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9511x2_4 : Sum (page 9511) 64 64 (-28987) := join (a:=64) (n:=32) (m:=32) (z:=(-99644)) (w:=70657) p9511x2_3 p9511x3_4
private theorem p9511x0_4 : Sum (page 9511) 0 128 (-10158) := join (a:=0) (n:=64) (m:=64) (z:=18829) (w:=(-28987)) p9511x0_2 p9511x2_4
private theorem p9511x4_5 : Sum (page 9511) 128 32 10521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9511x5_6 : Sum (page 9511) 160 32 3320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9511x4_6 : Sum (page 9511) 128 64 13841 := join (a:=128) (n:=32) (m:=32) (z:=10521) (w:=3320) p9511x4_5 p9511x5_6
private theorem p9511x6_7 : Sum (page 9511) 192 32 (-45988) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9511x7_8 : Sum (page 9511) 224 17 35775 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9511x6_8 : Sum (page 9511) 192 49 (-10213) := join (a:=192) (n:=32) (m:=17) (z:=(-45988)) (w:=35775) p9511x6_7 p9511x7_8
private theorem p9511x4_8 : Sum (page 9511) 128 113 3628 := join (a:=128) (n:=64) (m:=49) (z:=13841) (w:=(-10213)) p9511x4_6 p9511x6_8
private theorem p9511x0_8 : Sum (page 9511) 0 241 (-6530) := join (a:=0) (n:=128) (m:=113) (z:=(-10158)) (w:=3628) p9511x0_4 p9511x4_8
private theorem r9511 : Mixed 9511 9512 := rect_one (certify (K:=426) (blocks:=241) (s:=567) (t:=(-6530)) (by decide +kernel) s9511x0_3 p9511x0_8 (by decide +kernel))
private theorem g9511 : Mixed 9512 9521 := from_sparse (skip_interval (n:=9) (w:=0x10018083e04028081208) (by decide +kernel))
private theorem s9521x0_1 : Sum (candidate 9521) 1 192 (-612) := checked (by decide +kernel)
private theorem s9521x1_2 : Sum (candidate 9521) 193 192 1994 := checked (by decide +kernel)
private theorem s9521x2_3 : Sum (candidate 9521) 385 41 (-821) := checked (by decide +kernel)
private theorem s9521x1_3 : Sum (candidate 9521) 193 233 1173 := join (a:=193) (n:=192) (m:=41) (z:=1994) (w:=(-821)) s9521x1_2 s9521x2_3
private theorem s9521x0_3 : Sum (candidate 9521) 1 425 561 := join (a:=1) (n:=192) (m:=233) (z:=(-612)) (w:=1173) s9521x0_1 s9521x1_3
private theorem p9521x0_1 : Sum (page 9521) 0 32 96732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9521x1_2 : Sum (page 9521) 32 32 (-77950) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9521x0_2 : Sum (page 9521) 0 64 18782 := join (a:=0) (n:=32) (m:=32) (z:=96732) (w:=(-77950)) p9521x0_1 p9521x1_2
private theorem p9521x2_3 : Sum (page 9521) 64 32 (-99649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9521x3_4 : Sum (page 9521) 96 32 70599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9521x2_4 : Sum (page 9521) 64 64 (-29050) := join (a:=64) (n:=32) (m:=32) (z:=(-99649)) (w:=70599) p9521x2_3 p9521x3_4
private theorem p9521x0_4 : Sum (page 9521) 0 128 (-10268) := join (a:=0) (n:=64) (m:=64) (z:=18782) (w:=(-29050)) p9521x0_2 p9521x2_4
private theorem p9521x4_5 : Sum (page 9521) 128 32 10438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9521x5_6 : Sum (page 9521) 160 32 3433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9521x4_6 : Sum (page 9521) 128 64 13871 := join (a:=128) (n:=32) (m:=32) (z:=10438) (w:=3433) p9521x4_5 p9521x5_6
private theorem p9521x6_7 : Sum (page 9521) 192 32 (-45905) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9521x7_8 : Sum (page 9521) 224 17 35792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9521x6_8 : Sum (page 9521) 192 49 (-10113) := join (a:=192) (n:=32) (m:=17) (z:=(-45905)) (w:=35792) p9521x6_7 p9521x7_8
private theorem p9521x4_8 : Sum (page 9521) 128 113 3758 := join (a:=128) (n:=64) (m:=49) (z:=13871) (w:=(-10113)) p9521x4_6 p9521x6_8
private theorem p9521x0_8 : Sum (page 9521) 0 241 (-6510) := join (a:=0) (n:=128) (m:=113) (z:=(-10268)) (w:=3758) p9521x0_4 p9521x4_8
private theorem r9521 : Mixed 9521 9522 := rect_one (certify (K:=425) (blocks:=241) (s:=561) (t:=(-6510)) (by decide +kernel) s9521x0_3 p9521x0_8 (by decide +kernel))
private theorem g9521 : Mixed 9522 9533 := from_sparse (skip_interval (n:=11) (w:=0x103602068200e0201810b202) (by decide +kernel))
private theorem s9533x0_1 : Sum (candidate 9533) 1 192 (-500) := checked (by decide +kernel)
private theorem s9533x1_2 : Sum (candidate 9533) 193 192 1908 := checked (by decide +kernel)
private theorem s9533x2_3 : Sum (candidate 9533) 385 41 (-817) := checked (by decide +kernel)
private theorem s9533x1_3 : Sum (candidate 9533) 193 233 1091 := join (a:=193) (n:=192) (m:=41) (z:=1908) (w:=(-817)) s9533x1_2 s9533x2_3
private theorem s9533x0_3 : Sum (candidate 9533) 1 425 591 := join (a:=1) (n:=192) (m:=233) (z:=(-500)) (w:=1091) s9533x0_1 s9533x1_3
private theorem p9533x0_1 : Sum (page 9533) 0 32 96598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9533x1_2 : Sum (page 9533) 32 32 (-77923) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9533x0_2 : Sum (page 9533) 0 64 18675 := join (a:=0) (n:=32) (m:=32) (z:=96598) (w:=(-77923)) p9533x0_1 p9533x1_2
private theorem p9533x2_3 : Sum (page 9533) 64 32 (-99488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9533x3_4 : Sum (page 9533) 96 32 70582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9533x2_4 : Sum (page 9533) 64 64 (-28906) := join (a:=64) (n:=32) (m:=32) (z:=(-99488)) (w:=70582) p9533x2_3 p9533x3_4
private theorem p9533x0_4 : Sum (page 9533) 0 128 (-10231) := join (a:=0) (n:=64) (m:=64) (z:=18675) (w:=(-28906)) p9533x0_2 p9533x2_4
private theorem p9533x4_5 : Sum (page 9533) 128 32 10475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9533x5_6 : Sum (page 9533) 160 32 3433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9533x4_6 : Sum (page 9533) 128 64 13908 := join (a:=128) (n:=32) (m:=32) (z:=10475) (w:=3433) p9533x4_5 p9533x5_6
private theorem p9533x6_7 : Sum (page 9533) 192 32 (-45910) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9533x7_8 : Sum (page 9533) 224 17 35693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9533x6_8 : Sum (page 9533) 192 49 (-10217) := join (a:=192) (n:=32) (m:=17) (z:=(-45910)) (w:=35693) p9533x6_7 p9533x7_8
private theorem p9533x4_8 : Sum (page 9533) 128 113 3691 := join (a:=128) (n:=64) (m:=49) (z:=13908) (w:=(-10217)) p9533x4_6 p9533x6_8
private theorem p9533x0_8 : Sum (page 9533) 0 241 (-6540) := join (a:=0) (n:=128) (m:=113) (z:=(-10231)) (w:=3691) p9533x0_4 p9533x4_8
private theorem r9533 : Mixed 9533 9534 := rect_one (certify (K:=425) (blocks:=241) (s:=591) (t:=(-6540)) (by decide +kernel) s9533x0_3 p9533x0_8 (by decide +kernel))
private theorem g9533 : Mixed 9534 9539 := from_sparse (skip_interval (n:=5) (w:=0x2019000a02) (by decide +kernel))
private theorem s9539x0_1 : Sum (candidate 9539) 1 192 (-652) := checked (by decide +kernel)
private theorem s9539x1_2 : Sum (candidate 9539) 193 192 1889 := checked (by decide +kernel)
private theorem s9539x2_3 : Sum (candidate 9539) 385 42 (-798) := checked (by decide +kernel)
private theorem s9539x1_3 : Sum (candidate 9539) 193 234 1091 := join (a:=193) (n:=192) (m:=42) (z:=1889) (w:=(-798)) s9539x1_2 s9539x2_3
private theorem s9539x0_3 : Sum (candidate 9539) 1 426 439 := join (a:=1) (n:=192) (m:=234) (z:=(-652)) (w:=1091) s9539x0_1 s9539x1_3
private theorem p9539x0_1 : Sum (page 9539) 0 32 96580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9539x1_2 : Sum (page 9539) 32 32 (-77852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9539x0_2 : Sum (page 9539) 0 64 18728 := join (a:=0) (n:=32) (m:=32) (z:=96580) (w:=(-77852)) p9539x0_1 p9539x1_2
private theorem p9539x2_3 : Sum (page 9539) 64 32 (-99383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9539x3_4 : Sum (page 9539) 96 32 70510 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9539x2_4 : Sum (page 9539) 64 64 (-28873) := join (a:=64) (n:=32) (m:=32) (z:=(-99383)) (w:=70510) p9539x2_3 p9539x3_4
private theorem p9539x0_4 : Sum (page 9539) 0 128 (-10145) := join (a:=0) (n:=64) (m:=64) (z:=18728) (w:=(-28873)) p9539x0_2 p9539x2_4
private theorem p9539x4_5 : Sum (page 9539) 128 32 10484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9539x5_6 : Sum (page 9539) 160 32 3445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9539x4_6 : Sum (page 9539) 128 64 13929 := join (a:=128) (n:=32) (m:=32) (z:=10484) (w:=3445) p9539x4_5 p9539x5_6
private theorem p9539x6_7 : Sum (page 9539) 192 32 (-45851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9539x7_8 : Sum (page 9539) 224 16 28423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9539x6_8 : Sum (page 9539) 192 48 (-17428) := join (a:=192) (n:=32) (m:=16) (z:=(-45851)) (w:=28423) p9539x6_7 p9539x7_8
private theorem p9539x4_8 : Sum (page 9539) 128 112 (-3499) := join (a:=128) (n:=64) (m:=48) (z:=13929) (w:=(-17428)) p9539x4_6 p9539x6_8
private theorem p9539x0_8 : Sum (page 9539) 0 240 (-13644) := join (a:=0) (n:=128) (m:=112) (z:=(-10145)) (w:=(-3499)) p9539x0_4 p9539x4_8
private theorem r9539 : Mixed 9539 9540 := rect_one (certify (K:=426) (blocks:=240) (s:=439) (t:=(-13644)) (by decide +kernel) s9539x0_3 p9539x0_8 (by decide +kernel))
private theorem g9539 : Mixed 9540 9547 := from_sparse (skip_interval (n:=7) (w:=0x80a08018080e04) (by decide +kernel))
private theorem s9547x0_1 : Sum (candidate 9547) 1 192 (-545) := checked (by decide +kernel)
private theorem s9547x1_2 : Sum (candidate 9547) 193 192 1906 := checked (by decide +kernel)
private theorem s9547x2_3 : Sum (candidate 9547) 385 42 (-823) := checked (by decide +kernel)
private theorem s9547x1_3 : Sum (candidate 9547) 193 234 1083 := join (a:=193) (n:=192) (m:=42) (z:=1906) (w:=(-823)) s9547x1_2 s9547x2_3
private theorem s9547x0_3 : Sum (candidate 9547) 1 426 538 := join (a:=1) (n:=192) (m:=234) (z:=(-545)) (w:=1083) s9547x0_1 s9547x1_3
private theorem p9547x0_1 : Sum (page 9547) 0 32 96516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9547x1_2 : Sum (page 9547) 32 32 (-77737) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9547x0_2 : Sum (page 9547) 0 64 18779 := join (a:=0) (n:=32) (m:=32) (z:=96516) (w:=(-77737)) p9547x0_1 p9547x1_2
private theorem p9547x2_3 : Sum (page 9547) 64 32 (-99332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9547x3_4 : Sum (page 9547) 96 32 70422 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9547x2_4 : Sum (page 9547) 64 64 (-28910) := join (a:=64) (n:=32) (m:=32) (z:=(-99332)) (w:=70422) p9547x2_3 p9547x3_4
private theorem p9547x0_4 : Sum (page 9547) 0 128 (-10131) := join (a:=0) (n:=64) (m:=64) (z:=18779) (w:=(-28910)) p9547x0_2 p9547x2_4
private theorem p9547x4_5 : Sum (page 9547) 128 32 10491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9547x5_6 : Sum (page 9547) 160 32 3367 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9547x4_6 : Sum (page 9547) 128 64 13858 := join (a:=128) (n:=32) (m:=32) (z:=10491) (w:=3367) p9547x4_5 p9547x5_6
private theorem p9547x6_7 : Sum (page 9547) 192 32 (-45901) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9547x7_8 : Sum (page 9547) 224 16 28431 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9547x6_8 : Sum (page 9547) 192 48 (-17470) := join (a:=192) (n:=32) (m:=16) (z:=(-45901)) (w:=28431) p9547x6_7 p9547x7_8
private theorem p9547x4_8 : Sum (page 9547) 128 112 (-3612) := join (a:=128) (n:=64) (m:=48) (z:=13858) (w:=(-17470)) p9547x4_6 p9547x6_8
private theorem p9547x0_8 : Sum (page 9547) 0 240 (-13743) := join (a:=0) (n:=128) (m:=112) (z:=(-10131)) (w:=(-3612)) p9547x0_4 p9547x4_8
private theorem r9547 : Mixed 9547 9548 := rect_one (certify (K:=426) (blocks:=240) (s:=538) (t:=(-13743)) (by decide +kernel) s9547x0_3 p9547x0_8 (by decide +kernel))
private theorem g9547 : Mixed 9548 9551 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s9551x0_1 : Sum (candidate 9551) 1 192 (-604) := checked (by decide +kernel)
private theorem s9551x1_2 : Sum (candidate 9551) 193 192 2104 := checked (by decide +kernel)
private theorem s9551x2_3 : Sum (candidate 9551) 385 42 (-851) := checked (by decide +kernel)
private theorem s9551x1_3 : Sum (candidate 9551) 193 234 1253 := join (a:=193) (n:=192) (m:=42) (z:=2104) (w:=(-851)) s9551x1_2 s9551x2_3
private theorem s9551x0_3 : Sum (candidate 9551) 1 426 649 := join (a:=1) (n:=192) (m:=234) (z:=(-604)) (w:=1253) s9551x0_1 s9551x1_3
private theorem p9551x0_1 : Sum (page 9551) 0 32 96415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9551x1_2 : Sum (page 9551) 32 32 (-77711) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9551x0_2 : Sum (page 9551) 0 64 18704 := join (a:=0) (n:=32) (m:=32) (z:=96415) (w:=(-77711)) p9551x0_1 p9551x1_2
private theorem p9551x2_3 : Sum (page 9551) 64 32 (-99258) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9551x3_4 : Sum (page 9551) 96 32 70373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9551x2_4 : Sum (page 9551) 64 64 (-28885) := join (a:=64) (n:=32) (m:=32) (z:=(-99258)) (w:=70373) p9551x2_3 p9551x3_4
private theorem p9551x0_4 : Sum (page 9551) 0 128 (-10181) := join (a:=0) (n:=64) (m:=64) (z:=18704) (w:=(-28885)) p9551x0_2 p9551x2_4
private theorem p9551x4_5 : Sum (page 9551) 128 32 10394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9551x5_6 : Sum (page 9551) 160 32 3387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9551x4_6 : Sum (page 9551) 128 64 13781 := join (a:=128) (n:=32) (m:=32) (z:=10394) (w:=3387) p9551x4_5 p9551x5_6
private theorem p9551x6_7 : Sum (page 9551) 192 32 (-45841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9551x7_8 : Sum (page 9551) 224 16 28387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9551x6_8 : Sum (page 9551) 192 48 (-17454) := join (a:=192) (n:=32) (m:=16) (z:=(-45841)) (w:=28387) p9551x6_7 p9551x7_8
private theorem p9551x4_8 : Sum (page 9551) 128 112 (-3673) := join (a:=128) (n:=64) (m:=48) (z:=13781) (w:=(-17454)) p9551x4_6 p9551x6_8
private theorem p9551x0_8 : Sum (page 9551) 0 240 (-13854) := join (a:=0) (n:=128) (m:=112) (z:=(-10181)) (w:=(-3673)) p9551x0_4 p9551x4_8
private theorem r9551 : Mixed 9551 9552 := rect_one (certify (K:=426) (blocks:=240) (s:=649) (t:=(-13854)) (by decide +kernel) s9551x0_3 p9551x0_8 (by decide +kernel))
private theorem g9551 : Mixed 9552 9587 := from_sparse (skip_interval (n:=35) (w:=0x83610038081604018087a080c8080604088080e20048080a04248080608278082604018085210) (by decide +kernel))
private theorem s9587x0_1 : Sum (candidate 9587) 1 192 (-730) := checked (by decide +kernel)
private theorem s9587x1_2 : Sum (candidate 9587) 193 192 2031 := checked (by decide +kernel)
private theorem s9587x2_3 : Sum (candidate 9587) 385 40 (-734) := checked (by decide +kernel)
private theorem s9587x1_3 : Sum (candidate 9587) 193 232 1297 := join (a:=193) (n:=192) (m:=40) (z:=2031) (w:=(-734)) s9587x1_2 s9587x2_3
private theorem s9587x0_3 : Sum (candidate 9587) 1 424 567 := join (a:=1) (n:=192) (m:=232) (z:=(-730)) (w:=1297) s9587x0_1 s9587x1_3
private theorem p9587x0_1 : Sum (page 9587) 0 32 96059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9587x1_2 : Sum (page 9587) 32 32 (-77386) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9587x0_2 : Sum (page 9587) 0 64 18673 := join (a:=0) (n:=32) (m:=32) (z:=96059) (w:=(-77386)) p9587x0_1 p9587x1_2
private theorem p9587x2_3 : Sum (page 9587) 64 32 (-98897) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9587x3_4 : Sum (page 9587) 96 32 70114 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9587x2_4 : Sum (page 9587) 64 64 (-28783) := join (a:=64) (n:=32) (m:=32) (z:=(-98897)) (w:=70114) p9587x2_3 p9587x3_4
private theorem p9587x0_4 : Sum (page 9587) 0 128 (-10110) := join (a:=0) (n:=64) (m:=64) (z:=18673) (w:=(-28783)) p9587x0_2 p9587x2_4
private theorem p9587x4_5 : Sum (page 9587) 128 32 10434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9587x5_6 : Sum (page 9587) 160 32 3386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9587x4_6 : Sum (page 9587) 128 64 13820 := join (a:=128) (n:=32) (m:=32) (z:=10434) (w:=3386) p9587x4_5 p9587x5_6
private theorem p9587x6_7 : Sum (page 9587) 192 32 (-45730) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9587x7_8 : Sum (page 9587) 224 16 28310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9587x6_8 : Sum (page 9587) 192 48 (-17420) := join (a:=192) (n:=32) (m:=16) (z:=(-45730)) (w:=28310) p9587x6_7 p9587x7_8
private theorem p9587x4_8 : Sum (page 9587) 128 112 (-3600) := join (a:=128) (n:=64) (m:=48) (z:=13820) (w:=(-17420)) p9587x4_6 p9587x6_8
private theorem p9587x0_8 : Sum (page 9587) 0 240 (-13710) := join (a:=0) (n:=128) (m:=112) (z:=(-10110)) (w:=(-3600)) p9587x0_4 p9587x4_8
private theorem r9587 : Mixed 9587 9588 := rect_one (certify (K:=424) (blocks:=240) (s:=567) (t:=(-13710)) (by decide +kernel) s9587x0_3 p9587x0_8 (by decide +kernel))
private theorem g9587 : Mixed 9588 9601 := from_sparse (skip_interval (n:=13) (w:=0x4b0e8080604028086a08018085604) (by decide +kernel))
private theorem s9601x0_1 : Sum (candidate 9601) 1 192 (-607) := checked (by decide +kernel)
private theorem s9601x1_2 : Sum (candidate 9601) 193 192 1877 := checked (by decide +kernel)
private theorem s9601x2_3 : Sum (candidate 9601) 385 39 (-675) := checked (by decide +kernel)
private theorem s9601x1_3 : Sum (candidate 9601) 193 231 1202 := join (a:=193) (n:=192) (m:=39) (z:=1877) (w:=(-675)) s9601x1_2 s9601x2_3
private theorem s9601x0_3 : Sum (candidate 9601) 1 423 595 := join (a:=1) (n:=192) (m:=231) (z:=(-607)) (w:=1202) s9601x0_1 s9601x1_3
private theorem p9601x0_1 : Sum (page 9601) 0 32 95942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9601x1_2 : Sum (page 9601) 32 32 (-77397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9601x0_2 : Sum (page 9601) 0 64 18545 := join (a:=0) (n:=32) (m:=32) (z:=95942) (w:=(-77397)) p9601x0_1 p9601x1_2
private theorem p9601x2_3 : Sum (page 9601) 64 32 (-98768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9601x3_4 : Sum (page 9601) 96 32 70128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9601x2_4 : Sum (page 9601) 64 64 (-28640) := join (a:=64) (n:=32) (m:=32) (z:=(-98768)) (w:=70128) p9601x2_3 p9601x3_4
private theorem p9601x0_4 : Sum (page 9601) 0 128 (-10095) := join (a:=0) (n:=64) (m:=64) (z:=18545) (w:=(-28640)) p9601x0_2 p9601x2_4
private theorem p9601x4_5 : Sum (page 9601) 128 32 10421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9601x5_6 : Sum (page 9601) 160 32 3372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9601x4_6 : Sum (page 9601) 128 64 13793 := join (a:=128) (n:=32) (m:=32) (z:=10421) (w:=3372) p9601x4_5 p9601x5_6
private theorem p9601x6_7 : Sum (page 9601) 192 32 (-45629) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9601x7_8 : Sum (page 9601) 224 16 28224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9601x6_8 : Sum (page 9601) 192 48 (-17405) := join (a:=192) (n:=32) (m:=16) (z:=(-45629)) (w:=28224) p9601x6_7 p9601x7_8
private theorem p9601x4_8 : Sum (page 9601) 128 112 (-3612) := join (a:=128) (n:=64) (m:=48) (z:=13793) (w:=(-17405)) p9601x4_6 p9601x6_8
private theorem p9601x0_8 : Sum (page 9601) 0 240 (-13707) := join (a:=0) (n:=128) (m:=112) (z:=(-10095)) (w:=(-3612)) p9601x0_4 p9601x4_8
private theorem r9601 : Mixed 9601 9602 := rect_one (certify (K:=423) (blocks:=240) (s:=595) (t:=(-13707)) (by decide +kernel) s9601x0_3 p9601x0_8 (by decide +kernel))
private theorem g9601 : Mixed 9602 9613 := from_sparse (skip_interval (n:=11) (w:=0x100e02018201a02028101202) (by decide +kernel))
private theorem s9613x0_1 : Sum (candidate 9613) 1 192 (-717) := checked (by decide +kernel)
private theorem s9613x1_2 : Sum (candidate 9613) 193 192 1832 := checked (by decide +kernel)
private theorem s9613x2_3 : Sum (candidate 9613) 385 39 (-654) := checked (by decide +kernel)
private theorem s9613x1_3 : Sum (candidate 9613) 193 231 1178 := join (a:=193) (n:=192) (m:=39) (z:=1832) (w:=(-654)) s9613x1_2 s9613x2_3
private theorem s9613x0_3 : Sum (candidate 9613) 1 423 461 := join (a:=1) (n:=192) (m:=231) (z:=(-717)) (w:=1178) s9613x0_1 s9613x1_3
private theorem p9613x0_1 : Sum (page 9613) 0 32 95837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9613x1_2 : Sum (page 9613) 32 32 (-77196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9613x0_2 : Sum (page 9613) 0 64 18641 := join (a:=0) (n:=32) (m:=32) (z:=95837) (w:=(-77196)) p9613x0_1 p9613x1_2
private theorem p9613x2_3 : Sum (page 9613) 64 32 (-98665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9613x3_4 : Sum (page 9613) 96 32 69982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9613x2_4 : Sum (page 9613) 64 64 (-28683) := join (a:=64) (n:=32) (m:=32) (z:=(-98665)) (w:=69982) p9613x2_3 p9613x3_4
private theorem p9613x0_4 : Sum (page 9613) 0 128 (-10042) := join (a:=0) (n:=64) (m:=64) (z:=18641) (w:=(-28683)) p9613x0_2 p9613x2_4
private theorem p9613x4_5 : Sum (page 9613) 128 32 10419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9613x5_6 : Sum (page 9613) 160 32 3370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9613x4_6 : Sum (page 9613) 128 64 13789 := join (a:=128) (n:=32) (m:=32) (z:=10419) (w:=3370) p9613x4_5 p9613x5_6
private theorem p9613x6_7 : Sum (page 9613) 192 32 (-45534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9613x7_8 : Sum (page 9613) 224 16 28214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9613x6_8 : Sum (page 9613) 192 48 (-17320) := join (a:=192) (n:=32) (m:=16) (z:=(-45534)) (w:=28214) p9613x6_7 p9613x7_8
private theorem p9613x4_8 : Sum (page 9613) 128 112 (-3531) := join (a:=128) (n:=64) (m:=48) (z:=13789) (w:=(-17320)) p9613x4_6 p9613x6_8
private theorem p9613x0_8 : Sum (page 9613) 0 240 (-13573) := join (a:=0) (n:=128) (m:=112) (z:=(-10042)) (w:=(-3531)) p9613x0_4 p9613x4_8
private theorem r9613 : Mixed 9613 9614 := rect_one (certify (K:=423) (blocks:=240) (s:=461) (t:=(-13573)) (by decide +kernel) s9613x0_3 p9613x0_8 (by decide +kernel))
private theorem g9613 : Mixed 9614 9619 := from_sparse (skip_interval (n:=5) (w:=0x21d8400602) (by decide +kernel))
private theorem s9619x0_1 : Sum (candidate 9619) 1 192 (-699) := checked (by decide +kernel)
private theorem s9619x1_2 : Sum (candidate 9619) 193 192 1905 := checked (by decide +kernel)
private theorem s9619x2_3 : Sum (candidate 9619) 385 40 (-677) := checked (by decide +kernel)
private theorem s9619x1_3 : Sum (candidate 9619) 193 232 1228 := join (a:=193) (n:=192) (m:=40) (z:=1905) (w:=(-677)) s9619x1_2 s9619x2_3
private theorem s9619x0_3 : Sum (candidate 9619) 1 424 529 := join (a:=1) (n:=192) (m:=232) (z:=(-699)) (w:=1228) s9619x0_1 s9619x1_3
private theorem p9619x0_1 : Sum (page 9619) 0 32 95742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9619x1_2 : Sum (page 9619) 32 32 (-77186) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9619x0_2 : Sum (page 9619) 0 64 18556 := join (a:=0) (n:=32) (m:=32) (z:=95742) (w:=(-77186)) p9619x0_1 p9619x1_2
private theorem p9619x2_3 : Sum (page 9619) 64 32 (-98605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9619x3_4 : Sum (page 9619) 96 32 69911 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9619x2_4 : Sum (page 9619) 64 64 (-28694) := join (a:=64) (n:=32) (m:=32) (z:=(-98605)) (w:=69911) p9619x2_3 p9619x3_4
private theorem p9619x0_4 : Sum (page 9619) 0 128 (-10138) := join (a:=0) (n:=64) (m:=64) (z:=18556) (w:=(-28694)) p9619x0_2 p9619x2_4
private theorem p9619x4_5 : Sum (page 9619) 128 32 10401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9619x5_6 : Sum (page 9619) 160 32 3378 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9619x4_6 : Sum (page 9619) 128 64 13779 := join (a:=128) (n:=32) (m:=32) (z:=10401) (w:=3378) p9619x4_5 p9619x5_6
private theorem p9619x6_7 : Sum (page 9619) 192 32 (-45476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9619x7_8 : Sum (page 9619) 224 15 39187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9619x6_8 : Sum (page 9619) 192 47 (-6289) := join (a:=192) (n:=32) (m:=15) (z:=(-45476)) (w:=39187) p9619x6_7 p9619x7_8
private theorem p9619x4_8 : Sum (page 9619) 128 111 7490 := join (a:=128) (n:=64) (m:=47) (z:=13779) (w:=(-6289)) p9619x4_6 p9619x6_8
private theorem p9619x0_8 : Sum (page 9619) 0 239 (-2648) := join (a:=0) (n:=128) (m:=111) (z:=(-10138)) (w:=7490) p9619x0_4 p9619x4_8
private theorem r9619 : Mixed 9619 9620 := rect_one (certify (K:=424) (blocks:=239) (s:=529) (t:=(-2648)) (by decide +kernel) s9619x0_3 p9619x0_8 (by decide +kernel))
private theorem g9619 : Mixed 9620 9623 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s9623x0_1 : Sum (candidate 9623) 1 192 (-631) := checked (by decide +kernel)
private theorem s9623x1_2 : Sum (candidate 9623) 193 192 1736 := checked (by decide +kernel)
private theorem s9623x2_3 : Sum (candidate 9623) 385 40 (-690) := checked (by decide +kernel)
private theorem s9623x1_3 : Sum (candidate 9623) 193 232 1046 := join (a:=193) (n:=192) (m:=40) (z:=1736) (w:=(-690)) s9623x1_2 s9623x2_3
private theorem s9623x0_3 : Sum (candidate 9623) 1 424 415 := join (a:=1) (n:=192) (m:=232) (z:=(-631)) (w:=1046) s9623x0_1 s9623x1_3
private theorem p9623x0_1 : Sum (page 9623) 0 32 95757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9623x1_2 : Sum (page 9623) 32 32 (-77137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9623x0_2 : Sum (page 9623) 0 64 18620 := join (a:=0) (n:=32) (m:=32) (z:=95757) (w:=(-77137)) p9623x0_1 p9623x1_2
private theorem p9623x2_3 : Sum (page 9623) 64 32 (-98526) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9623x3_4 : Sum (page 9623) 96 32 69926 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9623x2_4 : Sum (page 9623) 64 64 (-28600) := join (a:=64) (n:=32) (m:=32) (z:=(-98526)) (w:=69926) p9623x2_3 p9623x3_4
private theorem p9623x0_4 : Sum (page 9623) 0 128 (-9980) := join (a:=0) (n:=64) (m:=64) (z:=18620) (w:=(-28600)) p9623x0_2 p9623x2_4
private theorem p9623x4_5 : Sum (page 9623) 128 32 10399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9623x5_6 : Sum (page 9623) 160 32 3380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9623x4_6 : Sum (page 9623) 128 64 13779 := join (a:=128) (n:=32) (m:=32) (z:=10399) (w:=3380) p9623x4_5 p9623x5_6
private theorem p9623x6_7 : Sum (page 9623) 192 32 (-45487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9623x7_8 : Sum (page 9623) 224 15 39154 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9623x6_8 : Sum (page 9623) 192 47 (-6333) := join (a:=192) (n:=32) (m:=15) (z:=(-45487)) (w:=39154) p9623x6_7 p9623x7_8
private theorem p9623x4_8 : Sum (page 9623) 128 111 7446 := join (a:=128) (n:=64) (m:=47) (z:=13779) (w:=(-6333)) p9623x4_6 p9623x6_8
private theorem p9623x0_8 : Sum (page 9623) 0 239 (-2534) := join (a:=0) (n:=128) (m:=111) (z:=(-9980)) (w:=7446) p9623x0_4 p9623x4_8
private theorem r9623 : Mixed 9623 9624 := rect_one (certify (K:=424) (blocks:=239) (s:=415) (t:=(-2534)) (by decide +kernel) s9623x0_3 p9623x0_8 (by decide +kernel))
private theorem g9623 : Mixed 9624 9629 := from_sparse (skip_interval (n:=5) (w:=0x4018089a08) (by decide +kernel))
private theorem s9629x0_1 : Sum (candidate 9629) 1 192 (-532) := checked (by decide +kernel)
private theorem s9629x1_2 : Sum (candidate 9629) 193 192 1782 := checked (by decide +kernel)
private theorem s9629x2_3 : Sum (candidate 9629) 385 40 (-611) := checked (by decide +kernel)
private theorem s9629x1_3 : Sum (candidate 9629) 193 232 1171 := join (a:=193) (n:=192) (m:=40) (z:=1782) (w:=(-611)) s9629x1_2 s9629x2_3
private theorem s9629x0_3 : Sum (candidate 9629) 1 424 639 := join (a:=1) (n:=192) (m:=232) (z:=(-532)) (w:=1171) s9629x0_1 s9629x1_3
private theorem p9629x0_1 : Sum (page 9629) 0 32 95598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9629x1_2 : Sum (page 9629) 32 32 (-77063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9629x0_2 : Sum (page 9629) 0 64 18535 := join (a:=0) (n:=32) (m:=32) (z:=95598) (w:=(-77063)) p9629x0_1 p9629x1_2
private theorem p9629x2_3 : Sum (page 9629) 64 32 (-98454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9629x3_4 : Sum (page 9629) 96 32 69767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9629x2_4 : Sum (page 9629) 64 64 (-28687) := join (a:=64) (n:=32) (m:=32) (z:=(-98454)) (w:=69767) p9629x2_3 p9629x3_4
private theorem p9629x0_4 : Sum (page 9629) 0 128 (-10152) := join (a:=0) (n:=64) (m:=64) (z:=18535) (w:=(-28687)) p9629x0_2 p9629x2_4
private theorem p9629x4_5 : Sum (page 9629) 128 32 10350 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9629x5_6 : Sum (page 9629) 160 32 3355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9629x4_6 : Sum (page 9629) 128 64 13705 := join (a:=128) (n:=32) (m:=32) (z:=10350) (w:=3355) p9629x4_5 p9629x5_6
private theorem p9629x6_7 : Sum (page 9629) 192 32 (-45503) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9629x7_8 : Sum (page 9629) 224 15 39192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9629x6_8 : Sum (page 9629) 192 47 (-6311) := join (a:=192) (n:=32) (m:=15) (z:=(-45503)) (w:=39192) p9629x6_7 p9629x7_8
private theorem p9629x4_8 : Sum (page 9629) 128 111 7394 := join (a:=128) (n:=64) (m:=47) (z:=13705) (w:=(-6311)) p9629x4_6 p9629x6_8
private theorem p9629x0_8 : Sum (page 9629) 0 239 (-2758) := join (a:=0) (n:=128) (m:=111) (z:=(-10152)) (w:=7394) p9629x0_4 p9629x4_8
private theorem r9629 : Mixed 9629 9630 := rect_one (certify (K:=424) (blocks:=239) (s:=639) (t:=(-2758)) (by decide +kernel) s9629x0_3 p9629x0_8 (by decide +kernel))
private theorem g9629 : Mixed 9630 9631 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s9631x0_1 : Sum (candidate 9631) 1 192 (-535) := checked (by decide +kernel)
private theorem s9631x1_2 : Sum (candidate 9631) 193 192 1683 := checked (by decide +kernel)
private theorem s9631x2_3 : Sum (candidate 9631) 385 40 (-673) := checked (by decide +kernel)
private theorem s9631x1_3 : Sum (candidate 9631) 193 232 1010 := join (a:=193) (n:=192) (m:=40) (z:=1683) (w:=(-673)) s9631x1_2 s9631x2_3
private theorem s9631x0_3 : Sum (candidate 9631) 1 424 475 := join (a:=1) (n:=192) (m:=232) (z:=(-535)) (w:=1010) s9631x0_1 s9631x1_3
private theorem p9631x0_1 : Sum (page 9631) 0 32 95666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9631x1_2 : Sum (page 9631) 32 32 (-77079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9631x0_2 : Sum (page 9631) 0 64 18587 := join (a:=0) (n:=32) (m:=32) (z:=95666) (w:=(-77079)) p9631x0_1 p9631x1_2
private theorem p9631x2_3 : Sum (page 9631) 64 32 (-98481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9631x3_4 : Sum (page 9631) 96 32 69840 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9631x2_4 : Sum (page 9631) 64 64 (-28641) := join (a:=64) (n:=32) (m:=32) (z:=(-98481)) (w:=69840) p9631x2_3 p9631x3_4
private theorem p9631x0_4 : Sum (page 9631) 0 128 (-10054) := join (a:=0) (n:=64) (m:=64) (z:=18587) (w:=(-28641)) p9631x0_2 p9631x2_4
private theorem p9631x4_5 : Sum (page 9631) 128 32 10382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9631x5_6 : Sum (page 9631) 160 32 3338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9631x4_6 : Sum (page 9631) 128 64 13720 := join (a:=128) (n:=32) (m:=32) (z:=10382) (w:=3338) p9631x4_5 p9631x5_6
private theorem p9631x6_7 : Sum (page 9631) 192 32 (-45443) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9631x7_8 : Sum (page 9631) 224 15 39183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9631x6_8 : Sum (page 9631) 192 47 (-6260) := join (a:=192) (n:=32) (m:=15) (z:=(-45443)) (w:=39183) p9631x6_7 p9631x7_8
private theorem p9631x4_8 : Sum (page 9631) 128 111 7460 := join (a:=128) (n:=64) (m:=47) (z:=13720) (w:=(-6260)) p9631x4_6 p9631x6_8
private theorem p9631x0_8 : Sum (page 9631) 0 239 (-2594) := join (a:=0) (n:=128) (m:=111) (z:=(-10054)) (w:=7460) p9631x0_4 p9631x4_8
private theorem r9631 : Mixed 9631 9632 := rect_one (certify (K:=424) (blocks:=239) (s:=475) (t:=(-2594)) (by decide +kernel) s9631x0_3 p9631x0_8 (by decide +kernel))
private theorem g9631 : Mixed 9632 9643 := from_sparse (skip_interval (n:=11) (w:=0x83e08288082e04028080620) (by decide +kernel))
private theorem s9643x0_1 : Sum (candidate 9643) 1 192 (-668) := checked (by decide +kernel)
private theorem s9643x1_2 : Sum (candidate 9643) 193 192 1796 := checked (by decide +kernel)
private theorem s9643x2_3 : Sum (candidate 9643) 385 39 (-639) := checked (by decide +kernel)
private theorem s9643x1_3 : Sum (candidate 9643) 193 231 1157 := join (a:=193) (n:=192) (m:=39) (z:=1796) (w:=(-639)) s9643x1_2 s9643x2_3
private theorem s9643x0_3 : Sum (candidate 9643) 1 423 489 := join (a:=1) (n:=192) (m:=231) (z:=(-668)) (w:=1157) s9643x0_1 s9643x1_3
private theorem p9643x0_1 : Sum (page 9643) 0 32 95512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9643x1_2 : Sum (page 9643) 32 32 (-76951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9643x0_2 : Sum (page 9643) 0 64 18561 := join (a:=0) (n:=32) (m:=32) (z:=95512) (w:=(-76951)) p9643x0_1 p9643x1_2
private theorem p9643x2_3 : Sum (page 9643) 64 32 (-98343) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9643x3_4 : Sum (page 9643) 96 32 69741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9643x2_4 : Sum (page 9643) 64 64 (-28602) := join (a:=64) (n:=32) (m:=32) (z:=(-98343)) (w:=69741) p9643x2_3 p9643x3_4
private theorem p9643x0_4 : Sum (page 9643) 0 128 (-10041) := join (a:=0) (n:=64) (m:=64) (z:=18561) (w:=(-28602)) p9643x0_2 p9643x2_4
private theorem p9643x4_5 : Sum (page 9643) 128 32 10408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9643x5_6 : Sum (page 9643) 160 32 3376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9643x4_6 : Sum (page 9643) 128 64 13784 := join (a:=128) (n:=32) (m:=32) (z:=10408) (w:=3376) p9643x4_5 p9643x5_6
private theorem p9643x6_7 : Sum (page 9643) 192 32 (-45407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9643x7_8 : Sum (page 9643) 224 15 39061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9643x6_8 : Sum (page 9643) 192 47 (-6346) := join (a:=192) (n:=32) (m:=15) (z:=(-45407)) (w:=39061) p9643x6_7 p9643x7_8
private theorem p9643x4_8 : Sum (page 9643) 128 111 7438 := join (a:=128) (n:=64) (m:=47) (z:=13784) (w:=(-6346)) p9643x4_6 p9643x6_8
private theorem p9643x0_8 : Sum (page 9643) 0 239 (-2603) := join (a:=0) (n:=128) (m:=111) (z:=(-10041)) (w:=7438) p9643x0_4 p9643x4_8
private theorem r9643 : Mixed 9643 9644 := rect_one (certify (K:=423) (blocks:=239) (s:=489) (t:=(-2603)) (by decide +kernel) s9643x0_3 p9643x0_8 (by decide +kernel))
private theorem g9643 : Mixed 9644 9649 := from_sparse (skip_interval (n:=5) (w:=0x10058080604) (by decide +kernel))
private theorem s9649x0_1 : Sum (candidate 9649) 1 192 (-638) := checked (by decide +kernel)
private theorem s9649x1_2 : Sum (candidate 9649) 193 192 1816 := checked (by decide +kernel)
private theorem s9649x2_3 : Sum (candidate 9649) 385 39 (-538) := checked (by decide +kernel)
private theorem s9649x1_3 : Sum (candidate 9649) 193 231 1278 := join (a:=193) (n:=192) (m:=39) (z:=1816) (w:=(-538)) s9649x1_2 s9649x2_3
private theorem s9649x0_3 : Sum (candidate 9649) 1 423 640 := join (a:=1) (n:=192) (m:=231) (z:=(-638)) (w:=1278) s9649x0_1 s9649x1_3
private theorem p9649x0_1 : Sum (page 9649) 0 32 95471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9649x1_2 : Sum (page 9649) 32 32 (-76961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9649x0_2 : Sum (page 9649) 0 64 18510 := join (a:=0) (n:=32) (m:=32) (z:=95471) (w:=(-76961)) p9649x0_1 p9649x1_2
private theorem p9649x2_3 : Sum (page 9649) 64 32 (-98234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9649x3_4 : Sum (page 9649) 96 32 69678 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9649x2_4 : Sum (page 9649) 64 64 (-28556) := join (a:=64) (n:=32) (m:=32) (z:=(-98234)) (w:=69678) p9649x2_3 p9649x3_4
private theorem p9649x0_4 : Sum (page 9649) 0 128 (-10046) := join (a:=0) (n:=64) (m:=64) (z:=18510) (w:=(-28556)) p9649x0_2 p9649x2_4
private theorem p9649x4_5 : Sum (page 9649) 128 32 10294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9649x5_6 : Sum (page 9649) 160 32 3324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9649x4_6 : Sum (page 9649) 128 64 13618 := join (a:=128) (n:=32) (m:=32) (z:=10294) (w:=3324) p9649x4_5 p9649x5_6
private theorem p9649x6_7 : Sum (page 9649) 192 32 (-45415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9649x7_8 : Sum (page 9649) 224 15 39089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9649x6_8 : Sum (page 9649) 192 47 (-6326) := join (a:=192) (n:=32) (m:=15) (z:=(-45415)) (w:=39089) p9649x6_7 p9649x7_8
private theorem p9649x4_8 : Sum (page 9649) 128 111 7292 := join (a:=128) (n:=64) (m:=47) (z:=13618) (w:=(-6326)) p9649x4_6 p9649x6_8
private theorem p9649x0_8 : Sum (page 9649) 0 239 (-2754) := join (a:=0) (n:=128) (m:=111) (z:=(-10046)) (w:=7292) p9649x0_4 p9649x4_8
private theorem r9649 : Mixed 9649 9650 := rect_one (certify (K:=423) (blocks:=239) (s:=640) (t:=(-2754)) (by decide +kernel) s9649x0_3 p9649x0_8 (by decide +kernel))
private theorem g9649 : Mixed 9650 9661 := from_sparse (skip_interval (n:=11) (w:=0x101a02048200a02188100602) (by decide +kernel))
private theorem s9661x0_1 : Sum (candidate 9661) 1 192 (-813) := checked (by decide +kernel)
private theorem s9661x1_2 : Sum (candidate 9661) 193 192 1896 := checked (by decide +kernel)
private theorem s9661x2_3 : Sum (candidate 9661) 385 38 (-578) := checked (by decide +kernel)
private theorem s9661x1_3 : Sum (candidate 9661) 193 230 1318 := join (a:=193) (n:=192) (m:=38) (z:=1896) (w:=(-578)) s9661x1_2 s9661x2_3
private theorem s9661x0_3 : Sum (candidate 9661) 1 422 505 := join (a:=1) (n:=192) (m:=230) (z:=(-813)) (w:=1318) s9661x0_1 s9661x1_3
private theorem p9661x0_1 : Sum (page 9661) 0 32 95337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9661x1_2 : Sum (page 9661) 32 32 (-76867) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9661x0_2 : Sum (page 9661) 0 64 18470 := join (a:=0) (n:=32) (m:=32) (z:=95337) (w:=(-76867)) p9661x0_1 p9661x1_2
private theorem p9661x2_3 : Sum (page 9661) 64 32 (-98163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9661x3_4 : Sum (page 9661) 96 32 69632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9661x2_4 : Sum (page 9661) 64 64 (-28531) := join (a:=64) (n:=32) (m:=32) (z:=(-98163)) (w:=69632) p9661x2_3 p9661x3_4
private theorem p9661x0_4 : Sum (page 9661) 0 128 (-10061) := join (a:=0) (n:=64) (m:=64) (z:=18470) (w:=(-28531)) p9661x0_2 p9661x2_4
private theorem p9661x4_5 : Sum (page 9661) 128 32 10313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9661x5_6 : Sum (page 9661) 160 32 3364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9661x4_6 : Sum (page 9661) 128 64 13677 := join (a:=128) (n:=32) (m:=32) (z:=10313) (w:=3364) p9661x4_5 p9661x5_6
private theorem p9661x6_7 : Sum (page 9661) 192 32 (-45284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9661x7_8 : Sum (page 9661) 224 15 39054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9661x6_8 : Sum (page 9661) 192 47 (-6230) := join (a:=192) (n:=32) (m:=15) (z:=(-45284)) (w:=39054) p9661x6_7 p9661x7_8
private theorem p9661x4_8 : Sum (page 9661) 128 111 7447 := join (a:=128) (n:=64) (m:=47) (z:=13677) (w:=(-6230)) p9661x4_6 p9661x6_8
private theorem p9661x0_8 : Sum (page 9661) 0 239 (-2614) := join (a:=0) (n:=128) (m:=111) (z:=(-10061)) (w:=7447) p9661x0_4 p9661x4_8
private theorem r9661 : Mixed 9661 9662 := rect_one (certify (K:=422) (blocks:=239) (s:=505) (t:=(-2614)) (by decide +kernel) s9661x0_3 p9661x0_8 (by decide +kernel))
private theorem g9661 : Mixed 9662 9677 := from_sparse (skip_interval (n:=15) (w:=0x101202088202602018100e02029000602) (by decide +kernel))
private theorem s9677x0_1 : Sum (candidate 9677) 1 192 (-485) := checked (by decide +kernel)
private theorem s9677x1_2 : Sum (candidate 9677) 193 192 1625 := checked (by decide +kernel)
private theorem s9677x2_3 : Sum (candidate 9677) 385 38 (-567) := checked (by decide +kernel)
private theorem s9677x1_3 : Sum (candidate 9677) 193 230 1058 := join (a:=193) (n:=192) (m:=38) (z:=1625) (w:=(-567)) s9677x1_2 s9677x2_3
private theorem s9677x0_3 : Sum (candidate 9677) 1 422 573 := join (a:=1) (n:=192) (m:=230) (z:=(-485)) (w:=1058) s9677x0_1 s9677x1_3
private theorem p9677x0_1 : Sum (page 9677) 0 32 95228 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9677x1_2 : Sum (page 9677) 32 32 (-76776) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9677x0_2 : Sum (page 9677) 0 64 18452 := join (a:=0) (n:=32) (m:=32) (z:=95228) (w:=(-76776)) p9677x0_1 p9677x1_2
private theorem p9677x2_3 : Sum (page 9677) 64 32 (-97998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9677x3_4 : Sum (page 9677) 96 32 69566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9677x2_4 : Sum (page 9677) 64 64 (-28432) := join (a:=64) (n:=32) (m:=32) (z:=(-97998)) (w:=69566) p9677x2_3 p9677x3_4
private theorem p9677x0_4 : Sum (page 9677) 0 128 (-9980) := join (a:=0) (n:=64) (m:=64) (z:=18452) (w:=(-28432)) p9677x0_2 p9677x2_4
private theorem p9677x4_5 : Sum (page 9677) 128 32 10264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9677x5_6 : Sum (page 9677) 160 32 3336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9677x4_6 : Sum (page 9677) 128 64 13600 := join (a:=128) (n:=32) (m:=32) (z:=10264) (w:=3336) p9677x4_5 p9677x5_6
private theorem p9677x6_7 : Sum (page 9677) 192 32 (-45245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9677x7_8 : Sum (page 9677) 224 15 38943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9677x6_8 : Sum (page 9677) 192 47 (-6302) := join (a:=192) (n:=32) (m:=15) (z:=(-45245)) (w:=38943) p9677x6_7 p9677x7_8
private theorem p9677x4_8 : Sum (page 9677) 128 111 7298 := join (a:=128) (n:=64) (m:=47) (z:=13600) (w:=(-6302)) p9677x4_6 p9677x6_8
private theorem p9677x0_8 : Sum (page 9677) 0 239 (-2682) := join (a:=0) (n:=128) (m:=111) (z:=(-9980)) (w:=7298) p9677x0_4 p9677x4_8
private theorem r9677 : Mixed 9677 9678 := rect_one (certify (K:=422) (blocks:=239) (s:=573) (t:=(-2682)) (by decide +kernel) s9677x0_3 p9677x0_8 (by decide +kernel))
private theorem g9677 : Mixed 9678 9679 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s9679x0_1 : Sum (candidate 9679) 1 192 (-621) := checked (by decide +kernel)
private theorem s9679x1_2 : Sum (candidate 9679) 193 192 1585 := checked (by decide +kernel)
private theorem s9679x2_3 : Sum (candidate 9679) 385 38 (-554) := checked (by decide +kernel)
private theorem s9679x1_3 : Sum (candidate 9679) 193 230 1031 := join (a:=193) (n:=192) (m:=38) (z:=1585) (w:=(-554)) s9679x1_2 s9679x2_3
private theorem s9679x0_3 : Sum (candidate 9679) 1 422 410 := join (a:=1) (n:=192) (m:=230) (z:=(-621)) (w:=1031) s9679x0_1 s9679x1_3
private theorem p9679x0_1 : Sum (page 9679) 0 32 95182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9679x1_2 : Sum (page 9679) 32 32 (-76644) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9679x0_2 : Sum (page 9679) 0 64 18538 := join (a:=0) (n:=32) (m:=32) (z:=95182) (w:=(-76644)) p9679x0_1 p9679x1_2
private theorem p9679x2_3 : Sum (page 9679) 64 32 (-97970) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9679x3_4 : Sum (page 9679) 96 32 69538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9679x2_4 : Sum (page 9679) 64 64 (-28432) := join (a:=64) (n:=32) (m:=32) (z:=(-97970)) (w:=69538) p9679x2_3 p9679x3_4
private theorem p9679x0_4 : Sum (page 9679) 0 128 (-9894) := join (a:=0) (n:=64) (m:=64) (z:=18538) (w:=(-28432)) p9679x0_2 p9679x2_4
private theorem p9679x4_5 : Sum (page 9679) 128 32 10257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9679x5_6 : Sum (page 9679) 160 32 3363 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9679x4_6 : Sum (page 9679) 128 64 13620 := join (a:=128) (n:=32) (m:=32) (z:=10257) (w:=3363) p9679x4_5 p9679x5_6
private theorem p9679x6_7 : Sum (page 9679) 192 32 (-45212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9679x7_8 : Sum (page 9679) 224 15 38967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9679x6_8 : Sum (page 9679) 192 47 (-6245) := join (a:=192) (n:=32) (m:=15) (z:=(-45212)) (w:=38967) p9679x6_7 p9679x7_8
private theorem p9679x4_8 : Sum (page 9679) 128 111 7375 := join (a:=128) (n:=64) (m:=47) (z:=13620) (w:=(-6245)) p9679x4_6 p9679x6_8
private theorem p9679x0_8 : Sum (page 9679) 0 239 (-2519) := join (a:=0) (n:=128) (m:=111) (z:=(-9894)) (w:=7375) p9679x0_4 p9679x4_8
private theorem r9679 : Mixed 9679 9680 := rect_one (certify (K:=422) (blocks:=239) (s:=410) (t:=(-2519)) (by decide +kernel) s9679x0_3 p9679x0_8 (by decide +kernel))
private theorem g9679 : Mixed 9680 9689 := from_sparse (skip_interval (n:=9) (w:=0x8018080a040b8080610) (by decide +kernel))
private theorem s9689x0_1 : Sum (candidate 9689) 1 192 (-1054) := checked (by decide +kernel)
private theorem s9689x1_2 : Sum (candidate 9689) 193 192 2049 := checked (by decide +kernel)
private theorem s9689x2_3 : Sum (candidate 9689) 385 37 (-523) := checked (by decide +kernel)
private theorem s9689x1_3 : Sum (candidate 9689) 193 229 1526 := join (a:=193) (n:=192) (m:=37) (z:=2049) (w:=(-523)) s9689x1_2 s9689x2_3
private theorem s9689x0_3 : Sum (candidate 9689) 1 421 472 := join (a:=1) (n:=192) (m:=229) (z:=(-1054)) (w:=1526) s9689x0_1 s9689x1_3
private theorem p9689x0_1 : Sum (page 9689) 0 32 95052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9689x1_2 : Sum (page 9689) 32 32 (-76622) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9689x0_2 : Sum (page 9689) 0 64 18430 := join (a:=0) (n:=32) (m:=32) (z:=95052) (w:=(-76622)) p9689x0_1 p9689x1_2
private theorem p9689x2_3 : Sum (page 9689) 64 32 (-97900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9689x3_4 : Sum (page 9689) 96 32 69486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9689x2_4 : Sum (page 9689) 64 64 (-28414) := join (a:=64) (n:=32) (m:=32) (z:=(-97900)) (w:=69486) p9689x2_3 p9689x3_4
private theorem p9689x0_4 : Sum (page 9689) 0 128 (-9984) := join (a:=0) (n:=64) (m:=64) (z:=18430) (w:=(-28414)) p9689x0_2 p9689x2_4
private theorem p9689x4_5 : Sum (page 9689) 128 32 10293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9689x5_6 : Sum (page 9689) 160 32 3385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9689x4_6 : Sum (page 9689) 128 64 13678 := join (a:=128) (n:=32) (m:=32) (z:=10293) (w:=3385) p9689x4_5 p9689x5_6
private theorem p9689x6_7 : Sum (page 9689) 192 32 (-45149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9689x7_8 : Sum (page 9689) 224 15 38879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9689x6_8 : Sum (page 9689) 192 47 (-6270) := join (a:=192) (n:=32) (m:=15) (z:=(-45149)) (w:=38879) p9689x6_7 p9689x7_8
private theorem p9689x4_8 : Sum (page 9689) 128 111 7408 := join (a:=128) (n:=64) (m:=47) (z:=13678) (w:=(-6270)) p9689x4_6 p9689x6_8
private theorem p9689x0_8 : Sum (page 9689) 0 239 (-2576) := join (a:=0) (n:=128) (m:=111) (z:=(-9984)) (w:=7408) p9689x0_4 p9689x4_8
private theorem r9689 : Mixed 9689 9690 := rect_one (certify (K:=421) (blocks:=239) (s:=472) (t:=(-2576)) (by decide +kernel) s9689x0_3 p9689x0_8 (by decide +kernel))
private theorem g9689 : Mixed 9690 9697 := from_sparse (skip_interval (n:=7) (w:=0x800a020d8101602) (by decide +kernel))
private theorem s9697x0_1 : Sum (candidate 9697) 1 192 (-918) := checked (by decide +kernel)
private theorem s9697x1_2 : Sum (candidate 9697) 193 192 1932 := checked (by decide +kernel)
private theorem s9697x2_3 : Sum (candidate 9697) 385 37 (-462) := checked (by decide +kernel)
private theorem s9697x1_3 : Sum (candidate 9697) 193 229 1470 := join (a:=193) (n:=192) (m:=37) (z:=1932) (w:=(-462)) s9697x1_2 s9697x2_3
private theorem s9697x0_3 : Sum (candidate 9697) 1 421 552 := join (a:=1) (n:=192) (m:=229) (z:=(-918)) (w:=1470) s9697x0_1 s9697x1_3
private theorem p9697x0_1 : Sum (page 9697) 0 32 94963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9697x1_2 : Sum (page 9697) 32 32 (-76520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9697x0_2 : Sum (page 9697) 0 64 18443 := join (a:=0) (n:=32) (m:=32) (z:=94963) (w:=(-76520)) p9697x0_1 p9697x1_2
private theorem p9697x2_3 : Sum (page 9697) 64 32 (-97786) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9697x3_4 : Sum (page 9697) 96 32 69308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9697x2_4 : Sum (page 9697) 64 64 (-28478) := join (a:=64) (n:=32) (m:=32) (z:=(-97786)) (w:=69308) p9697x2_3 p9697x3_4
private theorem p9697x0_4 : Sum (page 9697) 0 128 (-10035) := join (a:=0) (n:=64) (m:=64) (z:=18443) (w:=(-28478)) p9697x0_2 p9697x2_4
private theorem p9697x4_5 : Sum (page 9697) 128 32 10293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9697x5_6 : Sum (page 9697) 160 32 3353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9697x4_6 : Sum (page 9697) 128 64 13646 := join (a:=128) (n:=32) (m:=32) (z:=10293) (w:=3353) p9697x4_5 p9697x5_6
private theorem p9697x6_7 : Sum (page 9697) 192 32 (-45160) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9697x7_8 : Sum (page 9697) 224 15 38893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9697x6_8 : Sum (page 9697) 192 47 (-6267) := join (a:=192) (n:=32) (m:=15) (z:=(-45160)) (w:=38893) p9697x6_7 p9697x7_8
private theorem p9697x4_8 : Sum (page 9697) 128 111 7379 := join (a:=128) (n:=64) (m:=47) (z:=13646) (w:=(-6267)) p9697x4_6 p9697x6_8
private theorem p9697x0_8 : Sum (page 9697) 0 239 (-2656) := join (a:=0) (n:=128) (m:=111) (z:=(-10035)) (w:=7379) p9697x0_4 p9697x4_8
private theorem r9697 : Mixed 9697 9698 := rect_one (certify (K:=421) (blocks:=239) (s:=552) (t:=(-2656)) (by decide +kernel) s9697x0_3 p9697x0_8 (by decide +kernel))
private theorem g9697 : Mixed 9698 9719 := from_sparse (skip_interval (n:=21) (w:=0x2018100a02058401202038102202018203e022c8100602) (by decide +kernel))
private theorem h0_1 : Mixed 9293 9294 := r9293
private theorem h1_2 : Mixed 9294 9311 := g9293
private theorem h2_3 : Mixed 9311 9312 := r9311
private theorem h1_3 : Mixed 9294 9312 := mixed_join (b:=9311) h1_2 h2_3
private theorem h0_3 : Mixed 9293 9312 := mixed_join (b:=9294) h0_1 h1_3
private theorem h3_4 : Mixed 9312 9319 := g9311
private theorem h4_5 : Mixed 9319 9320 := r9319
private theorem h5_6 : Mixed 9320 9323 := g9319
private theorem h4_6 : Mixed 9319 9323 := mixed_join (b:=9320) h4_5 h5_6
private theorem h3_6 : Mixed 9312 9323 := mixed_join (b:=9319) h3_4 h4_6
private theorem h0_6 : Mixed 9293 9323 := mixed_join (b:=9312) h0_3 h3_6
private theorem h6_7 : Mixed 9323 9324 := r9323
private theorem h7_8 : Mixed 9324 9337 := g9323
private theorem h8_9 : Mixed 9337 9338 := r9337
private theorem h7_9 : Mixed 9324 9338 := mixed_join (b:=9337) h7_8 h8_9
private theorem h6_9 : Mixed 9323 9338 := mixed_join (b:=9324) h6_7 h7_9
private theorem h9_10 : Mixed 9338 9341 := g9337
private theorem h10_11 : Mixed 9341 9342 := r9341
private theorem h11_12 : Mixed 9342 9343 := g9341
private theorem h10_12 : Mixed 9341 9343 := mixed_join (b:=9342) h10_11 h11_12
private theorem h9_12 : Mixed 9338 9343 := mixed_join (b:=9341) h9_10 h10_12
private theorem h6_12 : Mixed 9323 9343 := mixed_join (b:=9338) h6_9 h9_12
private theorem h0_12 : Mixed 9293 9343 := mixed_join (b:=9323) h0_6 h6_12
private theorem h12_13 : Mixed 9343 9344 := r9343
private theorem h13_14 : Mixed 9344 9349 := g9343
private theorem h14_15 : Mixed 9349 9350 := r9349
private theorem h13_15 : Mixed 9344 9350 := mixed_join (b:=9349) h13_14 h14_15
private theorem h12_15 : Mixed 9343 9350 := mixed_join (b:=9344) h12_13 h13_15
private theorem h15_16 : Mixed 9350 9371 := g9349
private theorem h16_17 : Mixed 9371 9372 := r9371
private theorem h17_18 : Mixed 9372 9377 := g9371
private theorem h16_18 : Mixed 9371 9377 := mixed_join (b:=9372) h16_17 h17_18
private theorem h15_18 : Mixed 9350 9377 := mixed_join (b:=9371) h15_16 h16_18
private theorem h12_18 : Mixed 9343 9377 := mixed_join (b:=9350) h12_15 h15_18
private theorem h18_19 : Mixed 9377 9378 := r9377
private theorem h19_20 : Mixed 9378 9391 := g9377
private theorem h20_21 : Mixed 9391 9392 := r9391
private theorem h19_21 : Mixed 9378 9392 := mixed_join (b:=9391) h19_20 h20_21
private theorem h18_21 : Mixed 9377 9392 := mixed_join (b:=9378) h18_19 h19_21
private theorem h21_22 : Mixed 9392 9397 := g9391
private theorem h22_23 : Mixed 9397 9398 := r9397
private theorem h23_24 : Mixed 9398 9403 := g9397
private theorem h22_24 : Mixed 9397 9403 := mixed_join (b:=9398) h22_23 h23_24
private theorem h21_24 : Mixed 9392 9403 := mixed_join (b:=9397) h21_22 h22_24
private theorem h18_24 : Mixed 9377 9403 := mixed_join (b:=9392) h18_21 h21_24
private theorem h12_24 : Mixed 9343 9403 := mixed_join (b:=9377) h12_18 h18_24
private theorem h0_24 : Mixed 9293 9403 := mixed_join (b:=9343) h0_12 h12_24
private theorem h24_25 : Mixed 9403 9404 := r9403
private theorem h25_26 : Mixed 9404 9409 := g9403
private theorem h26_27 : Mixed 9409 9410 := r9409
private theorem h25_27 : Mixed 9404 9410 := mixed_join (b:=9409) h25_26 h26_27
private theorem h24_27 : Mixed 9403 9410 := mixed_join (b:=9404) h24_25 h25_27
private theorem h27_28 : Mixed 9410 9413 := g9409
private theorem h28_29 : Mixed 9413 9414 := r9413
private theorem h29_30 : Mixed 9414 9419 := g9413
private theorem h28_30 : Mixed 9413 9419 := mixed_join (b:=9414) h28_29 h29_30
private theorem h27_30 : Mixed 9410 9419 := mixed_join (b:=9413) h27_28 h28_30
private theorem h24_30 : Mixed 9403 9419 := mixed_join (b:=9410) h24_27 h27_30
private theorem h30_31 : Mixed 9419 9420 := r9419
private theorem h31_32 : Mixed 9420 9421 := g9419
private theorem h32_33 : Mixed 9421 9422 := r9421
private theorem h31_33 : Mixed 9420 9422 := mixed_join (b:=9421) h31_32 h32_33
private theorem h30_33 : Mixed 9419 9422 := mixed_join (b:=9420) h30_31 h31_33
private theorem h33_34 : Mixed 9422 9431 := g9421
private theorem h34_35 : Mixed 9431 9432 := r9431
private theorem h35_36 : Mixed 9432 9433 := g9431
private theorem h34_36 : Mixed 9431 9433 := mixed_join (b:=9432) h34_35 h35_36
private theorem h33_36 : Mixed 9422 9433 := mixed_join (b:=9431) h33_34 h34_36
private theorem h30_36 : Mixed 9419 9433 := mixed_join (b:=9422) h30_33 h33_36
private theorem h24_36 : Mixed 9403 9433 := mixed_join (b:=9419) h24_30 h30_36
private theorem h36_37 : Mixed 9433 9434 := r9433
private theorem h37_38 : Mixed 9434 9437 := g9433
private theorem h38_39 : Mixed 9437 9438 := r9437
private theorem h37_39 : Mixed 9434 9438 := mixed_join (b:=9437) h37_38 h38_39
private theorem h36_39 : Mixed 9433 9438 := mixed_join (b:=9434) h36_37 h37_39
private theorem h39_40 : Mixed 9438 9439 := g9437
private theorem h40_41 : Mixed 9439 9440 := r9439
private theorem h41_42 : Mixed 9440 9461 := g9439
private theorem h40_42 : Mixed 9439 9461 := mixed_join (b:=9440) h40_41 h41_42
private theorem h39_42 : Mixed 9438 9461 := mixed_join (b:=9439) h39_40 h40_42
private theorem h36_42 : Mixed 9433 9461 := mixed_join (b:=9438) h36_39 h39_42
private theorem h42_43 : Mixed 9461 9462 := r9461
private theorem h43_44 : Mixed 9462 9463 := g9461
private theorem h44_45 : Mixed 9463 9464 := r9463
private theorem h43_45 : Mixed 9462 9464 := mixed_join (b:=9463) h43_44 h44_45
private theorem h42_45 : Mixed 9461 9464 := mixed_join (b:=9462) h42_43 h43_45
private theorem h45_46 : Mixed 9464 9467 := g9463
private theorem h46_47 : Mixed 9467 9468 := r9467
private theorem h47_48 : Mixed 9468 9473 := g9467
private theorem h46_48 : Mixed 9467 9473 := mixed_join (b:=9468) h46_47 h47_48
private theorem h45_48 : Mixed 9464 9473 := mixed_join (b:=9467) h45_46 h46_48
private theorem h42_48 : Mixed 9461 9473 := mixed_join (b:=9464) h42_45 h45_48
private theorem h36_48 : Mixed 9433 9473 := mixed_join (b:=9461) h36_42 h42_48
private theorem h24_48 : Mixed 9403 9473 := mixed_join (b:=9433) h24_36 h36_48
private theorem h0_48 : Mixed 9293 9473 := mixed_join (b:=9403) h0_24 h24_48
private theorem h48_49 : Mixed 9473 9474 := r9473
private theorem h49_50 : Mixed 9474 9479 := g9473
private theorem h50_51 : Mixed 9479 9480 := r9479
private theorem h49_51 : Mixed 9474 9480 := mixed_join (b:=9479) h49_50 h50_51
private theorem h48_51 : Mixed 9473 9480 := mixed_join (b:=9474) h48_49 h49_51
private theorem h51_52 : Mixed 9480 9491 := g9479
private theorem h52_53 : Mixed 9491 9492 := r9491
private theorem h53_54 : Mixed 9492 9497 := g9491
private theorem h52_54 : Mixed 9491 9497 := mixed_join (b:=9492) h52_53 h53_54
private theorem h51_54 : Mixed 9480 9497 := mixed_join (b:=9491) h51_52 h52_54
private theorem h48_54 : Mixed 9473 9497 := mixed_join (b:=9480) h48_51 h51_54
private theorem h54_55 : Mixed 9497 9498 := r9497
private theorem h55_56 : Mixed 9498 9511 := g9497
private theorem h56_57 : Mixed 9511 9512 := r9511
private theorem h55_57 : Mixed 9498 9512 := mixed_join (b:=9511) h55_56 h56_57
private theorem h54_57 : Mixed 9497 9512 := mixed_join (b:=9498) h54_55 h55_57
private theorem h57_58 : Mixed 9512 9521 := g9511
private theorem h58_59 : Mixed 9521 9522 := r9521
private theorem h59_60 : Mixed 9522 9533 := g9521
private theorem h58_60 : Mixed 9521 9533 := mixed_join (b:=9522) h58_59 h59_60
private theorem h57_60 : Mixed 9512 9533 := mixed_join (b:=9521) h57_58 h58_60
private theorem h54_60 : Mixed 9497 9533 := mixed_join (b:=9512) h54_57 h57_60
private theorem h48_60 : Mixed 9473 9533 := mixed_join (b:=9497) h48_54 h54_60
private theorem h60_61 : Mixed 9533 9534 := r9533
private theorem h61_62 : Mixed 9534 9539 := g9533
private theorem h62_63 : Mixed 9539 9540 := r9539
private theorem h61_63 : Mixed 9534 9540 := mixed_join (b:=9539) h61_62 h62_63
private theorem h60_63 : Mixed 9533 9540 := mixed_join (b:=9534) h60_61 h61_63
private theorem h63_64 : Mixed 9540 9547 := g9539
private theorem h64_65 : Mixed 9547 9548 := r9547
private theorem h65_66 : Mixed 9548 9551 := g9547
private theorem h64_66 : Mixed 9547 9551 := mixed_join (b:=9548) h64_65 h65_66
private theorem h63_66 : Mixed 9540 9551 := mixed_join (b:=9547) h63_64 h64_66
private theorem h60_66 : Mixed 9533 9551 := mixed_join (b:=9540) h60_63 h63_66
private theorem h66_67 : Mixed 9551 9552 := r9551
private theorem h67_68 : Mixed 9552 9587 := g9551
private theorem h68_69 : Mixed 9587 9588 := r9587
private theorem h67_69 : Mixed 9552 9588 := mixed_join (b:=9587) h67_68 h68_69
private theorem h66_69 : Mixed 9551 9588 := mixed_join (b:=9552) h66_67 h67_69
private theorem h69_70 : Mixed 9588 9601 := g9587
private theorem h70_71 : Mixed 9601 9602 := r9601
private theorem h71_72 : Mixed 9602 9613 := g9601
private theorem h70_72 : Mixed 9601 9613 := mixed_join (b:=9602) h70_71 h71_72
private theorem h69_72 : Mixed 9588 9613 := mixed_join (b:=9601) h69_70 h70_72
private theorem h66_72 : Mixed 9551 9613 := mixed_join (b:=9588) h66_69 h69_72
private theorem h60_72 : Mixed 9533 9613 := mixed_join (b:=9551) h60_66 h66_72
private theorem h48_72 : Mixed 9473 9613 := mixed_join (b:=9533) h48_60 h60_72
private theorem h72_73 : Mixed 9613 9614 := r9613
private theorem h73_74 : Mixed 9614 9619 := g9613
private theorem h74_75 : Mixed 9619 9620 := r9619
private theorem h73_75 : Mixed 9614 9620 := mixed_join (b:=9619) h73_74 h74_75
private theorem h72_75 : Mixed 9613 9620 := mixed_join (b:=9614) h72_73 h73_75
private theorem h75_76 : Mixed 9620 9623 := g9619
private theorem h76_77 : Mixed 9623 9624 := r9623
private theorem h77_78 : Mixed 9624 9629 := g9623
private theorem h76_78 : Mixed 9623 9629 := mixed_join (b:=9624) h76_77 h77_78
private theorem h75_78 : Mixed 9620 9629 := mixed_join (b:=9623) h75_76 h76_78
private theorem h72_78 : Mixed 9613 9629 := mixed_join (b:=9620) h72_75 h75_78
private theorem h78_79 : Mixed 9629 9630 := r9629
private theorem h79_80 : Mixed 9630 9631 := g9629
private theorem h80_81 : Mixed 9631 9632 := r9631
private theorem h79_81 : Mixed 9630 9632 := mixed_join (b:=9631) h79_80 h80_81
private theorem h78_81 : Mixed 9629 9632 := mixed_join (b:=9630) h78_79 h79_81
private theorem h81_82 : Mixed 9632 9643 := g9631
private theorem h82_83 : Mixed 9643 9644 := r9643
private theorem h83_84 : Mixed 9644 9649 := g9643
private theorem h82_84 : Mixed 9643 9649 := mixed_join (b:=9644) h82_83 h83_84
private theorem h81_84 : Mixed 9632 9649 := mixed_join (b:=9643) h81_82 h82_84
private theorem h78_84 : Mixed 9629 9649 := mixed_join (b:=9632) h78_81 h81_84
private theorem h72_84 : Mixed 9613 9649 := mixed_join (b:=9629) h72_78 h78_84
private theorem h84_85 : Mixed 9649 9650 := r9649
private theorem h85_86 : Mixed 9650 9661 := g9649
private theorem h86_87 : Mixed 9661 9662 := r9661
private theorem h85_87 : Mixed 9650 9662 := mixed_join (b:=9661) h85_86 h86_87
private theorem h84_87 : Mixed 9649 9662 := mixed_join (b:=9650) h84_85 h85_87
private theorem h87_88 : Mixed 9662 9677 := g9661
private theorem h88_89 : Mixed 9677 9678 := r9677
private theorem h89_90 : Mixed 9678 9679 := g9677
private theorem h88_90 : Mixed 9677 9679 := mixed_join (b:=9678) h88_89 h89_90
private theorem h87_90 : Mixed 9662 9679 := mixed_join (b:=9677) h87_88 h88_90
private theorem h84_90 : Mixed 9649 9679 := mixed_join (b:=9662) h84_87 h87_90
private theorem h90_91 : Mixed 9679 9680 := r9679
private theorem h91_92 : Mixed 9680 9689 := g9679
private theorem h92_93 : Mixed 9689 9690 := r9689
private theorem h91_93 : Mixed 9680 9690 := mixed_join (b:=9689) h91_92 h92_93
private theorem h90_93 : Mixed 9679 9690 := mixed_join (b:=9680) h90_91 h91_93
private theorem h93_94 : Mixed 9690 9697 := g9689
private theorem h94_95 : Mixed 9697 9698 := r9697
private theorem h95_96 : Mixed 9698 9719 := g9697
private theorem h94_96 : Mixed 9697 9719 := mixed_join (b:=9698) h94_95 h95_96
private theorem h93_96 : Mixed 9690 9719 := mixed_join (b:=9697) h93_94 h94_96
private theorem h90_96 : Mixed 9679 9719 := mixed_join (b:=9690) h90_93 h93_96
private theorem h84_96 : Mixed 9649 9719 := mixed_join (b:=9679) h84_90 h90_96
private theorem h72_96 : Mixed 9613 9719 := mixed_join (b:=9649) h72_84 h84_96
private theorem h48_96 : Mixed 9473 9719 := mixed_join (b:=9613) h48_72 h72_96
private theorem h0_96 : Mixed 9293 9719 := mixed_join (b:=9473) h0_48 h48_96
public theorem rows : Mixed 9293 9719 := h0_96
end ButheNumeric.Rect.RectGroup025
