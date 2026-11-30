module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup224
private theorem s112247x0_1 : Sum (candidate 112247) 1 124 (-71) := checked (by decide +kernel)
private theorem p112247x0_1 : Sum (page 112247) 0 32 8177 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112247x1_2 : Sum (page 112247) 32 32 (-6677) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112247x2_3 : Sum (page 112247) 64 6 1920 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112247x1_3 : Sum (page 112247) 32 38 (-4757) := join (a:=32) (n:=32) (m:=6) (z:=(-6677)) (w:=1920) p112247x1_2 p112247x2_3
private theorem p112247x0_3 : Sum (page 112247) 0 70 3420 := join (a:=0) (n:=32) (m:=38) (z:=8177) (w:=(-4757)) p112247x0_1 p112247x1_3
private theorem r112247 : Mixed 112247 112248 := rect_one (certify (K:=124) (blocks:=70) (s:=(-71)) (t:=3420) (by decide +kernel) s112247x0_1 p112247x0_3 (by decide +kernel))
private theorem g112247 : Mixed 112248 112249 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s112249x0_1 : Sum (candidate 112249) 1 124 (-84) := checked (by decide +kernel)
private theorem p112249x0_1 : Sum (page 112249) 0 32 8181 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112249x1_2 : Sum (page 112249) 32 32 (-6672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112249x2_3 : Sum (page 112249) 64 6 1924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112249x1_3 : Sum (page 112249) 32 38 (-4748) := join (a:=32) (n:=32) (m:=6) (z:=(-6672)) (w:=1924) p112249x1_2 p112249x2_3
private theorem p112249x0_3 : Sum (page 112249) 0 70 3433 := join (a:=0) (n:=32) (m:=38) (z:=8181) (w:=(-4748)) p112249x0_1 p112249x1_3
private theorem r112249 : Mixed 112249 112250 := rect_one (certify (K:=124) (blocks:=70) (s:=(-84)) (t:=3433) (by decide +kernel) s112249x0_1 p112249x0_3 (by decide +kernel))
private theorem g112249 : Mixed 112250 112253 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s112253x0_1 : Sum (candidate 112253) 1 124 (-82) := checked (by decide +kernel)
private theorem p112253x0_1 : Sum (page 112253) 0 32 8182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112253x1_2 : Sum (page 112253) 32 32 (-6675) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112253x2_3 : Sum (page 112253) 64 6 1924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112253x1_3 : Sum (page 112253) 32 38 (-4751) := join (a:=32) (n:=32) (m:=6) (z:=(-6675)) (w:=1924) p112253x1_2 p112253x2_3
private theorem p112253x0_3 : Sum (page 112253) 0 70 3431 := join (a:=0) (n:=32) (m:=38) (z:=8182) (w:=(-4751)) p112253x0_1 p112253x1_3
private theorem r112253 : Mixed 112253 112254 := rect_one (certify (K:=124) (blocks:=70) (s:=(-82)) (t:=3431) (by decide +kernel) s112253x0_1 p112253x0_3 (by decide +kernel))
private theorem g112253 : Mixed 112254 112261 := from_sparse (skip_interval (n:=7) (w:=0x10620204a000a02) (by decide +kernel))
private theorem s112261x0_1 : Sum (candidate 112261) 1 124 (-76) := checked (by decide +kernel)
private theorem p112261x0_1 : Sum (page 112261) 0 32 8188 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112261x1_2 : Sum (page 112261) 32 32 (-6686) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112261x2_3 : Sum (page 112261) 64 6 1923 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112261x1_3 : Sum (page 112261) 32 38 (-4763) := join (a:=32) (n:=32) (m:=6) (z:=(-6686)) (w:=1923) p112261x1_2 p112261x2_3
private theorem p112261x0_3 : Sum (page 112261) 0 70 3425 := join (a:=0) (n:=32) (m:=38) (z:=8188) (w:=(-4763)) p112261x0_1 p112261x1_3
private theorem r112261 : Mixed 112261 112262 := rect_one (certify (K:=124) (blocks:=70) (s:=(-76)) (t:=3425) (by decide +kernel) s112261x0_1 p112261x0_3 (by decide +kernel))
private theorem g112261 : Mixed 112262 112279 := from_sparse (skip_interval (n:=17) (w:=0x2058101202038426e02018110602028200602) (by decide +kernel))
private theorem s112279x0_1 : Sum (candidate 112279) 1 124 (-78) := checked (by decide +kernel)
private theorem p112279x0_1 : Sum (page 112279) 0 32 8148 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112279x1_2 : Sum (page 112279) 32 32 (-6646) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112279x2_3 : Sum (page 112279) 64 6 1925 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112279x1_3 : Sum (page 112279) 32 38 (-4721) := join (a:=32) (n:=32) (m:=6) (z:=(-6646)) (w:=1925) p112279x1_2 p112279x2_3
private theorem p112279x0_3 : Sum (page 112279) 0 70 3427 := join (a:=0) (n:=32) (m:=38) (z:=8148) (w:=(-4721)) p112279x0_1 p112279x1_3
private theorem r112279 : Mixed 112279 112280 := rect_one (certify (K:=124) (blocks:=70) (s:=(-78)) (t:=3427) (by decide +kernel) s112279x0_1 p112279x0_3 (by decide +kernel))
private theorem g112279 : Mixed 112280 112289 := from_sparse (skip_interval (n:=9) (w:=0x20018080a04178080608) (by decide +kernel))
private theorem s112289x0_1 : Sum (candidate 112289) 1 124 (-74) := checked (by decide +kernel)
private theorem p112289x0_1 : Sum (page 112289) 0 32 8160 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112289x1_2 : Sum (page 112289) 32 32 (-6660) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112289x2_3 : Sum (page 112289) 64 6 1923 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112289x1_3 : Sum (page 112289) 32 38 (-4737) := join (a:=32) (n:=32) (m:=6) (z:=(-6660)) (w:=1923) p112289x1_2 p112289x2_3
private theorem p112289x0_3 : Sum (page 112289) 0 70 3423 := join (a:=0) (n:=32) (m:=38) (z:=8160) (w:=(-4737)) p112289x0_1 p112289x1_3
private theorem r112289 : Mixed 112289 112290 := rect_one (certify (K:=124) (blocks:=70) (s:=(-74)) (t:=3423) (by decide +kernel) s112289x0_1 p112289x0_3 (by decide +kernel))
private theorem g112289 : Mixed 112290 112291 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s112291x0_1 : Sum (candidate 112291) 1 124 (-70) := checked (by decide +kernel)
private theorem p112291x0_1 : Sum (page 112291) 0 32 8169 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112291x1_2 : Sum (page 112291) 32 32 (-6674) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112291x2_3 : Sum (page 112291) 64 6 1924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112291x1_3 : Sum (page 112291) 32 38 (-4750) := join (a:=32) (n:=32) (m:=6) (z:=(-6674)) (w:=1924) p112291x1_2 p112291x2_3
private theorem p112291x0_3 : Sum (page 112291) 0 70 3419 := join (a:=0) (n:=32) (m:=38) (z:=8169) (w:=(-4750)) p112291x0_1 p112291x1_3
private theorem r112291 : Mixed 112291 112292 := rect_one (certify (K:=124) (blocks:=70) (s:=(-70)) (t:=3419) (by decide +kernel) s112291x0_1 p112291x0_3 (by decide +kernel))
private theorem g112291 : Mixed 112292 112297 := from_sparse (skip_interval (n:=5) (w:=0x8028083604) (by decide +kernel))
private theorem s112297x0_1 : Sum (candidate 112297) 1 124 (-75) := checked (by decide +kernel)
private theorem p112297x0_1 : Sum (page 112297) 0 32 8159 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112297x1_2 : Sum (page 112297) 32 32 (-6662) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112297x2_3 : Sum (page 112297) 64 6 1927 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112297x1_3 : Sum (page 112297) 32 38 (-4735) := join (a:=32) (n:=32) (m:=6) (z:=(-6662)) (w:=1927) p112297x1_2 p112297x2_3
private theorem p112297x0_3 : Sum (page 112297) 0 70 3424 := join (a:=0) (n:=32) (m:=38) (z:=8159) (w:=(-4735)) p112297x0_1 p112297x1_3
private theorem r112297 : Mixed 112297 112298 := rect_one (certify (K:=124) (blocks:=70) (s:=(-75)) (t:=3424) (by decide +kernel) s112297x0_1 p112297x0_3 (by decide +kernel))
private theorem g112297 : Mixed 112298 112303 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s112303x0_1 : Sum (candidate 112303) 1 124 (-66) := checked (by decide +kernel)
private theorem p112303x0_1 : Sum (page 112303) 0 32 8145 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112303x1_2 : Sum (page 112303) 32 32 (-6663) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112303x2_3 : Sum (page 112303) 64 6 1933 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112303x1_3 : Sum (page 112303) 32 38 (-4730) := join (a:=32) (n:=32) (m:=6) (z:=(-6663)) (w:=1933) p112303x1_2 p112303x2_3
private theorem p112303x0_3 : Sum (page 112303) 0 70 3415 := join (a:=0) (n:=32) (m:=38) (z:=8145) (w:=(-4730)) p112303x0_1 p112303x1_3
private theorem r112303 : Mixed 112303 112304 := rect_one (certify (K:=124) (blocks:=70) (s:=(-66)) (t:=3415) (by decide +kernel) s112303x0_1 p112303x0_3 (by decide +kernel))
private theorem g112303 : Mixed 112304 112327 := from_sparse (skip_interval (n:=23) (w:=0x83204018081640088080604028083e08048082604068080610) (by decide +kernel))
private theorem s112327x0_1 : Sum (candidate 112327) 1 124 (-139) := checked (by decide +kernel)
private theorem p112327x0_1 : Sum (page 112327) 0 32 8184 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112327x1_2 : Sum (page 112327) 32 32 (-6635) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112327x2_3 : Sum (page 112327) 64 6 1939 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112327x1_3 : Sum (page 112327) 32 38 (-4696) := join (a:=32) (n:=32) (m:=6) (z:=(-6635)) (w:=1939) p112327x1_2 p112327x2_3
private theorem p112327x0_3 : Sum (page 112327) 0 70 3488 := join (a:=0) (n:=32) (m:=38) (z:=8184) (w:=(-4696)) p112327x0_1 p112327x1_3
private theorem r112327 : Mixed 112327 112328 := rect_one (certify (K:=124) (blocks:=70) (s:=(-139)) (t:=3488) (by decide +kernel) s112327x0_1 p112327x0_3 (by decide +kernel))
private theorem g112327 : Mixed 112328 112331 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s112331x0_1 : Sum (candidate 112331) 1 124 (-133) := checked (by decide +kernel)
private theorem p112331x0_1 : Sum (page 112331) 0 32 8171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112331x1_2 : Sum (page 112331) 32 32 (-6626) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112331x2_3 : Sum (page 112331) 64 6 1937 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112331x1_3 : Sum (page 112331) 32 38 (-4689) := join (a:=32) (n:=32) (m:=6) (z:=(-6626)) (w:=1937) p112331x1_2 p112331x2_3
private theorem p112331x0_3 : Sum (page 112331) 0 70 3482 := join (a:=0) (n:=32) (m:=38) (z:=8171) (w:=(-4689)) p112331x0_1 p112331x1_3
private theorem r112331 : Mixed 112331 112332 := rect_one (certify (K:=124) (blocks:=70) (s:=(-133)) (t:=3482) (by decide +kernel) s112331x0_1 p112331x0_3 (by decide +kernel))
private theorem g112331 : Mixed 112332 112337 := from_sparse (skip_interval (n:=5) (w:=0x10018081a04) (by decide +kernel))
private theorem s112337x0_1 : Sum (candidate 112337) 1 124 (-128) := checked (by decide +kernel)
private theorem p112337x0_1 : Sum (page 112337) 0 32 8177 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112337x1_2 : Sum (page 112337) 32 32 (-6632) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112337x2_3 : Sum (page 112337) 64 6 1932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112337x1_3 : Sum (page 112337) 32 38 (-4700) := join (a:=32) (n:=32) (m:=6) (z:=(-6632)) (w:=1932) p112337x1_2 p112337x2_3
private theorem p112337x0_3 : Sum (page 112337) 0 70 3477 := join (a:=0) (n:=32) (m:=38) (z:=8177) (w:=(-4700)) p112337x0_1 p112337x1_3
private theorem r112337 : Mixed 112337 112338 := rect_one (certify (K:=124) (blocks:=70) (s:=(-128)) (t:=3477) (by decide +kernel) s112337x0_1 p112337x0_3 (by decide +kernel))
private theorem g112337 : Mixed 112338 112339 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s112339x0_1 : Sum (candidate 112339) 1 124 (-120) := checked (by decide +kernel)
private theorem p112339x0_1 : Sum (page 112339) 0 32 8161 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112339x1_2 : Sum (page 112339) 32 32 (-6629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112339x2_3 : Sum (page 112339) 64 6 1937 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112339x1_3 : Sum (page 112339) 32 38 (-4692) := join (a:=32) (n:=32) (m:=6) (z:=(-6629)) (w:=1937) p112339x1_2 p112339x2_3
private theorem p112339x0_3 : Sum (page 112339) 0 70 3469 := join (a:=0) (n:=32) (m:=38) (z:=8161) (w:=(-4692)) p112339x0_1 p112339x1_3
private theorem r112339 : Mixed 112339 112340 := rect_one (certify (K:=124) (blocks:=70) (s:=(-120)) (t:=3469) (by decide +kernel) s112339x0_1 p112339x0_3 (by decide +kernel))
private theorem g112339 : Mixed 112340 112349 := from_sparse (skip_interval (n:=9) (w:=0x4288080a08038080604) (by decide +kernel))
private theorem s112349x0_1 : Sum (candidate 112349) 1 124 (-163) := checked (by decide +kernel)
private theorem p112349x0_1 : Sum (page 112349) 0 32 8191 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112349x1_2 : Sum (page 112349) 32 32 (-6620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112349x2_3 : Sum (page 112349) 64 6 1941 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112349x1_3 : Sum (page 112349) 32 38 (-4679) := join (a:=32) (n:=32) (m:=6) (z:=(-6620)) (w:=1941) p112349x1_2 p112349x2_3
private theorem p112349x0_3 : Sum (page 112349) 0 70 3512 := join (a:=0) (n:=32) (m:=38) (z:=8191) (w:=(-4679)) p112349x0_1 p112349x1_3
private theorem r112349 : Mixed 112349 112350 := rect_one (certify (K:=124) (blocks:=70) (s:=(-163)) (t:=3512) (by decide +kernel) s112349x0_1 p112349x0_3 (by decide +kernel))
private theorem g112349 : Mixed 112350 112361 := from_sparse (skip_interval (n:=11) (w:=0x200602188100a02018823602) (by decide +kernel))
private theorem s112361x0_1 : Sum (candidate 112361) 1 124 (-191) := checked (by decide +kernel)
private theorem p112361x0_1 : Sum (page 112361) 0 32 8202 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112361x1_2 : Sum (page 112361) 32 32 (-6597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112361x2_3 : Sum (page 112361) 64 6 1935 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112361x1_3 : Sum (page 112361) 32 38 (-4662) := join (a:=32) (n:=32) (m:=6) (z:=(-6597)) (w:=1935) p112361x1_2 p112361x2_3
private theorem p112361x0_3 : Sum (page 112361) 0 70 3540 := join (a:=0) (n:=32) (m:=38) (z:=8202) (w:=(-4662)) p112361x0_1 p112361x1_3
private theorem r112361 : Mixed 112361 112362 := rect_one (certify (K:=124) (blocks:=70) (s:=(-191)) (t:=3540) (by decide +kernel) s112361x0_1 p112361x0_3 (by decide +kernel))
private theorem g112361 : Mixed 112362 112363 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s112363x0_1 : Sum (candidate 112363) 1 124 (-186) := checked (by decide +kernel)
private theorem p112363x0_1 : Sum (page 112363) 0 32 8199 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112363x1_2 : Sum (page 112363) 32 32 (-6595) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112363x2_3 : Sum (page 112363) 64 6 1931 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112363x1_3 : Sum (page 112363) 32 38 (-4664) := join (a:=32) (n:=32) (m:=6) (z:=(-6595)) (w:=1931) p112363x1_2 p112363x2_3
private theorem p112363x0_3 : Sum (page 112363) 0 70 3535 := join (a:=0) (n:=32) (m:=38) (z:=8199) (w:=(-4664)) p112363x0_1 p112363x1_3
private theorem r112363 : Mixed 112363 112364 := rect_one (certify (K:=124) (blocks:=70) (s:=(-186)) (t:=3535) (by decide +kernel) s112363x0_1 p112363x0_3 (by decide +kernel))
private theorem g112363 : Mixed 112364 112397 := from_sparse (skip_interval (n:=33) (w:=0x4018088e08538080604058080b000480852043680806083e808ce04018084a109c8081204) (by decide +kernel))
private theorem s112397x0_1 : Sum (candidate 112397) 1 124 (-141) := checked (by decide +kernel)
private theorem p112397x0_1 : Sum (page 112397) 0 32 8205 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112397x1_2 : Sum (page 112397) 32 32 (-6637) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112397x2_3 : Sum (page 112397) 64 6 1922 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112397x1_3 : Sum (page 112397) 32 38 (-4715) := join (a:=32) (n:=32) (m:=6) (z:=(-6637)) (w:=1922) p112397x1_2 p112397x2_3
private theorem p112397x0_3 : Sum (page 112397) 0 70 3490 := join (a:=0) (n:=32) (m:=38) (z:=8205) (w:=(-4715)) p112397x0_1 p112397x1_3
private theorem r112397 : Mixed 112397 112398 := rect_one (certify (K:=124) (blocks:=70) (s:=(-141)) (t:=3490) (by decide +kernel) s112397x0_1 p112397x0_3 (by decide +kernel))
private theorem g112397 : Mixed 112398 112403 := from_sparse (skip_interval (n:=5) (w:=0x20d8400e02) (by decide +kernel))
private theorem s112403x0_1 : Sum (candidate 112403) 1 124 (-168) := checked (by decide +kernel)
private theorem p112403x0_1 : Sum (page 112403) 0 32 8204 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112403x1_2 : Sum (page 112403) 32 32 (-6608) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112403x2_3 : Sum (page 112403) 64 6 1921 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112403x1_3 : Sum (page 112403) 32 38 (-4687) := join (a:=32) (n:=32) (m:=6) (z:=(-6608)) (w:=1921) p112403x1_2 p112403x2_3
private theorem p112403x0_3 : Sum (page 112403) 0 70 3517 := join (a:=0) (n:=32) (m:=38) (z:=8204) (w:=(-4687)) p112403x0_1 p112403x1_3
private theorem r112403 : Mixed 112403 112404 := rect_one (certify (K:=124) (blocks:=70) (s:=(-168)) (t:=3517) (by decide +kernel) s112403x0_1 p112403x0_3 (by decide +kernel))
private theorem g112403 : Mixed 112404 112429 := from_sparse (skip_interval (n:=25) (w:=0x40380806080980a4204048089e2002808060406808f208018080a04) (by decide +kernel))
private theorem s112429x0_1 : Sum (candidate 112429) 1 124 (-161) := checked (by decide +kernel)
private theorem p112429x0_1 : Sum (page 112429) 0 32 8165 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112429x1_2 : Sum (page 112429) 32 32 (-6568) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112429x2_3 : Sum (page 112429) 64 6 1913 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112429x1_3 : Sum (page 112429) 32 38 (-4655) := join (a:=32) (n:=32) (m:=6) (z:=(-6568)) (w:=1913) p112429x1_2 p112429x2_3
private theorem p112429x0_3 : Sum (page 112429) 0 70 3510 := join (a:=0) (n:=32) (m:=38) (z:=8165) (w:=(-4655)) p112429x0_1 p112429x1_3
private theorem r112429 : Mixed 112429 112430 := rect_one (certify (K:=124) (blocks:=70) (s:=(-161)) (t:=3510) (by decide +kernel) s112429x0_1 p112429x0_3 (by decide +kernel))
private theorem g112429 : Mixed 112430 112459 := from_sparse (skip_interval (n:=29) (w:=0x2358203602058111602019002e0202810060203821ca02048100a020e8400602) (by decide +kernel))
private theorem s112459x0_1 : Sum (candidate 112459) 1 124 (-141) := checked (by decide +kernel)
private theorem p112459x0_1 : Sum (page 112459) 0 32 8143 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112459x1_2 : Sum (page 112459) 32 32 (-6582) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112459x2_3 : Sum (page 112459) 64 6 1929 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112459x1_3 : Sum (page 112459) 32 38 (-4653) := join (a:=32) (n:=32) (m:=6) (z:=(-6582)) (w:=1929) p112459x1_2 p112459x2_3
private theorem p112459x0_3 : Sum (page 112459) 0 70 3490 := join (a:=0) (n:=32) (m:=38) (z:=8143) (w:=(-4653)) p112459x0_1 p112459x1_3
private theorem r112459 : Mixed 112459 112460 := rect_one (certify (K:=124) (blocks:=70) (s:=(-141)) (t:=3490) (by decide +kernel) s112459x0_1 p112459x0_3 (by decide +kernel))
private theorem g112459 : Mixed 112460 112481 := from_sparse (skip_interval (n:=21) (w:=0x200180912040c8081208178080e04018080a10068080604) (by decide +kernel))
private theorem s112481x0_1 : Sum (candidate 112481) 1 124 (-196) := checked (by decide +kernel)
private theorem p112481x0_1 : Sum (page 112481) 0 32 8194 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112481x1_2 : Sum (page 112481) 32 32 (-6573) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112481x2_3 : Sum (page 112481) 64 6 1924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112481x1_3 : Sum (page 112481) 32 38 (-4649) := join (a:=32) (n:=32) (m:=6) (z:=(-6573)) (w:=1924) p112481x1_2 p112481x2_3
private theorem p112481x0_3 : Sum (page 112481) 0 70 3545 := join (a:=0) (n:=32) (m:=38) (z:=8194) (w:=(-4649)) p112481x0_1 p112481x1_3
private theorem r112481 : Mixed 112481 112482 := rect_one (certify (K:=124) (blocks:=70) (s:=(-196)) (t:=3545) (by decide +kernel) s112481x0_1 p112481x0_3 (by decide +kernel))
private theorem g112481 : Mixed 112482 112501 := from_sparse (skip_interval (n:=19) (w:=0x102602018400a020b8101202068218a02018100e02) (by decide +kernel))
private theorem s112501x0_1 : Sum (candidate 112501) 1 124 (-228) := checked (by decide +kernel)
private theorem p112501x0_1 : Sum (page 112501) 0 32 8215 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112501x1_2 : Sum (page 112501) 32 32 (-6575) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112501x2_3 : Sum (page 112501) 64 6 1937 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112501x1_3 : Sum (page 112501) 32 38 (-4638) := join (a:=32) (n:=32) (m:=6) (z:=(-6575)) (w:=1937) p112501x1_2 p112501x2_3
private theorem p112501x0_3 : Sum (page 112501) 0 70 3577 := join (a:=0) (n:=32) (m:=38) (z:=8215) (w:=(-4638)) p112501x0_1 p112501x1_3
private theorem r112501 : Mixed 112501 112502 := rect_one (certify (K:=124) (blocks:=70) (s:=(-228)) (t:=3577) (by decide +kernel) s112501x0_1 p112501x0_3 (by decide +kernel))
private theorem g112501 : Mixed 112502 112507 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s112507x0_1 : Sum (candidate 112507) 1 124 (-227) := checked (by decide +kernel)
private theorem p112507x0_1 : Sum (page 112507) 0 32 8210 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112507x1_2 : Sum (page 112507) 32 32 (-6578) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112507x2_3 : Sum (page 112507) 64 6 1944 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112507x1_3 : Sum (page 112507) 32 38 (-4634) := join (a:=32) (n:=32) (m:=6) (z:=(-6578)) (w:=1944) p112507x1_2 p112507x2_3
private theorem p112507x0_3 : Sum (page 112507) 0 70 3576 := join (a:=0) (n:=32) (m:=38) (z:=8210) (w:=(-4634)) p112507x0_1 p112507x1_3
private theorem r112507 : Mixed 112507 112508 := rect_one (certify (K:=124) (blocks:=70) (s:=(-227)) (t:=3576) (by decide +kernel) s112507x0_1 p112507x0_3 (by decide +kernel))
private theorem g112507 : Mixed 112508 112543 := from_sparse (skip_interval (n:=35) (w:=0x81604018082608028080604158090610048083204088080608058084a0401808768003809e604) (by decide +kernel))
private theorem s112543x0_1 : Sum (candidate 112543) 1 123 (-232) := checked (by decide +kernel)
private theorem p112543x0_1 : Sum (page 112543) 0 32 8181 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112543x1_2 : Sum (page 112543) 32 32 (-6568) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112543x2_3 : Sum (page 112543) 64 6 1941 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112543x1_3 : Sum (page 112543) 32 38 (-4627) := join (a:=32) (n:=32) (m:=6) (z:=(-6568)) (w:=1941) p112543x1_2 p112543x2_3
private theorem p112543x0_3 : Sum (page 112543) 0 70 3554 := join (a:=0) (n:=32) (m:=38) (z:=8181) (w:=(-4627)) p112543x0_1 p112543x1_3
private theorem r112543 : Mixed 112543 112544 := rect_one (certify (K:=123) (blocks:=70) (s:=(-232)) (t:=3554) (by decide +kernel) s112543x0_1 p112543x0_3 (by decide +kernel))
private theorem g112543 : Mixed 112544 112559 := from_sparse (skip_interval (n:=15) (w:=0x80604028086208018083a04788081220) (by decide +kernel))
private theorem s112559x0_1 : Sum (candidate 112559) 1 123 (-262) := checked (by decide +kernel)
private theorem p112559x0_1 : Sum (page 112559) 0 32 8176 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112559x1_2 : Sum (page 112559) 32 32 (-6510) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112559x2_3 : Sum (page 112559) 64 6 1918 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112559x1_3 : Sum (page 112559) 32 38 (-4592) := join (a:=32) (n:=32) (m:=6) (z:=(-6510)) (w:=1918) p112559x1_2 p112559x2_3
private theorem p112559x0_3 : Sum (page 112559) 0 70 3584 := join (a:=0) (n:=32) (m:=38) (z:=8176) (w:=(-4592)) p112559x0_1 p112559x1_3
private theorem r112559 : Mixed 112559 112560 := rect_one (certify (K:=123) (blocks:=70) (s:=(-262)) (t:=3584) (by decide +kernel) s112559x0_1 p112559x0_3 (by decide +kernel))
private theorem g112559 : Mixed 112560 112571 := from_sparse (skip_interval (n:=11) (w:=0x80608038080a040d8083e10) (by decide +kernel))
private theorem s112571x0_1 : Sum (candidate 112571) 1 123 (-259) := checked (by decide +kernel)
private theorem p112571x0_1 : Sum (page 112571) 0 32 8195 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112571x1_2 : Sum (page 112571) 32 32 (-6529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112571x2_3 : Sum (page 112571) 64 6 1915 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112571x1_3 : Sum (page 112571) 32 38 (-4614) := join (a:=32) (n:=32) (m:=6) (z:=(-6529)) (w:=1915) p112571x1_2 p112571x2_3
private theorem p112571x0_3 : Sum (page 112571) 0 70 3581 := join (a:=0) (n:=32) (m:=38) (z:=8195) (w:=(-4614)) p112571x0_1 p112571x1_3
private theorem r112571 : Mixed 112571 112572 := rect_one (certify (K:=123) (blocks:=70) (s:=(-259)) (t:=3581) (by decide +kernel) s112571x0_1 p112571x0_3 (by decide +kernel))
private theorem g112571 : Mixed 112572 112573 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s112573x0_1 : Sum (candidate 112573) 1 123 (-246) := checked (by decide +kernel)
private theorem p112573x0_1 : Sum (page 112573) 0 32 8178 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112573x1_2 : Sum (page 112573) 32 32 (-6523) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112573x2_3 : Sum (page 112573) 64 6 1913 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112573x1_3 : Sum (page 112573) 32 38 (-4610) := join (a:=32) (n:=32) (m:=6) (z:=(-6523)) (w:=1913) p112573x1_2 p112573x2_3
private theorem p112573x0_3 : Sum (page 112573) 0 70 3568 := join (a:=0) (n:=32) (m:=38) (z:=8178) (w:=(-4610)) p112573x0_1 p112573x1_3
private theorem r112573 : Mixed 112573 112574 := rect_one (certify (K:=123) (blocks:=70) (s:=(-246)) (t:=3568) (by decide +kernel) s112573x0_1 p112573x0_3 (by decide +kernel))
private theorem g112573 : Mixed 112574 112577 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s112577x0_1 : Sum (candidate 112577) 1 123 (-230) := checked (by decide +kernel)
private theorem p112577x0_1 : Sum (page 112577) 0 32 8164 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112577x1_2 : Sum (page 112577) 32 32 (-6526) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112577x2_3 : Sum (page 112577) 64 6 1914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112577x1_3 : Sum (page 112577) 32 38 (-4612) := join (a:=32) (n:=32) (m:=6) (z:=(-6526)) (w:=1914) p112577x1_2 p112577x2_3
private theorem p112577x0_3 : Sum (page 112577) 0 70 3552 := join (a:=0) (n:=32) (m:=38) (z:=8164) (w:=(-4612)) p112577x0_1 p112577x1_3
private theorem r112577 : Mixed 112577 112578 := rect_one (certify (K:=123) (blocks:=70) (s:=(-230)) (t:=3552) (by decide +kernel) s112577x0_1 p112577x0_3 (by decide +kernel))
private theorem g112577 : Mixed 112578 112583 := from_sparse (skip_interval (n:=5) (w:=0x204810ce02) (by decide +kernel))
private theorem s112583x0_1 : Sum (candidate 112583) 1 123 (-251) := checked (by decide +kernel)
private theorem p112583x0_1 : Sum (page 112583) 0 32 8169 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112583x1_2 : Sum (page 112583) 32 32 (-6511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112583x2_3 : Sum (page 112583) 64 6 1915 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112583x1_3 : Sum (page 112583) 32 38 (-4596) := join (a:=32) (n:=32) (m:=6) (z:=(-6511)) (w:=1915) p112583x1_2 p112583x2_3
private theorem p112583x0_3 : Sum (page 112583) 0 70 3573 := join (a:=0) (n:=32) (m:=38) (z:=8169) (w:=(-4596)) p112583x0_1 p112583x1_3
private theorem r112583 : Mixed 112583 112584 := rect_one (certify (K:=123) (blocks:=70) (s:=(-251)) (t:=3573) (by decide +kernel) s112583x0_1 p112583x0_3 (by decide +kernel))
private theorem g112583 : Mixed 112584 112589 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s112589x0_1 : Sum (candidate 112589) 1 123 (-270) := checked (by decide +kernel)
private theorem p112589x0_1 : Sum (page 112589) 0 32 8177 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112589x1_2 : Sum (page 112589) 32 32 (-6500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112589x2_3 : Sum (page 112589) 64 6 1915 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112589x1_3 : Sum (page 112589) 32 38 (-4585) := join (a:=32) (n:=32) (m:=6) (z:=(-6500)) (w:=1915) p112589x1_2 p112589x2_3
private theorem p112589x0_3 : Sum (page 112589) 0 70 3592 := join (a:=0) (n:=32) (m:=38) (z:=8177) (w:=(-4585)) p112589x0_1 p112589x1_3
private theorem r112589 : Mixed 112589 112590 := rect_one (certify (K:=123) (blocks:=70) (s:=(-270)) (t:=3592) (by decide +kernel) s112589x0_1 p112589x0_3 (by decide +kernel))
private theorem g112589 : Mixed 112590 112601 := from_sparse (skip_interval (n:=11) (w:=0x201202368100a02018402202) (by decide +kernel))
private theorem s112601x0_1 : Sum (candidate 112601) 1 123 (-257) := checked (by decide +kernel)
private theorem p112601x0_1 : Sum (page 112601) 0 32 8184 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112601x1_2 : Sum (page 112601) 32 32 (-6518) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112601x2_3 : Sum (page 112601) 64 6 1913 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112601x1_3 : Sum (page 112601) 32 38 (-4605) := join (a:=32) (n:=32) (m:=6) (z:=(-6518)) (w:=1913) p112601x1_2 p112601x2_3
private theorem p112601x0_3 : Sum (page 112601) 0 70 3579 := join (a:=0) (n:=32) (m:=38) (z:=8184) (w:=(-4605)) p112601x0_1 p112601x1_3
private theorem r112601 : Mixed 112601 112602 := rect_one (certify (K:=123) (blocks:=70) (s:=(-257)) (t:=3579) (by decide +kernel) s112601x0_1 p112601x0_3 (by decide +kernel))
private theorem g112601 : Mixed 112602 112603 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s112603x0_1 : Sum (candidate 112603) 1 123 (-257) := checked (by decide +kernel)
private theorem p112603x0_1 : Sum (page 112603) 0 32 8194 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112603x1_2 : Sum (page 112603) 32 32 (-6523) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112603x2_3 : Sum (page 112603) 64 6 1908 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112603x1_3 : Sum (page 112603) 32 38 (-4615) := join (a:=32) (n:=32) (m:=6) (z:=(-6523)) (w:=1908) p112603x1_2 p112603x2_3
private theorem p112603x0_3 : Sum (page 112603) 0 70 3579 := join (a:=0) (n:=32) (m:=38) (z:=8194) (w:=(-4615)) p112603x0_1 p112603x1_3
private theorem r112603 : Mixed 112603 112604 := rect_one (certify (K:=123) (blocks:=70) (s:=(-257)) (t:=3579) (by decide +kernel) s112603x0_1 p112603x0_3 (by decide +kernel))
private theorem g112603 : Mixed 112604 112621 := from_sparse (skip_interval (n:=17) (w:=0x4068083608028082604018080e20058080604) (by decide +kernel))
private theorem s112621x0_1 : Sum (candidate 112621) 1 123 (-263) := checked (by decide +kernel)
private theorem p112621x0_1 : Sum (page 112621) 0 32 8196 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112621x1_2 : Sum (page 112621) 32 32 (-6511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112621x2_3 : Sum (page 112621) 64 6 1900 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112621x1_3 : Sum (page 112621) 32 38 (-4611) := join (a:=32) (n:=32) (m:=6) (z:=(-6511)) (w:=1900) p112621x1_2 p112621x2_3
private theorem p112621x0_3 : Sum (page 112621) 0 70 3585 := join (a:=0) (n:=32) (m:=38) (z:=8196) (w:=(-4611)) p112621x0_1 p112621x1_3
private theorem r112621 : Mixed 112621 112622 := rect_one (certify (K:=123) (blocks:=70) (s:=(-263)) (t:=3585) (by decide +kernel) s112621x0_1 p112621x0_3 (by decide +kernel))
private theorem g112621 : Mixed 112622 112643 := from_sparse (skip_interval (n:=21) (w:=0x2018dc9202038101202518202e020181086023e8400602) (by decide +kernel))
private theorem s112643x0_1 : Sum (candidate 112643) 1 123 (-195) := checked (by decide +kernel)
private theorem p112643x0_1 : Sum (page 112643) 0 32 8130 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112643x1_2 : Sum (page 112643) 32 32 (-6518) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112643x2_3 : Sum (page 112643) 64 6 1905 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112643x1_3 : Sum (page 112643) 32 38 (-4613) := join (a:=32) (n:=32) (m:=6) (z:=(-6518)) (w:=1905) p112643x1_2 p112643x2_3
private theorem p112643x0_3 : Sum (page 112643) 0 70 3517 := join (a:=0) (n:=32) (m:=38) (z:=8130) (w:=(-4613)) p112643x0_1 p112643x1_3
private theorem r112643 : Mixed 112643 112644 := rect_one (certify (K:=123) (blocks:=70) (s:=(-195)) (t:=3517) (by decide +kernel) s112643x0_1 p112643x0_3 (by decide +kernel))
private theorem g112643 : Mixed 112644 112657 := from_sparse (skip_interval (n:=13) (w:=0x1002808120418808fe08018080a04) (by decide +kernel))
private theorem s112657x0_1 : Sum (candidate 112657) 1 123 (-172) := checked (by decide +kernel)
private theorem p112657x0_1 : Sum (page 112657) 0 32 8133 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112657x1_2 : Sum (page 112657) 32 32 (-6540) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112657x2_3 : Sum (page 112657) 64 6 1901 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112657x1_3 : Sum (page 112657) 32 38 (-4639) := join (a:=32) (n:=32) (m:=6) (z:=(-6540)) (w:=1901) p112657x1_2 p112657x2_3
private theorem p112657x0_3 : Sum (page 112657) 0 70 3494 := join (a:=0) (n:=32) (m:=38) (z:=8133) (w:=(-4639)) p112657x0_1 p112657x1_3
private theorem r112657 : Mixed 112657 112658 := rect_one (certify (K:=123) (blocks:=70) (s:=(-172)) (t:=3494) (by decide +kernel) s112657x0_1 p112657x0_3 (by decide +kernel))
private theorem g112657 : Mixed 112658 112663 := from_sparse (skip_interval (n:=5) (w:=0x2388100602) (by decide +kernel))
private theorem s112663x0_1 : Sum (candidate 112663) 1 123 (-162) := checked (by decide +kernel)
private theorem p112663x0_1 : Sum (page 112663) 0 32 8130 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112663x1_2 : Sum (page 112663) 32 32 (-6542) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112663x2_3 : Sum (page 112663) 64 6 1896 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112663x1_3 : Sum (page 112663) 32 38 (-4646) := join (a:=32) (n:=32) (m:=6) (z:=(-6542)) (w:=1896) p112663x1_2 p112663x2_3
private theorem p112663x0_3 : Sum (page 112663) 0 70 3484 := join (a:=0) (n:=32) (m:=38) (z:=8130) (w:=(-4646)) p112663x0_1 p112663x1_3
private theorem r112663 : Mixed 112663 112664 := rect_one (certify (K:=123) (blocks:=70) (s:=(-162)) (t:=3484) (by decide +kernel) s112663x0_1 p112663x0_3 (by decide +kernel))
private theorem g112663 : Mixed 112664 112687 := from_sparse (skip_interval (n:=23) (w:=0x80a040180a32080380806040c80816202880a66041e8080608) (by decide +kernel))
private theorem s112687x0_1 : Sum (candidate 112687) 1 123 (-159) := checked (by decide +kernel)
private theorem p112687x0_1 : Sum (page 112687) 0 32 8168 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112687x1_2 : Sum (page 112687) 32 32 (-6581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112687x2_3 : Sum (page 112687) 64 6 1894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112687x1_3 : Sum (page 112687) 32 38 (-4687) := join (a:=32) (n:=32) (m:=6) (z:=(-6581)) (w:=1894) p112687x1_2 p112687x2_3
private theorem p112687x0_3 : Sum (page 112687) 0 70 3481 := join (a:=0) (n:=32) (m:=38) (z:=8168) (w:=(-4687)) p112687x0_1 p112687x1_3
private theorem r112687 : Mixed 112687 112688 := rect_one (certify (K:=123) (blocks:=70) (s:=(-159)) (t:=3481) (by decide +kernel) s112687x0_1 p112687x0_3 (by decide +kernel))
private theorem g112687 : Mixed 112688 112691 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s112691x0_1 : Sum (candidate 112691) 1 123 (-171) := checked (by decide +kernel)
private theorem p112691x0_1 : Sum (page 112691) 0 32 8179 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112691x1_2 : Sum (page 112691) 32 32 (-6580) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112691x2_3 : Sum (page 112691) 64 6 1894 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112691x1_3 : Sum (page 112691) 32 38 (-4686) := join (a:=32) (n:=32) (m:=6) (z:=(-6580)) (w:=1894) p112691x1_2 p112691x2_3
private theorem p112691x0_3 : Sum (page 112691) 0 70 3493 := join (a:=0) (n:=32) (m:=38) (z:=8179) (w:=(-4686)) p112691x0_1 p112691x1_3
private theorem r112691 : Mixed 112691 112692 := rect_one (certify (K:=123) (blocks:=70) (s:=(-171)) (t:=3493) (by decide +kernel) s112691x0_1 p112691x0_3 (by decide +kernel))
private theorem g112691 : Mixed 112692 112741 := from_sparse (skip_interval (n:=49) (w:=0x4058080620028089e04018091608088083604548080e10018081604028080608868085204048080a401580806047d8081a08018080e04) (by decide +kernel))
private theorem s112741x0_1 : Sum (candidate 112741) 1 123 (-120) := checked (by decide +kernel)
private theorem p112741x0_1 : Sum (page 112741) 0 32 8174 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112741x1_2 : Sum (page 112741) 32 32 (-6636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112741x2_3 : Sum (page 112741) 64 6 1904 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112741x1_3 : Sum (page 112741) 32 38 (-4732) := join (a:=32) (n:=32) (m:=6) (z:=(-6636)) (w:=1904) p112741x1_2 p112741x2_3
private theorem p112741x0_3 : Sum (page 112741) 0 70 3442 := join (a:=0) (n:=32) (m:=38) (z:=8174) (w:=(-4732)) p112741x0_1 p112741x1_3
private theorem r112741 : Mixed 112741 112742 := rect_one (certify (K:=123) (blocks:=70) (s:=(-120)) (t:=3442) (by decide +kernel) s112741x0_1 p112741x0_3 (by decide +kernel))
private theorem g112741 : Mixed 112742 112757 := from_sparse (skip_interval (n:=15) (w:=0x100602178411202018103e02028201202) (by decide +kernel))
private theorem s112757x0_1 : Sum (candidate 112757) 1 123 (-101) := checked (by decide +kernel)
private theorem p112757x0_1 : Sum (page 112757) 0 32 8147 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112757x1_2 : Sum (page 112757) 32 32 (-6633) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112757x2_3 : Sum (page 112757) 64 6 1909 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112757x1_3 : Sum (page 112757) 32 38 (-4724) := join (a:=32) (n:=32) (m:=6) (z:=(-6633)) (w:=1909) p112757x1_2 p112757x2_3
private theorem p112757x0_3 : Sum (page 112757) 0 70 3423 := join (a:=0) (n:=32) (m:=38) (z:=8147) (w:=(-4724)) p112757x0_1 p112757x1_3
private theorem r112757 : Mixed 112757 112758 := rect_one (certify (K:=123) (blocks:=70) (s:=(-101)) (t:=3423) (by decide +kernel) s112757x0_1 p112757x0_3 (by decide +kernel))
private theorem g112757 : Mixed 112758 112759 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s112759x0_1 : Sum (candidate 112759) 1 123 (-107) := checked (by decide +kernel)
private theorem p112759x0_1 : Sum (page 112759) 0 32 8152 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112759x1_2 : Sum (page 112759) 32 32 (-6635) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112759x2_3 : Sum (page 112759) 64 6 1912 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112759x1_3 : Sum (page 112759) 32 38 (-4723) := join (a:=32) (n:=32) (m:=6) (z:=(-6635)) (w:=1912) p112759x1_2 p112759x2_3
private theorem p112759x0_3 : Sum (page 112759) 0 70 3429 := join (a:=0) (n:=32) (m:=38) (z:=8152) (w:=(-4723)) p112759x0_1 p112759x1_3
private theorem r112759 : Mixed 112759 112760 := rect_one (certify (K:=123) (blocks:=70) (s:=(-107)) (t:=3429) (by decide +kernel) s112759x0_1 p112759x0_3 (by decide +kernel))
private theorem g112759 : Mixed 112760 112771 := from_sparse (skip_interval (n:=11) (w:=0x82e80018080a04038081208) (by decide +kernel))
private theorem s112771x0_1 : Sum (candidate 112771) 1 123 (-104) := checked (by decide +kernel)
private theorem p112771x0_1 : Sum (page 112771) 0 32 8169 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112771x1_2 : Sum (page 112771) 32 32 (-6667) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112771x2_3 : Sum (page 112771) 64 6 1924 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112771x1_3 : Sum (page 112771) 32 38 (-4743) := join (a:=32) (n:=32) (m:=6) (z:=(-6667)) (w:=1924) p112771x1_2 p112771x2_3
private theorem p112771x0_3 : Sum (page 112771) 0 70 3426 := join (a:=0) (n:=32) (m:=38) (z:=8169) (w:=(-4743)) p112771x0_1 p112771x1_3
private theorem r112771 : Mixed 112771 112772 := rect_one (certify (K:=123) (blocks:=70) (s:=(-104)) (t:=3426) (by decide +kernel) s112771x0_1 p112771x0_3 (by decide +kernel))
private theorem g112771 : Mixed 112772 112787 := from_sparse (skip_interval (n:=15) (w:=0x80610058083a040d8080e080c8080604) (by decide +kernel))
private theorem s112787x0_1 : Sum (candidate 112787) 1 123 (-100) := checked (by decide +kernel)
private theorem p112787x0_1 : Sum (page 112787) 0 32 8161 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112787x1_2 : Sum (page 112787) 32 32 (-6652) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112787x2_3 : Sum (page 112787) 64 6 1913 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112787x1_3 : Sum (page 112787) 32 38 (-4739) := join (a:=32) (n:=32) (m:=6) (z:=(-6652)) (w:=1913) p112787x1_2 p112787x2_3
private theorem p112787x0_3 : Sum (page 112787) 0 70 3422 := join (a:=0) (n:=32) (m:=38) (z:=8161) (w:=(-4739)) p112787x0_1 p112787x1_3
private theorem r112787 : Mixed 112787 112788 := rect_one (certify (K:=123) (blocks:=70) (s:=(-100)) (t:=3422) (by decide +kernel) s112787x0_1 p112787x0_3 (by decide +kernel))
private theorem g112787 : Mixed 112788 112799 := from_sparse (skip_interval (n:=11) (w:=0x81204028092a08018087a04) (by decide +kernel))
private theorem s112799x0_1 : Sum (candidate 112799) 1 123 (-92) := checked (by decide +kernel)
private theorem p112799x0_1 : Sum (page 112799) 0 32 8133 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112799x1_2 : Sum (page 112799) 32 32 (-6630) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112799x2_3 : Sum (page 112799) 64 6 1911 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112799x1_3 : Sum (page 112799) 32 38 (-4719) := join (a:=32) (n:=32) (m:=6) (z:=(-6630)) (w:=1911) p112799x1_2 p112799x2_3
private theorem p112799x0_3 : Sum (page 112799) 0 70 3414 := join (a:=0) (n:=32) (m:=38) (z:=8133) (w:=(-4719)) p112799x0_1 p112799x1_3
private theorem r112799 : Mixed 112799 112800 := rect_one (certify (K:=123) (blocks:=70) (s:=(-92)) (t:=3414) (by decide +kernel) s112799x0_1 p112799x0_3 (by decide +kernel))
private theorem g112799 : Mixed 112800 112807 := from_sparse (skip_interval (n:=7) (w:=0x80a04018081a20) (by decide +kernel))
private theorem s112807x0_1 : Sum (candidate 112807) 1 123 (-93) := checked (by decide +kernel)
private theorem p112807x0_1 : Sum (page 112807) 0 32 8117 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112807x1_2 : Sum (page 112807) 32 32 (-6619) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112807x2_3 : Sum (page 112807) 64 6 1917 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112807x1_3 : Sum (page 112807) 32 38 (-4702) := join (a:=32) (n:=32) (m:=6) (z:=(-6619)) (w:=1917) p112807x1_2 p112807x2_3
private theorem p112807x0_3 : Sum (page 112807) 0 70 3415 := join (a:=0) (n:=32) (m:=38) (z:=8117) (w:=(-4702)) p112807x0_1 p112807x1_3
private theorem r112807 : Mixed 112807 112808 := rect_one (certify (K:=123) (blocks:=70) (s:=(-93)) (t:=3415) (by decide +kernel) s112807x0_1 p112807x0_3 (by decide +kernel))
private theorem g112807 : Mixed 112808 112831 := from_sparse (skip_interval (n:=23) (w:=0x8220401808320880808060403808ca10048084a04308080608) (by decide +kernel))
private theorem s112831x0_1 : Sum (candidate 112831) 1 123 (-146) := checked (by decide +kernel)
private theorem p112831x0_1 : Sum (page 112831) 0 32 8170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112831x1_2 : Sum (page 112831) 32 32 (-6612) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112831x2_3 : Sum (page 112831) 64 6 1910 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112831x1_3 : Sum (page 112831) 32 38 (-4702) := join (a:=32) (n:=32) (m:=6) (z:=(-6612)) (w:=1910) p112831x1_2 p112831x2_3
private theorem p112831x0_3 : Sum (page 112831) 0 70 3468 := join (a:=0) (n:=32) (m:=38) (z:=8170) (w:=(-4702)) p112831x0_1 p112831x1_3
private theorem r112831 : Mixed 112831 112832 := rect_one (certify (K:=123) (blocks:=70) (s:=(-146)) (t:=3468) (by decide +kernel) s112831x0_1 p112831x0_3 (by decide +kernel))
private theorem g112831 : Mixed 112832 112843 := from_sparse (skip_interval (n:=11) (w:=0x82608018086a0402808a240) (by decide +kernel))
private theorem s112843x0_1 : Sum (candidate 112843) 1 123 (-134) := checked (by decide +kernel)
private theorem p112843x0_1 : Sum (page 112843) 0 32 8153 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112843x1_2 : Sum (page 112843) 32 32 (-6609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112843x2_3 : Sum (page 112843) 64 6 1912 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112843x1_3 : Sum (page 112843) 32 38 (-4697) := join (a:=32) (n:=32) (m:=6) (z:=(-6609)) (w:=1912) p112843x1_2 p112843x2_3
private theorem p112843x0_3 : Sum (page 112843) 0 70 3456 := join (a:=0) (n:=32) (m:=38) (z:=8153) (w:=(-4697)) p112843x0_1 p112843x1_3
private theorem r112843 : Mixed 112843 112844 := rect_one (certify (K:=123) (blocks:=70) (s:=(-134)) (t:=3456) (by decide +kernel) s112843x0_1 p112843x0_3 (by decide +kernel))
private theorem g112843 : Mixed 112844 112859 := from_sparse (skip_interval (n:=15) (w:=0x80608028081a04048081610178080604) (by decide +kernel))
private theorem s112859x0_1 : Sum (candidate 112859) 1 123 (-101) := checked (by decide +kernel)
private theorem p112859x0_1 : Sum (page 112859) 0 32 8153 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112859x1_2 : Sum (page 112859) 32 32 (-6629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112859x2_3 : Sum (page 112859) 64 6 1899 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p112859x1_3 : Sum (page 112859) 32 38 (-4730) := join (a:=32) (n:=32) (m:=6) (z:=(-6629)) (w:=1899) p112859x1_2 p112859x2_3
private theorem p112859x0_3 : Sum (page 112859) 0 70 3423 := join (a:=0) (n:=32) (m:=38) (z:=8153) (w:=(-4730)) p112859x0_1 p112859x1_3
private theorem r112859 : Mixed 112859 112860 := rect_one (certify (K:=123) (blocks:=70) (s:=(-101)) (t:=3423) (by decide +kernel) s112859x0_1 p112859x0_3 (by decide +kernel))
private theorem g112859 : Mixed 112860 112877 := from_sparse (skip_interval (n:=17) (w:=0x40180852080580812041d8080a20018080e04) (by decide +kernel))
private theorem h0_1 : Mixed 112247 112248 := r112247
private theorem h1_2 : Mixed 112248 112249 := g112247
private theorem h2_3 : Mixed 112249 112250 := r112249
private theorem h1_3 : Mixed 112248 112250 := mixed_join (b:=112249) h1_2 h2_3
private theorem h0_3 : Mixed 112247 112250 := mixed_join (b:=112248) h0_1 h1_3
private theorem h3_4 : Mixed 112250 112253 := g112249
private theorem h4_5 : Mixed 112253 112254 := r112253
private theorem h5_6 : Mixed 112254 112261 := g112253
private theorem h4_6 : Mixed 112253 112261 := mixed_join (b:=112254) h4_5 h5_6
private theorem h3_6 : Mixed 112250 112261 := mixed_join (b:=112253) h3_4 h4_6
private theorem h0_6 : Mixed 112247 112261 := mixed_join (b:=112250) h0_3 h3_6
private theorem h6_7 : Mixed 112261 112262 := r112261
private theorem h7_8 : Mixed 112262 112279 := g112261
private theorem h8_9 : Mixed 112279 112280 := r112279
private theorem h7_9 : Mixed 112262 112280 := mixed_join (b:=112279) h7_8 h8_9
private theorem h6_9 : Mixed 112261 112280 := mixed_join (b:=112262) h6_7 h7_9
private theorem h9_10 : Mixed 112280 112289 := g112279
private theorem h10_11 : Mixed 112289 112290 := r112289
private theorem h11_12 : Mixed 112290 112291 := g112289
private theorem h10_12 : Mixed 112289 112291 := mixed_join (b:=112290) h10_11 h11_12
private theorem h9_12 : Mixed 112280 112291 := mixed_join (b:=112289) h9_10 h10_12
private theorem h6_12 : Mixed 112261 112291 := mixed_join (b:=112280) h6_9 h9_12
private theorem h0_12 : Mixed 112247 112291 := mixed_join (b:=112261) h0_6 h6_12
private theorem h12_13 : Mixed 112291 112292 := r112291
private theorem h13_14 : Mixed 112292 112297 := g112291
private theorem h14_15 : Mixed 112297 112298 := r112297
private theorem h13_15 : Mixed 112292 112298 := mixed_join (b:=112297) h13_14 h14_15
private theorem h12_15 : Mixed 112291 112298 := mixed_join (b:=112292) h12_13 h13_15
private theorem h15_16 : Mixed 112298 112303 := g112297
private theorem h16_17 : Mixed 112303 112304 := r112303
private theorem h17_18 : Mixed 112304 112327 := g112303
private theorem h16_18 : Mixed 112303 112327 := mixed_join (b:=112304) h16_17 h17_18
private theorem h15_18 : Mixed 112298 112327 := mixed_join (b:=112303) h15_16 h16_18
private theorem h12_18 : Mixed 112291 112327 := mixed_join (b:=112298) h12_15 h15_18
private theorem h18_19 : Mixed 112327 112328 := r112327
private theorem h19_20 : Mixed 112328 112331 := g112327
private theorem h20_21 : Mixed 112331 112332 := r112331
private theorem h19_21 : Mixed 112328 112332 := mixed_join (b:=112331) h19_20 h20_21
private theorem h18_21 : Mixed 112327 112332 := mixed_join (b:=112328) h18_19 h19_21
private theorem h21_22 : Mixed 112332 112337 := g112331
private theorem h22_23 : Mixed 112337 112338 := r112337
private theorem h23_24 : Mixed 112338 112339 := g112337
private theorem h22_24 : Mixed 112337 112339 := mixed_join (b:=112338) h22_23 h23_24
private theorem h21_24 : Mixed 112332 112339 := mixed_join (b:=112337) h21_22 h22_24
private theorem h18_24 : Mixed 112327 112339 := mixed_join (b:=112332) h18_21 h21_24
private theorem h12_24 : Mixed 112291 112339 := mixed_join (b:=112327) h12_18 h18_24
private theorem h0_24 : Mixed 112247 112339 := mixed_join (b:=112291) h0_12 h12_24
private theorem h24_25 : Mixed 112339 112340 := r112339
private theorem h25_26 : Mixed 112340 112349 := g112339
private theorem h26_27 : Mixed 112349 112350 := r112349
private theorem h25_27 : Mixed 112340 112350 := mixed_join (b:=112349) h25_26 h26_27
private theorem h24_27 : Mixed 112339 112350 := mixed_join (b:=112340) h24_25 h25_27
private theorem h27_28 : Mixed 112350 112361 := g112349
private theorem h28_29 : Mixed 112361 112362 := r112361
private theorem h29_30 : Mixed 112362 112363 := g112361
private theorem h28_30 : Mixed 112361 112363 := mixed_join (b:=112362) h28_29 h29_30
private theorem h27_30 : Mixed 112350 112363 := mixed_join (b:=112361) h27_28 h28_30
private theorem h24_30 : Mixed 112339 112363 := mixed_join (b:=112350) h24_27 h27_30
private theorem h30_31 : Mixed 112363 112364 := r112363
private theorem h31_32 : Mixed 112364 112397 := g112363
private theorem h32_33 : Mixed 112397 112398 := r112397
private theorem h31_33 : Mixed 112364 112398 := mixed_join (b:=112397) h31_32 h32_33
private theorem h30_33 : Mixed 112363 112398 := mixed_join (b:=112364) h30_31 h31_33
private theorem h33_34 : Mixed 112398 112403 := g112397
private theorem h34_35 : Mixed 112403 112404 := r112403
private theorem h35_36 : Mixed 112404 112429 := g112403
private theorem h34_36 : Mixed 112403 112429 := mixed_join (b:=112404) h34_35 h35_36
private theorem h33_36 : Mixed 112398 112429 := mixed_join (b:=112403) h33_34 h34_36
private theorem h30_36 : Mixed 112363 112429 := mixed_join (b:=112398) h30_33 h33_36
private theorem h24_36 : Mixed 112339 112429 := mixed_join (b:=112363) h24_30 h30_36
private theorem h36_37 : Mixed 112429 112430 := r112429
private theorem h37_38 : Mixed 112430 112459 := g112429
private theorem h38_39 : Mixed 112459 112460 := r112459
private theorem h37_39 : Mixed 112430 112460 := mixed_join (b:=112459) h37_38 h38_39
private theorem h36_39 : Mixed 112429 112460 := mixed_join (b:=112430) h36_37 h37_39
private theorem h39_40 : Mixed 112460 112481 := g112459
private theorem h40_41 : Mixed 112481 112482 := r112481
private theorem h41_42 : Mixed 112482 112501 := g112481
private theorem h40_42 : Mixed 112481 112501 := mixed_join (b:=112482) h40_41 h41_42
private theorem h39_42 : Mixed 112460 112501 := mixed_join (b:=112481) h39_40 h40_42
private theorem h36_42 : Mixed 112429 112501 := mixed_join (b:=112460) h36_39 h39_42
private theorem h42_43 : Mixed 112501 112502 := r112501
private theorem h43_44 : Mixed 112502 112507 := g112501
private theorem h44_45 : Mixed 112507 112508 := r112507
private theorem h43_45 : Mixed 112502 112508 := mixed_join (b:=112507) h43_44 h44_45
private theorem h42_45 : Mixed 112501 112508 := mixed_join (b:=112502) h42_43 h43_45
private theorem h45_46 : Mixed 112508 112543 := g112507
private theorem h46_47 : Mixed 112543 112544 := r112543
private theorem h47_48 : Mixed 112544 112559 := g112543
private theorem h46_48 : Mixed 112543 112559 := mixed_join (b:=112544) h46_47 h47_48
private theorem h45_48 : Mixed 112508 112559 := mixed_join (b:=112543) h45_46 h46_48
private theorem h42_48 : Mixed 112501 112559 := mixed_join (b:=112508) h42_45 h45_48
private theorem h36_48 : Mixed 112429 112559 := mixed_join (b:=112501) h36_42 h42_48
private theorem h24_48 : Mixed 112339 112559 := mixed_join (b:=112429) h24_36 h36_48
private theorem h0_48 : Mixed 112247 112559 := mixed_join (b:=112339) h0_24 h24_48
private theorem h48_49 : Mixed 112559 112560 := r112559
private theorem h49_50 : Mixed 112560 112571 := g112559
private theorem h50_51 : Mixed 112571 112572 := r112571
private theorem h49_51 : Mixed 112560 112572 := mixed_join (b:=112571) h49_50 h50_51
private theorem h48_51 : Mixed 112559 112572 := mixed_join (b:=112560) h48_49 h49_51
private theorem h51_52 : Mixed 112572 112573 := g112571
private theorem h52_53 : Mixed 112573 112574 := r112573
private theorem h53_54 : Mixed 112574 112577 := g112573
private theorem h52_54 : Mixed 112573 112577 := mixed_join (b:=112574) h52_53 h53_54
private theorem h51_54 : Mixed 112572 112577 := mixed_join (b:=112573) h51_52 h52_54
private theorem h48_54 : Mixed 112559 112577 := mixed_join (b:=112572) h48_51 h51_54
private theorem h54_55 : Mixed 112577 112578 := r112577
private theorem h55_56 : Mixed 112578 112583 := g112577
private theorem h56_57 : Mixed 112583 112584 := r112583
private theorem h55_57 : Mixed 112578 112584 := mixed_join (b:=112583) h55_56 h56_57
private theorem h54_57 : Mixed 112577 112584 := mixed_join (b:=112578) h54_55 h55_57
private theorem h57_58 : Mixed 112584 112589 := g112583
private theorem h58_59 : Mixed 112589 112590 := r112589
private theorem h59_60 : Mixed 112590 112601 := g112589
private theorem h58_60 : Mixed 112589 112601 := mixed_join (b:=112590) h58_59 h59_60
private theorem h57_60 : Mixed 112584 112601 := mixed_join (b:=112589) h57_58 h58_60
private theorem h54_60 : Mixed 112577 112601 := mixed_join (b:=112584) h54_57 h57_60
private theorem h48_60 : Mixed 112559 112601 := mixed_join (b:=112577) h48_54 h54_60
private theorem h60_61 : Mixed 112601 112602 := r112601
private theorem h61_62 : Mixed 112602 112603 := g112601
private theorem h62_63 : Mixed 112603 112604 := r112603
private theorem h61_63 : Mixed 112602 112604 := mixed_join (b:=112603) h61_62 h62_63
private theorem h60_63 : Mixed 112601 112604 := mixed_join (b:=112602) h60_61 h61_63
private theorem h63_64 : Mixed 112604 112621 := g112603
private theorem h64_65 : Mixed 112621 112622 := r112621
private theorem h65_66 : Mixed 112622 112643 := g112621
private theorem h64_66 : Mixed 112621 112643 := mixed_join (b:=112622) h64_65 h65_66
private theorem h63_66 : Mixed 112604 112643 := mixed_join (b:=112621) h63_64 h64_66
private theorem h60_66 : Mixed 112601 112643 := mixed_join (b:=112604) h60_63 h63_66
private theorem h66_67 : Mixed 112643 112644 := r112643
private theorem h67_68 : Mixed 112644 112657 := g112643
private theorem h68_69 : Mixed 112657 112658 := r112657
private theorem h67_69 : Mixed 112644 112658 := mixed_join (b:=112657) h67_68 h68_69
private theorem h66_69 : Mixed 112643 112658 := mixed_join (b:=112644) h66_67 h67_69
private theorem h69_70 : Mixed 112658 112663 := g112657
private theorem h70_71 : Mixed 112663 112664 := r112663
private theorem h71_72 : Mixed 112664 112687 := g112663
private theorem h70_72 : Mixed 112663 112687 := mixed_join (b:=112664) h70_71 h71_72
private theorem h69_72 : Mixed 112658 112687 := mixed_join (b:=112663) h69_70 h70_72
private theorem h66_72 : Mixed 112643 112687 := mixed_join (b:=112658) h66_69 h69_72
private theorem h60_72 : Mixed 112601 112687 := mixed_join (b:=112643) h60_66 h66_72
private theorem h48_72 : Mixed 112559 112687 := mixed_join (b:=112601) h48_60 h60_72
private theorem h72_73 : Mixed 112687 112688 := r112687
private theorem h73_74 : Mixed 112688 112691 := g112687
private theorem h74_75 : Mixed 112691 112692 := r112691
private theorem h73_75 : Mixed 112688 112692 := mixed_join (b:=112691) h73_74 h74_75
private theorem h72_75 : Mixed 112687 112692 := mixed_join (b:=112688) h72_73 h73_75
private theorem h75_76 : Mixed 112692 112741 := g112691
private theorem h76_77 : Mixed 112741 112742 := r112741
private theorem h77_78 : Mixed 112742 112757 := g112741
private theorem h76_78 : Mixed 112741 112757 := mixed_join (b:=112742) h76_77 h77_78
private theorem h75_78 : Mixed 112692 112757 := mixed_join (b:=112741) h75_76 h76_78
private theorem h72_78 : Mixed 112687 112757 := mixed_join (b:=112692) h72_75 h75_78
private theorem h78_79 : Mixed 112757 112758 := r112757
private theorem h79_80 : Mixed 112758 112759 := g112757
private theorem h80_81 : Mixed 112759 112760 := r112759
private theorem h79_81 : Mixed 112758 112760 := mixed_join (b:=112759) h79_80 h80_81
private theorem h78_81 : Mixed 112757 112760 := mixed_join (b:=112758) h78_79 h79_81
private theorem h81_82 : Mixed 112760 112771 := g112759
private theorem h82_83 : Mixed 112771 112772 := r112771
private theorem h83_84 : Mixed 112772 112787 := g112771
private theorem h82_84 : Mixed 112771 112787 := mixed_join (b:=112772) h82_83 h83_84
private theorem h81_84 : Mixed 112760 112787 := mixed_join (b:=112771) h81_82 h82_84
private theorem h78_84 : Mixed 112757 112787 := mixed_join (b:=112760) h78_81 h81_84
private theorem h72_84 : Mixed 112687 112787 := mixed_join (b:=112757) h72_78 h78_84
private theorem h84_85 : Mixed 112787 112788 := r112787
private theorem h85_86 : Mixed 112788 112799 := g112787
private theorem h86_87 : Mixed 112799 112800 := r112799
private theorem h85_87 : Mixed 112788 112800 := mixed_join (b:=112799) h85_86 h86_87
private theorem h84_87 : Mixed 112787 112800 := mixed_join (b:=112788) h84_85 h85_87
private theorem h87_88 : Mixed 112800 112807 := g112799
private theorem h88_89 : Mixed 112807 112808 := r112807
private theorem h89_90 : Mixed 112808 112831 := g112807
private theorem h88_90 : Mixed 112807 112831 := mixed_join (b:=112808) h88_89 h89_90
private theorem h87_90 : Mixed 112800 112831 := mixed_join (b:=112807) h87_88 h88_90
private theorem h84_90 : Mixed 112787 112831 := mixed_join (b:=112800) h84_87 h87_90
private theorem h90_91 : Mixed 112831 112832 := r112831
private theorem h91_92 : Mixed 112832 112843 := g112831
private theorem h92_93 : Mixed 112843 112844 := r112843
private theorem h91_93 : Mixed 112832 112844 := mixed_join (b:=112843) h91_92 h92_93
private theorem h90_93 : Mixed 112831 112844 := mixed_join (b:=112832) h90_91 h91_93
private theorem h93_94 : Mixed 112844 112859 := g112843
private theorem h94_95 : Mixed 112859 112860 := r112859
private theorem h95_96 : Mixed 112860 112877 := g112859
private theorem h94_96 : Mixed 112859 112877 := mixed_join (b:=112860) h94_95 h95_96
private theorem h93_96 : Mixed 112844 112877 := mixed_join (b:=112859) h93_94 h94_96
private theorem h90_96 : Mixed 112831 112877 := mixed_join (b:=112844) h90_93 h93_96
private theorem h84_96 : Mixed 112787 112877 := mixed_join (b:=112831) h84_90 h90_96
private theorem h72_96 : Mixed 112687 112877 := mixed_join (b:=112787) h72_84 h84_96
private theorem h48_96 : Mixed 112559 112877 := mixed_join (b:=112687) h48_72 h72_96
private theorem h0_96 : Mixed 112247 112877 := mixed_join (b:=112559) h0_48 h48_96
public theorem rows : Mixed 112247 112877 := h0_96
end ButheNumeric.Rect.RectGroup224
