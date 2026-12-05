module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup126
private theorem s58963x0_1 : Sum (candidate 58963) 1 170 15 := checked (by decide +kernel)
private theorem p58963x0_1 : Sum (page 58963) 0 32 15665 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58963x1_2 : Sum (page 58963) 32 32 (-12570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58963x0_2 : Sum (page 58963) 0 64 3095 := join (a:=0) (n:=32) (m:=32) (z:=15665) (w:=(-12570)) p58963x0_1 p58963x1_2
private theorem p58963x2_3 : Sum (page 58963) 64 32 (-16050) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58963x3_4 : Sum (page 58963) 96 1 1551 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58963x2_4 : Sum (page 58963) 64 33 (-14499) := join (a:=64) (n:=32) (m:=1) (z:=(-16050)) (w:=1551) p58963x2_3 p58963x3_4
private theorem p58963x0_4 : Sum (page 58963) 0 97 (-11404) := join (a:=0) (n:=64) (m:=33) (z:=3095) (w:=(-14499)) p58963x0_2 p58963x2_4
private theorem r58963 : Mixed 58963 58964 := rect_one (certify (K:=170) (blocks:=97) (s:=15) (t:=(-11404)) (by decide +kernel) s58963x0_1 p58963x0_4 (by decide +kernel))
private theorem g58963 : Mixed 58964 58967 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s58967x0_1 : Sum (candidate 58967) 1 170 51 := checked (by decide +kernel)
private theorem p58967x0_1 : Sum (page 58967) 0 32 15662 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58967x1_2 : Sum (page 58967) 32 32 (-12593) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58967x0_2 : Sum (page 58967) 0 64 3069 := join (a:=0) (n:=32) (m:=32) (z:=15662) (w:=(-12593)) p58967x0_1 p58967x1_2
private theorem p58967x2_3 : Sum (page 58967) 64 32 (-16065) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58967x3_4 : Sum (page 58967) 96 1 1556 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58967x2_4 : Sum (page 58967) 64 33 (-14509) := join (a:=64) (n:=32) (m:=1) (z:=(-16065)) (w:=1556) p58967x2_3 p58967x3_4
private theorem p58967x0_4 : Sum (page 58967) 0 97 (-11440) := join (a:=0) (n:=64) (m:=33) (z:=3069) (w:=(-14509)) p58967x0_2 p58967x2_4
private theorem r58967 : Mixed 58967 58968 := rect_one (certify (K:=170) (blocks:=97) (s:=51) (t:=(-11440)) (by decide +kernel) s58967x0_1 p58967x0_4 (by decide +kernel))
private theorem g58967 : Mixed 58968 58979 := from_sparse (skip_interval (n:=11) (w:=0x812200c808220401808da08) (by decide +kernel))
private theorem s58979x0_1 : Sum (candidate 58979) 1 170 79 := checked (by decide +kernel)
private theorem p58979x0_1 : Sum (page 58979) 0 32 15566 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58979x1_2 : Sum (page 58979) 32 32 (-12563) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58979x0_2 : Sum (page 58979) 0 64 3003 := join (a:=0) (n:=32) (m:=32) (z:=15566) (w:=(-12563)) p58979x0_1 p58979x1_2
private theorem p58979x2_3 : Sum (page 58979) 64 32 (-16026) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58979x3_4 : Sum (page 58979) 96 1 1555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58979x2_4 : Sum (page 58979) 64 33 (-14471) := join (a:=64) (n:=32) (m:=1) (z:=(-16026)) (w:=1555) p58979x2_3 p58979x3_4
private theorem p58979x0_4 : Sum (page 58979) 0 97 (-11468) := join (a:=0) (n:=64) (m:=33) (z:=3003) (w:=(-14471)) p58979x0_2 p58979x2_4
private theorem r58979 : Mixed 58979 58980 := rect_one (certify (K:=170) (blocks:=97) (s:=79) (t:=(-11468)) (by decide +kernel) s58979x0_1 p58979x0_4 (by decide +kernel))
private theorem g58979 : Mixed 58980 58991 := from_sparse (skip_interval (n:=11) (w:=0x806041e8080a08018095204) (by decide +kernel))
private theorem s58991x0_1 : Sum (candidate 58991) 1 170 128 := checked (by decide +kernel)
private theorem p58991x0_1 : Sum (page 58991) 0 32 15534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58991x1_2 : Sum (page 58991) 32 32 (-12581) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58991x0_2 : Sum (page 58991) 0 64 2953 := join (a:=0) (n:=32) (m:=32) (z:=15534) (w:=(-12581)) p58991x0_1 p58991x1_2
private theorem p58991x2_3 : Sum (page 58991) 64 32 (-16031) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58991x3_4 : Sum (page 58991) 96 1 1561 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58991x2_4 : Sum (page 58991) 64 33 (-14470) := join (a:=64) (n:=32) (m:=1) (z:=(-16031)) (w:=1561) p58991x2_3 p58991x3_4
private theorem p58991x0_4 : Sum (page 58991) 0 97 (-11517) := join (a:=0) (n:=64) (m:=33) (z:=2953) (w:=(-14470)) p58991x0_2 p58991x2_4
private theorem r58991 : Mixed 58991 58992 := rect_one (certify (K:=170) (blocks:=97) (s:=128) (t:=(-11517)) (by decide +kernel) s58991x0_1 p58991x0_4 (by decide +kernel))
private theorem g58991 : Mixed 58992 58997 := from_sparse (skip_interval (n:=5) (w:=0x40d8081610) (by decide +kernel))
private theorem s58997x0_1 : Sum (candidate 58997) 1 170 127 := checked (by decide +kernel)
private theorem p58997x0_1 : Sum (page 58997) 0 32 15542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58997x1_2 : Sum (page 58997) 32 32 (-12585) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58997x0_2 : Sum (page 58997) 0 64 2957 := join (a:=0) (n:=32) (m:=32) (z:=15542) (w:=(-12585)) p58997x0_1 p58997x1_2
private theorem p58997x2_3 : Sum (page 58997) 64 32 (-16034) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58997x3_4 : Sum (page 58997) 96 1 1561 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p58997x2_4 : Sum (page 58997) 64 33 (-14473) := join (a:=64) (n:=32) (m:=1) (z:=(-16034)) (w:=1561) p58997x2_3 p58997x3_4
private theorem p58997x0_4 : Sum (page 58997) 0 97 (-11516) := join (a:=0) (n:=64) (m:=33) (z:=2957) (w:=(-14473)) p58997x0_2 p58997x2_4
private theorem r58997 : Mixed 58997 58998 := rect_one (certify (K:=170) (blocks:=97) (s:=127) (t:=(-11516)) (by decide +kernel) s58997x0_1 p58997x0_4 (by decide +kernel))
private theorem g58997 : Mixed 58998 59009 := from_sparse (skip_interval (n:=11) (w:=0x2000602028100e02018205202) (by decide +kernel))
private theorem s59009x0_1 : Sum (candidate 59009) 1 170 115 := checked (by decide +kernel)
private theorem p59009x0_1 : Sum (page 59009) 0 32 15636 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59009x1_2 : Sum (page 59009) 32 32 (-12614) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59009x0_2 : Sum (page 59009) 0 64 3022 := join (a:=0) (n:=32) (m:=32) (z:=15636) (w:=(-12614)) p59009x0_1 p59009x1_2
private theorem p59009x2_3 : Sum (page 59009) 64 32 (-16093) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59009x3_4 : Sum (page 59009) 96 1 1567 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59009x2_4 : Sum (page 59009) 64 33 (-14526) := join (a:=64) (n:=32) (m:=1) (z:=(-16093)) (w:=1567) p59009x2_3 p59009x3_4
private theorem p59009x0_4 : Sum (page 59009) 0 97 (-11504) := join (a:=0) (n:=64) (m:=33) (z:=3022) (w:=(-14526)) p59009x0_2 p59009x2_4
private theorem r59009 : Mixed 59009 59010 := rect_one (certify (K:=170) (blocks:=97) (s:=115) (t:=(-11504)) (by decide +kernel) s59009x0_1 p59009x0_4 (by decide +kernel))
private theorem g59009 : Mixed 59010 59011 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s59011x0_1 : Sum (candidate 59011) 1 170 137 := checked (by decide +kernel)
private theorem p59011x0_1 : Sum (page 59011) 0 32 15618 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59011x1_2 : Sum (page 59011) 32 32 (-12617) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59011x0_2 : Sum (page 59011) 0 64 3001 := join (a:=0) (n:=32) (m:=32) (z:=15618) (w:=(-12617)) p59011x0_1 p59011x1_2
private theorem p59011x2_3 : Sum (page 59011) 64 32 (-16093) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59011x3_4 : Sum (page 59011) 96 1 1566 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59011x2_4 : Sum (page 59011) 64 33 (-14527) := join (a:=64) (n:=32) (m:=1) (z:=(-16093)) (w:=1566) p59011x2_3 p59011x3_4
private theorem p59011x0_4 : Sum (page 59011) 0 97 (-11526) := join (a:=0) (n:=64) (m:=33) (z:=3001) (w:=(-14527)) p59011x0_2 p59011x2_4
private theorem r59011 : Mixed 59011 59012 := rect_one (certify (K:=170) (blocks:=97) (s:=137) (t:=(-11526)) (by decide +kernel) s59011x0_1 p59011x0_4 (by decide +kernel))
private theorem g59011 : Mixed 59012 59021 := from_sparse (skip_interval (n:=9) (w:=0x4018080e08028081204) (by decide +kernel))
private theorem s59021x0_1 : Sum (candidate 59021) 1 170 115 := checked (by decide +kernel)
private theorem p59021x0_1 : Sum (page 59021) 0 32 15583 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59021x1_2 : Sum (page 59021) 32 32 (-12597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59021x0_2 : Sum (page 59021) 0 64 2986 := join (a:=0) (n:=32) (m:=32) (z:=15583) (w:=(-12597)) p59021x0_1 p59021x1_2
private theorem p59021x2_3 : Sum (page 59021) 64 32 (-16048) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59021x3_4 : Sum (page 59021) 96 1 1558 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59021x2_4 : Sum (page 59021) 64 33 (-14490) := join (a:=64) (n:=32) (m:=1) (z:=(-16048)) (w:=1558) p59021x2_3 p59021x3_4
private theorem p59021x0_4 : Sum (page 59021) 0 97 (-11504) := join (a:=0) (n:=64) (m:=33) (z:=2986) (w:=(-14490)) p59021x0_2 p59021x2_4
private theorem r59021 : Mixed 59021 59022 := rect_one (certify (K:=170) (blocks:=97) (s:=115) (t:=(-11504)) (by decide +kernel) s59021x0_1 p59021x0_4 (by decide +kernel))
private theorem g59021 : Mixed 59022 59023 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s59023x0_1 : Sum (candidate 59023) 1 170 120 := checked (by decide +kernel)
private theorem p59023x0_1 : Sum (page 59023) 0 32 15590 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59023x1_2 : Sum (page 59023) 32 32 (-12606) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59023x0_2 : Sum (page 59023) 0 64 2984 := join (a:=0) (n:=32) (m:=32) (z:=15590) (w:=(-12606)) p59023x0_1 p59023x1_2
private theorem p59023x2_3 : Sum (page 59023) 64 32 (-16051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59023x3_4 : Sum (page 59023) 96 1 1558 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59023x2_4 : Sum (page 59023) 64 33 (-14493) := join (a:=64) (n:=32) (m:=1) (z:=(-16051)) (w:=1558) p59023x2_3 p59023x3_4
private theorem p59023x0_4 : Sum (page 59023) 0 97 (-11509) := join (a:=0) (n:=64) (m:=33) (z:=2984) (w:=(-14493)) p59023x0_2 p59023x2_4
private theorem r59023 : Mixed 59023 59024 := rect_one (certify (K:=170) (blocks:=97) (s:=120) (t:=(-11509)) (by decide +kernel) s59023x0_1 p59023x0_4 (by decide +kernel))
private theorem g59023 : Mixed 59024 59029 := from_sparse (skip_interval (n:=5) (w:=0x4218080610) (by decide +kernel))
private theorem s59029x0_1 : Sum (candidate 59029) 1 170 111 := checked (by decide +kernel)
private theorem p59029x0_1 : Sum (page 59029) 0 32 15613 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59029x1_2 : Sum (page 59029) 32 32 (-12629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59029x0_2 : Sum (page 59029) 0 64 2984 := join (a:=0) (n:=32) (m:=32) (z:=15613) (w:=(-12629)) p59029x0_1 p59029x1_2
private theorem p59029x2_3 : Sum (page 59029) 64 32 (-16037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59029x3_4 : Sum (page 59029) 96 1 1553 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59029x2_4 : Sum (page 59029) 64 33 (-14484) := join (a:=64) (n:=32) (m:=1) (z:=(-16037)) (w:=1553) p59029x2_3 p59029x3_4
private theorem p59029x0_4 : Sum (page 59029) 0 97 (-11500) := join (a:=0) (n:=64) (m:=33) (z:=2984) (w:=(-14484)) p59029x0_2 p59029x2_4
private theorem r59029 : Mixed 59029 59030 := rect_one (certify (K:=170) (blocks:=97) (s:=111) (t:=(-11500)) (by decide +kernel) s59029x0_1 p59029x0_4 (by decide +kernel))
private theorem g59029 : Mixed 59030 59049 := from_sparse (skip_interval (n:=19) (w:=0x211202028100602088805602018100a02068201202) (by decide +kernel))
private theorem s59049x0_1 : Sum (candidate 59049) 1 170 123 := checked (by decide +kernel)
private theorem p59049x0_1 : Sum (page 59049) 0 32 15623 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59049x1_2 : Sum (page 59049) 32 32 (-12638) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59049x0_2 : Sum (page 59049) 0 64 2985 := join (a:=0) (n:=32) (m:=32) (z:=15623) (w:=(-12638)) p59049x0_1 p59049x1_2
private theorem p59049x2_3 : Sum (page 59049) 64 32 (-16051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59049x3_4 : Sum (page 59049) 96 1 1554 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59049x2_4 : Sum (page 59049) 64 33 (-14497) := join (a:=64) (n:=32) (m:=1) (z:=(-16051)) (w:=1554) p59049x2_3 p59049x3_4
private theorem p59049x0_4 : Sum (page 59049) 0 97 (-11512) := join (a:=0) (n:=64) (m:=33) (z:=2985) (w:=(-14497)) p59049x0_2 p59049x2_4
private theorem r59049 : Mixed 59049 59050 := rect_one (certify (K:=170) (blocks:=97) (s:=123) (t:=(-11512)) (by decide +kernel) s59049x0_1 p59049x0_4 (by decide +kernel))
private theorem g59049 : Mixed 59050 59051 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s59051x0_1 : Sum (candidate 59051) 1 170 85 := checked (by decide +kernel)
private theorem p59051x0_1 : Sum (page 59051) 0 32 15629 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59051x1_2 : Sum (page 59051) 32 32 (-12623) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59051x0_2 : Sum (page 59051) 0 64 3006 := join (a:=0) (n:=32) (m:=32) (z:=15629) (w:=(-12623)) p59051x0_1 p59051x1_2
private theorem p59051x2_3 : Sum (page 59051) 64 32 (-16039) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59051x3_4 : Sum (page 59051) 96 1 1559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59051x2_4 : Sum (page 59051) 64 33 (-14480) := join (a:=64) (n:=32) (m:=1) (z:=(-16039)) (w:=1559) p59051x2_3 p59051x3_4
private theorem p59051x0_4 : Sum (page 59051) 0 97 (-11474) := join (a:=0) (n:=64) (m:=33) (z:=3006) (w:=(-14480)) p59051x0_2 p59051x2_4
private theorem r59051 : Mixed 59051 59052 := rect_one (certify (K:=170) (blocks:=97) (s:=85) (t:=(-11474)) (by decide +kernel) s59051x0_1 p59051x0_4 (by decide +kernel))
private theorem g59051 : Mixed 59052 59053 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s59053x0_1 : Sum (candidate 59053) 1 170 80 := checked (by decide +kernel)
private theorem p59053x0_1 : Sum (page 59053) 0 32 15631 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59053x1_2 : Sum (page 59053) 32 32 (-12618) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59053x0_2 : Sum (page 59053) 0 64 3013 := join (a:=0) (n:=32) (m:=32) (z:=15631) (w:=(-12618)) p59053x0_1 p59053x1_2
private theorem p59053x2_3 : Sum (page 59053) 64 32 (-16037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59053x3_4 : Sum (page 59053) 96 1 1555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59053x2_4 : Sum (page 59053) 64 33 (-14482) := join (a:=64) (n:=32) (m:=1) (z:=(-16037)) (w:=1555) p59053x2_3 p59053x3_4
private theorem p59053x0_4 : Sum (page 59053) 0 97 (-11469) := join (a:=0) (n:=64) (m:=33) (z:=3013) (w:=(-14482)) p59053x0_2 p59053x2_4
private theorem r59053 : Mixed 59053 59054 := rect_one (certify (K:=170) (blocks:=97) (s:=80) (t:=(-11469)) (by decide +kernel) s59053x0_1 p59053x0_4 (by decide +kernel))
private theorem g59053 : Mixed 59054 59063 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02248400602) (by decide +kernel))
private theorem s59063x0_1 : Sum (candidate 59063) 1 170 37 := checked (by decide +kernel)
private theorem p59063x0_1 : Sum (page 59063) 0 32 15580 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59063x1_2 : Sum (page 59063) 32 32 (-12550) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59063x0_2 : Sum (page 59063) 0 64 3030 := join (a:=0) (n:=32) (m:=32) (z:=15580) (w:=(-12550)) p59063x0_1 p59063x1_2
private theorem p59063x2_3 : Sum (page 59063) 64 32 (-16015) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59063x3_4 : Sum (page 59063) 96 1 1559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59063x2_4 : Sum (page 59063) 64 33 (-14456) := join (a:=64) (n:=32) (m:=1) (z:=(-16015)) (w:=1559) p59063x2_3 p59063x3_4
private theorem p59063x0_4 : Sum (page 59063) 0 97 (-11426) := join (a:=0) (n:=64) (m:=33) (z:=3030) (w:=(-14456)) p59063x0_2 p59063x2_4
private theorem r59063 : Mixed 59063 59064 := rect_one (certify (K:=170) (blocks:=97) (s:=37) (t:=(-11426)) (by decide +kernel) s59063x0_1 p59063x0_4 (by decide +kernel))
private theorem g59063 : Mixed 59064 59069 := from_sparse (skip_interval (n:=5) (w:=0x4048080a08) (by decide +kernel))
private theorem s59069x0_1 : Sum (candidate 59069) 1 170 60 := checked (by decide +kernel)
private theorem p59069x0_1 : Sum (page 59069) 0 32 15578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59069x1_2 : Sum (page 59069) 32 32 (-12570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59069x0_2 : Sum (page 59069) 0 64 3008 := join (a:=0) (n:=32) (m:=32) (z:=15578) (w:=(-12570)) p59069x0_1 p59069x1_2
private theorem p59069x2_3 : Sum (page 59069) 64 32 (-16012) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59069x3_4 : Sum (page 59069) 96 1 1555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59069x2_4 : Sum (page 59069) 64 33 (-14457) := join (a:=64) (n:=32) (m:=1) (z:=(-16012)) (w:=1555) p59069x2_3 p59069x3_4
private theorem p59069x0_4 : Sum (page 59069) 0 97 (-11449) := join (a:=0) (n:=64) (m:=33) (z:=3008) (w:=(-14457)) p59069x0_2 p59069x2_4
private theorem r59069 : Mixed 59069 59070 := rect_one (certify (K:=170) (blocks:=97) (s:=60) (t:=(-11449)) (by decide +kernel) s59069x0_1 p59069x0_4 (by decide +kernel))
private theorem g59069 : Mixed 59070 59077 := from_sparse (skip_interval (n:=7) (w:=0x103202019002602) (by decide +kernel))
private theorem s59077x0_1 : Sum (candidate 59077) 1 170 94 := checked (by decide +kernel)
private theorem p59077x0_1 : Sum (page 59077) 0 32 15559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59077x1_2 : Sum (page 59077) 32 32 (-12567) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59077x0_2 : Sum (page 59077) 0 64 2992 := join (a:=0) (n:=32) (m:=32) (z:=15559) (w:=(-12567)) p59077x0_1 p59077x1_2
private theorem p59077x2_3 : Sum (page 59077) 64 32 (-16030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59077x3_4 : Sum (page 59077) 96 1 1555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59077x2_4 : Sum (page 59077) 64 33 (-14475) := join (a:=64) (n:=32) (m:=1) (z:=(-16030)) (w:=1555) p59077x2_3 p59077x3_4
private theorem p59077x0_4 : Sum (page 59077) 0 97 (-11483) := join (a:=0) (n:=64) (m:=33) (z:=2992) (w:=(-14475)) p59077x0_2 p59077x2_4
private theorem r59077 : Mixed 59077 59078 := rect_one (certify (K:=170) (blocks:=97) (s:=94) (t:=(-11483)) (by decide +kernel) s59077x0_1 p59077x0_4 (by decide +kernel))
private theorem g59077 : Mixed 59078 59083 := from_sparse (skip_interval (n:=5) (w:=0x2058200602) (by decide +kernel))
private theorem s59083x0_1 : Sum (candidate 59083) 1 170 54 := checked (by decide +kernel)
private theorem p59083x0_1 : Sum (page 59083) 0 32 15567 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59083x1_2 : Sum (page 59083) 32 32 (-12566) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59083x0_2 : Sum (page 59083) 0 64 3001 := join (a:=0) (n:=32) (m:=32) (z:=15567) (w:=(-12566)) p59083x0_1 p59083x1_2
private theorem p59083x2_3 : Sum (page 59083) 64 32 (-16002) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59083x3_4 : Sum (page 59083) 96 1 1558 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59083x2_4 : Sum (page 59083) 64 33 (-14444) := join (a:=64) (n:=32) (m:=1) (z:=(-16002)) (w:=1558) p59083x2_3 p59083x3_4
private theorem p59083x0_4 : Sum (page 59083) 0 97 (-11443) := join (a:=0) (n:=64) (m:=33) (z:=3001) (w:=(-14444)) p59083x0_2 p59083x2_4
private theorem r59083 : Mixed 59083 59084 := rect_one (certify (K:=170) (blocks:=97) (s:=54) (t:=(-11443)) (by decide +kernel) s59083x0_1 p59083x0_4 (by decide +kernel))
private theorem g59083 : Mixed 59084 59093 := from_sparse (skip_interval (n:=9) (w:=0x4018084a10038081204) (by decide +kernel))
private theorem s59093x0_1 : Sum (candidate 59093) 1 170 13 := checked (by decide +kernel)
private theorem p59093x0_1 : Sum (page 59093) 0 32 15592 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59093x1_2 : Sum (page 59093) 32 32 (-12530) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59093x0_2 : Sum (page 59093) 0 64 3062 := join (a:=0) (n:=32) (m:=32) (z:=15592) (w:=(-12530)) p59093x0_1 p59093x1_2
private theorem p59093x2_3 : Sum (page 59093) 64 32 (-16017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59093x3_4 : Sum (page 59093) 96 1 1553 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59093x2_4 : Sum (page 59093) 64 33 (-14464) := join (a:=64) (n:=32) (m:=1) (z:=(-16017)) (w:=1553) p59093x2_3 p59093x3_4
private theorem p59093x0_4 : Sum (page 59093) 0 97 (-11402) := join (a:=0) (n:=64) (m:=33) (z:=3062) (w:=(-14464)) p59093x0_2 p59093x2_4
private theorem r59093 : Mixed 59093 59094 := rect_one (certify (K:=170) (blocks:=97) (s:=13) (t:=(-11402)) (by decide +kernel) s59093x0_1 p59093x0_4 (by decide +kernel))
private theorem g59093 : Mixed 59094 59107 := from_sparse (skip_interval (n:=13) (w:=0x202880360203810e202018200a02) (by decide +kernel))
private theorem s59107x0_1 : Sum (candidate 59107) 1 170 (-22) := checked (by decide +kernel)
private theorem p59107x0_1 : Sum (page 59107) 0 32 15546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59107x1_2 : Sum (page 59107) 32 32 (-12511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59107x0_2 : Sum (page 59107) 0 64 3035 := join (a:=0) (n:=32) (m:=32) (z:=15546) (w:=(-12511)) p59107x0_1 p59107x1_2
private theorem p59107x2_3 : Sum (page 59107) 64 32 (-15952) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59107x3_4 : Sum (page 59107) 96 1 1550 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59107x2_4 : Sum (page 59107) 64 33 (-14402) := join (a:=64) (n:=32) (m:=1) (z:=(-15952)) (w:=1550) p59107x2_3 p59107x3_4
private theorem p59107x0_4 : Sum (page 59107) 0 97 (-11367) := join (a:=0) (n:=64) (m:=33) (z:=3035) (w:=(-14402)) p59107x0_2 p59107x2_4
private theorem r59107 : Mixed 59107 59108 := rect_one (certify (K:=170) (blocks:=97) (s:=(-22)) (t:=(-11367)) (by decide +kernel) s59107x0_1 p59107x0_4 (by decide +kernel))
private theorem g59107 : Mixed 59108 59113 := from_sparse (skip_interval (n:=5) (w:=0x8068080604) (by decide +kernel))
private theorem s59113x0_1 : Sum (candidate 59113) 1 170 (-60) := checked (by decide +kernel)
private theorem p59113x0_1 : Sum (page 59113) 0 32 15537 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59113x1_2 : Sum (page 59113) 32 32 (-12469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59113x0_2 : Sum (page 59113) 0 64 3068 := join (a:=0) (n:=32) (m:=32) (z:=15537) (w:=(-12469)) p59113x0_1 p59113x1_2
private theorem p59113x2_3 : Sum (page 59113) 64 32 (-15943) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59113x3_4 : Sum (page 59113) 96 1 1546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59113x2_4 : Sum (page 59113) 64 33 (-14397) := join (a:=64) (n:=32) (m:=1) (z:=(-15943)) (w:=1546) p59113x2_3 p59113x3_4
private theorem p59113x0_4 : Sum (page 59113) 0 97 (-11329) := join (a:=0) (n:=64) (m:=33) (z:=3068) (w:=(-14397)) p59113x0_2 p59113x2_4
private theorem r59113 : Mixed 59113 59114 := rect_one (certify (K:=170) (blocks:=97) (s:=(-60)) (t:=(-11329)) (by decide +kernel) s59113x0_1 p59113x0_4 (by decide +kernel))
private theorem g59113 : Mixed 59114 59119 := from_sparse (skip_interval (n:=5) (w:=0x20f8100602) (by decide +kernel))
private theorem s59119x0_1 : Sum (candidate 59119) 1 170 (-40) := checked (by decide +kernel)
private theorem p59119x0_1 : Sum (page 59119) 0 32 15531 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59119x1_2 : Sum (page 59119) 32 32 (-12453) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59119x0_2 : Sum (page 59119) 0 64 3078 := join (a:=0) (n:=32) (m:=32) (z:=15531) (w:=(-12453)) p59119x0_1 p59119x1_2
private theorem p59119x2_3 : Sum (page 59119) 64 32 (-15969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59119x3_4 : Sum (page 59119) 96 1 1542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59119x2_4 : Sum (page 59119) 64 33 (-14427) := join (a:=64) (n:=32) (m:=1) (z:=(-15969)) (w:=1542) p59119x2_3 p59119x3_4
private theorem p59119x0_4 : Sum (page 59119) 0 97 (-11349) := join (a:=0) (n:=64) (m:=33) (z:=3078) (w:=(-14427)) p59119x0_2 p59119x2_4
private theorem r59119 : Mixed 59119 59120 := rect_one (certify (K:=170) (blocks:=97) (s:=(-40)) (t:=(-11349)) (by decide +kernel) s59119x0_1 p59119x0_4 (by decide +kernel))
private theorem g59119 : Mixed 59120 59123 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s59123x0_1 : Sum (candidate 59123) 1 170 (-41) := checked (by decide +kernel)
private theorem p59123x0_1 : Sum (page 59123) 0 32 15539 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59123x1_2 : Sum (page 59123) 32 32 (-12433) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59123x0_2 : Sum (page 59123) 0 64 3106 := join (a:=0) (n:=32) (m:=32) (z:=15539) (w:=(-12433)) p59123x0_1 p59123x1_2
private theorem p59123x2_3 : Sum (page 59123) 64 32 (-15991) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59123x3_4 : Sum (page 59123) 96 1 1537 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59123x2_4 : Sum (page 59123) 64 33 (-14454) := join (a:=64) (n:=32) (m:=1) (z:=(-15991)) (w:=1537) p59123x2_3 p59123x3_4
private theorem p59123x0_4 : Sum (page 59123) 0 97 (-11348) := join (a:=0) (n:=64) (m:=33) (z:=3106) (w:=(-14454)) p59123x0_2 p59123x2_4
private theorem r59123 : Mixed 59123 59124 := rect_one (certify (K:=170) (blocks:=97) (s:=(-41)) (t:=(-11348)) (by decide +kernel) s59123x0_1 p59123x0_4 (by decide +kernel))
private theorem g59123 : Mixed 59124 59141 := from_sparse (skip_interval (n:=17) (w:=0x4048081ae70280806040e8080e0801808fa04) (by decide +kernel))
private theorem s59141x0_1 : Sum (candidate 59141) 1 170 (-13) := checked (by decide +kernel)
private theorem p59141x0_1 : Sum (page 59141) 0 32 15589 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59141x1_2 : Sum (page 59141) 32 32 (-12498) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59141x0_2 : Sum (page 59141) 0 64 3091 := join (a:=0) (n:=32) (m:=32) (z:=15589) (w:=(-12498)) p59141x0_1 p59141x1_2
private theorem p59141x2_3 : Sum (page 59141) 64 32 (-16013) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59141x3_4 : Sum (page 59141) 96 1 1546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59141x2_4 : Sum (page 59141) 64 33 (-14467) := join (a:=64) (n:=32) (m:=1) (z:=(-16013)) (w:=1546) p59141x2_3 p59141x3_4
private theorem p59141x0_4 : Sum (page 59141) 0 97 (-11376) := join (a:=0) (n:=64) (m:=33) (z:=3091) (w:=(-14467)) p59141x0_2 p59141x2_4
private theorem r59141 : Mixed 59141 59142 := rect_one (certify (K:=170) (blocks:=97) (s:=(-13)) (t:=(-11376)) (by decide +kernel) s59141x0_1 p59141x0_4 (by decide +kernel))
private theorem g59141 : Mixed 59142 59149 := from_sparse (skip_interval (n:=7) (w:=0x101602018206202) (by decide +kernel))
private theorem s59149x0_1 : Sum (candidate 59149) 1 170 0 := checked (by decide +kernel)
private theorem p59149x0_1 : Sum (page 59149) 0 32 15613 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59149x1_2 : Sum (page 59149) 32 32 (-12532) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59149x0_2 : Sum (page 59149) 0 64 3081 := join (a:=0) (n:=32) (m:=32) (z:=15613) (w:=(-12532)) p59149x0_1 p59149x1_2
private theorem p59149x2_3 : Sum (page 59149) 64 32 (-16018) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59149x3_4 : Sum (page 59149) 96 1 1548 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59149x2_4 : Sum (page 59149) 64 33 (-14470) := join (a:=64) (n:=32) (m:=1) (z:=(-16018)) (w:=1548) p59149x2_3 p59149x3_4
private theorem p59149x0_4 : Sum (page 59149) 0 97 (-11389) := join (a:=0) (n:=64) (m:=33) (z:=3081) (w:=(-14470)) p59149x0_2 p59149x2_4
private theorem r59149 : Mixed 59149 59150 := rect_one (certify (K:=170) (blocks:=97) (s:=0) (t:=(-11389)) (by decide +kernel) s59149x0_1 p59149x0_4 (by decide +kernel))
private theorem g59149 : Mixed 59150 59159 := from_sparse (skip_interval (n:=9) (w:=0x20d8100a024a8400602) (by decide +kernel))
private theorem s59159x0_1 : Sum (candidate 59159) 1 170 1 := checked (by decide +kernel)
private theorem p59159x0_1 : Sum (page 59159) 0 32 15609 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59159x1_2 : Sum (page 59159) 32 32 (-12546) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59159x0_2 : Sum (page 59159) 0 64 3063 := join (a:=0) (n:=32) (m:=32) (z:=15609) (w:=(-12546)) p59159x0_1 p59159x1_2
private theorem p59159x2_3 : Sum (page 59159) 64 32 (-16003) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59159x3_4 : Sum (page 59159) 96 1 1550 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59159x2_4 : Sum (page 59159) 64 33 (-14453) := join (a:=64) (n:=32) (m:=1) (z:=(-16003)) (w:=1550) p59159x2_3 p59159x3_4
private theorem p59159x0_4 : Sum (page 59159) 0 97 (-11390) := join (a:=0) (n:=64) (m:=33) (z:=3063) (w:=(-14453)) p59159x0_2 p59159x2_4
private theorem r59159 : Mixed 59159 59160 := rect_one (certify (K:=170) (blocks:=97) (s:=1) (t:=(-11390)) (by decide +kernel) s59159x0_1 p59159x0_4 (by decide +kernel))
private theorem g59159 : Mixed 59160 59167 := from_sparse (skip_interval (n:=7) (w:=0x80a04018088608) (by decide +kernel))
private theorem s59167x0_1 : Sum (candidate 59167) 1 170 40 := checked (by decide +kernel)
private theorem p59167x0_1 : Sum (page 59167) 0 32 15544 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59167x1_2 : Sum (page 59167) 32 32 (-12547) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59167x0_2 : Sum (page 59167) 0 64 2997 := join (a:=0) (n:=32) (m:=32) (z:=15544) (w:=(-12547)) p59167x0_1 p59167x1_2
private theorem p59167x2_3 : Sum (page 59167) 64 32 (-15978) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59167x3_4 : Sum (page 59167) 96 1 1552 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59167x2_4 : Sum (page 59167) 64 33 (-14426) := join (a:=64) (n:=32) (m:=1) (z:=(-15978)) (w:=1552) p59167x2_3 p59167x3_4
private theorem p59167x0_4 : Sum (page 59167) 0 97 (-11429) := join (a:=0) (n:=64) (m:=33) (z:=2997) (w:=(-14426)) p59167x0_2 p59167x2_4
private theorem r59167 : Mixed 59167 59168 := rect_one (certify (K:=170) (blocks:=97) (s:=40) (t:=(-11429)) (by decide +kernel) s59167x0_1 p59167x0_4 (by decide +kernel))
private theorem g59167 : Mixed 59168 59183 := from_sparse (skip_interval (n:=15) (w:=0x806040b8082208048085e04038080620) (by decide +kernel))
private theorem s59183x0_1 : Sum (candidate 59183) 1 170 82 := checked (by decide +kernel)
private theorem p59183x0_1 : Sum (page 59183) 0 32 15564 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59183x1_2 : Sum (page 59183) 32 32 (-12611) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59183x0_2 : Sum (page 59183) 0 64 2953 := join (a:=0) (n:=32) (m:=32) (z:=15564) (w:=(-12611)) p59183x0_1 p59183x1_2
private theorem p59183x2_3 : Sum (page 59183) 64 32 (-15970) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59183x3_4 : Sum (page 59183) 96 1 1546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59183x2_4 : Sum (page 59183) 64 33 (-14424) := join (a:=64) (n:=32) (m:=1) (z:=(-15970)) (w:=1546) p59183x2_3 p59183x3_4
private theorem p59183x0_4 : Sum (page 59183) 0 97 (-11471) := join (a:=0) (n:=64) (m:=33) (z:=2953) (w:=(-14424)) p59183x0_2 p59183x2_4
private theorem r59183 : Mixed 59183 59184 := rect_one (certify (K:=170) (blocks:=97) (s:=82) (t:=(-11471)) (by decide +kernel) s59183x0_1 p59183x0_4 (by decide +kernel))
private theorem g59183 : Mixed 59184 59197 := from_sparse (skip_interval (n:=13) (w:=0x4028081208058081a04018080a10) (by decide +kernel))
private theorem s59197x0_1 : Sum (candidate 59197) 1 170 90 := checked (by decide +kernel)
private theorem p59197x0_1 : Sum (page 59197) 0 32 15533 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59197x1_2 : Sum (page 59197) 32 32 (-12629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59197x0_2 : Sum (page 59197) 0 64 2904 := join (a:=0) (n:=32) (m:=32) (z:=15533) (w:=(-12629)) p59197x0_1 p59197x1_2
private theorem p59197x2_3 : Sum (page 59197) 64 32 (-15930) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59197x3_4 : Sum (page 59197) 96 1 1547 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59197x2_4 : Sum (page 59197) 64 33 (-14383) := join (a:=64) (n:=32) (m:=1) (z:=(-15930)) (w:=1547) p59197x2_3 p59197x3_4
private theorem p59197x0_4 : Sum (page 59197) 0 97 (-11479) := join (a:=0) (n:=64) (m:=33) (z:=2904) (w:=(-14383)) p59197x0_2 p59197x2_4
private theorem r59197 : Mixed 59197 59198 := rect_one (certify (K:=170) (blocks:=97) (s:=90) (t:=(-11479)) (by decide +kernel) s59197x0_1 p59197x0_4 (by decide +kernel))
private theorem g59197 : Mixed 59198 59207 := from_sparse (skip_interval (n:=9) (w:=0x20181092021a9000602) (by decide +kernel))
private theorem s59207x0_1 : Sum (candidate 59207) 1 170 96 := checked (by decide +kernel)
private theorem p59207x0_1 : Sum (page 59207) 0 32 15546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59207x1_2 : Sum (page 59207) 32 32 (-12629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59207x0_2 : Sum (page 59207) 0 64 2917 := join (a:=0) (n:=32) (m:=32) (z:=15546) (w:=(-12629)) p59207x0_1 p59207x1_2
private theorem p59207x2_3 : Sum (page 59207) 64 32 (-15948) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59207x3_4 : Sum (page 59207) 96 1 1546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59207x2_4 : Sum (page 59207) 64 33 (-14402) := join (a:=64) (n:=32) (m:=1) (z:=(-15948)) (w:=1546) p59207x2_3 p59207x3_4
private theorem p59207x0_4 : Sum (page 59207) 0 97 (-11485) := join (a:=0) (n:=64) (m:=33) (z:=2917) (w:=(-14402)) p59207x0_2 p59207x2_4
private theorem r59207 : Mixed 59207 59208 := rect_one (certify (K:=170) (blocks:=97) (s:=96) (t:=(-11485)) (by decide +kernel) s59207x0_1 p59207x0_4 (by decide +kernel))
private theorem g59207 : Mixed 59208 59209 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s59209x0_1 : Sum (candidate 59209) 1 170 89 := checked (by decide +kernel)
private theorem p59209x0_1 : Sum (page 59209) 0 32 15526 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59209x1_2 : Sum (page 59209) 32 32 (-12609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59209x0_2 : Sum (page 59209) 0 64 2917 := join (a:=0) (n:=32) (m:=32) (z:=15526) (w:=(-12609)) p59209x0_1 p59209x1_2
private theorem p59209x2_3 : Sum (page 59209) 64 32 (-15940) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59209x3_4 : Sum (page 59209) 96 1 1545 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59209x2_4 : Sum (page 59209) 64 33 (-14395) := join (a:=64) (n:=32) (m:=1) (z:=(-15940)) (w:=1545) p59209x2_3 p59209x3_4
private theorem p59209x0_4 : Sum (page 59209) 0 97 (-11478) := join (a:=0) (n:=64) (m:=33) (z:=2917) (w:=(-14395)) p59209x0_2 p59209x2_4
private theorem r59209 : Mixed 59209 59210 := rect_one (certify (K:=170) (blocks:=97) (s:=89) (t:=(-11478)) (by decide +kernel) s59209x0_1 p59209x0_4 (by decide +kernel))
private theorem g59209 : Mixed 59210 59219 := from_sparse (skip_interval (n:=9) (w:=0x2018400a0203810a202) (by decide +kernel))
private theorem s59219x0_1 : Sum (candidate 59219) 1 170 101 := checked (by decide +kernel)
private theorem p59219x0_1 : Sum (page 59219) 0 32 15515 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59219x1_2 : Sum (page 59219) 32 32 (-12559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59219x0_2 : Sum (page 59219) 0 64 2956 := join (a:=0) (n:=32) (m:=32) (z:=15515) (w:=(-12559)) p59219x0_1 p59219x1_2
private theorem p59219x2_3 : Sum (page 59219) 64 32 (-15988) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59219x3_4 : Sum (page 59219) 96 1 1542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59219x2_4 : Sum (page 59219) 64 33 (-14446) := join (a:=64) (n:=32) (m:=1) (z:=(-15988)) (w:=1542) p59219x2_3 p59219x3_4
private theorem p59219x0_4 : Sum (page 59219) 0 97 (-11490) := join (a:=0) (n:=64) (m:=33) (z:=2956) (w:=(-14446)) p59219x0_2 p59219x2_4
private theorem r59219 : Mixed 59219 59220 := rect_one (certify (K:=170) (blocks:=97) (s:=101) (t:=(-11490)) (by decide +kernel) s59219x0_1 p59219x0_4 (by decide +kernel))
private theorem g59219 : Mixed 59220 59221 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s59221x0_1 : Sum (candidate 59221) 1 170 97 := checked (by decide +kernel)
private theorem p59221x0_1 : Sum (page 59221) 0 32 15515 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59221x1_2 : Sum (page 59221) 32 32 (-12539) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59221x0_2 : Sum (page 59221) 0 64 2976 := join (a:=0) (n:=32) (m:=32) (z:=15515) (w:=(-12539)) p59221x0_1 p59221x1_2
private theorem p59221x2_3 : Sum (page 59221) 64 32 (-16002) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59221x3_4 : Sum (page 59221) 96 1 1540 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59221x2_4 : Sum (page 59221) 64 33 (-14462) := join (a:=64) (n:=32) (m:=1) (z:=(-16002)) (w:=1540) p59221x2_3 p59221x3_4
private theorem p59221x0_4 : Sum (page 59221) 0 97 (-11486) := join (a:=0) (n:=64) (m:=33) (z:=2976) (w:=(-14462)) p59221x0_2 p59221x2_4
private theorem r59221 : Mixed 59221 59222 := rect_one (certify (K:=170) (blocks:=97) (s:=97) (t:=(-11486)) (by decide +kernel) s59221x0_1 p59221x0_4 (by decide +kernel))
private theorem g59221 : Mixed 59222 59233 := from_sparse (skip_interval (n:=11) (w:=0x807a02048100e020c8200602) (by decide +kernel))
private theorem s59233x0_1 : Sum (candidate 59233) 1 169 91 := checked (by decide +kernel)
private theorem p59233x0_1 : Sum (page 59233) 0 32 15546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59233x1_2 : Sum (page 59233) 32 32 (-12532) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59233x0_2 : Sum (page 59233) 0 64 3014 := join (a:=0) (n:=32) (m:=32) (z:=15546) (w:=(-12532)) p59233x0_1 p59233x1_2
private theorem p59233x2_3 : Sum (page 59233) 64 32 (-15965) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59233x3_4 : Sum (page 59233) 96 1 1538 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59233x2_4 : Sum (page 59233) 64 33 (-14427) := join (a:=64) (n:=32) (m:=1) (z:=(-15965)) (w:=1538) p59233x2_3 p59233x3_4
private theorem p59233x0_4 : Sum (page 59233) 0 97 (-11413) := join (a:=0) (n:=64) (m:=33) (z:=3014) (w:=(-14427)) p59233x0_2 p59233x2_4
private theorem r59233 : Mixed 59233 59234 := rect_one (certify (K:=169) (blocks:=97) (s:=91) (t:=(-11413)) (by decide +kernel) s59233x0_1 p59233x0_4 (by decide +kernel))
private theorem g59233 : Mixed 59234 59239 := from_sparse (skip_interval (n:=5) (w:=0x2128100602) (by decide +kernel))
private theorem s59239x0_1 : Sum (candidate 59239) 1 169 82 := checked (by decide +kernel)
private theorem p59239x0_1 : Sum (page 59239) 0 32 15560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59239x1_2 : Sum (page 59239) 32 32 (-12540) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59239x0_2 : Sum (page 59239) 0 64 3020 := join (a:=0) (n:=32) (m:=32) (z:=15560) (w:=(-12540)) p59239x0_1 p59239x1_2
private theorem p59239x2_3 : Sum (page 59239) 64 32 (-15956) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59239x3_4 : Sum (page 59239) 96 1 1532 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59239x2_4 : Sum (page 59239) 64 33 (-14424) := join (a:=64) (n:=32) (m:=1) (z:=(-15956)) (w:=1532) p59239x2_3 p59239x3_4
private theorem p59239x0_4 : Sum (page 59239) 0 97 (-11404) := join (a:=0) (n:=64) (m:=33) (z:=3020) (w:=(-14424)) p59239x0_2 p59239x2_4
private theorem r59239 : Mixed 59239 59240 := rect_one (certify (K:=169) (blocks:=97) (s:=82) (t:=(-11404)) (by decide +kernel) s59239x0_1 p59239x0_4 (by decide +kernel))
private theorem g59239 : Mixed 59240 59243 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s59243x0_1 : Sum (candidate 59243) 1 169 80 := checked (by decide +kernel)
private theorem p59243x0_1 : Sum (page 59243) 0 32 15591 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59243x1_2 : Sum (page 59243) 32 32 (-12565) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59243x0_2 : Sum (page 59243) 0 64 3026 := join (a:=0) (n:=32) (m:=32) (z:=15591) (w:=(-12565)) p59243x0_1 p59243x1_2
private theorem p59243x2_3 : Sum (page 59243) 64 32 (-15964) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59243x3_4 : Sum (page 59243) 96 1 1536 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59243x2_4 : Sum (page 59243) 64 33 (-14428) := join (a:=64) (n:=32) (m:=1) (z:=(-15964)) (w:=1536) p59243x2_3 p59243x3_4
private theorem p59243x0_4 : Sum (page 59243) 0 97 (-11402) := join (a:=0) (n:=64) (m:=33) (z:=3026) (w:=(-14428)) p59243x0_2 p59243x2_4
private theorem r59243 : Mixed 59243 59244 := rect_one (certify (K:=169) (blocks:=97) (s:=80) (t:=(-11402)) (by decide +kernel) s59243x0_1 p59243x0_4 (by decide +kernel))
private theorem g59243 : Mixed 59244 59263 := from_sparse (skip_interval (n:=19) (w:=0x82604018081608028080604608096610048080a04) (by decide +kernel))
private theorem s59263x0_1 : Sum (candidate 59263) 1 169 16 := checked (by decide +kernel)
private theorem p59263x0_1 : Sum (page 59263) 0 32 15585 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59263x1_2 : Sum (page 59263) 32 32 (-12510) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59263x0_2 : Sum (page 59263) 0 64 3075 := join (a:=0) (n:=32) (m:=32) (z:=15585) (w:=(-12510)) p59263x0_1 p59263x1_2
private theorem p59263x2_3 : Sum (page 59263) 64 32 (-15955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59263x3_4 : Sum (page 59263) 96 1 1542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59263x2_4 : Sum (page 59263) 64 33 (-14413) := join (a:=64) (n:=32) (m:=1) (z:=(-15955)) (w:=1542) p59263x2_3 p59263x3_4
private theorem p59263x0_4 : Sum (page 59263) 0 97 (-11338) := join (a:=0) (n:=64) (m:=33) (z:=3075) (w:=(-14413)) p59263x0_2 p59263x2_4
private theorem r59263 : Mixed 59263 59264 := rect_one (certify (K:=169) (blocks:=97) (s:=16) (t:=(-11338)) (by decide +kernel) s59263x0_1 p59263x0_4 (by decide +kernel))
private theorem g59263 : Mixed 59264 59273 := from_sparse (skip_interval (n:=9) (w:=0x8018080e04068083680) (by decide +kernel))
private theorem s59273x0_1 : Sum (candidate 59273) 1 169 32 := checked (by decide +kernel)
private theorem p59273x0_1 : Sum (page 59273) 0 32 15495 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59273x1_2 : Sum (page 59273) 32 32 (-12454) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59273x0_2 : Sum (page 59273) 0 64 3041 := join (a:=0) (n:=32) (m:=32) (z:=15495) (w:=(-12454)) p59273x0_1 p59273x1_2
private theorem p59273x2_3 : Sum (page 59273) 64 32 (-15936) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59273x3_4 : Sum (page 59273) 96 1 1541 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59273x2_4 : Sum (page 59273) 64 33 (-14395) := join (a:=64) (n:=32) (m:=1) (z:=(-15936)) (w:=1541) p59273x2_3 p59273x3_4
private theorem p59273x0_4 : Sum (page 59273) 0 97 (-11354) := join (a:=0) (n:=64) (m:=33) (z:=3041) (w:=(-14395)) p59273x0_2 p59273x2_4
private theorem r59273 : Mixed 59273 59274 := rect_one (certify (K:=169) (blocks:=97) (s:=32) (t:=(-11354)) (by decide +kernel) s59273x0_1 p59273x0_4 (by decide +kernel))
private theorem g59273 : Mixed 59274 59281 := from_sparse (skip_interval (n:=7) (w:=0x401602018103202) (by decide +kernel))
private theorem s59281x0_1 : Sum (candidate 59281) 1 169 37 := checked (by decide +kernel)
private theorem p59281x0_1 : Sum (page 59281) 0 32 15477 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59281x1_2 : Sum (page 59281) 32 32 (-12461) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59281x0_2 : Sum (page 59281) 0 64 3016 := join (a:=0) (n:=32) (m:=32) (z:=15477) (w:=(-12461)) p59281x0_1 p59281x1_2
private theorem p59281x2_3 : Sum (page 59281) 64 32 (-15919) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59281x3_4 : Sum (page 59281) 96 1 1544 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59281x2_4 : Sum (page 59281) 64 33 (-14375) := join (a:=64) (n:=32) (m:=1) (z:=(-15919)) (w:=1544) p59281x2_3 p59281x3_4
private theorem p59281x0_4 : Sum (page 59281) 0 97 (-11359) := join (a:=0) (n:=64) (m:=33) (z:=3016) (w:=(-14375)) p59281x0_2 p59281x2_4
private theorem r59281 : Mixed 59281 59282 := rect_one (certify (K:=169) (blocks:=97) (s:=37) (t:=(-11359)) (by decide +kernel) s59281x0_1 p59281x0_4 (by decide +kernel))
private theorem g59281 : Mixed 59282 59333 := from_sparse (skip_interval (n:=51) (w:=0x1006022790052020181016024482036020b8100a02018400e023f8100602028203e0204810260203880060206811a60201820ca02028101202) (by decide +kernel))
private theorem s59333x0_1 : Sum (candidate 59333) 1 169 110 := checked (by decide +kernel)
private theorem p59333x0_1 : Sum (page 59333) 0 32 15495 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59333x1_2 : Sum (page 59333) 32 32 (-12507) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59333x0_2 : Sum (page 59333) 0 64 2988 := join (a:=0) (n:=32) (m:=32) (z:=15495) (w:=(-12507)) p59333x0_1 p59333x1_2
private theorem p59333x2_3 : Sum (page 59333) 64 32 (-15969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59333x3_4 : Sum (page 59333) 96 1 1549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59333x2_4 : Sum (page 59333) 64 33 (-14420) := join (a:=64) (n:=32) (m:=1) (z:=(-15969)) (w:=1549) p59333x2_3 p59333x3_4
private theorem p59333x0_4 : Sum (page 59333) 0 97 (-11432) := join (a:=0) (n:=64) (m:=33) (z:=2988) (w:=(-14420)) p59333x0_2 p59333x2_4
private theorem r59333 : Mixed 59333 59334 := rect_one (certify (K:=169) (blocks:=97) (s:=110) (t:=(-11432)) (by decide +kernel) s59333x0_1 p59333x0_4 (by decide +kernel))
private theorem g59333 : Mixed 59334 59341 := from_sparse (skip_interval (n:=7) (w:=0x115a02048200a02) (by decide +kernel))
private theorem s59341x0_1 : Sum (candidate 59341) 1 169 119 := checked (by decide +kernel)
private theorem p59341x0_1 : Sum (page 59341) 0 32 15492 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59341x1_2 : Sum (page 59341) 32 32 (-12498) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59341x0_2 : Sum (page 59341) 0 64 2994 := join (a:=0) (n:=32) (m:=32) (z:=15492) (w:=(-12498)) p59341x0_1 p59341x1_2
private theorem p59341x2_3 : Sum (page 59341) 64 32 (-15987) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59341x3_4 : Sum (page 59341) 96 1 1552 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59341x2_4 : Sum (page 59341) 64 33 (-14435) := join (a:=64) (n:=32) (m:=1) (z:=(-15987)) (w:=1552) p59341x2_3 p59341x3_4
private theorem p59341x0_4 : Sum (page 59341) 0 97 (-11441) := join (a:=0) (n:=64) (m:=33) (z:=2994) (w:=(-14435)) p59341x0_2 p59341x2_4
private theorem r59341 : Mixed 59341 59342 := rect_one (certify (K:=169) (blocks:=97) (s:=119) (t:=(-11441)) (by decide +kernel) s59341x0_1 p59341x0_4 (by decide +kernel))
private theorem g59341 : Mixed 59342 59351 := from_sparse (skip_interval (n:=9) (w:=0x2018102202028400602) (by decide +kernel))
private theorem s59351x0_1 : Sum (candidate 59351) 1 169 106 := checked (by decide +kernel)
private theorem p59351x0_1 : Sum (page 59351) 0 32 15515 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59351x1_2 : Sum (page 59351) 32 32 (-12522) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59351x0_2 : Sum (page 59351) 0 64 2993 := join (a:=0) (n:=32) (m:=32) (z:=15515) (w:=(-12522)) p59351x0_1 p59351x1_2
private theorem p59351x2_3 : Sum (page 59351) 64 32 (-15977) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59351x3_4 : Sum (page 59351) 96 1 1556 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59351x2_4 : Sum (page 59351) 64 33 (-14421) := join (a:=64) (n:=32) (m:=1) (z:=(-15977)) (w:=1556) p59351x2_3 p59351x3_4
private theorem p59351x0_4 : Sum (page 59351) 0 97 (-11428) := join (a:=0) (n:=64) (m:=33) (z:=2993) (w:=(-14421)) p59351x0_2 p59351x2_4
private theorem r59351 : Mixed 59351 59352 := rect_one (certify (K:=169) (blocks:=97) (s:=106) (t:=(-11428)) (by decide +kernel) s59351x0_1 p59351x0_4 (by decide +kernel))
private theorem g59351 : Mixed 59352 59357 := from_sparse (skip_interval (n:=5) (w:=0x4048080e08) (by decide +kernel))
private theorem s59357x0_1 : Sum (candidate 59357) 1 169 51 := checked (by decide +kernel)
private theorem p59357x0_1 : Sum (page 59357) 0 32 15523 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59357x1_2 : Sum (page 59357) 32 32 (-12515) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59357x0_2 : Sum (page 59357) 0 64 3008 := join (a:=0) (n:=32) (m:=32) (z:=15523) (w:=(-12515)) p59357x0_1 p59357x1_2
private theorem p59357x2_3 : Sum (page 59357) 64 32 (-15938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59357x3_4 : Sum (page 59357) 96 1 1557 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59357x2_4 : Sum (page 59357) 64 33 (-14381) := join (a:=64) (n:=32) (m:=1) (z:=(-15938)) (w:=1557) p59357x2_3 p59357x3_4
private theorem p59357x0_4 : Sum (page 59357) 0 97 (-11373) := join (a:=0) (n:=64) (m:=33) (z:=3008) (w:=(-14381)) p59357x0_2 p59357x2_4
private theorem r59357 : Mixed 59357 59358 := rect_one (certify (K:=169) (blocks:=97) (s:=51) (t:=(-11373)) (by decide +kernel) s59357x0_1 p59357x0_4 (by decide +kernel))
private theorem g59357 : Mixed 59358 59359 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s59359x0_1 : Sum (candidate 59359) 1 169 31 := checked (by decide +kernel)
private theorem p59359x0_1 : Sum (page 59359) 0 32 15535 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59359x1_2 : Sum (page 59359) 32 32 (-12505) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59359x0_2 : Sum (page 59359) 0 64 3030 := join (a:=0) (n:=32) (m:=32) (z:=15535) (w:=(-12505)) p59359x0_1 p59359x1_2
private theorem p59359x2_3 : Sum (page 59359) 64 32 (-15938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59359x3_4 : Sum (page 59359) 96 1 1555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59359x2_4 : Sum (page 59359) 64 33 (-14383) := join (a:=64) (n:=32) (m:=1) (z:=(-15938)) (w:=1555) p59359x2_3 p59359x3_4
private theorem p59359x0_4 : Sum (page 59359) 0 97 (-11353) := join (a:=0) (n:=64) (m:=33) (z:=3030) (w:=(-14383)) p59359x0_2 p59359x2_4
private theorem r59359 : Mixed 59359 59360 := rect_one (certify (K:=169) (blocks:=97) (s:=31) (t:=(-11353)) (by decide +kernel) s59359x0_1 p59359x0_4 (by decide +kernel))
private theorem g59359 : Mixed 59360 59369 := from_sparse (skip_interval (n:=9) (w:=0x8018080a040b8080620) (by decide +kernel))
private theorem s59369x0_1 : Sum (candidate 59369) 1 169 45 := checked (by decide +kernel)
private theorem p59369x0_1 : Sum (page 59369) 0 32 15503 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59369x1_2 : Sum (page 59369) 32 32 (-12486) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59369x0_2 : Sum (page 59369) 0 64 3017 := join (a:=0) (n:=32) (m:=32) (z:=15503) (w:=(-12486)) p59369x0_1 p59369x1_2
private theorem p59369x2_3 : Sum (page 59369) 64 32 (-15933) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59369x3_4 : Sum (page 59369) 96 1 1549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59369x2_4 : Sum (page 59369) 64 33 (-14384) := join (a:=64) (n:=32) (m:=1) (z:=(-15933)) (w:=1549) p59369x2_3 p59369x3_4
private theorem p59369x0_4 : Sum (page 59369) 0 97 (-11367) := join (a:=0) (n:=64) (m:=33) (z:=3017) (w:=(-14384)) p59369x0_2 p59369x2_4
private theorem r59369 : Mixed 59369 59370 := rect_one (certify (K:=169) (blocks:=97) (s:=45) (t:=(-11367)) (by decide +kernel) s59369x0_1 p59369x0_4 (by decide +kernel))
private theorem g59369 : Mixed 59370 59377 := from_sparse (skip_interval (n:=7) (w:=0x402602288101a02) (by decide +kernel))
private theorem s59377x0_1 : Sum (candidate 59377) 1 169 64 := checked (by decide +kernel)
private theorem p59377x0_1 : Sum (page 59377) 0 32 15516 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59377x1_2 : Sum (page 59377) 32 32 (-12515) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59377x0_2 : Sum (page 59377) 0 64 3001 := join (a:=0) (n:=32) (m:=32) (z:=15516) (w:=(-12515)) p59377x0_1 p59377x1_2
private theorem p59377x2_3 : Sum (page 59377) 64 32 (-15929) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59377x3_4 : Sum (page 59377) 96 1 1542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59377x2_4 : Sum (page 59377) 64 33 (-14387) := join (a:=64) (n:=32) (m:=1) (z:=(-15929)) (w:=1542) p59377x2_3 p59377x3_4
private theorem p59377x0_4 : Sum (page 59377) 0 97 (-11386) := join (a:=0) (n:=64) (m:=33) (z:=3001) (w:=(-14387)) p59377x0_2 p59377x2_4
private theorem r59377 : Mixed 59377 59378 := rect_one (certify (K:=169) (blocks:=97) (s:=64) (t:=(-11386)) (by decide +kernel) s59377x0_1 p59377x0_4 (by decide +kernel))
private theorem g59377 : Mixed 59378 59387 := from_sparse (skip_interval (n:=9) (w:=0x2018205602038100602) (by decide +kernel))
private theorem s59387x0_1 : Sum (candidate 59387) 1 169 37 := checked (by decide +kernel)
private theorem p59387x0_1 : Sum (page 59387) 0 32 15494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59387x1_2 : Sum (page 59387) 32 32 (-12445) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59387x0_2 : Sum (page 59387) 0 64 3049 := join (a:=0) (n:=32) (m:=32) (z:=15494) (w:=(-12445)) p59387x0_1 p59387x1_2
private theorem p59387x2_3 : Sum (page 59387) 64 32 (-15955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59387x3_4 : Sum (page 59387) 96 1 1547 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59387x2_4 : Sum (page 59387) 64 33 (-14408) := join (a:=64) (n:=32) (m:=1) (z:=(-15955)) (w:=1547) p59387x2_3 p59387x3_4
private theorem p59387x0_4 : Sum (page 59387) 0 97 (-11359) := join (a:=0) (n:=64) (m:=33) (z:=3049) (w:=(-14408)) p59387x0_2 p59387x2_4
private theorem r59387 : Mixed 59387 59388 := rect_one (certify (K:=169) (blocks:=97) (s:=37) (t:=(-11359)) (by decide +kernel) s59387x0_1 p59387x0_4 (by decide +kernel))
private theorem g59387 : Mixed 59388 59393 := from_sparse (skip_interval (n:=5) (w:=0x1d048081604) (by decide +kernel))
private theorem s59393x0_1 : Sum (candidate 59393) 1 169 72 := checked (by decide +kernel)
private theorem p59393x0_1 : Sum (page 59393) 0 32 15477 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59393x1_2 : Sum (page 59393) 32 32 (-12488) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59393x0_2 : Sum (page 59393) 0 64 2989 := join (a:=0) (n:=32) (m:=32) (z:=15477) (w:=(-12488)) p59393x0_1 p59393x1_2
private theorem p59393x2_3 : Sum (page 59393) 64 32 (-15929) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59393x3_4 : Sum (page 59393) 96 1 1546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59393x2_4 : Sum (page 59393) 64 33 (-14383) := join (a:=64) (n:=32) (m:=1) (z:=(-15929)) (w:=1546) p59393x2_3 p59393x3_4
private theorem p59393x0_4 : Sum (page 59393) 0 97 (-11394) := join (a:=0) (n:=64) (m:=33) (z:=2989) (w:=(-14383)) p59393x0_2 p59393x2_4
private theorem r59393 : Mixed 59393 59394 := rect_one (certify (K:=169) (blocks:=97) (s:=72) (t:=(-11394)) (by decide +kernel) s59393x0_1 p59393x0_4 (by decide +kernel))
private theorem g59393 : Mixed 59394 59399 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s59399x0_1 : Sum (candidate 59399) 1 169 59 := checked (by decide +kernel)
private theorem p59399x0_1 : Sum (page 59399) 0 32 15488 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59399x1_2 : Sum (page 59399) 32 32 (-12486) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59399x0_2 : Sum (page 59399) 0 64 3002 := join (a:=0) (n:=32) (m:=32) (z:=15488) (w:=(-12486)) p59399x0_1 p59399x1_2
private theorem p59399x2_3 : Sum (page 59399) 64 32 (-15932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59399x3_4 : Sum (page 59399) 96 1 1549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p59399x2_4 : Sum (page 59399) 64 33 (-14383) := join (a:=64) (n:=32) (m:=1) (z:=(-15932)) (w:=1549) p59399x2_3 p59399x3_4
private theorem p59399x0_4 : Sum (page 59399) 0 97 (-11381) := join (a:=0) (n:=64) (m:=33) (z:=3002) (w:=(-14383)) p59399x0_2 p59399x2_4
private theorem r59399 : Mixed 59399 59400 := rect_one (certify (K:=169) (blocks:=97) (s:=59) (t:=(-11381)) (by decide +kernel) s59399x0_1 p59399x0_4 (by decide +kernel))
private theorem g59399 : Mixed 59400 59407 := from_sparse (skip_interval (n:=7) (w:=0x80a04018097e08) (by decide +kernel))
private theorem h0_1 : Mixed 58963 58964 := r58963
private theorem h1_2 : Mixed 58964 58967 := g58963
private theorem h2_3 : Mixed 58967 58968 := r58967
private theorem h1_3 : Mixed 58964 58968 := mixed_join (b:=58967) h1_2 h2_3
private theorem h0_3 : Mixed 58963 58968 := mixed_join (b:=58964) h0_1 h1_3
private theorem h3_4 : Mixed 58968 58979 := g58967
private theorem h4_5 : Mixed 58979 58980 := r58979
private theorem h5_6 : Mixed 58980 58991 := g58979
private theorem h4_6 : Mixed 58979 58991 := mixed_join (b:=58980) h4_5 h5_6
private theorem h3_6 : Mixed 58968 58991 := mixed_join (b:=58979) h3_4 h4_6
private theorem h0_6 : Mixed 58963 58991 := mixed_join (b:=58968) h0_3 h3_6
private theorem h6_7 : Mixed 58991 58992 := r58991
private theorem h7_8 : Mixed 58992 58997 := g58991
private theorem h8_9 : Mixed 58997 58998 := r58997
private theorem h7_9 : Mixed 58992 58998 := mixed_join (b:=58997) h7_8 h8_9
private theorem h6_9 : Mixed 58991 58998 := mixed_join (b:=58992) h6_7 h7_9
private theorem h9_10 : Mixed 58998 59009 := g58997
private theorem h10_11 : Mixed 59009 59010 := r59009
private theorem h11_12 : Mixed 59010 59011 := g59009
private theorem h10_12 : Mixed 59009 59011 := mixed_join (b:=59010) h10_11 h11_12
private theorem h9_12 : Mixed 58998 59011 := mixed_join (b:=59009) h9_10 h10_12
private theorem h6_12 : Mixed 58991 59011 := mixed_join (b:=58998) h6_9 h9_12
private theorem h0_12 : Mixed 58963 59011 := mixed_join (b:=58991) h0_6 h6_12
private theorem h12_13 : Mixed 59011 59012 := r59011
private theorem h13_14 : Mixed 59012 59021 := g59011
private theorem h14_15 : Mixed 59021 59022 := r59021
private theorem h13_15 : Mixed 59012 59022 := mixed_join (b:=59021) h13_14 h14_15
private theorem h12_15 : Mixed 59011 59022 := mixed_join (b:=59012) h12_13 h13_15
private theorem h15_16 : Mixed 59022 59023 := g59021
private theorem h16_17 : Mixed 59023 59024 := r59023
private theorem h17_18 : Mixed 59024 59029 := g59023
private theorem h16_18 : Mixed 59023 59029 := mixed_join (b:=59024) h16_17 h17_18
private theorem h15_18 : Mixed 59022 59029 := mixed_join (b:=59023) h15_16 h16_18
private theorem h12_18 : Mixed 59011 59029 := mixed_join (b:=59022) h12_15 h15_18
private theorem h18_19 : Mixed 59029 59030 := r59029
private theorem h19_20 : Mixed 59030 59049 := g59029
private theorem h20_21 : Mixed 59049 59050 := r59049
private theorem h19_21 : Mixed 59030 59050 := mixed_join (b:=59049) h19_20 h20_21
private theorem h18_21 : Mixed 59029 59050 := mixed_join (b:=59030) h18_19 h19_21
private theorem h21_22 : Mixed 59050 59051 := g59049
private theorem h22_23 : Mixed 59051 59052 := r59051
private theorem h23_24 : Mixed 59052 59053 := g59051
private theorem h22_24 : Mixed 59051 59053 := mixed_join (b:=59052) h22_23 h23_24
private theorem h21_24 : Mixed 59050 59053 := mixed_join (b:=59051) h21_22 h22_24
private theorem h18_24 : Mixed 59029 59053 := mixed_join (b:=59050) h18_21 h21_24
private theorem h12_24 : Mixed 59011 59053 := mixed_join (b:=59029) h12_18 h18_24
private theorem h0_24 : Mixed 58963 59053 := mixed_join (b:=59011) h0_12 h12_24
private theorem h24_25 : Mixed 59053 59054 := r59053
private theorem h25_26 : Mixed 59054 59063 := g59053
private theorem h26_27 : Mixed 59063 59064 := r59063
private theorem h25_27 : Mixed 59054 59064 := mixed_join (b:=59063) h25_26 h26_27
private theorem h24_27 : Mixed 59053 59064 := mixed_join (b:=59054) h24_25 h25_27
private theorem h27_28 : Mixed 59064 59069 := g59063
private theorem h28_29 : Mixed 59069 59070 := r59069
private theorem h29_30 : Mixed 59070 59077 := g59069
private theorem h28_30 : Mixed 59069 59077 := mixed_join (b:=59070) h28_29 h29_30
private theorem h27_30 : Mixed 59064 59077 := mixed_join (b:=59069) h27_28 h28_30
private theorem h24_30 : Mixed 59053 59077 := mixed_join (b:=59064) h24_27 h27_30
private theorem h30_31 : Mixed 59077 59078 := r59077
private theorem h31_32 : Mixed 59078 59083 := g59077
private theorem h32_33 : Mixed 59083 59084 := r59083
private theorem h31_33 : Mixed 59078 59084 := mixed_join (b:=59083) h31_32 h32_33
private theorem h30_33 : Mixed 59077 59084 := mixed_join (b:=59078) h30_31 h31_33
private theorem h33_34 : Mixed 59084 59093 := g59083
private theorem h34_35 : Mixed 59093 59094 := r59093
private theorem h35_36 : Mixed 59094 59107 := g59093
private theorem h34_36 : Mixed 59093 59107 := mixed_join (b:=59094) h34_35 h35_36
private theorem h33_36 : Mixed 59084 59107 := mixed_join (b:=59093) h33_34 h34_36
private theorem h30_36 : Mixed 59077 59107 := mixed_join (b:=59084) h30_33 h33_36
private theorem h24_36 : Mixed 59053 59107 := mixed_join (b:=59077) h24_30 h30_36
private theorem h36_37 : Mixed 59107 59108 := r59107
private theorem h37_38 : Mixed 59108 59113 := g59107
private theorem h38_39 : Mixed 59113 59114 := r59113
private theorem h37_39 : Mixed 59108 59114 := mixed_join (b:=59113) h37_38 h38_39
private theorem h36_39 : Mixed 59107 59114 := mixed_join (b:=59108) h36_37 h37_39
private theorem h39_40 : Mixed 59114 59119 := g59113
private theorem h40_41 : Mixed 59119 59120 := r59119
private theorem h41_42 : Mixed 59120 59123 := g59119
private theorem h40_42 : Mixed 59119 59123 := mixed_join (b:=59120) h40_41 h41_42
private theorem h39_42 : Mixed 59114 59123 := mixed_join (b:=59119) h39_40 h40_42
private theorem h36_42 : Mixed 59107 59123 := mixed_join (b:=59114) h36_39 h39_42
private theorem h42_43 : Mixed 59123 59124 := r59123
private theorem h43_44 : Mixed 59124 59141 := g59123
private theorem h44_45 : Mixed 59141 59142 := r59141
private theorem h43_45 : Mixed 59124 59142 := mixed_join (b:=59141) h43_44 h44_45
private theorem h42_45 : Mixed 59123 59142 := mixed_join (b:=59124) h42_43 h43_45
private theorem h45_46 : Mixed 59142 59149 := g59141
private theorem h46_47 : Mixed 59149 59150 := r59149
private theorem h47_48 : Mixed 59150 59159 := g59149
private theorem h46_48 : Mixed 59149 59159 := mixed_join (b:=59150) h46_47 h47_48
private theorem h45_48 : Mixed 59142 59159 := mixed_join (b:=59149) h45_46 h46_48
private theorem h42_48 : Mixed 59123 59159 := mixed_join (b:=59142) h42_45 h45_48
private theorem h36_48 : Mixed 59107 59159 := mixed_join (b:=59123) h36_42 h42_48
private theorem h24_48 : Mixed 59053 59159 := mixed_join (b:=59107) h24_36 h36_48
private theorem h0_48 : Mixed 58963 59159 := mixed_join (b:=59053) h0_24 h24_48
private theorem h48_49 : Mixed 59159 59160 := r59159
private theorem h49_50 : Mixed 59160 59167 := g59159
private theorem h50_51 : Mixed 59167 59168 := r59167
private theorem h49_51 : Mixed 59160 59168 := mixed_join (b:=59167) h49_50 h50_51
private theorem h48_51 : Mixed 59159 59168 := mixed_join (b:=59160) h48_49 h49_51
private theorem h51_52 : Mixed 59168 59183 := g59167
private theorem h52_53 : Mixed 59183 59184 := r59183
private theorem h53_54 : Mixed 59184 59197 := g59183
private theorem h52_54 : Mixed 59183 59197 := mixed_join (b:=59184) h52_53 h53_54
private theorem h51_54 : Mixed 59168 59197 := mixed_join (b:=59183) h51_52 h52_54
private theorem h48_54 : Mixed 59159 59197 := mixed_join (b:=59168) h48_51 h51_54
private theorem h54_55 : Mixed 59197 59198 := r59197
private theorem h55_56 : Mixed 59198 59207 := g59197
private theorem h56_57 : Mixed 59207 59208 := r59207
private theorem h55_57 : Mixed 59198 59208 := mixed_join (b:=59207) h55_56 h56_57
private theorem h54_57 : Mixed 59197 59208 := mixed_join (b:=59198) h54_55 h55_57
private theorem h57_58 : Mixed 59208 59209 := g59207
private theorem h58_59 : Mixed 59209 59210 := r59209
private theorem h59_60 : Mixed 59210 59219 := g59209
private theorem h58_60 : Mixed 59209 59219 := mixed_join (b:=59210) h58_59 h59_60
private theorem h57_60 : Mixed 59208 59219 := mixed_join (b:=59209) h57_58 h58_60
private theorem h54_60 : Mixed 59197 59219 := mixed_join (b:=59208) h54_57 h57_60
private theorem h48_60 : Mixed 59159 59219 := mixed_join (b:=59197) h48_54 h54_60
private theorem h60_61 : Mixed 59219 59220 := r59219
private theorem h61_62 : Mixed 59220 59221 := g59219
private theorem h62_63 : Mixed 59221 59222 := r59221
private theorem h61_63 : Mixed 59220 59222 := mixed_join (b:=59221) h61_62 h62_63
private theorem h60_63 : Mixed 59219 59222 := mixed_join (b:=59220) h60_61 h61_63
private theorem h63_64 : Mixed 59222 59233 := g59221
private theorem h64_65 : Mixed 59233 59234 := r59233
private theorem h65_66 : Mixed 59234 59239 := g59233
private theorem h64_66 : Mixed 59233 59239 := mixed_join (b:=59234) h64_65 h65_66
private theorem h63_66 : Mixed 59222 59239 := mixed_join (b:=59233) h63_64 h64_66
private theorem h60_66 : Mixed 59219 59239 := mixed_join (b:=59222) h60_63 h63_66
private theorem h66_67 : Mixed 59239 59240 := r59239
private theorem h67_68 : Mixed 59240 59243 := g59239
private theorem h68_69 : Mixed 59243 59244 := r59243
private theorem h67_69 : Mixed 59240 59244 := mixed_join (b:=59243) h67_68 h68_69
private theorem h66_69 : Mixed 59239 59244 := mixed_join (b:=59240) h66_67 h67_69
private theorem h69_70 : Mixed 59244 59263 := g59243
private theorem h70_71 : Mixed 59263 59264 := r59263
private theorem h71_72 : Mixed 59264 59273 := g59263
private theorem h70_72 : Mixed 59263 59273 := mixed_join (b:=59264) h70_71 h71_72
private theorem h69_72 : Mixed 59244 59273 := mixed_join (b:=59263) h69_70 h70_72
private theorem h66_72 : Mixed 59239 59273 := mixed_join (b:=59244) h66_69 h69_72
private theorem h60_72 : Mixed 59219 59273 := mixed_join (b:=59239) h60_66 h66_72
private theorem h48_72 : Mixed 59159 59273 := mixed_join (b:=59219) h48_60 h60_72
private theorem h72_73 : Mixed 59273 59274 := r59273
private theorem h73_74 : Mixed 59274 59281 := g59273
private theorem h74_75 : Mixed 59281 59282 := r59281
private theorem h73_75 : Mixed 59274 59282 := mixed_join (b:=59281) h73_74 h74_75
private theorem h72_75 : Mixed 59273 59282 := mixed_join (b:=59274) h72_73 h73_75
private theorem h75_76 : Mixed 59282 59333 := g59281
private theorem h76_77 : Mixed 59333 59334 := r59333
private theorem h77_78 : Mixed 59334 59341 := g59333
private theorem h76_78 : Mixed 59333 59341 := mixed_join (b:=59334) h76_77 h77_78
private theorem h75_78 : Mixed 59282 59341 := mixed_join (b:=59333) h75_76 h76_78
private theorem h72_78 : Mixed 59273 59341 := mixed_join (b:=59282) h72_75 h75_78
private theorem h78_79 : Mixed 59341 59342 := r59341
private theorem h79_80 : Mixed 59342 59351 := g59341
private theorem h80_81 : Mixed 59351 59352 := r59351
private theorem h79_81 : Mixed 59342 59352 := mixed_join (b:=59351) h79_80 h80_81
private theorem h78_81 : Mixed 59341 59352 := mixed_join (b:=59342) h78_79 h79_81
private theorem h81_82 : Mixed 59352 59357 := g59351
private theorem h82_83 : Mixed 59357 59358 := r59357
private theorem h83_84 : Mixed 59358 59359 := g59357
private theorem h82_84 : Mixed 59357 59359 := mixed_join (b:=59358) h82_83 h83_84
private theorem h81_84 : Mixed 59352 59359 := mixed_join (b:=59357) h81_82 h82_84
private theorem h78_84 : Mixed 59341 59359 := mixed_join (b:=59352) h78_81 h81_84
private theorem h72_84 : Mixed 59273 59359 := mixed_join (b:=59341) h72_78 h78_84
private theorem h84_85 : Mixed 59359 59360 := r59359
private theorem h85_86 : Mixed 59360 59369 := g59359
private theorem h86_87 : Mixed 59369 59370 := r59369
private theorem h85_87 : Mixed 59360 59370 := mixed_join (b:=59369) h85_86 h86_87
private theorem h84_87 : Mixed 59359 59370 := mixed_join (b:=59360) h84_85 h85_87
private theorem h87_88 : Mixed 59370 59377 := g59369
private theorem h88_89 : Mixed 59377 59378 := r59377
private theorem h89_90 : Mixed 59378 59387 := g59377
private theorem h88_90 : Mixed 59377 59387 := mixed_join (b:=59378) h88_89 h89_90
private theorem h87_90 : Mixed 59370 59387 := mixed_join (b:=59377) h87_88 h88_90
private theorem h84_90 : Mixed 59359 59387 := mixed_join (b:=59370) h84_87 h87_90
private theorem h90_91 : Mixed 59387 59388 := r59387
private theorem h91_92 : Mixed 59388 59393 := g59387
private theorem h92_93 : Mixed 59393 59394 := r59393
private theorem h91_93 : Mixed 59388 59394 := mixed_join (b:=59393) h91_92 h92_93
private theorem h90_93 : Mixed 59387 59394 := mixed_join (b:=59388) h90_91 h91_93
private theorem h93_94 : Mixed 59394 59399 := g59393
private theorem h94_95 : Mixed 59399 59400 := r59399
private theorem h95_96 : Mixed 59400 59407 := g59399
private theorem h94_96 : Mixed 59399 59407 := mixed_join (b:=59400) h94_95 h95_96
private theorem h93_96 : Mixed 59394 59407 := mixed_join (b:=59399) h93_94 h94_96
private theorem h90_96 : Mixed 59387 59407 := mixed_join (b:=59394) h90_93 h93_96
private theorem h84_96 : Mixed 59359 59407 := mixed_join (b:=59387) h84_90 h90_96
private theorem h72_96 : Mixed 59273 59407 := mixed_join (b:=59359) h72_84 h84_96
private theorem h48_96 : Mixed 59159 59407 := mixed_join (b:=59273) h48_72 h72_96
private theorem h0_96 : Mixed 58963 59407 := mixed_join (b:=59159) h0_48 h48_96
public theorem rows : Mixed 58963 59407 := h0_96
end ButheNumeric.Rect.RectGroup126
