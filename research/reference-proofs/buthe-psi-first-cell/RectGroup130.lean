module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup130
private theorem s61043x0_1 : Sum (candidate 61043) 1 168 (-202) := checked (by decide +kernel)
private theorem p61043x0_1 : Sum (page 61043) 0 32 15079 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61043x1_2 : Sum (page 61043) 32 32 (-12152) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61043x2_3 : Sum (page 61043) 64 31 (-18348) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61043x1_3 : Sum (page 61043) 32 63 (-30500) := join (a:=32) (n:=32) (m:=31) (z:=(-12152)) (w:=(-18348)) p61043x1_2 p61043x2_3
private theorem p61043x0_3 : Sum (page 61043) 0 95 (-15421) := join (a:=0) (n:=32) (m:=63) (z:=15079) (w:=(-30500)) p61043x0_1 p61043x1_3
private theorem r61043 : Mixed 61043 61044 := rect_one (certify (K:=168) (blocks:=95) (s:=(-202)) (t:=(-15421)) (by decide +kernel) s61043x0_1 p61043x0_3 (by decide +kernel))
private theorem g61043 : Mixed 61044 61051 := from_sparse (skip_interval (n:=7) (w:=0x852080d8080a04) (by decide +kernel))
private theorem s61051x0_1 : Sum (candidate 61051) 1 168 (-187) := checked (by decide +kernel)
private theorem p61051x0_1 : Sum (page 61051) 0 32 15057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61051x1_2 : Sum (page 61051) 32 32 (-12164) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61051x2_3 : Sum (page 61051) 64 31 (-18329) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61051x1_3 : Sum (page 61051) 32 63 (-30493) := join (a:=32) (n:=32) (m:=31) (z:=(-12164)) (w:=(-18329)) p61051x1_2 p61051x2_3
private theorem p61051x0_3 : Sum (page 61051) 0 95 (-15436) := join (a:=0) (n:=32) (m:=63) (z:=15057) (w:=(-30493)) p61051x0_1 p61051x1_3
private theorem r61051 : Mixed 61051 61052 := rect_one (certify (K:=168) (blocks:=95) (s:=(-187)) (t:=(-15436)) (by decide +kernel) s61051x0_1 p61051x0_3 (by decide +kernel))
private theorem g61051 : Mixed 61052 61057 := from_sparse (skip_interval (n:=5) (w:=0x80028080604) (by decide +kernel))
private theorem s61057x0_1 : Sum (candidate 61057) 1 168 (-184) := checked (by decide +kernel)
private theorem p61057x0_1 : Sum (page 61057) 0 32 15057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61057x1_2 : Sum (page 61057) 32 32 (-12158) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61057x2_3 : Sum (page 61057) 64 31 (-18338) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61057x1_3 : Sum (page 61057) 32 63 (-30496) := join (a:=32) (n:=32) (m:=31) (z:=(-12158)) (w:=(-18338)) p61057x1_2 p61057x2_3
private theorem p61057x0_3 : Sum (page 61057) 0 95 (-15439) := join (a:=0) (n:=32) (m:=63) (z:=15057) (w:=(-30496)) p61057x0_1 p61057x1_3
private theorem r61057 : Mixed 61057 61058 := rect_one (certify (K:=168) (blocks:=95) (s:=(-184)) (t:=(-15439)) (by decide +kernel) s61057x0_1 p61057x0_3 (by decide +kernel))
private theorem g61057 : Mixed 61058 61091 := from_sparse (skip_interval (n:=33) (w:=0x2018801a0202810120208820ce020181032024e8400602568109e0204821c602038100602) (by decide +kernel))
private theorem s61091x0_1 : Sum (candidate 61091) 1 168 (-135) := checked (by decide +kernel)
private theorem p61091x0_1 : Sum (page 61091) 0 32 15072 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61091x1_2 : Sum (page 61091) 32 32 (-12165) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61091x2_3 : Sum (page 61091) 64 31 (-18395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61091x1_3 : Sum (page 61091) 32 63 (-30560) := join (a:=32) (n:=32) (m:=31) (z:=(-12165)) (w:=(-18395)) p61091x1_2 p61091x2_3
private theorem p61091x0_3 : Sum (page 61091) 0 95 (-15488) := join (a:=0) (n:=32) (m:=63) (z:=15072) (w:=(-30560)) p61091x0_1 p61091x1_3
private theorem r61091 : Mixed 61091 61092 := rect_one (certify (K:=168) (blocks:=95) (s:=(-135)) (t:=(-15488)) (by decide +kernel) s61091x0_1 p61091x0_3 (by decide +kernel))
private theorem g61091 : Mixed 61092 61099 := from_sparse (skip_interval (n:=7) (w:=0x8d608018098e04) (by decide +kernel))
private theorem s61099x0_1 : Sum (candidate 61099) 1 168 (-205) := checked (by decide +kernel)
private theorem p61099x0_1 : Sum (page 61099) 0 32 15123 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61099x1_2 : Sum (page 61099) 32 32 (-12154) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61099x2_3 : Sum (page 61099) 64 31 (-18387) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61099x1_3 : Sum (page 61099) 32 63 (-30541) := join (a:=32) (n:=32) (m:=31) (z:=(-12154)) (w:=(-18387)) p61099x1_2 p61099x2_3
private theorem p61099x0_3 : Sum (page 61099) 0 95 (-15418) := join (a:=0) (n:=32) (m:=63) (z:=15123) (w:=(-30541)) p61099x0_1 p61099x1_3
private theorem r61099 : Mixed 61099 61100 := rect_one (certify (K:=168) (blocks:=95) (s:=(-205)) (t:=(-15418)) (by decide +kernel) s61099x0_1 p61099x0_3 (by decide +kernel))
private theorem g61099 : Mixed 61100 61121 := from_sparse (skip_interval (n:=21) (w:=0x40048080e040280806080b8086a04018080a10188083604) (by decide +kernel))
private theorem s61121x0_1 : Sum (candidate 61121) 1 168 (-195) := checked (by decide +kernel)
private theorem p61121x0_1 : Sum (page 61121) 0 32 15058 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61121x1_2 : Sum (page 61121) 32 32 (-12163) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61121x2_3 : Sum (page 61121) 64 31 (-18323) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61121x1_3 : Sum (page 61121) 32 63 (-30486) := join (a:=32) (n:=32) (m:=31) (z:=(-12163)) (w:=(-18323)) p61121x1_2 p61121x2_3
private theorem p61121x0_3 : Sum (page 61121) 0 95 (-15428) := join (a:=0) (n:=32) (m:=63) (z:=15058) (w:=(-30486)) p61121x0_1 p61121x1_3
private theorem r61121 : Mixed 61121 61122 := rect_one (certify (K:=168) (blocks:=95) (s:=(-195)) (t:=(-15428)) (by decide +kernel) s61121x0_1 p61121x0_3 (by decide +kernel))
private theorem g61121 : Mixed 61122 61129 := from_sparse (skip_interval (n:=7) (w:=0x201602018102602) (by decide +kernel))
private theorem s61129x0_1 : Sum (candidate 61129) 1 168 (-205) := checked (by decide +kernel)
private theorem p61129x0_1 : Sum (page 61129) 0 32 15046 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61129x1_2 : Sum (page 61129) 32 32 (-12153) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61129x2_3 : Sum (page 61129) 64 31 (-18311) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61129x1_3 : Sum (page 61129) 32 63 (-30464) := join (a:=32) (n:=32) (m:=31) (z:=(-12153)) (w:=(-18311)) p61129x1_2 p61129x2_3
private theorem p61129x0_3 : Sum (page 61129) 0 95 (-15418) := join (a:=0) (n:=32) (m:=63) (z:=15046) (w:=(-30464)) p61129x0_1 p61129x1_3
private theorem r61129 : Mixed 61129 61130 := rect_one (certify (K:=168) (blocks:=95) (s:=(-205)) (t:=(-15418)) (by decide +kernel) s61129x0_1 p61129x0_3 (by decide +kernel))
private theorem g61129 : Mixed 61130 61141 := from_sparse (skip_interval (n:=11) (w:=0x101a02048400a02388100602) (by decide +kernel))
private theorem s61141x0_1 : Sum (candidate 61141) 1 168 (-257) := checked (by decide +kernel)
private theorem p61141x0_1 : Sum (page 61141) 0 32 15039 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61141x1_2 : Sum (page 61141) 32 32 (-12124) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61141x2_3 : Sum (page 61141) 64 31 (-18281) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61141x1_3 : Sum (page 61141) 32 63 (-30405) := join (a:=32) (n:=32) (m:=31) (z:=(-12124)) (w:=(-18281)) p61141x1_2 p61141x2_3
private theorem p61141x0_3 : Sum (page 61141) 0 95 (-15366) := join (a:=0) (n:=32) (m:=63) (z:=15039) (w:=(-30405)) p61141x0_1 p61141x1_3
private theorem r61141 : Mixed 61141 61142 := rect_one (certify (K:=168) (blocks:=95) (s:=(-257)) (t:=(-15366)) (by decide +kernel) s61141x0_1 p61141x0_3 (by decide +kernel))
private theorem g61141 : Mixed 61142 61151 := from_sparse (skip_interval (n:=9) (w:=0x2018105e02028200602) (by decide +kernel))
private theorem s61151x0_1 : Sum (candidate 61151) 1 168 (-281) := checked (by decide +kernel)
private theorem p61151x0_1 : Sum (page 61151) 0 32 15046 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61151x1_2 : Sum (page 61151) 32 32 (-12088) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61151x2_3 : Sum (page 61151) 64 31 (-18300) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61151x1_3 : Sum (page 61151) 32 63 (-30388) := join (a:=32) (n:=32) (m:=31) (z:=(-12088)) (w:=(-18300)) p61151x1_2 p61151x2_3
private theorem p61151x0_3 : Sum (page 61151) 0 95 (-15342) := join (a:=0) (n:=32) (m:=63) (z:=15046) (w:=(-30388)) p61151x0_1 p61151x1_3
private theorem r61151 : Mixed 61151 61152 := rect_one (certify (K:=168) (blocks:=95) (s:=(-281)) (t:=(-15342)) (by decide +kernel) s61151x0_1 p61151x0_3 (by decide +kernel))
private theorem g61151 : Mixed 61152 61153 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s61153x0_1 : Sum (candidate 61153) 1 168 (-256) := checked (by decide +kernel)
private theorem p61153x0_1 : Sum (page 61153) 0 32 15048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61153x1_2 : Sum (page 61153) 32 32 (-12126) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61153x2_3 : Sum (page 61153) 64 31 (-18289) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61153x1_3 : Sum (page 61153) 32 63 (-30415) := join (a:=32) (n:=32) (m:=31) (z:=(-12126)) (w:=(-18289)) p61153x1_2 p61153x2_3
private theorem p61153x0_3 : Sum (page 61153) 0 95 (-15367) := join (a:=0) (n:=32) (m:=63) (z:=15048) (w:=(-30415)) p61153x0_1 p61153x1_3
private theorem r61153 : Mixed 61153 61154 := rect_one (certify (K:=168) (blocks:=95) (s:=(-256)) (t:=(-15367)) (by decide +kernel) s61153x0_1 p61153x0_3 (by decide +kernel))
private theorem g61153 : Mixed 61154 61169 := from_sparse (skip_interval (n:=15) (w:=0x400602028103e02018200e020b810a202) (by decide +kernel))
private theorem s61169x0_1 : Sum (candidate 61169) 1 168 (-212) := checked (by decide +kernel)
private theorem p61169x0_1 : Sum (page 61169) 0 32 15050 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61169x1_2 : Sum (page 61169) 32 32 (-12141) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61169x2_3 : Sum (page 61169) 64 31 (-18320) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61169x1_3 : Sum (page 61169) 32 63 (-30461) := join (a:=32) (n:=32) (m:=31) (z:=(-12141)) (w:=(-18320)) p61169x1_2 p61169x2_3
private theorem p61169x0_3 : Sum (page 61169) 0 95 (-15411) := join (a:=0) (n:=32) (m:=63) (z:=15050) (w:=(-30461)) p61169x0_1 p61169x1_3
private theorem r61169 : Mixed 61169 61170 := rect_one (certify (K:=168) (blocks:=95) (s:=(-212)) (t:=(-15411)) (by decide +kernel) s61169x0_1 p61169x0_3 (by decide +kernel))
private theorem g61169 : Mixed 61170 61211 := from_sparse (skip_interval (n:=41) (w:=0x20d820c202028100602188402602018100a02058201202158100e0201bbc2202608100602418203202048101602) (by decide +kernel))
private theorem s61211x0_1 : Sum (candidate 61211) 1 167 (-180) := checked (by decide +kernel)
private theorem p61211x0_1 : Sum (page 61211) 0 32 15059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61211x1_2 : Sum (page 61211) 32 32 (-12124) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61211x2_3 : Sum (page 61211) 64 31 (-18285) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61211x1_3 : Sum (page 61211) 32 63 (-30409) := join (a:=32) (n:=32) (m:=31) (z:=(-12124)) (w:=(-18285)) p61211x1_2 p61211x2_3
private theorem p61211x0_3 : Sum (page 61211) 0 95 (-15350) := join (a:=0) (n:=32) (m:=63) (z:=15059) (w:=(-30409)) p61211x0_1 p61211x1_3
private theorem r61211 : Mixed 61211 61212 := rect_one (certify (K:=167) (blocks:=95) (s:=(-180)) (t:=(-15350)) (by decide +kernel) s61211x0_1 p61211x0_3 (by decide +kernel))
private theorem g61211 : Mixed 61212 61223 := from_sparse (skip_interval (n:=11) (w:=0x806040e8081a20018085204) (by decide +kernel))
private theorem s61223x0_1 : Sum (candidate 61223) 1 167 (-138) := checked (by decide +kernel)
private theorem p61223x0_1 : Sum (page 61223) 0 32 15067 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61223x1_2 : Sum (page 61223) 32 32 (-12128) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61223x2_3 : Sum (page 61223) 64 31 (-18331) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61223x1_3 : Sum (page 61223) 32 63 (-30459) := join (a:=32) (n:=32) (m:=31) (z:=(-12128)) (w:=(-18331)) p61223x1_2 p61223x2_3
private theorem p61223x0_3 : Sum (page 61223) 0 95 (-15392) := join (a:=0) (n:=32) (m:=63) (z:=15067) (w:=(-30459)) p61223x0_1 p61223x1_3
private theorem r61223 : Mixed 61223 61224 := rect_one (certify (K:=167) (blocks:=95) (s:=(-138)) (t:=(-15392)) (by decide +kernel) s61223x0_1 p61223x0_3 (by decide +kernel))
private theorem g61223 : Mixed 61224 61231 := from_sparse (skip_interval (n:=7) (w:=0x80e04048083208) (by decide +kernel))
private theorem s61231x0_1 : Sum (candidate 61231) 1 167 (-112) := checked (by decide +kernel)
private theorem p61231x0_1 : Sum (page 61231) 0 32 15071 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61231x1_2 : Sum (page 61231) 32 32 (-12135) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61231x2_3 : Sum (page 61231) 64 31 (-18354) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61231x1_3 : Sum (page 61231) 32 63 (-30489) := join (a:=32) (n:=32) (m:=31) (z:=(-12135)) (w:=(-18354)) p61231x1_2 p61231x2_3
private theorem p61231x0_3 : Sum (page 61231) 0 95 (-15418) := join (a:=0) (n:=32) (m:=63) (z:=15071) (w:=(-30489)) p61231x0_1 p61231x1_3
private theorem r61231 : Mixed 61231 61232 := rect_one (certify (K:=167) (blocks:=95) (s:=(-112)) (t:=(-15418)) (by decide +kernel) s61231x0_1 p61231x0_3 (by decide +kernel))
private theorem g61231 : Mixed 61232 61253 := from_sparse (skip_interval (n:=21) (w:=0x4018082e40248081204038085e08018081604028080610) (by decide +kernel))
private theorem s61253x0_1 : Sum (candidate 61253) 1 167 (-158) := checked (by decide +kernel)
private theorem p61253x0_1 : Sum (page 61253) 0 32 15051 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61253x1_2 : Sum (page 61253) 32 32 (-12101) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61253x2_3 : Sum (page 61253) 64 31 (-18322) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61253x1_3 : Sum (page 61253) 32 63 (-30423) := join (a:=32) (n:=32) (m:=31) (z:=(-12101)) (w:=(-18322)) p61253x1_2 p61253x2_3
private theorem p61253x0_3 : Sum (page 61253) 0 95 (-15372) := join (a:=0) (n:=32) (m:=63) (z:=15051) (w:=(-30423)) p61253x0_1 p61253x1_3
private theorem r61253 : Mixed 61253 61254 := rect_one (certify (K:=167) (blocks:=95) (s:=(-158)) (t:=(-15372)) (by decide +kernel) s61253x0_1 p61253x0_3 (by decide +kernel))
private theorem g61253 : Mixed 61254 61261 := from_sparse (skip_interval (n:=7) (w:=0x101602018200a02) (by decide +kernel))
private theorem s61261x0_1 : Sum (candidate 61261) 1 167 (-206) := checked (by decide +kernel)
private theorem p61261x0_1 : Sum (page 61261) 0 32 15057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61261x1_2 : Sum (page 61261) 32 32 (-12067) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61261x2_3 : Sum (page 61261) 64 31 (-18314) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61261x1_3 : Sum (page 61261) 32 63 (-30381) := join (a:=32) (n:=32) (m:=31) (z:=(-12067)) (w:=(-18314)) p61261x1_2 p61261x2_3
private theorem p61261x0_3 : Sum (page 61261) 0 95 (-15324) := join (a:=0) (n:=32) (m:=63) (z:=15057) (w:=(-30381)) p61261x0_1 p61261x1_3
private theorem r61261 : Mixed 61261 61262 := rect_one (certify (K:=167) (blocks:=95) (s:=(-206)) (t:=(-15324)) (by decide +kernel) s61261x0_1 p61261x0_3 (by decide +kernel))
private theorem g61261 : Mixed 61262 61283 := from_sparse (skip_interval (n:=21) (w:=0x204881d2020e8100602238200e02018118a02028403602) (by decide +kernel))
private theorem s61283x0_1 : Sum (candidate 61283) 1 167 (-270) := checked (by decide +kernel)
private theorem p61283x0_1 : Sum (page 61283) 0 32 14982 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61283x1_2 : Sum (page 61283) 32 32 (-11977) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61283x2_3 : Sum (page 61283) 64 31 (-18265) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61283x1_3 : Sum (page 61283) 32 63 (-30242) := join (a:=32) (n:=32) (m:=31) (z:=(-11977)) (w:=(-18265)) p61283x1_2 p61283x2_3
private theorem p61283x0_3 : Sum (page 61283) 0 95 (-15260) := join (a:=0) (n:=32) (m:=63) (z:=14982) (w:=(-30242)) p61283x0_1 p61283x1_3
private theorem r61283 : Mixed 61283 61284 := rect_one (certify (K:=167) (blocks:=95) (s:=(-270)) (t:=(-15260)) (by decide +kernel) s61283x0_1 p61283x0_3 (by decide +kernel))
private theorem g61283 : Mixed 61284 61291 := from_sparse (skip_interval (n:=7) (w:=0x94e08018080a04) (by decide +kernel))
private theorem s61291x0_1 : Sum (candidate 61291) 1 167 (-257) := checked (by decide +kernel)
private theorem p61291x0_1 : Sum (page 61291) 0 32 15021 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61291x1_2 : Sum (page 61291) 32 32 (-12034) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61291x2_3 : Sum (page 61291) 64 31 (-18260) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61291x1_3 : Sum (page 61291) 32 63 (-30294) := join (a:=32) (n:=32) (m:=31) (z:=(-12034)) (w:=(-18260)) p61291x1_2 p61291x2_3
private theorem p61291x0_3 : Sum (page 61291) 0 95 (-15273) := join (a:=0) (n:=32) (m:=63) (z:=15021) (w:=(-30294)) p61291x0_1 p61291x1_3
private theorem r61291 : Mixed 61291 61292 := rect_one (certify (K:=167) (blocks:=95) (s:=(-257)) (t:=(-15273)) (by decide +kernel) s61291x0_1 p61291x0_3 (by decide +kernel))
private theorem g61291 : Mixed 61292 61297 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s61297x0_1 : Sum (candidate 61297) 1 167 (-240) := checked (by decide +kernel)
private theorem p61297x0_1 : Sum (page 61297) 0 32 14995 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61297x1_2 : Sum (page 61297) 32 32 (-12030) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61297x2_3 : Sum (page 61297) 64 31 (-18255) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61297x1_3 : Sum (page 61297) 32 63 (-30285) := join (a:=32) (n:=32) (m:=31) (z:=(-12030)) (w:=(-18255)) p61297x1_2 p61297x2_3
private theorem p61297x0_3 : Sum (page 61297) 0 95 (-15290) := join (a:=0) (n:=32) (m:=63) (z:=14995) (w:=(-30285)) p61297x0_1 p61297x1_3
private theorem r61297 : Mixed 61297 61298 := rect_one (certify (K:=167) (blocks:=95) (s:=(-240)) (t:=(-15290)) (by decide +kernel) s61297x0_1 p61297x0_3 (by decide +kernel))
private theorem g61297 : Mixed 61298 61331 := from_sparse (skip_interval (n:=33) (w:=0x2018400e020c8100602068202202288100a0203a00060212810ca020182016021d8101202) (by decide +kernel))
private theorem s61331x0_1 : Sum (candidate 61331) 1 167 (-129) := checked (by decide +kernel)
private theorem p61331x0_1 : Sum (page 61331) 0 32 15055 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61331x1_2 : Sum (page 61331) 32 32 (-12210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61331x2_3 : Sum (page 61331) 64 31 (-18246) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61331x1_3 : Sum (page 61331) 32 63 (-30456) := join (a:=32) (n:=32) (m:=31) (z:=(-12210)) (w:=(-18246)) p61331x1_2 p61331x2_3
private theorem p61331x0_3 : Sum (page 61331) 0 95 (-15401) := join (a:=0) (n:=32) (m:=63) (z:=15055) (w:=(-30456)) p61331x0_1 p61331x1_3
private theorem r61331 : Mixed 61331 61332 := rect_one (certify (K:=167) (blocks:=95) (s:=(-129)) (t:=(-15401)) (by decide +kernel) s61331x0_1 p61331x0_3 (by decide +kernel))
private theorem g61331 : Mixed 61332 61333 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s61333x0_1 : Sum (candidate 61333) 1 167 (-118) := checked (by decide +kernel)
private theorem p61333x0_1 : Sum (page 61333) 0 32 15047 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61333x1_2 : Sum (page 61333) 32 32 (-12217) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61333x2_3 : Sum (page 61333) 64 31 (-18242) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61333x1_3 : Sum (page 61333) 32 63 (-30459) := join (a:=32) (n:=32) (m:=31) (z:=(-12217)) (w:=(-18242)) p61333x1_2 p61333x2_3
private theorem p61333x0_3 : Sum (page 61333) 0 95 (-15412) := join (a:=0) (n:=32) (m:=63) (z:=15047) (w:=(-30459)) p61333x0_1 p61333x1_3
private theorem r61333 : Mixed 61333 61334 := rect_one (certify (K:=167) (blocks:=95) (s:=(-118)) (t:=(-15412)) (by decide +kernel) s61333x0_1 p61333x0_3 (by decide +kernel))
private theorem g61333 : Mixed 61334 61339 := from_sparse (skip_interval (n:=5) (w:=0x2298201202) (by decide +kernel))
private theorem s61339x0_1 : Sum (candidate 61339) 1 167 (-165) := checked (by decide +kernel)
private theorem p61339x0_1 : Sum (page 61339) 0 32 15063 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61339x1_2 : Sum (page 61339) 32 32 (-12196) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61339x2_3 : Sum (page 61339) 64 31 (-18232) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61339x1_3 : Sum (page 61339) 32 63 (-30428) := join (a:=32) (n:=32) (m:=31) (z:=(-12196)) (w:=(-18232)) p61339x1_2 p61339x2_3
private theorem p61339x0_3 : Sum (page 61339) 0 95 (-15365) := join (a:=0) (n:=32) (m:=63) (z:=15063) (w:=(-30428)) p61339x0_1 p61339x1_3
private theorem r61339 : Mixed 61339 61340 := rect_one (certify (K:=167) (blocks:=95) (s:=(-165)) (t:=(-15365)) (by decide +kernel) s61339x0_1 p61339x0_3 (by decide +kernel))
private theorem g61339 : Mixed 61340 61343 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s61343x0_1 : Sum (candidate 61343) 1 167 (-152) := checked (by decide +kernel)
private theorem p61343x0_1 : Sum (page 61343) 0 32 15028 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61343x1_2 : Sum (page 61343) 32 32 (-12185) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61343x2_3 : Sum (page 61343) 64 31 (-18221) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61343x1_3 : Sum (page 61343) 32 63 (-30406) := join (a:=32) (n:=32) (m:=31) (z:=(-12185)) (w:=(-18221)) p61343x1_2 p61343x2_3
private theorem p61343x0_3 : Sum (page 61343) 0 95 (-15378) := join (a:=0) (n:=32) (m:=63) (z:=15028) (w:=(-30406)) p61343x0_1 p61343x1_3
private theorem r61343 : Mixed 61343 61344 := rect_one (certify (K:=167) (blocks:=95) (s:=(-152)) (t:=(-15378)) (by decide +kernel) s61343x0_1 p61343x0_3 (by decide +kernel))
private theorem g61343 : Mixed 61344 61357 := from_sparse (skip_interval (n:=13) (w:=0x4028081208098083e04018080a20) (by decide +kernel))
private theorem s61357x0_1 : Sum (candidate 61357) 1 167 (-163) := checked (by decide +kernel)
private theorem p61357x0_1 : Sum (page 61357) 0 32 15002 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61357x1_2 : Sum (page 61357) 32 32 (-12132) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61357x2_3 : Sum (page 61357) 64 31 (-18237) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61357x1_3 : Sum (page 61357) 32 63 (-30369) := join (a:=32) (n:=32) (m:=31) (z:=(-12132)) (w:=(-18237)) p61357x1_2 p61357x2_3
private theorem p61357x0_3 : Sum (page 61357) 0 95 (-15367) := join (a:=0) (n:=32) (m:=63) (z:=15002) (w:=(-30369)) p61357x0_1 p61357x1_3
private theorem r61357 : Mixed 61357 61358 := rect_one (certify (K:=167) (blocks:=95) (s:=(-163)) (t:=(-15367)) (by decide +kernel) s61357x0_1 p61357x0_3 (by decide +kernel))
private theorem g61357 : Mixed 61358 61363 := from_sparse (skip_interval (n:=5) (w:=0x2158400602) (by decide +kernel))
private theorem s61363x0_1 : Sum (candidate 61363) 1 167 (-142) := checked (by decide +kernel)
private theorem p61363x0_1 : Sum (page 61363) 0 32 15005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61363x1_2 : Sum (page 61363) 32 32 (-12143) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61363x2_3 : Sum (page 61363) 64 31 (-18250) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61363x1_3 : Sum (page 61363) 32 63 (-30393) := join (a:=32) (n:=32) (m:=31) (z:=(-12143)) (w:=(-18250)) p61363x1_2 p61363x2_3
private theorem p61363x0_3 : Sum (page 61363) 0 95 (-15388) := join (a:=0) (n:=32) (m:=63) (z:=15005) (w:=(-30393)) p61363x0_1 p61363x1_3
private theorem r61363 : Mixed 61363 61364 := rect_one (certify (K:=167) (blocks:=95) (s:=(-142)) (t:=(-15388)) (by decide +kernel) s61363x0_1 p61363x0_3 (by decide +kernel))
private theorem g61363 : Mixed 61364 61379 := from_sparse (skip_interval (n:=15) (w:=0x806403e8081a040d8080e08368080604) (by decide +kernel))
private theorem s61379x0_1 : Sum (candidate 61379) 1 167 (-116) := checked (by decide +kernel)
private theorem p61379x0_1 : Sum (page 61379) 0 32 14969 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61379x1_2 : Sum (page 61379) 32 32 (-12114) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61379x2_3 : Sum (page 61379) 64 31 (-18269) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61379x1_3 : Sum (page 61379) 32 63 (-30383) := join (a:=32) (n:=32) (m:=31) (z:=(-12114)) (w:=(-18269)) p61379x1_2 p61379x2_3
private theorem p61379x0_3 : Sum (page 61379) 0 95 (-15414) := join (a:=0) (n:=32) (m:=63) (z:=14969) (w:=(-30383)) p61379x0_1 p61379x1_3
private theorem r61379 : Mixed 61379 61380 := rect_one (certify (K:=167) (blocks:=95) (s:=(-116)) (t:=(-15414)) (by decide +kernel) s61379x0_1 p61379x0_3 (by decide +kernel))
private theorem g61379 : Mixed 61380 61381 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s61381x0_1 : Sum (candidate 61381) 1 167 (-131) := checked (by decide +kernel)
private theorem p61381x0_1 : Sum (page 61381) 0 32 14969 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61381x1_2 : Sum (page 61381) 32 32 (-12106) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61381x2_3 : Sum (page 61381) 64 31 (-18262) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61381x1_3 : Sum (page 61381) 32 63 (-30368) := join (a:=32) (n:=32) (m:=31) (z:=(-12106)) (w:=(-18262)) p61381x1_2 p61381x2_3
private theorem p61381x0_3 : Sum (page 61381) 0 95 (-15399) := join (a:=0) (n:=32) (m:=63) (z:=14969) (w:=(-30368)) p61381x0_1 p61381x1_3
private theorem r61381 : Mixed 61381 61382 := rect_one (certify (K:=167) (blocks:=95) (s:=(-131)) (t:=(-15399)) (by decide +kernel) s61381x0_1 p61381x0_3 (by decide +kernel))
private theorem g61381 : Mixed 61382 61403 := from_sparse (skip_interval (n:=21) (w:=0x2018201a02598100602248401602048102202028200602) (by decide +kernel))
private theorem s61403x0_1 : Sum (candidate 61403) 1 167 (-113) := checked (by decide +kernel)
private theorem p61403x0_1 : Sum (page 61403) 0 32 14964 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61403x1_2 : Sum (page 61403) 32 32 (-12122) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61403x2_3 : Sum (page 61403) 64 31 (-18259) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61403x1_3 : Sum (page 61403) 32 63 (-30381) := join (a:=32) (n:=32) (m:=31) (z:=(-12122)) (w:=(-18259)) p61403x1_2 p61403x2_3
private theorem p61403x0_3 : Sum (page 61403) 0 95 (-15417) := join (a:=0) (n:=32) (m:=63) (z:=14964) (w:=(-30381)) p61403x0_1 p61403x1_3
private theorem r61403 : Mixed 61403 61404 := rect_one (certify (K:=167) (blocks:=95) (s:=(-113)) (t:=(-15417)) (by decide +kernel) s61403x0_1 p61403x0_3 (by decide +kernel))
private theorem g61403 : Mixed 61404 61409 := from_sparse (skip_interval (n:=5) (w:=0x20048080a04) (by decide +kernel))
private theorem s61409x0_1 : Sum (candidate 61409) 1 167 (-127) := checked (by decide +kernel)
private theorem p61409x0_1 : Sum (page 61409) 0 32 14948 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61409x1_2 : Sum (page 61409) 32 32 (-12062) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61409x2_3 : Sum (page 61409) 64 31 (-18289) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61409x1_3 : Sum (page 61409) 32 63 (-30351) := join (a:=32) (n:=32) (m:=31) (z:=(-12062)) (w:=(-18289)) p61409x1_2 p61409x2_3
private theorem p61409x0_3 : Sum (page 61409) 0 95 (-15403) := join (a:=0) (n:=32) (m:=63) (z:=14948) (w:=(-30351)) p61409x0_1 p61409x1_3
private theorem r61409 : Mixed 61409 61410 := rect_one (certify (K:=167) (blocks:=95) (s:=(-127)) (t:=(-15403)) (by decide +kernel) s61409x0_1 p61409x0_3 (by decide +kernel))
private theorem g61409 : Mixed 61410 61417 := from_sparse (skip_interval (n:=7) (w:=0x200a02018100e02) (by decide +kernel))
private theorem s61417x0_1 : Sum (candidate 61417) 1 167 (-121) := checked (by decide +kernel)
private theorem p61417x0_1 : Sum (page 61417) 0 32 14954 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61417x1_2 : Sum (page 61417) 32 32 (-12080) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61417x2_3 : Sum (page 61417) 64 31 (-18283) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61417x1_3 : Sum (page 61417) 32 63 (-30363) := join (a:=32) (n:=32) (m:=31) (z:=(-12080)) (w:=(-18283)) p61417x1_2 p61417x2_3
private theorem p61417x0_3 : Sum (page 61417) 0 95 (-15409) := join (a:=0) (n:=32) (m:=63) (z:=14954) (w:=(-30363)) p61417x0_1 p61417x1_3
private theorem r61417 : Mixed 61417 61418 := rect_one (certify (K:=167) (blocks:=95) (s:=(-121)) (t:=(-15409)) (by decide +kernel) s61417x0_1 p61417x0_3 (by decide +kernel))
private theorem g61417 : Mixed 61418 61441 := from_sparse (skip_interval (n:=23) (w:=0x3c0e02018100a020b82006021781026020d841de02088100602) (by decide +kernel))
private theorem s61441x0_1 : Sum (candidate 61441) 1 167 (-260) := checked (by decide +kernel)
private theorem p61441x0_1 : Sum (page 61441) 0 32 15031 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61441x1_2 : Sum (page 61441) 32 32 (-12051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61441x2_3 : Sum (page 61441) 64 31 (-18250) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61441x1_3 : Sum (page 61441) 32 63 (-30301) := join (a:=32) (n:=32) (m:=31) (z:=(-12051)) (w:=(-18250)) p61441x1_2 p61441x2_3
private theorem p61441x0_3 : Sum (page 61441) 0 95 (-15270) := join (a:=0) (n:=32) (m:=63) (z:=15031) (w:=(-30301)) p61441x0_1 p61441x1_3
private theorem r61441 : Mixed 61441 61442 := rect_one (certify (K:=167) (blocks:=95) (s:=(-260)) (t:=(-15270)) (by decide +kernel) s61441x0_1 p61441x0_3 (by decide +kernel))
private theorem g61441 : Mixed 61442 61463 := from_sparse (skip_interval (n:=21) (w:=0x2048105202058400602038101a02018205602028101202) (by decide +kernel))
private theorem s61463x0_1 : Sum (candidate 61463) 1 167 (-308) := checked (by decide +kernel)
private theorem p61463x0_1 : Sum (page 61463) 0 32 15018 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61463x1_2 : Sum (page 61463) 32 32 (-12028) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61463x2_3 : Sum (page 61463) 64 31 (-18212) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61463x1_3 : Sum (page 61463) 32 63 (-30240) := join (a:=32) (n:=32) (m:=31) (z:=(-12028)) (w:=(-18212)) p61463x1_2 p61463x2_3
private theorem p61463x0_3 : Sum (page 61463) 0 95 (-15222) := join (a:=0) (n:=32) (m:=63) (z:=15018) (w:=(-30240)) p61463x0_1 p61463x1_3
private theorem r61463 : Mixed 61463 61464 := rect_one (certify (K:=167) (blocks:=95) (s:=(-308)) (t:=(-15222)) (by decide +kernel) s61463x0_1 p61463x0_3 (by decide +kernel))
private theorem g61463 : Mixed 61464 61469 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s61469x0_1 : Sum (candidate 61469) 1 167 (-267) := checked (by decide +kernel)
private theorem p61469x0_1 : Sum (page 61469) 0 32 14989 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61469x1_2 : Sum (page 61469) 32 32 (-12033) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61469x2_3 : Sum (page 61469) 64 31 (-18219) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61469x1_3 : Sum (page 61469) 32 63 (-30252) := join (a:=32) (n:=32) (m:=31) (z:=(-12033)) (w:=(-18219)) p61469x1_2 p61469x2_3
private theorem p61469x0_3 : Sum (page 61469) 0 95 (-15263) := join (a:=0) (n:=32) (m:=63) (z:=14989) (w:=(-30252)) p61469x0_1 p61469x1_3
private theorem r61469 : Mixed 61469 61470 := rect_one (certify (K:=167) (blocks:=95) (s:=(-267)) (t:=(-15263)) (by decide +kernel) s61469x0_1 p61469x0_3 (by decide +kernel))
private theorem g61469 : Mixed 61470 61471 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s61471x0_1 : Sum (candidate 61471) 1 167 (-245) := checked (by decide +kernel)
private theorem p61471x0_1 : Sum (page 61471) 0 32 14960 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61471x1_2 : Sum (page 61471) 32 32 (-12027) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61471x2_3 : Sum (page 61471) 64 31 (-18218) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61471x1_3 : Sum (page 61471) 32 63 (-30245) := join (a:=32) (n:=32) (m:=31) (z:=(-12027)) (w:=(-18218)) p61471x1_2 p61471x2_3
private theorem p61471x0_3 : Sum (page 61471) 0 95 (-15285) := join (a:=0) (n:=32) (m:=63) (z:=14960) (w:=(-30245)) p61471x0_1 p61471x1_3
private theorem r61471 : Mixed 61471 61472 := rect_one (certify (K:=167) (blocks:=95) (s:=(-245)) (t:=(-15285)) (by decide +kernel) s61471x0_1 p61471x0_3 (by decide +kernel))
private theorem g61471 : Mixed 61472 61483 := from_sparse (skip_interval (n:=11) (w:=0x80e08798081a040c8080620) (by decide +kernel))
private theorem s61483x0_1 : Sum (candidate 61483) 1 167 (-246) := checked (by decide +kernel)
private theorem p61483x0_1 : Sum (page 61483) 0 32 14962 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61483x1_2 : Sum (page 61483) 32 32 (-11973) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61483x2_3 : Sum (page 61483) 64 31 (-18273) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61483x1_3 : Sum (page 61483) 32 63 (-30246) := join (a:=32) (n:=32) (m:=31) (z:=(-11973)) (w:=(-18273)) p61483x1_2 p61483x2_3
private theorem p61483x0_3 : Sum (page 61483) 0 95 (-15284) := join (a:=0) (n:=32) (m:=63) (z:=14962) (w:=(-30246)) p61483x0_1 p61483x1_3
private theorem r61483 : Mixed 61483 61484 := rect_one (certify (K:=167) (blocks:=95) (s:=(-246)) (t:=(-15284)) (by decide +kernel) s61483x0_1 p61483x0_3 (by decide +kernel))
private theorem g61483 : Mixed 61484 61487 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s61487x0_1 : Sum (candidate 61487) 1 167 (-264) := checked (by decide +kernel)
private theorem p61487x0_1 : Sum (page 61487) 0 32 14973 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61487x1_2 : Sum (page 61487) 32 32 (-11982) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61487x2_3 : Sum (page 61487) 64 31 (-18257) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61487x1_3 : Sum (page 61487) 32 63 (-30239) := join (a:=32) (n:=32) (m:=31) (z:=(-11982)) (w:=(-18257)) p61487x1_2 p61487x2_3
private theorem p61487x0_3 : Sum (page 61487) 0 95 (-15266) := join (a:=0) (n:=32) (m:=63) (z:=14973) (w:=(-30239)) p61487x0_1 p61487x1_3
private theorem r61487 : Mixed 61487 61488 := rect_one (certify (K:=167) (blocks:=95) (s:=(-264)) (t:=(-15266)) (by decide +kernel) s61487x0_1 p61487x0_3 (by decide +kernel))
private theorem g61487 : Mixed 61488 61493 := from_sparse (skip_interval (n:=5) (w:=0x4018082210) (by decide +kernel))
private theorem s61493x0_1 : Sum (candidate 61493) 1 167 (-258) := checked (by decide +kernel)
private theorem p61493x0_1 : Sum (page 61493) 0 32 14971 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61493x1_2 : Sum (page 61493) 32 32 (-12015) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61493x2_3 : Sum (page 61493) 64 31 (-18228) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61493x1_3 : Sum (page 61493) 32 63 (-30243) := join (a:=32) (n:=32) (m:=31) (z:=(-12015)) (w:=(-18228)) p61493x1_2 p61493x2_3
private theorem p61493x0_3 : Sum (page 61493) 0 95 (-15272) := join (a:=0) (n:=32) (m:=63) (z:=14971) (w:=(-30243)) p61493x0_1 p61493x1_3
private theorem r61493 : Mixed 61493 61494 := rect_one (certify (K:=167) (blocks:=95) (s:=(-258)) (t:=(-15272)) (by decide +kernel) s61493x0_1 p61493x0_3 (by decide +kernel))
private theorem g61493 : Mixed 61494 61507 := from_sparse (skip_interval (n:=13) (w:=0x202900060205810b202048200a02) (by decide +kernel))
private theorem s61507x0_1 : Sum (candidate 61507) 1 167 (-204) := checked (by decide +kernel)
private theorem p61507x0_1 : Sum (page 61507) 0 32 14915 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61507x1_2 : Sum (page 61507) 32 32 (-12002) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61507x2_3 : Sum (page 61507) 64 31 (-18239) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61507x1_3 : Sum (page 61507) 32 63 (-30241) := join (a:=32) (n:=32) (m:=31) (z:=(-12002)) (w:=(-18239)) p61507x1_2 p61507x2_3
private theorem p61507x0_3 : Sum (page 61507) 0 95 (-15326) := join (a:=0) (n:=32) (m:=63) (z:=14915) (w:=(-30241)) p61507x0_1 p61507x1_3
private theorem r61507 : Mixed 61507 61508 := rect_one (certify (K:=167) (blocks:=95) (s:=(-204)) (t:=(-15326)) (by decide +kernel) s61507x0_1 p61507x0_3 (by decide +kernel))
private theorem g61507 : Mixed 61508 61511 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s61511x0_1 : Sum (candidate 61511) 1 167 (-248) := checked (by decide +kernel)
private theorem p61511x0_1 : Sum (page 61511) 0 32 14919 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61511x1_2 : Sum (page 61511) 32 32 (-11985) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61511x2_3 : Sum (page 61511) 64 31 (-18216) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61511x1_3 : Sum (page 61511) 32 63 (-30201) := join (a:=32) (n:=32) (m:=31) (z:=(-11985)) (w:=(-18216)) p61511x1_2 p61511x2_3
private theorem p61511x0_3 : Sum (page 61511) 0 95 (-15282) := join (a:=0) (n:=32) (m:=63) (z:=14919) (w:=(-30201)) p61511x0_1 p61511x1_3
private theorem r61511 : Mixed 61511 61512 := rect_one (certify (K:=167) (blocks:=95) (s:=(-248)) (t:=(-15282)) (by decide +kernel) s61511x0_1 p61511x0_3 (by decide +kernel))
private theorem g61511 : Mixed 61512 61519 := from_sparse (skip_interval (n:=7) (w:=0x9c604048091208) (by decide +kernel))
private theorem s61519x0_1 : Sum (candidate 61519) 1 167 (-224) := checked (by decide +kernel)
private theorem p61519x0_1 : Sum (page 61519) 0 32 14932 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61519x1_2 : Sum (page 61519) 32 32 (-12017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61519x2_3 : Sum (page 61519) 64 31 (-18221) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61519x1_3 : Sum (page 61519) 32 63 (-30238) := join (a:=32) (n:=32) (m:=31) (z:=(-12017)) (w:=(-18221)) p61519x1_2 p61519x2_3
private theorem p61519x0_3 : Sum (page 61519) 0 95 (-15306) := join (a:=0) (n:=32) (m:=63) (z:=14932) (w:=(-30238)) p61519x0_1 p61519x1_3
private theorem r61519 : Mixed 61519 61520 := rect_one (certify (K:=167) (blocks:=95) (s:=(-224)) (t:=(-15306)) (by decide +kernel) s61519x0_1 p61519x0_3 (by decide +kernel))
private theorem g61519 : Mixed 61520 61543 := from_sparse (skip_interval (n:=23) (w:=0x82604018080e20028083604128081a08018083204038080610) (by decide +kernel))
private theorem s61543x0_1 : Sum (candidate 61543) 1 167 (-212) := checked (by decide +kernel)
private theorem p61543x0_1 : Sum (page 61543) 0 32 14967 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61543x1_2 : Sum (page 61543) 32 32 (-12095) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61543x2_3 : Sum (page 61543) 64 31 (-18190) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61543x1_3 : Sum (page 61543) 32 63 (-30285) := join (a:=32) (n:=32) (m:=31) (z:=(-12095)) (w:=(-18190)) p61543x1_2 p61543x2_3
private theorem p61543x0_3 : Sum (page 61543) 0 95 (-15318) := join (a:=0) (n:=32) (m:=63) (z:=14967) (w:=(-30285)) p61543x0_1 p61543x1_3
private theorem r61543 : Mixed 61543 61544 := rect_one (certify (K:=167) (blocks:=95) (s:=(-212)) (t:=(-15318)) (by decide +kernel) s61543x0_1 p61543x0_3 (by decide +kernel))
private theorem g61543 : Mixed 61544 61547 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s61547x0_1 : Sum (candidate 61547) 1 167 (-243) := checked (by decide +kernel)
private theorem p61547x0_1 : Sum (page 61547) 0 32 14971 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61547x1_2 : Sum (page 61547) 32 32 (-12081) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61547x2_3 : Sum (page 61547) 64 31 (-18177) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61547x1_3 : Sum (page 61547) 32 63 (-30258) := join (a:=32) (n:=32) (m:=31) (z:=(-12081)) (w:=(-18177)) p61547x1_2 p61547x2_3
private theorem p61547x0_3 : Sum (page 61547) 0 95 (-15287) := join (a:=0) (n:=32) (m:=63) (z:=14971) (w:=(-30258)) p61547x0_1 p61547x1_3
private theorem r61547 : Mixed 61547 61548 := rect_one (certify (K:=167) (blocks:=95) (s:=(-243)) (t:=(-15287)) (by decide +kernel) s61547x0_1 p61547x0_3 (by decide +kernel))
private theorem g61547 : Mixed 61548 61553 := from_sparse (skip_interval (n:=5) (w:=0x10048087a04) (by decide +kernel))
private theorem s61553x0_1 : Sum (candidate 61553) 1 167 (-220) := checked (by decide +kernel)
private theorem p61553x0_1 : Sum (page 61553) 0 32 14972 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61553x1_2 : Sum (page 61553) 32 32 (-12105) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61553x2_3 : Sum (page 61553) 64 31 (-18177) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61553x1_3 : Sum (page 61553) 32 63 (-30282) := join (a:=32) (n:=32) (m:=31) (z:=(-12105)) (w:=(-18177)) p61553x1_2 p61553x2_3
private theorem p61553x0_3 : Sum (page 61553) 0 95 (-15310) := join (a:=0) (n:=32) (m:=63) (z:=14972) (w:=(-30282)) p61553x0_1 p61553x1_3
private theorem r61553 : Mixed 61553 61554 := rect_one (certify (K:=167) (blocks:=95) (s:=(-220)) (t:=(-15310)) (by decide +kernel) s61553x0_1 p61553x0_3 (by decide +kernel))
private theorem g61553 : Mixed 61554 61559 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s61559x0_1 : Sum (candidate 61559) 1 166 (-148) := checked (by decide +kernel)
private theorem p61559x0_1 : Sum (page 61559) 0 32 14958 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61559x1_2 : Sum (page 61559) 32 32 (-12073) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61559x2_3 : Sum (page 61559) 64 31 (-18174) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61559x1_3 : Sum (page 61559) 32 63 (-30247) := join (a:=32) (n:=32) (m:=31) (z:=(-12073)) (w:=(-18174)) p61559x1_2 p61559x2_3
private theorem p61559x0_3 : Sum (page 61559) 0 95 (-15289) := join (a:=0) (n:=32) (m:=63) (z:=14958) (w:=(-30247)) p61559x0_1 p61559x1_3
private theorem r61559 : Mixed 61559 61560 := rect_one (certify (K:=166) (blocks:=95) (s:=(-148)) (t:=(-15289)) (by decide +kernel) s61559x0_1 p61559x0_3 (by decide +kernel))
private theorem g61559 : Mixed 61560 61561 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s61561x0_1 : Sum (candidate 61561) 1 166 (-133) := checked (by decide +kernel)
private theorem p61561x0_1 : Sum (page 61561) 0 32 14964 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61561x1_2 : Sum (page 61561) 32 32 (-12085) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61561x2_3 : Sum (page 61561) 64 31 (-18183) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61561x1_3 : Sum (page 61561) 32 63 (-30268) := join (a:=32) (n:=32) (m:=31) (z:=(-12085)) (w:=(-18183)) p61561x1_2 p61561x2_3
private theorem p61561x0_3 : Sum (page 61561) 0 95 (-15304) := join (a:=0) (n:=32) (m:=63) (z:=14964) (w:=(-30268)) p61561x0_1 p61561x1_3
private theorem r61561 : Mixed 61561 61562 := rect_one (certify (K:=166) (blocks:=95) (s:=(-133)) (t:=(-15304)) (by decide +kernel) s61561x0_1 p61561x0_3 (by decide +kernel))
private theorem g61561 : Mixed 61562 61583 := from_sparse (skip_interval (n:=21) (w:=0x2018100e02458200602218102e0204a001602028100602) (by decide +kernel))
private theorem s61583x0_1 : Sum (candidate 61583) 1 166 (-117) := checked (by decide +kernel)
private theorem p61583x0_1 : Sum (page 61583) 0 32 14978 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61583x1_2 : Sum (page 61583) 32 32 (-12107) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61583x2_3 : Sum (page 61583) 64 31 (-18191) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61583x1_3 : Sum (page 61583) 32 63 (-30298) := join (a:=32) (n:=32) (m:=31) (z:=(-12107)) (w:=(-18191)) p61583x1_2 p61583x2_3
private theorem p61583x0_3 : Sum (page 61583) 0 95 (-15320) := join (a:=0) (n:=32) (m:=63) (z:=14978) (w:=(-30298)) p61583x0_1 p61583x1_3
private theorem r61583 : Mixed 61583 61584 := rect_one (certify (K:=166) (blocks:=95) (s:=(-117)) (t:=(-15320)) (by decide +kernel) s61583x0_1 p61583x0_3 (by decide +kernel))
private theorem g61583 : Mixed 61584 61603 := from_sparse (skip_interval (n:=19) (w:=0x9ca20018083e0402808060808808f2040d8080a10) (by decide +kernel))
private theorem s61603x0_1 : Sum (candidate 61603) 1 166 (-130) := checked (by decide +kernel)
private theorem p61603x0_1 : Sum (page 61603) 0 32 14896 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61603x1_2 : Sum (page 61603) 32 32 (-12069) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61603x2_3 : Sum (page 61603) 64 31 (-18134) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61603x1_3 : Sum (page 61603) 32 63 (-30203) := join (a:=32) (n:=32) (m:=31) (z:=(-12069)) (w:=(-18134)) p61603x1_2 p61603x2_3
private theorem p61603x0_3 : Sum (page 61603) 0 95 (-15307) := join (a:=0) (n:=32) (m:=63) (z:=14896) (w:=(-30203)) p61603x0_1 p61603x1_3
private theorem r61603 : Mixed 61603 61604 := rect_one (certify (K:=166) (blocks:=95) (s:=(-130)) (t:=(-15307)) (by decide +kernel) s61603x0_1 p61603x0_3 (by decide +kernel))
private theorem g61603 : Mixed 61604 61609 := from_sparse (skip_interval (n:=5) (w:=0x8038081204) (by decide +kernel))
private theorem s61609x0_1 : Sum (candidate 61609) 1 166 (-122) := checked (by decide +kernel)
private theorem p61609x0_1 : Sum (page 61609) 0 32 14892 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61609x1_2 : Sum (page 61609) 32 32 (-12055) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61609x2_3 : Sum (page 61609) 64 31 (-18152) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p61609x1_3 : Sum (page 61609) 32 63 (-30207) := join (a:=32) (n:=32) (m:=31) (z:=(-12055)) (w:=(-18152)) p61609x1_2 p61609x2_3
private theorem p61609x0_3 : Sum (page 61609) 0 95 (-15315) := join (a:=0) (n:=32) (m:=63) (z:=14892) (w:=(-30207)) p61609x0_1 p61609x1_3
private theorem r61609 : Mixed 61609 61610 := rect_one (certify (K:=166) (blocks:=95) (s:=(-122)) (t:=(-15315)) (by decide +kernel) s61609x0_1 p61609x0_3 (by decide +kernel))
private theorem g61609 : Mixed 61610 61613 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem h0_1 : Mixed 61043 61044 := r61043
private theorem h1_2 : Mixed 61044 61051 := g61043
private theorem h2_3 : Mixed 61051 61052 := r61051
private theorem h1_3 : Mixed 61044 61052 := mixed_join (b:=61051) h1_2 h2_3
private theorem h0_3 : Mixed 61043 61052 := mixed_join (b:=61044) h0_1 h1_3
private theorem h3_4 : Mixed 61052 61057 := g61051
private theorem h4_5 : Mixed 61057 61058 := r61057
private theorem h5_6 : Mixed 61058 61091 := g61057
private theorem h4_6 : Mixed 61057 61091 := mixed_join (b:=61058) h4_5 h5_6
private theorem h3_6 : Mixed 61052 61091 := mixed_join (b:=61057) h3_4 h4_6
private theorem h0_6 : Mixed 61043 61091 := mixed_join (b:=61052) h0_3 h3_6
private theorem h6_7 : Mixed 61091 61092 := r61091
private theorem h7_8 : Mixed 61092 61099 := g61091
private theorem h8_9 : Mixed 61099 61100 := r61099
private theorem h7_9 : Mixed 61092 61100 := mixed_join (b:=61099) h7_8 h8_9
private theorem h6_9 : Mixed 61091 61100 := mixed_join (b:=61092) h6_7 h7_9
private theorem h9_10 : Mixed 61100 61121 := g61099
private theorem h10_11 : Mixed 61121 61122 := r61121
private theorem h11_12 : Mixed 61122 61129 := g61121
private theorem h10_12 : Mixed 61121 61129 := mixed_join (b:=61122) h10_11 h11_12
private theorem h9_12 : Mixed 61100 61129 := mixed_join (b:=61121) h9_10 h10_12
private theorem h6_12 : Mixed 61091 61129 := mixed_join (b:=61100) h6_9 h9_12
private theorem h0_12 : Mixed 61043 61129 := mixed_join (b:=61091) h0_6 h6_12
private theorem h12_13 : Mixed 61129 61130 := r61129
private theorem h13_14 : Mixed 61130 61141 := g61129
private theorem h14_15 : Mixed 61141 61142 := r61141
private theorem h13_15 : Mixed 61130 61142 := mixed_join (b:=61141) h13_14 h14_15
private theorem h12_15 : Mixed 61129 61142 := mixed_join (b:=61130) h12_13 h13_15
private theorem h15_16 : Mixed 61142 61151 := g61141
private theorem h16_17 : Mixed 61151 61152 := r61151
private theorem h17_18 : Mixed 61152 61153 := g61151
private theorem h16_18 : Mixed 61151 61153 := mixed_join (b:=61152) h16_17 h17_18
private theorem h15_18 : Mixed 61142 61153 := mixed_join (b:=61151) h15_16 h16_18
private theorem h12_18 : Mixed 61129 61153 := mixed_join (b:=61142) h12_15 h15_18
private theorem h18_19 : Mixed 61153 61154 := r61153
private theorem h19_20 : Mixed 61154 61169 := g61153
private theorem h20_21 : Mixed 61169 61170 := r61169
private theorem h19_21 : Mixed 61154 61170 := mixed_join (b:=61169) h19_20 h20_21
private theorem h18_21 : Mixed 61153 61170 := mixed_join (b:=61154) h18_19 h19_21
private theorem h21_22 : Mixed 61170 61211 := g61169
private theorem h22_23 : Mixed 61211 61212 := r61211
private theorem h23_24 : Mixed 61212 61223 := g61211
private theorem h22_24 : Mixed 61211 61223 := mixed_join (b:=61212) h22_23 h23_24
private theorem h21_24 : Mixed 61170 61223 := mixed_join (b:=61211) h21_22 h22_24
private theorem h18_24 : Mixed 61153 61223 := mixed_join (b:=61170) h18_21 h21_24
private theorem h12_24 : Mixed 61129 61223 := mixed_join (b:=61153) h12_18 h18_24
private theorem h0_24 : Mixed 61043 61223 := mixed_join (b:=61129) h0_12 h12_24
private theorem h24_25 : Mixed 61223 61224 := r61223
private theorem h25_26 : Mixed 61224 61231 := g61223
private theorem h26_27 : Mixed 61231 61232 := r61231
private theorem h25_27 : Mixed 61224 61232 := mixed_join (b:=61231) h25_26 h26_27
private theorem h24_27 : Mixed 61223 61232 := mixed_join (b:=61224) h24_25 h25_27
private theorem h27_28 : Mixed 61232 61253 := g61231
private theorem h28_29 : Mixed 61253 61254 := r61253
private theorem h29_30 : Mixed 61254 61261 := g61253
private theorem h28_30 : Mixed 61253 61261 := mixed_join (b:=61254) h28_29 h29_30
private theorem h27_30 : Mixed 61232 61261 := mixed_join (b:=61253) h27_28 h28_30
private theorem h24_30 : Mixed 61223 61261 := mixed_join (b:=61232) h24_27 h27_30
private theorem h30_31 : Mixed 61261 61262 := r61261
private theorem h31_32 : Mixed 61262 61283 := g61261
private theorem h32_33 : Mixed 61283 61284 := r61283
private theorem h31_33 : Mixed 61262 61284 := mixed_join (b:=61283) h31_32 h32_33
private theorem h30_33 : Mixed 61261 61284 := mixed_join (b:=61262) h30_31 h31_33
private theorem h33_34 : Mixed 61284 61291 := g61283
private theorem h34_35 : Mixed 61291 61292 := r61291
private theorem h35_36 : Mixed 61292 61297 := g61291
private theorem h34_36 : Mixed 61291 61297 := mixed_join (b:=61292) h34_35 h35_36
private theorem h33_36 : Mixed 61284 61297 := mixed_join (b:=61291) h33_34 h34_36
private theorem h30_36 : Mixed 61261 61297 := mixed_join (b:=61284) h30_33 h33_36
private theorem h24_36 : Mixed 61223 61297 := mixed_join (b:=61261) h24_30 h30_36
private theorem h36_37 : Mixed 61297 61298 := r61297
private theorem h37_38 : Mixed 61298 61331 := g61297
private theorem h38_39 : Mixed 61331 61332 := r61331
private theorem h37_39 : Mixed 61298 61332 := mixed_join (b:=61331) h37_38 h38_39
private theorem h36_39 : Mixed 61297 61332 := mixed_join (b:=61298) h36_37 h37_39
private theorem h39_40 : Mixed 61332 61333 := g61331
private theorem h40_41 : Mixed 61333 61334 := r61333
private theorem h41_42 : Mixed 61334 61339 := g61333
private theorem h40_42 : Mixed 61333 61339 := mixed_join (b:=61334) h40_41 h41_42
private theorem h39_42 : Mixed 61332 61339 := mixed_join (b:=61333) h39_40 h40_42
private theorem h36_42 : Mixed 61297 61339 := mixed_join (b:=61332) h36_39 h39_42
private theorem h42_43 : Mixed 61339 61340 := r61339
private theorem h43_44 : Mixed 61340 61343 := g61339
private theorem h44_45 : Mixed 61343 61344 := r61343
private theorem h43_45 : Mixed 61340 61344 := mixed_join (b:=61343) h43_44 h44_45
private theorem h42_45 : Mixed 61339 61344 := mixed_join (b:=61340) h42_43 h43_45
private theorem h45_46 : Mixed 61344 61357 := g61343
private theorem h46_47 : Mixed 61357 61358 := r61357
private theorem h47_48 : Mixed 61358 61363 := g61357
private theorem h46_48 : Mixed 61357 61363 := mixed_join (b:=61358) h46_47 h47_48
private theorem h45_48 : Mixed 61344 61363 := mixed_join (b:=61357) h45_46 h46_48
private theorem h42_48 : Mixed 61339 61363 := mixed_join (b:=61344) h42_45 h45_48
private theorem h36_48 : Mixed 61297 61363 := mixed_join (b:=61339) h36_42 h42_48
private theorem h24_48 : Mixed 61223 61363 := mixed_join (b:=61297) h24_36 h36_48
private theorem h0_48 : Mixed 61043 61363 := mixed_join (b:=61223) h0_24 h24_48
private theorem h48_49 : Mixed 61363 61364 := r61363
private theorem h49_50 : Mixed 61364 61379 := g61363
private theorem h50_51 : Mixed 61379 61380 := r61379
private theorem h49_51 : Mixed 61364 61380 := mixed_join (b:=61379) h49_50 h50_51
private theorem h48_51 : Mixed 61363 61380 := mixed_join (b:=61364) h48_49 h49_51
private theorem h51_52 : Mixed 61380 61381 := g61379
private theorem h52_53 : Mixed 61381 61382 := r61381
private theorem h53_54 : Mixed 61382 61403 := g61381
private theorem h52_54 : Mixed 61381 61403 := mixed_join (b:=61382) h52_53 h53_54
private theorem h51_54 : Mixed 61380 61403 := mixed_join (b:=61381) h51_52 h52_54
private theorem h48_54 : Mixed 61363 61403 := mixed_join (b:=61380) h48_51 h51_54
private theorem h54_55 : Mixed 61403 61404 := r61403
private theorem h55_56 : Mixed 61404 61409 := g61403
private theorem h56_57 : Mixed 61409 61410 := r61409
private theorem h55_57 : Mixed 61404 61410 := mixed_join (b:=61409) h55_56 h56_57
private theorem h54_57 : Mixed 61403 61410 := mixed_join (b:=61404) h54_55 h55_57
private theorem h57_58 : Mixed 61410 61417 := g61409
private theorem h58_59 : Mixed 61417 61418 := r61417
private theorem h59_60 : Mixed 61418 61441 := g61417
private theorem h58_60 : Mixed 61417 61441 := mixed_join (b:=61418) h58_59 h59_60
private theorem h57_60 : Mixed 61410 61441 := mixed_join (b:=61417) h57_58 h58_60
private theorem h54_60 : Mixed 61403 61441 := mixed_join (b:=61410) h54_57 h57_60
private theorem h48_60 : Mixed 61363 61441 := mixed_join (b:=61403) h48_54 h54_60
private theorem h60_61 : Mixed 61441 61442 := r61441
private theorem h61_62 : Mixed 61442 61463 := g61441
private theorem h62_63 : Mixed 61463 61464 := r61463
private theorem h61_63 : Mixed 61442 61464 := mixed_join (b:=61463) h61_62 h62_63
private theorem h60_63 : Mixed 61441 61464 := mixed_join (b:=61442) h60_61 h61_63
private theorem h63_64 : Mixed 61464 61469 := g61463
private theorem h64_65 : Mixed 61469 61470 := r61469
private theorem h65_66 : Mixed 61470 61471 := g61469
private theorem h64_66 : Mixed 61469 61471 := mixed_join (b:=61470) h64_65 h65_66
private theorem h63_66 : Mixed 61464 61471 := mixed_join (b:=61469) h63_64 h64_66
private theorem h60_66 : Mixed 61441 61471 := mixed_join (b:=61464) h60_63 h63_66
private theorem h66_67 : Mixed 61471 61472 := r61471
private theorem h67_68 : Mixed 61472 61483 := g61471
private theorem h68_69 : Mixed 61483 61484 := r61483
private theorem h67_69 : Mixed 61472 61484 := mixed_join (b:=61483) h67_68 h68_69
private theorem h66_69 : Mixed 61471 61484 := mixed_join (b:=61472) h66_67 h67_69
private theorem h69_70 : Mixed 61484 61487 := g61483
private theorem h70_71 : Mixed 61487 61488 := r61487
private theorem h71_72 : Mixed 61488 61493 := g61487
private theorem h70_72 : Mixed 61487 61493 := mixed_join (b:=61488) h70_71 h71_72
private theorem h69_72 : Mixed 61484 61493 := mixed_join (b:=61487) h69_70 h70_72
private theorem h66_72 : Mixed 61471 61493 := mixed_join (b:=61484) h66_69 h69_72
private theorem h60_72 : Mixed 61441 61493 := mixed_join (b:=61471) h60_66 h66_72
private theorem h48_72 : Mixed 61363 61493 := mixed_join (b:=61441) h48_60 h60_72
private theorem h72_73 : Mixed 61493 61494 := r61493
private theorem h73_74 : Mixed 61494 61507 := g61493
private theorem h74_75 : Mixed 61507 61508 := r61507
private theorem h73_75 : Mixed 61494 61508 := mixed_join (b:=61507) h73_74 h74_75
private theorem h72_75 : Mixed 61493 61508 := mixed_join (b:=61494) h72_73 h73_75
private theorem h75_76 : Mixed 61508 61511 := g61507
private theorem h76_77 : Mixed 61511 61512 := r61511
private theorem h77_78 : Mixed 61512 61519 := g61511
private theorem h76_78 : Mixed 61511 61519 := mixed_join (b:=61512) h76_77 h77_78
private theorem h75_78 : Mixed 61508 61519 := mixed_join (b:=61511) h75_76 h76_78
private theorem h72_78 : Mixed 61493 61519 := mixed_join (b:=61508) h72_75 h75_78
private theorem h78_79 : Mixed 61519 61520 := r61519
private theorem h79_80 : Mixed 61520 61543 := g61519
private theorem h80_81 : Mixed 61543 61544 := r61543
private theorem h79_81 : Mixed 61520 61544 := mixed_join (b:=61543) h79_80 h80_81
private theorem h78_81 : Mixed 61519 61544 := mixed_join (b:=61520) h78_79 h79_81
private theorem h81_82 : Mixed 61544 61547 := g61543
private theorem h82_83 : Mixed 61547 61548 := r61547
private theorem h83_84 : Mixed 61548 61553 := g61547
private theorem h82_84 : Mixed 61547 61553 := mixed_join (b:=61548) h82_83 h83_84
private theorem h81_84 : Mixed 61544 61553 := mixed_join (b:=61547) h81_82 h82_84
private theorem h78_84 : Mixed 61519 61553 := mixed_join (b:=61544) h78_81 h81_84
private theorem h72_84 : Mixed 61493 61553 := mixed_join (b:=61519) h72_78 h78_84
private theorem h84_85 : Mixed 61553 61554 := r61553
private theorem h85_86 : Mixed 61554 61559 := g61553
private theorem h86_87 : Mixed 61559 61560 := r61559
private theorem h85_87 : Mixed 61554 61560 := mixed_join (b:=61559) h85_86 h86_87
private theorem h84_87 : Mixed 61553 61560 := mixed_join (b:=61554) h84_85 h85_87
private theorem h87_88 : Mixed 61560 61561 := g61559
private theorem h88_89 : Mixed 61561 61562 := r61561
private theorem h89_90 : Mixed 61562 61583 := g61561
private theorem h88_90 : Mixed 61561 61583 := mixed_join (b:=61562) h88_89 h89_90
private theorem h87_90 : Mixed 61560 61583 := mixed_join (b:=61561) h87_88 h88_90
private theorem h84_90 : Mixed 61553 61583 := mixed_join (b:=61560) h84_87 h87_90
private theorem h90_91 : Mixed 61583 61584 := r61583
private theorem h91_92 : Mixed 61584 61603 := g61583
private theorem h92_93 : Mixed 61603 61604 := r61603
private theorem h91_93 : Mixed 61584 61604 := mixed_join (b:=61603) h91_92 h92_93
private theorem h90_93 : Mixed 61583 61604 := mixed_join (b:=61584) h90_91 h91_93
private theorem h93_94 : Mixed 61604 61609 := g61603
private theorem h94_95 : Mixed 61609 61610 := r61609
private theorem h95_96 : Mixed 61610 61613 := g61609
private theorem h94_96 : Mixed 61609 61613 := mixed_join (b:=61610) h94_95 h95_96
private theorem h93_96 : Mixed 61604 61613 := mixed_join (b:=61609) h93_94 h94_96
private theorem h90_96 : Mixed 61583 61613 := mixed_join (b:=61604) h90_93 h93_96
private theorem h84_96 : Mixed 61553 61613 := mixed_join (b:=61583) h84_90 h90_96
private theorem h72_96 : Mixed 61493 61613 := mixed_join (b:=61553) h72_84 h84_96
private theorem h48_96 : Mixed 61363 61613 := mixed_join (b:=61493) h48_72 h72_96
private theorem h0_96 : Mixed 61043 61613 := mixed_join (b:=61363) h0_48 h48_96
public theorem rows : Mixed 61043 61613 := h0_96
end ButheNumeric.Rect.RectGroup130
