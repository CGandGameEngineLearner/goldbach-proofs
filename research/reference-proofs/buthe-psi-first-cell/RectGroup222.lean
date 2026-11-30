module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup222
private theorem s111121x0_1 : Sum (candidate 111121) 1 123 (-329) := checked (by decide +kernel)
private theorem p111121x0_1 : Sum (page 111121) 0 32 8275 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111121x1_2 : Sum (page 111121) 32 32 (-6572) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111121x2_3 : Sum (page 111121) 64 7 3055 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111121x1_3 : Sum (page 111121) 32 39 (-3517) := join (a:=32) (n:=32) (m:=7) (z:=(-6572)) (w:=3055) p111121x1_2 p111121x2_3
private theorem p111121x0_3 : Sum (page 111121) 0 71 4758 := join (a:=0) (n:=32) (m:=39) (z:=8275) (w:=(-3517)) p111121x0_1 p111121x1_3
private theorem r111121 : Mixed 111121 111122 := rect_one (certify (K:=123) (blocks:=71) (s:=(-329)) (t:=4758) (by decide +kernel) s111121x0_1 p111121x0_3 (by decide +kernel))
private theorem g111121 : Mixed 111122 111127 := from_sparse (skip_interval (n:=5) (w:=0x23e8101202) (by decide +kernel))
private theorem s111127x0_1 : Sum (candidate 111127) 1 123 (-319) := checked (by decide +kernel)
private theorem p111127x0_1 : Sum (page 111127) 0 32 8278 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111127x1_2 : Sum (page 111127) 32 32 (-6579) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111127x2_3 : Sum (page 111127) 64 7 3049 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111127x1_3 : Sum (page 111127) 32 39 (-3530) := join (a:=32) (n:=32) (m:=7) (z:=(-6579)) (w:=3049) p111127x1_2 p111127x2_3
private theorem p111127x0_3 : Sum (page 111127) 0 71 4748 := join (a:=0) (n:=32) (m:=39) (z:=8278) (w:=(-3530)) p111127x0_1 p111127x1_3
private theorem r111127 : Mixed 111127 111128 := rect_one (certify (K:=123) (blocks:=71) (s:=(-319)) (t:=4748) (by decide +kernel) s111127x0_1 p111127x0_3 (by decide +kernel))
private theorem g111127 : Mixed 111128 111143 := from_sparse (skip_interval (n:=15) (w:=0x81204038081a20018081604098080608) (by decide +kernel))
private theorem s111143x0_1 : Sum (candidate 111143) 1 123 (-298) := checked (by decide +kernel)
private theorem p111143x0_1 : Sum (page 111143) 0 32 8239 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111143x1_2 : Sum (page 111143) 32 32 (-6569) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111143x2_3 : Sum (page 111143) 64 7 3057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111143x1_3 : Sum (page 111143) 32 39 (-3512) := join (a:=32) (n:=32) (m:=7) (z:=(-6569)) (w:=3057) p111143x1_2 p111143x2_3
private theorem p111143x0_3 : Sum (page 111143) 0 71 4727 := join (a:=0) (n:=32) (m:=39) (z:=8239) (w:=(-3512)) p111143x0_1 p111143x1_3
private theorem r111143 : Mixed 111143 111144 := rect_one (certify (K:=123) (blocks:=71) (s:=(-298)) (t:=4727) (by decide +kernel) s111143x0_1 p111143x0_3 (by decide +kernel))
private theorem g111143 : Mixed 111144 111149 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s111149x0_1 : Sum (candidate 111149) 1 123 (-297) := checked (by decide +kernel)
private theorem p111149x0_1 : Sum (page 111149) 0 32 8265 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111149x1_2 : Sum (page 111149) 32 32 (-6598) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111149x2_3 : Sum (page 111149) 64 7 3059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111149x1_3 : Sum (page 111149) 32 39 (-3539) := join (a:=32) (n:=32) (m:=7) (z:=(-6598)) (w:=3059) p111149x1_2 p111149x2_3
private theorem p111149x0_3 : Sum (page 111149) 0 71 4726 := join (a:=0) (n:=32) (m:=39) (z:=8265) (w:=(-3539)) p111149x0_1 p111149x1_3
private theorem r111149 : Mixed 111149 111150 := rect_one (certify (K:=123) (blocks:=71) (s:=(-297)) (t:=4726) (by decide +kernel) s111149x0_1 p111149x0_3 (by decide +kernel))
private theorem g111149 : Mixed 111150 111187 := from_sparse (skip_interval (n:=37) (w:=0x2028400602188109202048203202358100602099000e02018101a022c82036020e8100a02018405202) (by decide +kernel))
private theorem s111187x0_1 : Sum (candidate 111187) 1 123 (-279) := checked (by decide +kernel)
private theorem p111187x0_1 : Sum (page 111187) 0 32 8246 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111187x1_2 : Sum (page 111187) 32 32 (-6604) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111187x2_3 : Sum (page 111187) 64 7 3066 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111187x1_3 : Sum (page 111187) 32 39 (-3538) := join (a:=32) (n:=32) (m:=7) (z:=(-6604)) (w:=3066) p111187x1_2 p111187x2_3
private theorem p111187x0_3 : Sum (page 111187) 0 71 4708 := join (a:=0) (n:=32) (m:=39) (z:=8246) (w:=(-3538)) p111187x0_1 p111187x1_3
private theorem r111187 : Mixed 111187 111188 := rect_one (certify (K:=123) (blocks:=71) (s:=(-279)) (t:=4708) (by decide +kernel) s111187x0_1 p111187x0_3 (by decide +kernel))
private theorem g111187 : Mixed 111188 111191 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s111191x0_1 : Sum (candidate 111191) 1 123 (-267) := checked (by decide +kernel)
private theorem p111191x0_1 : Sum (page 111191) 0 32 8242 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111191x1_2 : Sum (page 111191) 32 32 (-6610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111191x2_3 : Sum (page 111191) 64 7 3064 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111191x1_3 : Sum (page 111191) 32 39 (-3546) := join (a:=32) (n:=32) (m:=7) (z:=(-6610)) (w:=3064) p111191x1_2 p111191x2_3
private theorem p111191x0_3 : Sum (page 111191) 0 71 4696 := join (a:=0) (n:=32) (m:=39) (z:=8242) (w:=(-3546)) p111191x0_1 p111191x1_3
private theorem r111191 : Mixed 111191 111192 := rect_one (certify (K:=123) (blocks:=71) (s:=(-267)) (t:=4696) (by decide +kernel) s111191x0_1 p111191x0_3 (by decide +kernel))
private theorem g111191 : Mixed 111192 111211 := from_sparse (skip_interval (n:=19) (w:=0x80e08018080a041e80806203c808220404809f608) (by decide +kernel))
private theorem s111211x0_1 : Sum (candidate 111211) 1 123 (-233) := checked (by decide +kernel)
private theorem p111211x0_1 : Sum (page 111211) 0 32 8257 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111211x1_2 : Sum (page 111211) 32 32 (-6650) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111211x2_3 : Sum (page 111211) 64 7 3055 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111211x1_3 : Sum (page 111211) 32 39 (-3595) := join (a:=32) (n:=32) (m:=7) (z:=(-6650)) (w:=3055) p111211x1_2 p111211x2_3
private theorem p111211x0_3 : Sum (page 111211) 0 71 4662 := join (a:=0) (n:=32) (m:=39) (z:=8257) (w:=(-3595)) p111211x0_1 p111211x1_3
private theorem r111211 : Mixed 111211 111212 := rect_one (certify (K:=123) (blocks:=71) (s:=(-233)) (t:=4662) (by decide +kernel) s111211x0_1 p111211x0_3 (by decide +kernel))
private theorem g111211 : Mixed 111212 111217 := from_sparse (skip_interval (n:=5) (w:=0x1002808a204) (by decide +kernel))
private theorem s111217x0_1 : Sum (candidate 111217) 1 123 (-239) := checked (by decide +kernel)
private theorem p111217x0_1 : Sum (page 111217) 0 32 8268 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111217x1_2 : Sum (page 111217) 32 32 (-6657) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111217x2_3 : Sum (page 111217) 64 7 3057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111217x1_3 : Sum (page 111217) 32 39 (-3600) := join (a:=32) (n:=32) (m:=7) (z:=(-6657)) (w:=3057) p111217x1_2 p111217x2_3
private theorem p111217x0_3 : Sum (page 111217) 0 71 4668 := join (a:=0) (n:=32) (m:=39) (z:=8268) (w:=(-3600)) p111217x0_1 p111217x1_3
private theorem r111217 : Mixed 111217 111218 := rect_one (certify (K:=123) (blocks:=71) (s:=(-239)) (t:=4668) (by decide +kernel) s111217x0_1 p111217x0_3 (by decide +kernel))
private theorem g111217 : Mixed 111218 111227 := from_sparse (skip_interval (n:=9) (w:=0x2018200e02058100602) (by decide +kernel))
private theorem s111227x0_1 : Sum (candidate 111227) 1 123 (-253) := checked (by decide +kernel)
private theorem p111227x0_1 : Sum (page 111227) 0 32 8283 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111227x1_2 : Sum (page 111227) 32 32 (-6649) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111227x2_3 : Sum (page 111227) 64 7 3048 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111227x1_3 : Sum (page 111227) 32 39 (-3601) := join (a:=32) (n:=32) (m:=7) (z:=(-6649)) (w:=3048) p111227x1_2 p111227x2_3
private theorem p111227x0_3 : Sum (page 111227) 0 71 4682 := join (a:=0) (n:=32) (m:=39) (z:=8283) (w:=(-3601)) p111227x0_1 p111227x1_3
private theorem r111227 : Mixed 111227 111228 := rect_one (certify (K:=123) (blocks:=71) (s:=(-253)) (t:=4682) (by decide +kernel) s111227x0_1 p111227x0_3 (by decide +kernel))
private theorem g111227 : Mixed 111228 111229 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s111229x0_1 : Sum (candidate 111229) 1 123 (-248) := checked (by decide +kernel)
private theorem p111229x0_1 : Sum (page 111229) 0 32 8276 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111229x1_2 : Sum (page 111229) 32 32 (-6651) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111229x2_3 : Sum (page 111229) 64 7 3052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111229x1_3 : Sum (page 111229) 32 39 (-3599) := join (a:=32) (n:=32) (m:=7) (z:=(-6651)) (w:=3052) p111229x1_2 p111229x2_3
private theorem p111229x0_3 : Sum (page 111229) 0 71 4677 := join (a:=0) (n:=32) (m:=39) (z:=8276) (w:=(-3599)) p111229x0_1 p111229x1_3
private theorem r111229 : Mixed 111229 111230 := rect_one (certify (K:=123) (blocks:=71) (s:=(-248)) (t:=4677) (by decide +kernel) s111229x0_1 p111229x0_3 (by decide +kernel))
private theorem g111229 : Mixed 111230 111253 := from_sparse (skip_interval (n:=23) (w:=0x100e02048406a02028100602068215a02018100a0214a001202) (by decide +kernel))
private theorem s111253x0_1 : Sum (candidate 111253) 1 123 (-227) := checked (by decide +kernel)
private theorem p111253x0_1 : Sum (page 111253) 0 32 8270 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111253x1_2 : Sum (page 111253) 32 32 (-6668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111253x2_3 : Sum (page 111253) 64 7 3054 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111253x1_3 : Sum (page 111253) 32 39 (-3614) := join (a:=32) (n:=32) (m:=7) (z:=(-6668)) (w:=3054) p111253x1_2 p111253x2_3
private theorem p111253x0_3 : Sum (page 111253) 0 71 4656 := join (a:=0) (n:=32) (m:=39) (z:=8270) (w:=(-3614)) p111253x0_1 p111253x1_3
private theorem r111253 : Mixed 111253 111254 := rect_one (certify (K:=123) (blocks:=71) (s:=(-227)) (t:=4656) (by decide +kernel) s111253x0_1 p111253x0_3 (by decide +kernel))
private theorem g111253 : Mixed 111254 111263 := from_sparse (skip_interval (n:=9) (w:=0x2018103e02238200602) (by decide +kernel))
private theorem s111263x0_1 : Sum (candidate 111263) 1 123 (-242) := checked (by decide +kernel)
private theorem p111263x0_1 : Sum (page 111263) 0 32 8277 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111263x1_2 : Sum (page 111263) 32 32 (-6664) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111263x2_3 : Sum (page 111263) 64 7 3058 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111263x1_3 : Sum (page 111263) 32 39 (-3606) := join (a:=32) (n:=32) (m:=7) (z:=(-6664)) (w:=3058) p111263x1_2 p111263x2_3
private theorem p111263x0_3 : Sum (page 111263) 0 71 4671 := join (a:=0) (n:=32) (m:=39) (z:=8277) (w:=(-3606)) p111263x0_1 p111263x1_3
private theorem r111263 : Mixed 111263 111264 := rect_one (certify (K:=123) (blocks:=71) (s:=(-242)) (t:=4671) (by decide +kernel) s111263x0_1 p111263x0_3 (by decide +kernel))
private theorem g111263 : Mixed 111264 111269 := from_sparse (skip_interval (n:=5) (w:=0x40d8080a20) (by decide +kernel))
private theorem s111269x0_1 : Sum (candidate 111269) 1 123 (-228) := checked (by decide +kernel)
private theorem p111269x0_1 : Sum (page 111269) 0 32 8279 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111269x1_2 : Sum (page 111269) 32 32 (-6678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111269x2_3 : Sum (page 111269) 64 7 3056 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111269x1_3 : Sum (page 111269) 32 39 (-3622) := join (a:=32) (n:=32) (m:=7) (z:=(-6678)) (w:=3056) p111269x1_2 p111269x2_3
private theorem p111269x0_3 : Sum (page 111269) 0 71 4657 := join (a:=0) (n:=32) (m:=39) (z:=8279) (w:=(-3622)) p111269x0_1 p111269x1_3
private theorem r111269 : Mixed 111269 111270 := rect_one (certify (K:=123) (blocks:=71) (s:=(-228)) (t:=4657) (by decide +kernel) s111269x0_1 p111269x0_3 (by decide +kernel))
private theorem g111269 : Mixed 111270 111271 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s111271x0_1 : Sum (candidate 111271) 1 123 (-223) := checked (by decide +kernel)
private theorem p111271x0_1 : Sum (page 111271) 0 32 8283 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111271x1_2 : Sum (page 111271) 32 32 (-6686) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111271x2_3 : Sum (page 111271) 64 7 3055 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111271x1_3 : Sum (page 111271) 32 39 (-3631) := join (a:=32) (n:=32) (m:=7) (z:=(-6686)) (w:=3055) p111271x1_2 p111271x2_3
private theorem p111271x0_3 : Sum (page 111271) 0 71 4652 := join (a:=0) (n:=32) (m:=39) (z:=8283) (w:=(-3631)) p111271x0_1 p111271x1_3
private theorem r111271 : Mixed 111271 111272 := rect_one (certify (K:=123) (blocks:=71) (s:=(-223)) (t:=4652) (by decide +kernel) s111271x0_1 p111271x0_3 (by decide +kernel))
private theorem g111271 : Mixed 111272 111301 := from_sparse (skip_interval (n:=29) (w:=0x4088080640028080e0401808da080580812040980a021001809be040c8080608) (by decide +kernel))
private theorem s111301x0_1 : Sum (candidate 111301) 1 123 (-245) := checked (by decide +kernel)
private theorem p111301x0_1 : Sum (page 111301) 0 32 8286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111301x1_2 : Sum (page 111301) 32 32 (-6685) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111301x2_3 : Sum (page 111301) 64 7 3073 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111301x1_3 : Sum (page 111301) 32 39 (-3612) := join (a:=32) (n:=32) (m:=7) (z:=(-6685)) (w:=3073) p111301x1_2 p111301x2_3
private theorem p111301x0_3 : Sum (page 111301) 0 71 4674 := join (a:=0) (n:=32) (m:=39) (z:=8286) (w:=(-3612)) p111301x0_1 p111301x1_3
private theorem r111301 : Mixed 111301 111302 := rect_one (certify (K:=123) (blocks:=71) (s:=(-245)) (t:=4674) (by decide +kernel) s111301x0_1 p111301x0_3 (by decide +kernel))
private theorem g111301 : Mixed 111302 111317 := from_sparse (skip_interval (n:=15) (w:=0x1006024e8409e02018100e02028201202) (by decide +kernel))
private theorem s111317x0_1 : Sum (candidate 111317) 1 123 (-259) := checked (by decide +kernel)
private theorem p111317x0_1 : Sum (page 111317) 0 32 8299 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111317x1_2 : Sum (page 111317) 32 32 (-6674) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111317x2_3 : Sum (page 111317) 64 7 3063 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111317x1_3 : Sum (page 111317) 32 39 (-3611) := join (a:=32) (n:=32) (m:=7) (z:=(-6674)) (w:=3063) p111317x1_2 p111317x2_3
private theorem p111317x0_3 : Sum (page 111317) 0 71 4688 := join (a:=0) (n:=32) (m:=39) (z:=8299) (w:=(-3611)) p111317x0_1 p111317x1_3
private theorem r111317 : Mixed 111317 111318 := rect_one (certify (K:=123) (blocks:=71) (s:=(-259)) (t:=4688) (by decide +kernel) s111317x0_1 p111317x0_3 (by decide +kernel))
private theorem g111317 : Mixed 111318 111323 := from_sparse (skip_interval (n:=5) (w:=0x20d8201a02) (by decide +kernel))
private theorem s111323x0_1 : Sum (candidate 111323) 1 123 (-248) := checked (by decide +kernel)
private theorem p111323x0_1 : Sum (page 111323) 0 32 8304 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111323x1_2 : Sum (page 111323) 32 32 (-6691) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111323x2_3 : Sum (page 111323) 64 7 3064 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111323x1_3 : Sum (page 111323) 32 39 (-3627) := join (a:=32) (n:=32) (m:=7) (z:=(-6691)) (w:=3064) p111323x1_2 p111323x2_3
private theorem p111323x0_3 : Sum (page 111323) 0 71 4677 := join (a:=0) (n:=32) (m:=39) (z:=8304) (w:=(-3627)) p111323x0_1 p111323x1_3
private theorem r111323 : Mixed 111323 111324 := rect_one (certify (K:=123) (blocks:=71) (s:=(-248)) (t:=4677) (by decide +kernel) s111323x0_1 p111323x0_3 (by decide +kernel))
private theorem g111323 : Mixed 111324 111337 := from_sparse (skip_interval (n:=13) (w:=0x8028080604058094620018083204) (by decide +kernel))
private theorem s111337x0_1 : Sum (candidate 111337) 1 123 (-221) := checked (by decide +kernel)
private theorem p111337x0_1 : Sum (page 111337) 0 32 8284 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111337x1_2 : Sum (page 111337) 32 32 (-6694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111337x2_3 : Sum (page 111337) 64 7 3060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111337x1_3 : Sum (page 111337) 32 39 (-3634) := join (a:=32) (n:=32) (m:=7) (z:=(-6694)) (w:=3060) p111337x1_2 p111337x2_3
private theorem p111337x0_3 : Sum (page 111337) 0 71 4650 := join (a:=0) (n:=32) (m:=39) (z:=8284) (w:=(-3634)) p111337x0_1 p111337x1_3
private theorem r111337 : Mixed 111337 111338 := rect_one (certify (K:=123) (blocks:=71) (s:=(-221)) (t:=4650) (by decide +kernel) s111337x0_1 p111337x0_3 (by decide +kernel))
private theorem g111337 : Mixed 111338 111341 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s111341x0_1 : Sum (candidate 111341) 1 123 (-212) := checked (by decide +kernel)
private theorem p111341x0_1 : Sum (page 111341) 0 32 8285 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111341x1_2 : Sum (page 111341) 32 32 (-6707) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111341x2_3 : Sum (page 111341) 64 7 3063 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111341x1_3 : Sum (page 111341) 32 39 (-3644) := join (a:=32) (n:=32) (m:=7) (z:=(-6707)) (w:=3063) p111341x1_2 p111341x2_3
private theorem p111341x0_3 : Sum (page 111341) 0 71 4641 := join (a:=0) (n:=32) (m:=39) (z:=8285) (w:=(-3644)) p111341x0_1 p111341x1_3
private theorem r111341 : Mixed 111341 111342 := rect_one (certify (K:=123) (blocks:=71) (s:=(-212)) (t:=4641) (by decide +kernel) s111341x0_1 p111341x0_3 (by decide +kernel))
private theorem g111341 : Mixed 111342 111347 := from_sparse (skip_interval (n:=5) (w:=0x2018402e02) (by decide +kernel))
private theorem s111347x0_1 : Sum (candidate 111347) 1 123 (-208) := checked (by decide +kernel)
private theorem p111347x0_1 : Sum (page 111347) 0 32 8272 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111347x1_2 : Sum (page 111347) 32 32 (-6703) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111347x2_3 : Sum (page 111347) 64 7 3068 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111347x1_3 : Sum (page 111347) 32 39 (-3635) := join (a:=32) (n:=32) (m:=7) (z:=(-6703)) (w:=3068) p111347x1_2 p111347x2_3
private theorem p111347x0_3 : Sum (page 111347) 0 71 4637 := join (a:=0) (n:=32) (m:=39) (z:=8272) (w:=(-3635)) p111347x0_1 p111347x1_3
private theorem r111347 : Mixed 111347 111348 := rect_one (certify (K:=123) (blocks:=71) (s:=(-208)) (t:=4637) (by decide +kernel) s111347x0_1 p111347x0_3 (by decide +kernel))
private theorem g111347 : Mixed 111348 111373 := from_sparse (skip_interval (n:=25) (w:=0x4548080608088080a04018098300098081204028081608018080e04) (by decide +kernel))
private theorem s111373x0_1 : Sum (candidate 111373) 1 123 (-198) := checked (by decide +kernel)
private theorem p111373x0_1 : Sum (page 111373) 0 32 8251 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111373x1_2 : Sum (page 111373) 32 32 (-6691) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111373x2_3 : Sum (page 111373) 64 7 3067 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111373x1_3 : Sum (page 111373) 32 39 (-3624) := join (a:=32) (n:=32) (m:=7) (z:=(-6691)) (w:=3067) p111373x1_2 p111373x2_3
private theorem p111373x0_3 : Sum (page 111373) 0 71 4627 := join (a:=0) (n:=32) (m:=39) (z:=8251) (w:=(-3624)) p111373x0_1 p111373x1_3
private theorem r111373 : Mixed 111373 111374 := rect_one (certify (K:=123) (blocks:=71) (s:=(-198)) (t:=4627) (by decide +kernel) s111373x0_1 p111373x0_3 (by decide +kernel))
private theorem g111373 : Mixed 111374 111409 := from_sparse (skip_interval (n:=35) (w:=0x404a0201810ca02088200602058100a02048800e020b8100602028203e0201810fe0218840a202) (by decide +kernel))
private theorem s111409x0_1 : Sum (candidate 111409) 1 123 (-170) := checked (by decide +kernel)
private theorem p111409x0_1 : Sum (page 111409) 0 32 8217 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111409x1_2 : Sum (page 111409) 32 32 (-6680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111409x2_3 : Sum (page 111409) 64 7 3062 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111409x1_3 : Sum (page 111409) 32 39 (-3618) := join (a:=32) (n:=32) (m:=7) (z:=(-6680)) (w:=3062) p111409x1_2 p111409x2_3
private theorem p111409x0_3 : Sum (page 111409) 0 71 4599 := join (a:=0) (n:=32) (m:=39) (z:=8217) (w:=(-3618)) p111409x0_1 p111409x1_3
private theorem r111409 : Mixed 111409 111410 := rect_one (certify (K:=123) (blocks:=71) (s:=(-170)) (t:=4599) (by decide +kernel) s111409x0_1 p111409x0_3 (by decide +kernel))
private theorem g111409 : Mixed 111410 111427 := from_sparse (skip_interval (n:=17) (w:=0x20c9000602218100e02018200a02158101202) (by decide +kernel))
private theorem s111427x0_1 : Sum (candidate 111427) 1 123 (-179) := checked (by decide +kernel)
private theorem p111427x0_1 : Sum (page 111427) 0 32 8258 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111427x1_2 : Sum (page 111427) 32 32 (-6715) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111427x2_3 : Sum (page 111427) 64 7 3065 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111427x1_3 : Sum (page 111427) 32 39 (-3650) := join (a:=32) (n:=32) (m:=7) (z:=(-6715)) (w:=3065) p111427x1_2 p111427x2_3
private theorem p111427x0_3 : Sum (page 111427) 0 71 4608 := join (a:=0) (n:=32) (m:=39) (z:=8258) (w:=(-3650)) p111427x0_1 p111427x1_3
private theorem r111427 : Mixed 111427 111428 := rect_one (certify (K:=123) (blocks:=71) (s:=(-179)) (t:=4608) (by decide +kernel) s111427x0_1 p111427x0_3 (by decide +kernel))
private theorem g111427 : Mixed 111428 111431 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s111431x0_1 : Sum (candidate 111431) 1 123 (-200) := checked (by decide +kernel)
private theorem p111431x0_1 : Sum (page 111431) 0 32 8271 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111431x1_2 : Sum (page 111431) 32 32 (-6708) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111431x2_3 : Sum (page 111431) 64 7 3066 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111431x1_3 : Sum (page 111431) 32 39 (-3642) := join (a:=32) (n:=32) (m:=7) (z:=(-6708)) (w:=3066) p111431x1_2 p111431x2_3
private theorem p111431x0_3 : Sum (page 111431) 0 71 4629 := join (a:=0) (n:=32) (m:=39) (z:=8271) (w:=(-3642)) p111431x0_1 p111431x1_3
private theorem r111431 : Mixed 111431 111432 := rect_one (certify (K:=123) (blocks:=71) (s:=(-200)) (t:=4629) (by decide +kernel) s111431x0_1 p111431x0_3 (by decide +kernel))
private theorem g111431 : Mixed 111432 111439 := from_sparse (skip_interval (n:=7) (w:=0x85e04018080e08) (by decide +kernel))
private theorem s111439x0_1 : Sum (candidate 111439) 1 123 (-168) := checked (by decide +kernel)
private theorem p111439x0_1 : Sum (page 111439) 0 32 8247 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111439x1_2 : Sum (page 111439) 32 32 (-6707) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111439x2_3 : Sum (page 111439) 64 7 3057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111439x1_3 : Sum (page 111439) 32 39 (-3650) := join (a:=32) (n:=32) (m:=7) (z:=(-6707)) (w:=3057) p111439x1_2 p111439x2_3
private theorem p111439x0_3 : Sum (page 111439) 0 71 4597 := join (a:=0) (n:=32) (m:=39) (z:=8247) (w:=(-3650)) p111439x0_1 p111439x1_3
private theorem r111439 : Mixed 111439 111440 := rect_one (certify (K:=123) (blocks:=71) (s:=(-168)) (t:=4597) (by decide +kernel) s111439x0_1 p111439x0_3 (by decide +kernel))
private theorem g111439 : Mixed 111440 111443 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s111443x0_1 : Sum (candidate 111443) 1 123 (-179) := checked (by decide +kernel)
private theorem p111443x0_1 : Sum (page 111443) 0 32 8247 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111443x1_2 : Sum (page 111443) 32 32 (-6700) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111443x2_3 : Sum (page 111443) 64 7 3061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111443x1_3 : Sum (page 111443) 32 39 (-3639) := join (a:=32) (n:=32) (m:=7) (z:=(-6700)) (w:=3061) p111443x1_2 p111443x2_3
private theorem p111443x0_3 : Sum (page 111443) 0 71 4608 := join (a:=0) (n:=32) (m:=39) (z:=8247) (w:=(-3639)) p111443x0_1 p111443x1_3
private theorem r111443 : Mixed 111443 111444 := rect_one (certify (K:=123) (blocks:=71) (s:=(-179)) (t:=4608) (by decide +kernel) s111443x0_1 p111443x0_3 (by decide +kernel))
private theorem g111443 : Mixed 111444 111467 := from_sparse (skip_interval (n:=23) (w:=0x81208058080e0401809c6200280806041d8081a08048080a04) (by decide +kernel))
private theorem s111467x0_1 : Sum (candidate 111467) 1 123 (-154) := checked (by decide +kernel)
private theorem p111467x0_1 : Sum (page 111467) 0 32 8252 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111467x1_2 : Sum (page 111467) 32 32 (-6738) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111467x2_3 : Sum (page 111467) 64 7 3069 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111467x1_3 : Sum (page 111467) 32 39 (-3669) := join (a:=32) (n:=32) (m:=7) (z:=(-6738)) (w:=3069) p111467x1_2 p111467x2_3
private theorem p111467x0_3 : Sum (page 111467) 0 71 4583 := join (a:=0) (n:=32) (m:=39) (z:=8252) (w:=(-3669)) p111467x0_1 p111467x1_3
private theorem r111467 : Mixed 111467 111468 := rect_one (certify (K:=123) (blocks:=71) (s:=(-154)) (t:=4583) (by decide +kernel) s111467x0_1 p111467x0_3 (by decide +kernel))
private theorem g111467 : Mixed 111468 111487 := from_sparse (skip_interval (n:=19) (w:=0x80a040d8082e081480806040c8082610018082204) (by decide +kernel))
private theorem s111487x0_1 : Sum (candidate 111487) 1 123 (-169) := checked (by decide +kernel)
private theorem p111487x0_1 : Sum (page 111487) 0 32 8227 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111487x1_2 : Sum (page 111487) 32 32 (-6715) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111487x2_3 : Sum (page 111487) 64 7 3086 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111487x1_3 : Sum (page 111487) 32 39 (-3629) := join (a:=32) (n:=32) (m:=7) (z:=(-6715)) (w:=3086) p111487x1_2 p111487x2_3
private theorem p111487x0_3 : Sum (page 111487) 0 71 4598 := join (a:=0) (n:=32) (m:=39) (z:=8227) (w:=(-3629)) p111487x0_1 p111487x1_3
private theorem r111487 : Mixed 111487 111488 := rect_one (certify (K:=123) (blocks:=71) (s:=(-169)) (t:=4598) (by decide +kernel) s111487x0_1 p111487x0_3 (by decide +kernel))
private theorem g111487 : Mixed 111488 111491 := from_sparse (skip_interval (n:=3) (w:=0x80680) (by decide +kernel))
private theorem s111491x0_1 : Sum (candidate 111491) 1 123 (-182) := checked (by decide +kernel)
private theorem p111491x0_1 : Sum (page 111491) 0 32 8246 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111491x1_2 : Sum (page 111491) 32 32 (-6717) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111491x2_3 : Sum (page 111491) 64 7 3082 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111491x1_3 : Sum (page 111491) 32 39 (-3635) := join (a:=32) (n:=32) (m:=7) (z:=(-6717)) (w:=3082) p111491x1_2 p111491x2_3
private theorem p111491x0_3 : Sum (page 111491) 0 71 4611 := join (a:=0) (n:=32) (m:=39) (z:=8246) (w:=(-3635)) p111491x0_1 p111491x1_3
private theorem r111491 : Mixed 111491 111492 := rect_one (certify (K:=123) (blocks:=71) (s:=(-182)) (t:=4611) (by decide +kernel) s111491x0_1 p111491x0_3 (by decide +kernel))
private theorem g111491 : Mixed 111492 111493 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s111493x0_1 : Sum (candidate 111493) 1 123 (-173) := checked (by decide +kernel)
private theorem p111493x0_1 : Sum (page 111493) 0 32 8240 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111493x1_2 : Sum (page 111493) 32 32 (-6723) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111493x2_3 : Sum (page 111493) 64 7 3085 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111493x1_3 : Sum (page 111493) 32 39 (-3638) := join (a:=32) (n:=32) (m:=7) (z:=(-6723)) (w:=3085) p111493x1_2 p111493x2_3
private theorem p111493x0_3 : Sum (page 111493) 0 71 4602 := join (a:=0) (n:=32) (m:=39) (z:=8240) (w:=(-3638)) p111493x0_1 p111493x1_3
private theorem r111493 : Mixed 111493 111494 := rect_one (certify (K:=123) (blocks:=71) (s:=(-173)) (t:=4602) (by decide +kernel) s111493x0_1 p111493x0_3 (by decide +kernel))
private theorem g111493 : Mixed 111494 111497 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s111497x0_1 : Sum (candidate 111497) 1 123 (-159) := checked (by decide +kernel)
private theorem p111497x0_1 : Sum (page 111497) 0 32 8249 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111497x1_2 : Sum (page 111497) 32 32 (-6736) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111497x2_3 : Sum (page 111497) 64 7 3075 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111497x1_3 : Sum (page 111497) 32 39 (-3661) := join (a:=32) (n:=32) (m:=7) (z:=(-6736)) (w:=3075) p111497x1_2 p111497x2_3
private theorem p111497x0_3 : Sum (page 111497) 0 71 4588 := join (a:=0) (n:=32) (m:=39) (z:=8249) (w:=(-3661)) p111497x0_1 p111497x1_3
private theorem r111497 : Mixed 111497 111498 := rect_one (certify (K:=123) (blocks:=71) (s:=(-159)) (t:=4588) (by decide +kernel) s111497x0_1 p111497x0_3 (by decide +kernel))
private theorem g111497 : Mixed 111498 111509 := from_sparse (skip_interval (n:=11) (w:=0x100602028400e02048105602) (by decide +kernel))
private theorem s111509x0_1 : Sum (candidate 111509) 1 123 (-184) := checked (by decide +kernel)
private theorem p111509x0_1 : Sum (page 111509) 0 32 8248 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111509x1_2 : Sum (page 111509) 32 32 (-6712) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111509x2_3 : Sum (page 111509) 64 7 3077 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111509x1_3 : Sum (page 111509) 32 39 (-3635) := join (a:=32) (n:=32) (m:=7) (z:=(-6712)) (w:=3077) p111509x1_2 p111509x2_3
private theorem p111509x0_3 : Sum (page 111509) 0 71 4613 := join (a:=0) (n:=32) (m:=39) (z:=8248) (w:=(-3635)) p111509x0_1 p111509x1_3
private theorem r111509 : Mixed 111509 111510 := rect_one (certify (K:=123) (blocks:=71) (s:=(-184)) (t:=4613) (by decide +kernel) s111509x0_1 p111509x0_3 (by decide +kernel))
private theorem g111509 : Mixed 111510 111521 := from_sparse (skip_interval (n:=11) (w:=0x801202038100a02018202602) (by decide +kernel))
private theorem s111521x0_1 : Sum (candidate 111521) 1 123 (-204) := checked (by decide +kernel)
private theorem p111521x0_1 : Sum (page 111521) 0 32 8248 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111521x1_2 : Sum (page 111521) 32 32 (-6672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111521x2_3 : Sum (page 111521) 64 7 3057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111521x1_3 : Sum (page 111521) 32 39 (-3615) := join (a:=32) (n:=32) (m:=7) (z:=(-6672)) (w:=3057) p111521x1_2 p111521x2_3
private theorem p111521x0_3 : Sum (page 111521) 0 71 4633 := join (a:=0) (n:=32) (m:=39) (z:=8248) (w:=(-3615)) p111521x0_1 p111521x1_3
private theorem r111521 : Mixed 111521 111522 := rect_one (certify (K:=123) (blocks:=71) (s:=(-204)) (t:=4633) (by decide +kernel) s111521x0_1 p111521x0_3 (by decide +kernel))
private theorem g111521 : Mixed 111522 111533 := from_sparse (skip_interval (n:=11) (w:=0x100602058201a0201811ca02) (by decide +kernel))
private theorem s111533x0_1 : Sum (candidate 111533) 1 123 (-197) := checked (by decide +kernel)
private theorem p111533x0_1 : Sum (page 111533) 0 32 8221 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111533x1_2 : Sum (page 111533) 32 32 (-6652) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111533x2_3 : Sum (page 111533) 64 7 3057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111533x1_3 : Sum (page 111533) 32 39 (-3595) := join (a:=32) (n:=32) (m:=7) (z:=(-6652)) (w:=3057) p111533x1_2 p111533x2_3
private theorem p111533x0_3 : Sum (page 111533) 0 71 4626 := join (a:=0) (n:=32) (m:=39) (z:=8221) (w:=(-3595)) p111533x0_1 p111533x1_3
private theorem r111533 : Mixed 111533 111534 := rect_one (certify (K:=123) (blocks:=71) (s:=(-197)) (t:=4626) (by decide +kernel) s111533x0_1 p111533x0_3 (by decide +kernel))
private theorem g111533 : Mixed 111534 111539 := from_sparse (skip_interval (n:=5) (w:=0x2088400a02) (by decide +kernel))
private theorem s111539x0_1 : Sum (candidate 111539) 1 123 (-212) := checked (by decide +kernel)
private theorem p111539x0_1 : Sum (page 111539) 0 32 8259 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111539x1_2 : Sum (page 111539) 32 32 (-6668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111539x2_3 : Sum (page 111539) 64 7 3050 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111539x1_3 : Sum (page 111539) 32 39 (-3618) := join (a:=32) (n:=32) (m:=7) (z:=(-6668)) (w:=3050) p111539x1_2 p111539x2_3
private theorem p111539x0_3 : Sum (page 111539) 0 71 4641 := join (a:=0) (n:=32) (m:=39) (z:=8259) (w:=(-3618)) p111539x0_1 p111539x1_3
private theorem r111539 : Mixed 111539 111540 := rect_one (certify (K:=123) (blocks:=71) (s:=(-212)) (t:=4641) (by decide +kernel) s111539x0_1 p111539x0_3 (by decide +kernel))
private theorem g111539 : Mixed 111540 111577 := from_sparse (skip_interval (n:=37) (w:=0x80c8081204088083e10018080a040e80806080380a3204048081a40058080604a58080a08018088e04) (by decide +kernel))
private theorem s111577x0_1 : Sum (candidate 111577) 1 123 (-235) := checked (by decide +kernel)
private theorem p111577x0_1 : Sum (page 111577) 0 32 8212 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111577x1_2 : Sum (page 111577) 32 32 (-6601) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111577x2_3 : Sum (page 111577) 64 7 3053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111577x1_3 : Sum (page 111577) 32 39 (-3548) := join (a:=32) (n:=32) (m:=7) (z:=(-6601)) (w:=3053) p111577x1_2 p111577x2_3
private theorem p111577x0_3 : Sum (page 111577) 0 71 4664 := join (a:=0) (n:=32) (m:=39) (z:=8212) (w:=(-3548)) p111577x0_1 p111577x1_3
private theorem r111577 : Mixed 111577 111578 := rect_one (certify (K:=123) (blocks:=71) (s:=(-235)) (t:=4664) (by decide +kernel) s111577x0_1 p111577x0_3 (by decide +kernel))
private theorem g111577 : Mixed 111578 111581 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s111581x0_1 : Sum (candidate 111581) 1 123 (-247) := checked (by decide +kernel)
private theorem p111581x0_1 : Sum (page 111581) 0 32 8216 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111581x1_2 : Sum (page 111581) 32 32 (-6597) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111581x2_3 : Sum (page 111581) 64 7 3057 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111581x1_3 : Sum (page 111581) 32 39 (-3540) := join (a:=32) (n:=32) (m:=7) (z:=(-6597)) (w:=3057) p111581x1_2 p111581x2_3
private theorem p111581x0_3 : Sum (page 111581) 0 71 4676 := join (a:=0) (n:=32) (m:=39) (z:=8216) (w:=(-3540)) p111581x0_1 p111581x1_3
private theorem r111581 : Mixed 111581 111582 := rect_one (certify (K:=123) (blocks:=71) (s:=(-247)) (t:=4676) (by decide +kernel) s111581x0_1 p111581x0_3 (by decide +kernel))
private theorem g111581 : Mixed 111582 111593 := from_sparse (skip_interval (n:=11) (w:=0x2036024b8100e0201881e202) (by decide +kernel))
private theorem s111593x0_1 : Sum (candidate 111593) 1 123 (-242) := checked (by decide +kernel)
private theorem p111593x0_1 : Sum (page 111593) 0 32 8234 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111593x1_2 : Sum (page 111593) 32 32 (-6622) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111593x2_3 : Sum (page 111593) 64 7 3059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111593x1_3 : Sum (page 111593) 32 39 (-3563) := join (a:=32) (n:=32) (m:=7) (z:=(-6622)) (w:=3059) p111593x1_2 p111593x2_3
private theorem p111593x0_3 : Sum (page 111593) 0 71 4671 := join (a:=0) (n:=32) (m:=39) (z:=8234) (w:=(-3563)) p111593x0_1 p111593x1_3
private theorem r111593 : Mixed 111593 111594 := rect_one (certify (K:=123) (blocks:=71) (s:=(-242)) (t:=4671) (by decide +kernel) s111593x0_1 p111593x0_3 (by decide +kernel))
private theorem g111593 : Mixed 111594 111599 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s111599x0_1 : Sum (candidate 111599) 1 123 (-226) := checked (by decide +kernel)
private theorem p111599x0_1 : Sum (page 111599) 0 32 8232 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111599x1_2 : Sum (page 111599) 32 32 (-6638) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111599x2_3 : Sum (page 111599) 64 7 3061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111599x1_3 : Sum (page 111599) 32 39 (-3577) := join (a:=32) (n:=32) (m:=7) (z:=(-6638)) (w:=3061) p111599x1_2 p111599x2_3
private theorem p111599x0_3 : Sum (page 111599) 0 71 4655 := join (a:=0) (n:=32) (m:=39) (z:=8232) (w:=(-3577)) p111599x0_1 p111599x1_3
private theorem r111599 : Mixed 111599 111600 := rect_one (certify (K:=123) (blocks:=71) (s:=(-226)) (t:=4655) (by decide +kernel) s111599x0_1 p111599x0_3 (by decide +kernel))
private theorem g111599 : Mixed 111600 111611 := from_sparse (skip_interval (n:=11) (w:=0x81208748080a04018080e10) (by decide +kernel))
private theorem s111611x0_1 : Sum (candidate 111611) 1 123 (-212) := checked (by decide +kernel)
private theorem p111611x0_1 : Sum (page 111611) 0 32 8219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111611x1_2 : Sum (page 111611) 32 32 (-6628) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111611x2_3 : Sum (page 111611) 64 7 3050 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111611x1_3 : Sum (page 111611) 32 39 (-3578) := join (a:=32) (n:=32) (m:=7) (z:=(-6628)) (w:=3050) p111611x1_2 p111611x2_3
private theorem p111611x0_3 : Sum (page 111611) 0 71 4641 := join (a:=0) (n:=32) (m:=39) (z:=8219) (w:=(-3578)) p111611x0_1 p111611x1_3
private theorem r111611 : Mixed 111611 111612 := rect_one (certify (K:=123) (blocks:=71) (s:=(-212)) (t:=4641) (by decide +kernel) s111611x0_1 p111611x0_3 (by decide +kernel))
private theorem g111611 : Mixed 111612 111623 := from_sparse (skip_interval (n:=11) (w:=0x8060469808166d01809de04) (by decide +kernel))
private theorem s111623x0_1 : Sum (candidate 111623) 1 123 (-237) := checked (by decide +kernel)
private theorem p111623x0_1 : Sum (page 111623) 0 32 8234 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111623x1_2 : Sum (page 111623) 32 32 (-6621) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111623x2_3 : Sum (page 111623) 64 7 3053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111623x1_3 : Sum (page 111623) 32 39 (-3568) := join (a:=32) (n:=32) (m:=7) (z:=(-6621)) (w:=3053) p111623x1_2 p111623x2_3
private theorem p111623x0_3 : Sum (page 111623) 0 71 4666 := join (a:=0) (n:=32) (m:=39) (z:=8234) (w:=(-3568)) p111623x0_1 p111623x1_3
private theorem r111623 : Mixed 111623 111624 := rect_one (certify (K:=123) (blocks:=71) (s:=(-237)) (t:=4666) (by decide +kernel) s111623x0_1 p111623x0_3 (by decide +kernel))
private theorem g111623 : Mixed 111624 111637 := from_sparse (skip_interval (n:=13) (w:=0x4028080610068080e0404808fa08) (by decide +kernel))
private theorem s111637x0_1 : Sum (candidate 111637) 1 123 (-278) := checked (by decide +kernel)
private theorem p111637x0_1 : Sum (page 111637) 0 32 8258 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111637x1_2 : Sum (page 111637) 32 32 (-6609) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111637x2_3 : Sum (page 111637) 64 7 3058 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111637x1_3 : Sum (page 111637) 32 39 (-3551) := join (a:=32) (n:=32) (m:=7) (z:=(-6609)) (w:=3058) p111637x1_2 p111637x2_3
private theorem p111637x0_3 : Sum (page 111637) 0 71 4707 := join (a:=0) (n:=32) (m:=39) (z:=8258) (w:=(-3551)) p111637x0_1 p111637x1_3
private theorem r111637 : Mixed 111637 111638 := rect_one (certify (K:=123) (blocks:=71) (s:=(-278)) (t:=4707) (by decide +kernel) s111637x0_1 p111637x0_3 (by decide +kernel))
private theorem g111637 : Mixed 111638 111641 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s111641x0_1 : Sum (candidate 111641) 1 123 (-264) := checked (by decide +kernel)
private theorem p111641x0_1 : Sum (page 111641) 0 32 8252 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111641x1_2 : Sum (page 111641) 32 32 (-6620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111641x2_3 : Sum (page 111641) 64 7 3061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111641x1_3 : Sum (page 111641) 32 39 (-3559) := join (a:=32) (n:=32) (m:=7) (z:=(-6620)) (w:=3061) p111641x1_2 p111641x2_3
private theorem p111641x0_3 : Sum (page 111641) 0 71 4693 := join (a:=0) (n:=32) (m:=39) (z:=8252) (w:=(-3559)) p111641x0_1 p111641x1_3
private theorem r111641 : Mixed 111641 111642 := rect_one (certify (K:=123) (blocks:=71) (s:=(-264)) (t:=4693) (by decide +kernel) s111641x0_1 p111641x0_3 (by decide +kernel))
private theorem g111641 : Mixed 111642 111653 := from_sparse (skip_interval (n:=11) (w:=0x1006029b880c2020d8100e02) (by decide +kernel))
private theorem s111653x0_1 : Sum (candidate 111653) 1 123 (-285) := checked (by decide +kernel)
private theorem p111653x0_1 : Sum (page 111653) 0 32 8253 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111653x1_2 : Sum (page 111653) 32 32 (-6599) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111653x2_3 : Sum (page 111653) 64 7 3060 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111653x1_3 : Sum (page 111653) 32 39 (-3539) := join (a:=32) (n:=32) (m:=7) (z:=(-6599)) (w:=3060) p111653x1_2 p111653x2_3
private theorem p111653x0_3 : Sum (page 111653) 0 71 4714 := join (a:=0) (n:=32) (m:=39) (z:=8253) (w:=(-3539)) p111653x0_1 p111653x1_3
private theorem r111653 : Mixed 111653 111654 := rect_one (certify (K:=123) (blocks:=71) (s:=(-285)) (t:=4714) (by decide +kernel) s111653x0_1 p111653x0_3 (by decide +kernel))
private theorem g111653 : Mixed 111654 111659 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s111659x0_1 : Sum (candidate 111659) 1 123 (-287) := checked (by decide +kernel)
private theorem p111659x0_1 : Sum (page 111659) 0 32 8220 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111659x1_2 : Sum (page 111659) 32 32 (-6570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111659x2_3 : Sum (page 111659) 64 7 3066 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111659x1_3 : Sum (page 111659) 32 39 (-3504) := join (a:=32) (n:=32) (m:=7) (z:=(-6570)) (w:=3066) p111659x1_2 p111659x2_3
private theorem p111659x0_3 : Sum (page 111659) 0 71 4716 := join (a:=0) (n:=32) (m:=39) (z:=8220) (w:=(-3504)) p111659x0_1 p111659x1_3
private theorem r111659 : Mixed 111659 111660 := rect_one (certify (K:=123) (blocks:=71) (s:=(-287)) (t:=4716) (by decide +kernel) s111659x0_1 p111659x0_3 (by decide +kernel))
private theorem g111659 : Mixed 111660 111667 := from_sparse (skip_interval (n:=7) (w:=0x80a10048081604) (by decide +kernel))
private theorem s111667x0_1 : Sum (candidate 111667) 1 123 (-294) := checked (by decide +kernel)
private theorem p111667x0_1 : Sum (page 111667) 0 32 8248 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111667x1_2 : Sum (page 111667) 32 32 (-6598) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111667x2_3 : Sum (page 111667) 64 7 3073 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111667x1_3 : Sum (page 111667) 32 39 (-3525) := join (a:=32) (n:=32) (m:=7) (z:=(-6598)) (w:=3073) p111667x1_2 p111667x2_3
private theorem p111667x0_3 : Sum (page 111667) 0 71 4723 := join (a:=0) (n:=32) (m:=39) (z:=8248) (w:=(-3525)) p111667x0_1 p111667x1_3
private theorem r111667 : Mixed 111667 111668 := rect_one (certify (K:=123) (blocks:=71) (s:=(-294)) (t:=4723) (by decide +kernel) s111667x0_1 p111667x0_3 (by decide +kernel))
private theorem g111667 : Mixed 111668 111697 := from_sparse (skip_interval (n:=29) (w:=0x100280806041e8088608018080a043c80812400e8096a04018082208188080604) (by decide +kernel))
private theorem s111697x0_1 : Sum (candidate 111697) 1 123 (-264) := checked (by decide +kernel)
private theorem p111697x0_1 : Sum (page 111697) 0 32 8239 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111697x1_2 : Sum (page 111697) 32 32 (-6592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111697x2_3 : Sum (page 111697) 64 7 3046 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111697x1_3 : Sum (page 111697) 32 39 (-3546) := join (a:=32) (n:=32) (m:=7) (z:=(-6592)) (w:=3046) p111697x1_2 p111697x2_3
private theorem p111697x0_3 : Sum (page 111697) 0 71 4693 := join (a:=0) (n:=32) (m:=39) (z:=8239) (w:=(-3546)) p111697x0_1 p111697x1_3
private theorem r111697 : Mixed 111697 111698 := rect_one (certify (K:=123) (blocks:=71) (s:=(-264)) (t:=4693) (by decide +kernel) s111697x0_1 p111697x0_3 (by decide +kernel))
private theorem g111697 : Mixed 111698 111721 := from_sparse (skip_interval (n:=23) (w:=0x205e02048100a02038800602548102202018204a0209810a202) (by decide +kernel))
private theorem s111721x0_1 : Sum (candidate 111721) 1 123 (-245) := checked (by decide +kernel)
private theorem p111721x0_1 : Sum (page 111721) 0 32 8243 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111721x1_2 : Sum (page 111721) 32 32 (-6610) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111721x2_3 : Sum (page 111721) 64 7 3041 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p111721x1_3 : Sum (page 111721) 32 39 (-3569) := join (a:=32) (n:=32) (m:=7) (z:=(-6610)) (w:=3041) p111721x1_2 p111721x2_3
private theorem p111721x0_3 : Sum (page 111721) 0 71 4674 := join (a:=0) (n:=32) (m:=39) (z:=8243) (w:=(-3569)) p111721x0_1 p111721x1_3
private theorem r111721 : Mixed 111721 111722 := rect_one (certify (K:=123) (blocks:=71) (s:=(-245)) (t:=4674) (by decide +kernel) s111721x0_1 p111721x0_3 (by decide +kernel))
private theorem g111721 : Mixed 111722 111731 := from_sparse (skip_interval (n:=9) (w:=0x2018400e020c8100602) (by decide +kernel))
private theorem h0_1 : Mixed 111121 111122 := r111121
private theorem h1_2 : Mixed 111122 111127 := g111121
private theorem h2_3 : Mixed 111127 111128 := r111127
private theorem h1_3 : Mixed 111122 111128 := mixed_join (b:=111127) h1_2 h2_3
private theorem h0_3 : Mixed 111121 111128 := mixed_join (b:=111122) h0_1 h1_3
private theorem h3_4 : Mixed 111128 111143 := g111127
private theorem h4_5 : Mixed 111143 111144 := r111143
private theorem h5_6 : Mixed 111144 111149 := g111143
private theorem h4_6 : Mixed 111143 111149 := mixed_join (b:=111144) h4_5 h5_6
private theorem h3_6 : Mixed 111128 111149 := mixed_join (b:=111143) h3_4 h4_6
private theorem h0_6 : Mixed 111121 111149 := mixed_join (b:=111128) h0_3 h3_6
private theorem h6_7 : Mixed 111149 111150 := r111149
private theorem h7_8 : Mixed 111150 111187 := g111149
private theorem h8_9 : Mixed 111187 111188 := r111187
private theorem h7_9 : Mixed 111150 111188 := mixed_join (b:=111187) h7_8 h8_9
private theorem h6_9 : Mixed 111149 111188 := mixed_join (b:=111150) h6_7 h7_9
private theorem h9_10 : Mixed 111188 111191 := g111187
private theorem h10_11 : Mixed 111191 111192 := r111191
private theorem h11_12 : Mixed 111192 111211 := g111191
private theorem h10_12 : Mixed 111191 111211 := mixed_join (b:=111192) h10_11 h11_12
private theorem h9_12 : Mixed 111188 111211 := mixed_join (b:=111191) h9_10 h10_12
private theorem h6_12 : Mixed 111149 111211 := mixed_join (b:=111188) h6_9 h9_12
private theorem h0_12 : Mixed 111121 111211 := mixed_join (b:=111149) h0_6 h6_12
private theorem h12_13 : Mixed 111211 111212 := r111211
private theorem h13_14 : Mixed 111212 111217 := g111211
private theorem h14_15 : Mixed 111217 111218 := r111217
private theorem h13_15 : Mixed 111212 111218 := mixed_join (b:=111217) h13_14 h14_15
private theorem h12_15 : Mixed 111211 111218 := mixed_join (b:=111212) h12_13 h13_15
private theorem h15_16 : Mixed 111218 111227 := g111217
private theorem h16_17 : Mixed 111227 111228 := r111227
private theorem h17_18 : Mixed 111228 111229 := g111227
private theorem h16_18 : Mixed 111227 111229 := mixed_join (b:=111228) h16_17 h17_18
private theorem h15_18 : Mixed 111218 111229 := mixed_join (b:=111227) h15_16 h16_18
private theorem h12_18 : Mixed 111211 111229 := mixed_join (b:=111218) h12_15 h15_18
private theorem h18_19 : Mixed 111229 111230 := r111229
private theorem h19_20 : Mixed 111230 111253 := g111229
private theorem h20_21 : Mixed 111253 111254 := r111253
private theorem h19_21 : Mixed 111230 111254 := mixed_join (b:=111253) h19_20 h20_21
private theorem h18_21 : Mixed 111229 111254 := mixed_join (b:=111230) h18_19 h19_21
private theorem h21_22 : Mixed 111254 111263 := g111253
private theorem h22_23 : Mixed 111263 111264 := r111263
private theorem h23_24 : Mixed 111264 111269 := g111263
private theorem h22_24 : Mixed 111263 111269 := mixed_join (b:=111264) h22_23 h23_24
private theorem h21_24 : Mixed 111254 111269 := mixed_join (b:=111263) h21_22 h22_24
private theorem h18_24 : Mixed 111229 111269 := mixed_join (b:=111254) h18_21 h21_24
private theorem h12_24 : Mixed 111211 111269 := mixed_join (b:=111229) h12_18 h18_24
private theorem h0_24 : Mixed 111121 111269 := mixed_join (b:=111211) h0_12 h12_24
private theorem h24_25 : Mixed 111269 111270 := r111269
private theorem h25_26 : Mixed 111270 111271 := g111269
private theorem h26_27 : Mixed 111271 111272 := r111271
private theorem h25_27 : Mixed 111270 111272 := mixed_join (b:=111271) h25_26 h26_27
private theorem h24_27 : Mixed 111269 111272 := mixed_join (b:=111270) h24_25 h25_27
private theorem h27_28 : Mixed 111272 111301 := g111271
private theorem h28_29 : Mixed 111301 111302 := r111301
private theorem h29_30 : Mixed 111302 111317 := g111301
private theorem h28_30 : Mixed 111301 111317 := mixed_join (b:=111302) h28_29 h29_30
private theorem h27_30 : Mixed 111272 111317 := mixed_join (b:=111301) h27_28 h28_30
private theorem h24_30 : Mixed 111269 111317 := mixed_join (b:=111272) h24_27 h27_30
private theorem h30_31 : Mixed 111317 111318 := r111317
private theorem h31_32 : Mixed 111318 111323 := g111317
private theorem h32_33 : Mixed 111323 111324 := r111323
private theorem h31_33 : Mixed 111318 111324 := mixed_join (b:=111323) h31_32 h32_33
private theorem h30_33 : Mixed 111317 111324 := mixed_join (b:=111318) h30_31 h31_33
private theorem h33_34 : Mixed 111324 111337 := g111323
private theorem h34_35 : Mixed 111337 111338 := r111337
private theorem h35_36 : Mixed 111338 111341 := g111337
private theorem h34_36 : Mixed 111337 111341 := mixed_join (b:=111338) h34_35 h35_36
private theorem h33_36 : Mixed 111324 111341 := mixed_join (b:=111337) h33_34 h34_36
private theorem h30_36 : Mixed 111317 111341 := mixed_join (b:=111324) h30_33 h33_36
private theorem h24_36 : Mixed 111269 111341 := mixed_join (b:=111317) h24_30 h30_36
private theorem h36_37 : Mixed 111341 111342 := r111341
private theorem h37_38 : Mixed 111342 111347 := g111341
private theorem h38_39 : Mixed 111347 111348 := r111347
private theorem h37_39 : Mixed 111342 111348 := mixed_join (b:=111347) h37_38 h38_39
private theorem h36_39 : Mixed 111341 111348 := mixed_join (b:=111342) h36_37 h37_39
private theorem h39_40 : Mixed 111348 111373 := g111347
private theorem h40_41 : Mixed 111373 111374 := r111373
private theorem h41_42 : Mixed 111374 111409 := g111373
private theorem h40_42 : Mixed 111373 111409 := mixed_join (b:=111374) h40_41 h41_42
private theorem h39_42 : Mixed 111348 111409 := mixed_join (b:=111373) h39_40 h40_42
private theorem h36_42 : Mixed 111341 111409 := mixed_join (b:=111348) h36_39 h39_42
private theorem h42_43 : Mixed 111409 111410 := r111409
private theorem h43_44 : Mixed 111410 111427 := g111409
private theorem h44_45 : Mixed 111427 111428 := r111427
private theorem h43_45 : Mixed 111410 111428 := mixed_join (b:=111427) h43_44 h44_45
private theorem h42_45 : Mixed 111409 111428 := mixed_join (b:=111410) h42_43 h43_45
private theorem h45_46 : Mixed 111428 111431 := g111427
private theorem h46_47 : Mixed 111431 111432 := r111431
private theorem h47_48 : Mixed 111432 111439 := g111431
private theorem h46_48 : Mixed 111431 111439 := mixed_join (b:=111432) h46_47 h47_48
private theorem h45_48 : Mixed 111428 111439 := mixed_join (b:=111431) h45_46 h46_48
private theorem h42_48 : Mixed 111409 111439 := mixed_join (b:=111428) h42_45 h45_48
private theorem h36_48 : Mixed 111341 111439 := mixed_join (b:=111409) h36_42 h42_48
private theorem h24_48 : Mixed 111269 111439 := mixed_join (b:=111341) h24_36 h36_48
private theorem h0_48 : Mixed 111121 111439 := mixed_join (b:=111269) h0_24 h24_48
private theorem h48_49 : Mixed 111439 111440 := r111439
private theorem h49_50 : Mixed 111440 111443 := g111439
private theorem h50_51 : Mixed 111443 111444 := r111443
private theorem h49_51 : Mixed 111440 111444 := mixed_join (b:=111443) h49_50 h50_51
private theorem h48_51 : Mixed 111439 111444 := mixed_join (b:=111440) h48_49 h49_51
private theorem h51_52 : Mixed 111444 111467 := g111443
private theorem h52_53 : Mixed 111467 111468 := r111467
private theorem h53_54 : Mixed 111468 111487 := g111467
private theorem h52_54 : Mixed 111467 111487 := mixed_join (b:=111468) h52_53 h53_54
private theorem h51_54 : Mixed 111444 111487 := mixed_join (b:=111467) h51_52 h52_54
private theorem h48_54 : Mixed 111439 111487 := mixed_join (b:=111444) h48_51 h51_54
private theorem h54_55 : Mixed 111487 111488 := r111487
private theorem h55_56 : Mixed 111488 111491 := g111487
private theorem h56_57 : Mixed 111491 111492 := r111491
private theorem h55_57 : Mixed 111488 111492 := mixed_join (b:=111491) h55_56 h56_57
private theorem h54_57 : Mixed 111487 111492 := mixed_join (b:=111488) h54_55 h55_57
private theorem h57_58 : Mixed 111492 111493 := g111491
private theorem h58_59 : Mixed 111493 111494 := r111493
private theorem h59_60 : Mixed 111494 111497 := g111493
private theorem h58_60 : Mixed 111493 111497 := mixed_join (b:=111494) h58_59 h59_60
private theorem h57_60 : Mixed 111492 111497 := mixed_join (b:=111493) h57_58 h58_60
private theorem h54_60 : Mixed 111487 111497 := mixed_join (b:=111492) h54_57 h57_60
private theorem h48_60 : Mixed 111439 111497 := mixed_join (b:=111487) h48_54 h54_60
private theorem h60_61 : Mixed 111497 111498 := r111497
private theorem h61_62 : Mixed 111498 111509 := g111497
private theorem h62_63 : Mixed 111509 111510 := r111509
private theorem h61_63 : Mixed 111498 111510 := mixed_join (b:=111509) h61_62 h62_63
private theorem h60_63 : Mixed 111497 111510 := mixed_join (b:=111498) h60_61 h61_63
private theorem h63_64 : Mixed 111510 111521 := g111509
private theorem h64_65 : Mixed 111521 111522 := r111521
private theorem h65_66 : Mixed 111522 111533 := g111521
private theorem h64_66 : Mixed 111521 111533 := mixed_join (b:=111522) h64_65 h65_66
private theorem h63_66 : Mixed 111510 111533 := mixed_join (b:=111521) h63_64 h64_66
private theorem h60_66 : Mixed 111497 111533 := mixed_join (b:=111510) h60_63 h63_66
private theorem h66_67 : Mixed 111533 111534 := r111533
private theorem h67_68 : Mixed 111534 111539 := g111533
private theorem h68_69 : Mixed 111539 111540 := r111539
private theorem h67_69 : Mixed 111534 111540 := mixed_join (b:=111539) h67_68 h68_69
private theorem h66_69 : Mixed 111533 111540 := mixed_join (b:=111534) h66_67 h67_69
private theorem h69_70 : Mixed 111540 111577 := g111539
private theorem h70_71 : Mixed 111577 111578 := r111577
private theorem h71_72 : Mixed 111578 111581 := g111577
private theorem h70_72 : Mixed 111577 111581 := mixed_join (b:=111578) h70_71 h71_72
private theorem h69_72 : Mixed 111540 111581 := mixed_join (b:=111577) h69_70 h70_72
private theorem h66_72 : Mixed 111533 111581 := mixed_join (b:=111540) h66_69 h69_72
private theorem h60_72 : Mixed 111497 111581 := mixed_join (b:=111533) h60_66 h66_72
private theorem h48_72 : Mixed 111439 111581 := mixed_join (b:=111497) h48_60 h60_72
private theorem h72_73 : Mixed 111581 111582 := r111581
private theorem h73_74 : Mixed 111582 111593 := g111581
private theorem h74_75 : Mixed 111593 111594 := r111593
private theorem h73_75 : Mixed 111582 111594 := mixed_join (b:=111593) h73_74 h74_75
private theorem h72_75 : Mixed 111581 111594 := mixed_join (b:=111582) h72_73 h73_75
private theorem h75_76 : Mixed 111594 111599 := g111593
private theorem h76_77 : Mixed 111599 111600 := r111599
private theorem h77_78 : Mixed 111600 111611 := g111599
private theorem h76_78 : Mixed 111599 111611 := mixed_join (b:=111600) h76_77 h77_78
private theorem h75_78 : Mixed 111594 111611 := mixed_join (b:=111599) h75_76 h76_78
private theorem h72_78 : Mixed 111581 111611 := mixed_join (b:=111594) h72_75 h75_78
private theorem h78_79 : Mixed 111611 111612 := r111611
private theorem h79_80 : Mixed 111612 111623 := g111611
private theorem h80_81 : Mixed 111623 111624 := r111623
private theorem h79_81 : Mixed 111612 111624 := mixed_join (b:=111623) h79_80 h80_81
private theorem h78_81 : Mixed 111611 111624 := mixed_join (b:=111612) h78_79 h79_81
private theorem h81_82 : Mixed 111624 111637 := g111623
private theorem h82_83 : Mixed 111637 111638 := r111637
private theorem h83_84 : Mixed 111638 111641 := g111637
private theorem h82_84 : Mixed 111637 111641 := mixed_join (b:=111638) h82_83 h83_84
private theorem h81_84 : Mixed 111624 111641 := mixed_join (b:=111637) h81_82 h82_84
private theorem h78_84 : Mixed 111611 111641 := mixed_join (b:=111624) h78_81 h81_84
private theorem h72_84 : Mixed 111581 111641 := mixed_join (b:=111611) h72_78 h78_84
private theorem h84_85 : Mixed 111641 111642 := r111641
private theorem h85_86 : Mixed 111642 111653 := g111641
private theorem h86_87 : Mixed 111653 111654 := r111653
private theorem h85_87 : Mixed 111642 111654 := mixed_join (b:=111653) h85_86 h86_87
private theorem h84_87 : Mixed 111641 111654 := mixed_join (b:=111642) h84_85 h85_87
private theorem h87_88 : Mixed 111654 111659 := g111653
private theorem h88_89 : Mixed 111659 111660 := r111659
private theorem h89_90 : Mixed 111660 111667 := g111659
private theorem h88_90 : Mixed 111659 111667 := mixed_join (b:=111660) h88_89 h89_90
private theorem h87_90 : Mixed 111654 111667 := mixed_join (b:=111659) h87_88 h88_90
private theorem h84_90 : Mixed 111641 111667 := mixed_join (b:=111654) h84_87 h87_90
private theorem h90_91 : Mixed 111667 111668 := r111667
private theorem h91_92 : Mixed 111668 111697 := g111667
private theorem h92_93 : Mixed 111697 111698 := r111697
private theorem h91_93 : Mixed 111668 111698 := mixed_join (b:=111697) h91_92 h92_93
private theorem h90_93 : Mixed 111667 111698 := mixed_join (b:=111668) h90_91 h91_93
private theorem h93_94 : Mixed 111698 111721 := g111697
private theorem h94_95 : Mixed 111721 111722 := r111721
private theorem h95_96 : Mixed 111722 111731 := g111721
private theorem h94_96 : Mixed 111721 111731 := mixed_join (b:=111722) h94_95 h95_96
private theorem h93_96 : Mixed 111698 111731 := mixed_join (b:=111721) h93_94 h94_96
private theorem h90_96 : Mixed 111667 111731 := mixed_join (b:=111698) h90_93 h93_96
private theorem h84_96 : Mixed 111641 111731 := mixed_join (b:=111667) h84_90 h90_96
private theorem h72_96 : Mixed 111581 111731 := mixed_join (b:=111641) h72_84 h84_96
private theorem h48_96 : Mixed 111439 111731 := mixed_join (b:=111581) h48_72 h72_96
private theorem h0_96 : Mixed 111121 111731 := mixed_join (b:=111439) h0_48 h48_96
public theorem rows : Mixed 111121 111731 := h0_96
end ButheNumeric.Rect.RectGroup222
