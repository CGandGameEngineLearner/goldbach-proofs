module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup184
private theorem s90121x0_1 : Sum (candidate 90121) 1 137 (-537) := checked (by decide +kernel)
private theorem p90121x0_1 : Sum (page 90121) 0 32 10240 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90121x1_2 : Sum (page 90121) 32 32 (-8233) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90121x2_3 : Sum (page 90121) 64 15 (-647) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90121x1_3 : Sum (page 90121) 32 47 (-8880) := join (a:=32) (n:=32) (m:=15) (z:=(-8233)) (w:=(-647)) p90121x1_2 p90121x2_3
private theorem p90121x0_3 : Sum (page 90121) 0 79 1360 := join (a:=0) (n:=32) (m:=47) (z:=10240) (w:=(-8880)) p90121x0_1 p90121x1_3
private theorem r90121 : Mixed 90121 90122 := rect_one (certify (K:=137) (blocks:=79) (s:=(-537)) (t:=1360) (by decide +kernel) s90121x0_1 p90121x0_3 (by decide +kernel))
private theorem g90121 : Mixed 90122 90127 := from_sparse (skip_interval (n:=5) (w:=0x23e8100602) (by decide +kernel))
private theorem s90127x0_1 : Sum (candidate 90127) 1 137 (-524) := checked (by decide +kernel)
private theorem p90127x0_1 : Sum (page 90127) 0 32 10225 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90127x1_2 : Sum (page 90127) 32 32 (-8244) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90127x2_3 : Sum (page 90127) 64 15 (-634) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90127x1_3 : Sum (page 90127) 32 47 (-8878) := join (a:=32) (n:=32) (m:=15) (z:=(-8244)) (w:=(-634)) p90127x1_2 p90127x2_3
private theorem p90127x0_3 : Sum (page 90127) 0 79 1347 := join (a:=0) (n:=32) (m:=47) (z:=10225) (w:=(-8878)) p90127x0_1 p90127x1_3
private theorem r90127 : Mixed 90127 90128 := rect_one (certify (K:=137) (blocks:=79) (s:=(-524)) (t:=1347) (by decide +kernel) s90127x0_1 p90127x0_3 (by decide +kernel))
private theorem g90127 : Mixed 90128 90149 := from_sparse (skip_interval (n:=21) (w:=0x4018080a20368080604038082e08048095a04608080610) (by decide +kernel))
private theorem s90149x0_1 : Sum (candidate 90149) 1 137 (-542) := checked (by decide +kernel)
private theorem p90149x0_1 : Sum (page 90149) 0 32 10217 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90149x1_2 : Sum (page 90149) 32 32 (-8232) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90149x2_3 : Sum (page 90149) 64 15 (-620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90149x1_3 : Sum (page 90149) 32 47 (-8852) := join (a:=32) (n:=32) (m:=15) (z:=(-8232)) (w:=(-620)) p90149x1_2 p90149x2_3
private theorem p90149x0_3 : Sum (page 90149) 0 79 1365 := join (a:=0) (n:=32) (m:=47) (z:=10217) (w:=(-8852)) p90149x0_1 p90149x1_3
private theorem r90149 : Mixed 90149 90150 := rect_one (certify (K:=137) (blocks:=79) (s:=(-542)) (t:=1365) (by decide +kernel) s90149x0_1 p90149x0_3 (by decide +kernel))
private theorem g90149 : Mixed 90150 90163 := from_sparse (skip_interval (n:=13) (w:=0x20e84006022c8100a02798202202) (by decide +kernel))
private theorem s90163x0_1 : Sum (candidate 90163) 1 137 (-469) := checked (by decide +kernel)
private theorem p90163x0_1 : Sum (page 90163) 0 32 10154 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90163x1_2 : Sum (page 90163) 32 32 (-8259) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90163x2_3 : Sum (page 90163) 64 15 (-603) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90163x1_3 : Sum (page 90163) 32 47 (-8862) := join (a:=32) (n:=32) (m:=15) (z:=(-8259)) (w:=(-603)) p90163x1_2 p90163x2_3
private theorem p90163x0_3 : Sum (page 90163) 0 79 1292 := join (a:=0) (n:=32) (m:=47) (z:=10154) (w:=(-8862)) p90163x0_1 p90163x1_3
private theorem r90163 : Mixed 90163 90164 := rect_one (certify (K:=137) (blocks:=79) (s:=(-469)) (t:=1292) (by decide +kernel) s90163x0_1 p90163x0_3 (by decide +kernel))
private theorem g90163 : Mixed 90164 90173 := from_sparse (skip_interval (n:=9) (w:=0x4048084a08038080604) (by decide +kernel))
private theorem s90173x0_1 : Sum (candidate 90173) 1 137 (-463) := checked (by decide +kernel)
private theorem p90173x0_1 : Sum (page 90173) 0 32 10159 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90173x1_2 : Sum (page 90173) 32 32 (-8274) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90173x2_3 : Sum (page 90173) 64 15 (-599) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90173x1_3 : Sum (page 90173) 32 47 (-8873) := join (a:=32) (n:=32) (m:=15) (z:=(-8274)) (w:=(-599)) p90173x1_2 p90173x2_3
private theorem p90173x0_3 : Sum (page 90173) 0 79 1286 := join (a:=0) (n:=32) (m:=47) (z:=10159) (w:=(-8873)) p90173x0_1 p90173x1_3
private theorem r90173 : Mixed 90173 90174 := rect_one (certify (K:=137) (blocks:=79) (s:=(-463)) (t:=1286) (by decide +kernel) s90173x0_1 p90173x0_3 (by decide +kernel))
private theorem g90173 : Mixed 90174 90187 := from_sparse (skip_interval (n:=13) (w:=0x2028200602038103e02019003202) (by decide +kernel))
private theorem s90187x0_1 : Sum (candidate 90187) 1 137 (-471) := checked (by decide +kernel)
private theorem p90187x0_1 : Sum (page 90187) 0 32 10167 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90187x1_2 : Sum (page 90187) 32 32 (-8251) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90187x2_3 : Sum (page 90187) 64 15 (-622) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90187x1_3 : Sum (page 90187) 32 47 (-8873) := join (a:=32) (n:=32) (m:=15) (z:=(-8251)) (w:=(-622)) p90187x1_2 p90187x2_3
private theorem p90187x0_3 : Sum (page 90187) 0 79 1294 := join (a:=0) (n:=32) (m:=47) (z:=10167) (w:=(-8873)) p90187x0_1 p90187x1_3
private theorem r90187 : Mixed 90187 90188 := rect_one (certify (K:=137) (blocks:=79) (s:=(-471)) (t:=1294) (by decide +kernel) s90187x0_1 p90187x0_3 (by decide +kernel))
private theorem g90187 : Mixed 90188 90191 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s90191x0_1 : Sum (candidate 90191) 1 137 (-457) := checked (by decide +kernel)
private theorem p90191x0_1 : Sum (page 90191) 0 32 10158 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90191x1_2 : Sum (page 90191) 32 32 (-8249) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90191x2_3 : Sum (page 90191) 64 15 (-629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90191x1_3 : Sum (page 90191) 32 47 (-8878) := join (a:=32) (n:=32) (m:=15) (z:=(-8249)) (w:=(-629)) p90191x1_2 p90191x2_3
private theorem p90191x0_3 : Sum (page 90191) 0 79 1280 := join (a:=0) (n:=32) (m:=47) (z:=10158) (w:=(-8878)) p90191x0_1 p90191x1_3
private theorem r90191 : Mixed 90191 90192 := rect_one (certify (K:=137) (blocks:=79) (s:=(-457)) (t:=1280) (by decide +kernel) s90191x0_1 p90191x0_3 (by decide +kernel))
private theorem g90191 : Mixed 90192 90197 := from_sparse (skip_interval (n:=5) (w:=0x4018082610) (by decide +kernel))
private theorem s90197x0_1 : Sum (candidate 90197) 1 137 (-456) := checked (by decide +kernel)
private theorem p90197x0_1 : Sum (page 90197) 0 32 10151 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90197x1_2 : Sum (page 90197) 32 32 (-8249) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90197x2_3 : Sum (page 90197) 64 15 (-623) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90197x1_3 : Sum (page 90197) 32 47 (-8872) := join (a:=32) (n:=32) (m:=15) (z:=(-8249)) (w:=(-623)) p90197x1_2 p90197x2_3
private theorem p90197x0_3 : Sum (page 90197) 0 79 1279 := join (a:=0) (n:=32) (m:=47) (z:=10151) (w:=(-8872)) p90197x0_1 p90197x1_3
private theorem r90197 : Mixed 90197 90198 := rect_one (certify (K:=137) (blocks:=79) (s:=(-456)) (t:=1279) (by decide +kernel) s90197x0_1 p90197x0_3 (by decide +kernel))
private theorem g90197 : Mixed 90198 90199 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s90199x0_1 : Sum (candidate 90199) 1 137 (-450) := checked (by decide +kernel)
private theorem p90199x0_1 : Sum (page 90199) 0 32 10137 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90199x1_2 : Sum (page 90199) 32 32 (-8241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90199x2_3 : Sum (page 90199) 64 15 (-623) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90199x1_3 : Sum (page 90199) 32 47 (-8864) := join (a:=32) (n:=32) (m:=15) (z:=(-8241)) (w:=(-623)) p90199x1_2 p90199x2_3
private theorem p90199x0_3 : Sum (page 90199) 0 79 1273 := join (a:=0) (n:=32) (m:=47) (z:=10137) (w:=(-8864)) p90199x0_1 p90199x1_3
private theorem r90199 : Mixed 90199 90200 := rect_one (certify (K:=137) (blocks:=79) (s:=(-450)) (t:=1273) (by decide +kernel) s90199x0_1 p90199x0_3 (by decide +kernel))
private theorem g90199 : Mixed 90200 90203 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s90203x0_1 : Sum (candidate 90203) 1 137 (-455) := checked (by decide +kernel)
private theorem p90203x0_1 : Sum (page 90203) 0 32 10150 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90203x1_2 : Sum (page 90203) 32 32 (-8250) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90203x2_3 : Sum (page 90203) 64 15 (-622) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90203x1_3 : Sum (page 90203) 32 47 (-8872) := join (a:=32) (n:=32) (m:=15) (z:=(-8250)) (w:=(-622)) p90203x1_2 p90203x2_3
private theorem p90203x0_3 : Sum (page 90203) 0 79 1278 := join (a:=0) (n:=32) (m:=47) (z:=10150) (w:=(-8872)) p90203x0_1 p90203x1_3
private theorem r90203 : Mixed 90203 90204 := rect_one (certify (K:=137) (blocks:=79) (s:=(-455)) (t:=1278) (by decide +kernel) s90203x0_1 p90203x0_3 (by decide +kernel))
private theorem g90203 : Mixed 90204 90217 := from_sparse (skip_interval (n:=13) (w:=0x80280806040580a0e200d8080a04) (by decide +kernel))
private theorem s90217x0_1 : Sum (candidate 90217) 1 137 (-454) := checked (by decide +kernel)
private theorem p90217x0_1 : Sum (page 90217) 0 32 10231 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90217x1_2 : Sum (page 90217) 32 32 (-8299) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90217x2_3 : Sum (page 90217) 64 15 (-655) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90217x1_3 : Sum (page 90217) 32 47 (-8954) := join (a:=32) (n:=32) (m:=15) (z:=(-8299)) (w:=(-655)) p90217x1_2 p90217x2_3
private theorem p90217x0_3 : Sum (page 90217) 0 79 1277 := join (a:=0) (n:=32) (m:=47) (z:=10231) (w:=(-8954)) p90217x0_1 p90217x1_3
private theorem r90217 : Mixed 90217 90218 := rect_one (certify (K:=137) (blocks:=79) (s:=(-454)) (t:=1277) (by decide +kernel) s90217x0_1 p90217x0_3 (by decide +kernel))
private theorem g90217 : Mixed 90218 90227 := from_sparse (skip_interval (n:=9) (w:=0x2048400e02298100602) (by decide +kernel))
private theorem s90227x0_1 : Sum (candidate 90227) 1 137 (-433) := checked (by decide +kernel)
private theorem p90227x0_1 : Sum (page 90227) 0 32 10209 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90227x1_2 : Sum (page 90227) 32 32 (-8298) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90227x2_3 : Sum (page 90227) 64 15 (-655) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90227x1_3 : Sum (page 90227) 32 47 (-8953) := join (a:=32) (n:=32) (m:=15) (z:=(-8298)) (w:=(-655)) p90227x1_2 p90227x2_3
private theorem p90227x0_3 : Sum (page 90227) 0 79 1256 := join (a:=0) (n:=32) (m:=47) (z:=10209) (w:=(-8953)) p90227x0_1 p90227x1_3
private theorem r90227 : Mixed 90227 90228 := rect_one (certify (K:=137) (blocks:=79) (s:=(-433)) (t:=1256) (by decide +kernel) s90227x0_1 p90227x0_3 (by decide +kernel))
private theorem g90227 : Mixed 90228 90239 := from_sparse (skip_interval (n:=11) (w:=0x80604028081608018082e04) (by decide +kernel))
private theorem s90239x0_1 : Sum (candidate 90239) 1 138 (-480) := checked (by decide +kernel)
private theorem p90239x0_1 : Sum (page 90239) 0 32 10240 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90239x1_2 : Sum (page 90239) 32 32 (-8267) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90239x2_3 : Sum (page 90239) 64 14 (-940) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90239x1_3 : Sum (page 90239) 32 46 (-9207) := join (a:=32) (n:=32) (m:=14) (z:=(-8267)) (w:=(-940)) p90239x1_2 p90239x2_3
private theorem p90239x0_3 : Sum (page 90239) 0 78 1033 := join (a:=0) (n:=32) (m:=46) (z:=10240) (w:=(-9207)) p90239x0_1 p90239x1_3
private theorem r90239 : Mixed 90239 90240 := rect_one (certify (K:=138) (blocks:=78) (s:=(-480)) (t:=1033) (by decide +kernel) s90239x0_1 p90239x0_3 (by decide +kernel))
private theorem g90239 : Mixed 90240 90247 := from_sparse (skip_interval (n:=7) (w:=0x80a04048083e80) (by decide +kernel))
private theorem s90247x0_1 : Sum (candidate 90247) 1 138 (-505) := checked (by decide +kernel)
private theorem p90247x0_1 : Sum (page 90247) 0 32 10225 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90247x1_2 : Sum (page 90247) 32 32 (-8237) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90247x2_3 : Sum (page 90247) 64 14 (-930) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90247x1_3 : Sum (page 90247) 32 46 (-9167) := join (a:=32) (n:=32) (m:=14) (z:=(-8237)) (w:=(-930)) p90247x1_2 p90247x2_3
private theorem p90247x0_3 : Sum (page 90247) 0 78 1058 := join (a:=0) (n:=32) (m:=46) (z:=10225) (w:=(-9167)) p90247x0_1 p90247x1_3
private theorem r90247 : Mixed 90247 90248 := rect_one (certify (K:=138) (blocks:=78) (s:=(-505)) (t:=1058) (by decide +kernel) s90247x0_1 p90247x0_3 (by decide +kernel))
private theorem g90247 : Mixed 90248 90263 := from_sparse (skip_interval (n:=15) (w:=0x83604068085610018082204038080608) (by decide +kernel))
private theorem s90263x0_1 : Sum (candidate 90263) 1 138 (-525) := checked (by decide +kernel)
private theorem p90263x0_1 : Sum (page 90263) 0 32 10198 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90263x1_2 : Sum (page 90263) 32 32 (-8241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90263x2_3 : Sum (page 90263) 64 14 (-879) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90263x1_3 : Sum (page 90263) 32 46 (-9120) := join (a:=32) (n:=32) (m:=14) (z:=(-8241)) (w:=(-879)) p90263x1_2 p90263x2_3
private theorem p90263x0_3 : Sum (page 90263) 0 78 1078 := join (a:=0) (n:=32) (m:=46) (z:=10198) (w:=(-9120)) p90263x0_1 p90263x1_3
private theorem r90263 : Mixed 90263 90264 := rect_one (certify (K:=138) (blocks:=78) (s:=(-525)) (t:=1078) (by decide +kernel) s90263x0_1 p90263x0_3 (by decide +kernel))
private theorem g90263 : Mixed 90264 90271 := from_sparse (skip_interval (n:=7) (w:=0x82604018080a08) (by decide +kernel))
private theorem s90271x0_1 : Sum (candidate 90271) 1 138 (-532) := checked (by decide +kernel)
private theorem p90271x0_1 : Sum (page 90271) 0 32 10197 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90271x1_2 : Sum (page 90271) 32 32 (-8229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90271x2_3 : Sum (page 90271) 64 14 (-883) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90271x1_3 : Sum (page 90271) 32 46 (-9112) := join (a:=32) (n:=32) (m:=14) (z:=(-8229)) (w:=(-883)) p90271x1_2 p90271x2_3
private theorem p90271x0_3 : Sum (page 90271) 0 78 1085 := join (a:=0) (n:=32) (m:=46) (z:=10197) (w:=(-9112)) p90271x0_1 p90271x1_3
private theorem r90271 : Mixed 90271 90272 := rect_one (certify (K:=138) (blocks:=78) (s:=(-532)) (t:=1085) (by decide +kernel) s90271x0_1 p90271x0_3 (by decide +kernel))
private theorem g90271 : Mixed 90272 90281 := from_sparse (skip_interval (n:=9) (w:=0x80480816040c8080620) (by decide +kernel))
private theorem s90281x0_1 : Sum (candidate 90281) 1 138 (-556) := checked (by decide +kernel)
private theorem p90281x0_1 : Sum (page 90281) 0 32 10204 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90281x1_2 : Sum (page 90281) 32 32 (-8206) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90281x2_3 : Sum (page 90281) 64 14 (-889) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90281x1_3 : Sum (page 90281) 32 46 (-9095) := join (a:=32) (n:=32) (m:=14) (z:=(-8206)) (w:=(-889)) p90281x1_2 p90281x2_3
private theorem p90281x0_3 : Sum (page 90281) 0 78 1109 := join (a:=0) (n:=32) (m:=46) (z:=10204) (w:=(-9095)) p90281x0_1 p90281x1_3
private theorem r90281 : Mixed 90281 90282 := rect_one (certify (K:=138) (blocks:=78) (s:=(-556)) (t:=1109) (by decide +kernel) s90281x0_1 p90281x0_3 (by decide +kernel))
private theorem g90281 : Mixed 90282 90289 := from_sparse (skip_interval (n:=7) (w:=0x402202018111202) (by decide +kernel))
private theorem s90289x0_1 : Sum (candidate 90289) 1 138 (-536) := checked (by decide +kernel)
private theorem p90289x0_1 : Sum (page 90289) 0 32 10186 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90289x1_2 : Sum (page 90289) 32 32 (-8208) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90289x2_3 : Sum (page 90289) 64 14 (-889) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90289x1_3 : Sum (page 90289) 32 46 (-9097) := join (a:=32) (n:=32) (m:=14) (z:=(-8208)) (w:=(-889)) p90289x1_2 p90289x2_3
private theorem p90289x0_3 : Sum (page 90289) 0 78 1089 := join (a:=0) (n:=32) (m:=46) (z:=10186) (w:=(-9097)) p90289x0_1 p90289x1_3
private theorem r90289 : Mixed 90289 90290 := rect_one (certify (K:=138) (blocks:=78) (s:=(-536)) (t:=1089) (by decide +kernel) s90289x0_1 p90289x0_3 (by decide +kernel))
private theorem g90289 : Mixed 90290 90313 := from_sparse (skip_interval (n:=23) (w:=0x201a02018106202029000602248101602048200a02038100602) (by decide +kernel))
private theorem s90313x0_1 : Sum (candidate 90313) 1 138 (-536) := checked (by decide +kernel)
private theorem p90313x0_1 : Sum (page 90313) 0 32 10193 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90313x1_2 : Sum (page 90313) 32 32 (-8224) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90313x2_3 : Sum (page 90313) 64 14 (-880) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90313x1_3 : Sum (page 90313) 32 46 (-9104) := join (a:=32) (n:=32) (m:=14) (z:=(-8224)) (w:=(-880)) p90313x1_2 p90313x2_3
private theorem p90313x0_3 : Sum (page 90313) 0 78 1089 := join (a:=0) (n:=32) (m:=46) (z:=10193) (w:=(-9104)) p90313x0_1 p90313x1_3
private theorem r90313 : Mixed 90313 90314 := rect_one (certify (K:=138) (blocks:=78) (s:=(-536)) (t:=1089) (by decide +kernel) s90313x0_1 p90313x0_3 (by decide +kernel))
private theorem g90313 : Mixed 90314 90353 := from_sparse (skip_interval (n:=39) (w:=0x401202038114e020182016021e8100602068800a0204810ce021d82006020c8105202018416a0212810a202) (by decide +kernel))
private theorem s90353x0_1 : Sum (candidate 90353) 1 138 (-593) := checked (by decide +kernel)
private theorem p90353x0_1 : Sum (page 90353) 0 32 10201 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90353x1_2 : Sum (page 90353) 32 32 (-8187) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90353x2_3 : Sum (page 90353) 64 14 (-868) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90353x1_3 : Sum (page 90353) 32 46 (-9055) := join (a:=32) (n:=32) (m:=14) (z:=(-8187)) (w:=(-868)) p90353x1_2 p90353x2_3
private theorem p90353x0_3 : Sum (page 90353) 0 78 1146 := join (a:=0) (n:=32) (m:=46) (z:=10201) (w:=(-9055)) p90353x0_1 p90353x1_3
private theorem r90353 : Mixed 90353 90354 := rect_one (certify (K:=138) (blocks:=78) (s:=(-593)) (t:=1146) (by decide +kernel) s90353x0_1 p90353x0_3 (by decide +kernel))
private theorem g90353 : Mixed 90354 90359 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s90359x0_1 : Sum (candidate 90359) 1 138 (-614) := checked (by decide +kernel)
private theorem p90359x0_1 : Sum (page 90359) 0 32 10197 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90359x1_2 : Sum (page 90359) 32 32 (-8166) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90359x2_3 : Sum (page 90359) 64 14 (-864) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90359x1_3 : Sum (page 90359) 32 46 (-9030) := join (a:=32) (n:=32) (m:=14) (z:=(-8166)) (w:=(-864)) p90359x1_2 p90359x2_3
private theorem p90359x0_3 : Sum (page 90359) 0 78 1167 := join (a:=0) (n:=32) (m:=46) (z:=10197) (w:=(-9030)) p90359x0_1 p90359x1_3
private theorem r90359 : Mixed 90359 90360 := rect_one (certify (K:=138) (blocks:=78) (s:=(-614)) (t:=1167) (by decide +kernel) s90359x0_1 p90359x0_3 (by decide +kernel))
private theorem g90359 : Mixed 90360 90371 := from_sparse (skip_interval (n:=11) (w:=0x837000b8080a0401808da08) (by decide +kernel))
private theorem s90371x0_1 : Sum (candidate 90371) 1 138 (-614) := checked (by decide +kernel)
private theorem p90371x0_1 : Sum (page 90371) 0 32 10187 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90371x1_2 : Sum (page 90371) 32 32 (-8165) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90371x2_3 : Sum (page 90371) 64 14 (-855) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90371x1_3 : Sum (page 90371) 32 46 (-9020) := join (a:=32) (n:=32) (m:=14) (z:=(-8165)) (w:=(-855)) p90371x1_2 p90371x2_3
private theorem p90371x0_3 : Sum (page 90371) 0 78 1167 := join (a:=0) (n:=32) (m:=46) (z:=10187) (w:=(-9020)) p90371x0_1 p90371x1_3
private theorem r90371 : Mixed 90371 90372 := rect_one (certify (K:=138) (blocks:=78) (s:=(-614)) (t:=1167) (by decide +kernel) s90371x0_1 p90371x0_3 (by decide +kernel))
private theorem g90371 : Mixed 90372 90373 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s90373x0_1 : Sum (candidate 90373) 1 138 (-612) := checked (by decide +kernel)
private theorem p90373x0_1 : Sum (page 90373) 0 32 10168 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90373x1_2 : Sum (page 90373) 32 32 (-8143) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90373x2_3 : Sum (page 90373) 64 14 (-860) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90373x1_3 : Sum (page 90373) 32 46 (-9003) := join (a:=32) (n:=32) (m:=14) (z:=(-8143)) (w:=(-860)) p90373x1_2 p90373x2_3
private theorem p90373x0_3 : Sum (page 90373) 0 78 1165 := join (a:=0) (n:=32) (m:=46) (z:=10168) (w:=(-9003)) p90373x0_1 p90373x1_3
private theorem r90373 : Mixed 90373 90374 := rect_one (certify (K:=138) (blocks:=78) (s:=(-612)) (t:=1165) (by decide +kernel) s90373x0_1 p90373x0_3 (by decide +kernel))
private theorem g90373 : Mixed 90374 90379 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s90379x0_1 : Sum (candidate 90379) 1 138 (-602) := checked (by decide +kernel)
private theorem p90379x0_1 : Sum (page 90379) 0 32 10150 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90379x1_2 : Sum (page 90379) 32 32 (-8137) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90379x2_3 : Sum (page 90379) 64 14 (-858) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90379x1_3 : Sum (page 90379) 32 46 (-8995) := join (a:=32) (n:=32) (m:=14) (z:=(-8137)) (w:=(-858)) p90379x1_2 p90379x2_3
private theorem p90379x0_3 : Sum (page 90379) 0 78 1155 := join (a:=0) (n:=32) (m:=46) (z:=10150) (w:=(-8995)) p90379x0_1 p90379x1_3
private theorem r90379 : Mixed 90379 90380 := rect_one (certify (K:=138) (blocks:=78) (s:=(-602)) (t:=1155) (by decide +kernel) s90379x0_1 p90379x0_3 (by decide +kernel))
private theorem g90379 : Mixed 90380 90397 := from_sparse (skip_interval (n:=17) (w:=0x4028080608038081a04048080a10098080604) (by decide +kernel))
private theorem s90397x0_1 : Sum (candidate 90397) 1 138 (-574) := checked (by decide +kernel)
private theorem p90397x0_1 : Sum (page 90397) 0 32 10170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90397x1_2 : Sum (page 90397) 32 32 (-8170) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90397x2_3 : Sum (page 90397) 64 14 (-873) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90397x1_3 : Sum (page 90397) 32 46 (-9043) := join (a:=32) (n:=32) (m:=14) (z:=(-8170)) (w:=(-873)) p90397x1_2 p90397x2_3
private theorem p90397x0_3 : Sum (page 90397) 0 78 1127 := join (a:=0) (n:=32) (m:=46) (z:=10170) (w:=(-9043)) p90397x0_1 p90397x1_3
private theorem r90397 : Mixed 90397 90398 := rect_one (certify (K:=138) (blocks:=78) (s:=(-574)) (t:=1127) (by decide +kernel) s90397x0_1 p90397x0_3 (by decide +kernel))
private theorem g90397 : Mixed 90398 90401 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s90401x0_1 : Sum (candidate 90401) 1 138 (-584) := checked (by decide +kernel)
private theorem p90401x0_1 : Sum (page 90401) 0 32 10164 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90401x1_2 : Sum (page 90401) 32 32 (-8155) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90401x2_3 : Sum (page 90401) 64 14 (-872) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90401x1_3 : Sum (page 90401) 32 46 (-9027) := join (a:=32) (n:=32) (m:=14) (z:=(-8155)) (w:=(-872)) p90401x1_2 p90401x2_3
private theorem p90401x0_3 : Sum (page 90401) 0 78 1137 := join (a:=0) (n:=32) (m:=46) (z:=10164) (w:=(-9027)) p90401x0_1 p90401x1_3
private theorem r90401 : Mixed 90401 90402 := rect_one (certify (K:=138) (blocks:=78) (s:=(-584)) (t:=1137) (by decide +kernel) s90401x0_1 p90401x0_3 (by decide +kernel))
private theorem g90401 : Mixed 90402 90403 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s90403x0_1 : Sum (candidate 90403) 1 138 (-575) := checked (by decide +kernel)
private theorem p90403x0_1 : Sum (page 90403) 0 32 10173 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90403x1_2 : Sum (page 90403) 32 32 (-8172) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90403x2_3 : Sum (page 90403) 64 14 (-873) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90403x1_3 : Sum (page 90403) 32 46 (-9045) := join (a:=32) (n:=32) (m:=14) (z:=(-8172)) (w:=(-873)) p90403x1_2 p90403x2_3
private theorem p90403x0_3 : Sum (page 90403) 0 78 1128 := join (a:=0) (n:=32) (m:=46) (z:=10173) (w:=(-9045)) p90403x0_1 p90403x1_3
private theorem r90403 : Mixed 90403 90404 := rect_one (certify (K:=138) (blocks:=78) (s:=(-575)) (t:=1128) (by decide +kernel) s90403x0_1 p90403x0_3 (by decide +kernel))
private theorem g90403 : Mixed 90404 90407 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s90407x0_1 : Sum (candidate 90407) 1 138 (-578) := checked (by decide +kernel)
private theorem p90407x0_1 : Sum (page 90407) 0 32 10174 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90407x1_2 : Sum (page 90407) 32 32 (-8177) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90407x2_3 : Sum (page 90407) 64 14 (-866) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90407x1_3 : Sum (page 90407) 32 46 (-9043) := join (a:=32) (n:=32) (m:=14) (z:=(-8177)) (w:=(-866)) p90407x1_2 p90407x2_3
private theorem p90407x0_3 : Sum (page 90407) 0 78 1131 := join (a:=0) (n:=32) (m:=46) (z:=10174) (w:=(-9043)) p90407x0_1 p90407x1_3
private theorem r90407 : Mixed 90407 90408 := rect_one (certify (K:=138) (blocks:=78) (s:=(-578)) (t:=1131) (by decide +kernel) s90407x0_1 p90407x0_3 (by decide +kernel))
private theorem g90407 : Mixed 90408 90437 := from_sparse (skip_interval (n:=29) (w:=0x4018080e400580806040f80832080d8082604038080610028082e04018081608) (by decide +kernel))
private theorem s90437x0_1 : Sum (candidate 90437) 1 138 (-541) := checked (by decide +kernel)
private theorem p90437x0_1 : Sum (page 90437) 0 32 10165 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90437x1_2 : Sum (page 90437) 32 32 (-8216) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90437x2_3 : Sum (page 90437) 64 14 (-855) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90437x1_3 : Sum (page 90437) 32 46 (-9071) := join (a:=32) (n:=32) (m:=14) (z:=(-8216)) (w:=(-855)) p90437x1_2 p90437x2_3
private theorem p90437x0_3 : Sum (page 90437) 0 78 1094 := join (a:=0) (n:=32) (m:=46) (z:=10165) (w:=(-9071)) p90437x0_1 p90437x1_3
private theorem r90437 : Mixed 90437 90438 := rect_one (certify (K:=138) (blocks:=78) (s:=(-541)) (t:=1094) (by decide +kernel) s90437x0_1 p90437x0_3 (by decide +kernel))
private theorem g90437 : Mixed 90438 90439 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s90439x0_1 : Sum (candidate 90439) 1 138 (-550) := checked (by decide +kernel)
private theorem p90439x0_1 : Sum (page 90439) 0 32 10159 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90439x1_2 : Sum (page 90439) 32 32 (-8193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90439x2_3 : Sum (page 90439) 64 14 (-863) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90439x1_3 : Sum (page 90439) 32 46 (-9056) := join (a:=32) (n:=32) (m:=14) (z:=(-8193)) (w:=(-863)) p90439x1_2 p90439x2_3
private theorem p90439x0_3 : Sum (page 90439) 0 78 1103 := join (a:=0) (n:=32) (m:=46) (z:=10159) (w:=(-9056)) p90439x0_1 p90439x1_3
private theorem r90439 : Mixed 90439 90440 := rect_one (certify (K:=138) (blocks:=78) (s:=(-550)) (t:=1103) (by decide +kernel) s90439x0_1 p90439x0_3 (by decide +kernel))
private theorem g90439 : Mixed 90440 90469 := from_sparse (skip_interval (n:=29) (w:=0x40680806201e8080e040480a42080280806040e8092e10018080a044a8081208) (by decide +kernel))
private theorem s90469x0_1 : Sum (candidate 90469) 1 138 (-531) := checked (by decide +kernel)
private theorem p90469x0_1 : Sum (page 90469) 0 32 10171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90469x1_2 : Sum (page 90469) 32 32 (-8225) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90469x2_3 : Sum (page 90469) 64 14 (-862) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90469x1_3 : Sum (page 90469) 32 46 (-9087) := join (a:=32) (n:=32) (m:=14) (z:=(-8225)) (w:=(-862)) p90469x1_2 p90469x2_3
private theorem p90469x0_3 : Sum (page 90469) 0 78 1084 := join (a:=0) (n:=32) (m:=46) (z:=10171) (w:=(-9087)) p90469x0_1 p90469x1_3
private theorem r90469 : Mixed 90469 90470 := rect_one (certify (K:=138) (blocks:=78) (s:=(-531)) (t:=1084) (by decide +kernel) s90469x0_1 p90469x0_3 (by decide +kernel))
private theorem g90469 : Mixed 90470 90473 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s90473x0_1 : Sum (candidate 90473) 1 138 (-524) := checked (by decide +kernel)
private theorem p90473x0_1 : Sum (page 90473) 0 32 10189 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90473x1_2 : Sum (page 90473) 32 32 (-8244) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90473x2_3 : Sum (page 90473) 64 14 (-868) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90473x1_3 : Sum (page 90473) 32 46 (-9112) := join (a:=32) (n:=32) (m:=14) (z:=(-8244)) (w:=(-868)) p90473x1_2 p90473x2_3
private theorem p90473x0_3 : Sum (page 90473) 0 78 1077 := join (a:=0) (n:=32) (m:=46) (z:=10189) (w:=(-9112)) p90473x0_1 p90473x1_3
private theorem r90473 : Mixed 90473 90474 := rect_one (certify (K:=138) (blocks:=78) (s:=(-524)) (t:=1077) (by decide +kernel) s90473x0_1 p90473x0_3 (by decide +kernel))
private theorem g90473 : Mixed 90474 90481 := from_sparse (skip_interval (n:=7) (w:=0x415a02288103202) (by decide +kernel))
private theorem s90481x0_1 : Sum (candidate 90481) 1 138 (-495) := checked (by decide +kernel)
private theorem p90481x0_1 : Sum (page 90481) 0 32 10159 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90481x1_2 : Sum (page 90481) 32 32 (-8233) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90481x2_3 : Sum (page 90481) 64 14 (-878) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90481x1_3 : Sum (page 90481) 32 46 (-9111) := join (a:=32) (n:=32) (m:=14) (z:=(-8233)) (w:=(-878)) p90481x1_2 p90481x2_3
private theorem p90481x0_3 : Sum (page 90481) 0 78 1048 := join (a:=0) (n:=32) (m:=46) (z:=10159) (w:=(-9111)) p90481x0_1 p90481x1_3
private theorem r90481 : Mixed 90481 90482 := rect_one (certify (K:=138) (blocks:=78) (s:=(-495)) (t:=1048) (by decide +kernel) s90481x0_1 p90481x0_3 (by decide +kernel))
private theorem g90481 : Mixed 90482 90499 := from_sparse (skip_interval (n:=17) (w:=0x205a001202068102202018205202028100602) (by decide +kernel))
private theorem s90499x0_1 : Sum (candidate 90499) 1 138 (-526) := checked (by decide +kernel)
private theorem p90499x0_1 : Sum (page 90499) 0 32 10155 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90499x1_2 : Sum (page 90499) 32 32 (-8201) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90499x2_3 : Sum (page 90499) 64 14 (-875) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90499x1_3 : Sum (page 90499) 32 46 (-9076) := join (a:=32) (n:=32) (m:=14) (z:=(-8201)) (w:=(-875)) p90499x1_2 p90499x2_3
private theorem p90499x0_3 : Sum (page 90499) 0 78 1079 := join (a:=0) (n:=32) (m:=46) (z:=10155) (w:=(-9076)) p90499x0_1 p90499x1_3
private theorem r90499 : Mixed 90499 90500 := rect_one (certify (K:=138) (blocks:=78) (s:=(-526)) (t:=1079) (by decide +kernel) s90499x0_1 p90499x0_3 (by decide +kernel))
private theorem g90499 : Mixed 90500 90511 := from_sparse (skip_interval (n:=11) (w:=0x83a04018080a08188080604) (by decide +kernel))
private theorem s90511x0_1 : Sum (candidate 90511) 1 138 (-584) := checked (by decide +kernel)
private theorem p90511x0_1 : Sum (page 90511) 0 32 10173 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90511x1_2 : Sum (page 90511) 32 32 (-8180) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90511x2_3 : Sum (page 90511) 64 14 (-856) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90511x1_3 : Sum (page 90511) 32 46 (-9036) := join (a:=32) (n:=32) (m:=14) (z:=(-8180)) (w:=(-856)) p90511x1_2 p90511x2_3
private theorem p90511x0_3 : Sum (page 90511) 0 78 1137 := join (a:=0) (n:=32) (m:=46) (z:=10173) (w:=(-9036)) p90511x0_1 p90511x1_3
private theorem r90511 : Mixed 90511 90512 := rect_one (certify (K:=138) (blocks:=78) (s:=(-584)) (t:=1137) (by decide +kernel) s90511x0_1 p90511x0_3 (by decide +kernel))
private theorem g90511 : Mixed 90512 90523 := from_sparse (skip_interval (n:=11) (w:=0x90608018080e04028081210) (by decide +kernel))
private theorem s90523x0_1 : Sum (candidate 90523) 1 138 (-575) := checked (by decide +kernel)
private theorem p90523x0_1 : Sum (page 90523) 0 32 10149 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90523x1_2 : Sum (page 90523) 32 32 (-8152) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90523x2_3 : Sum (page 90523) 64 14 (-869) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90523x1_3 : Sum (page 90523) 32 46 (-9021) := join (a:=32) (n:=32) (m:=14) (z:=(-8152)) (w:=(-869)) p90523x1_2 p90523x2_3
private theorem p90523x0_3 : Sum (page 90523) 0 78 1128 := join (a:=0) (n:=32) (m:=46) (z:=10149) (w:=(-9021)) p90523x0_1 p90523x1_3
private theorem r90523 : Mixed 90523 90524 := rect_one (certify (K:=138) (blocks:=78) (s:=(-575)) (t:=1128) (by decide +kernel) s90523x0_1 p90523x0_3 (by decide +kernel))
private theorem g90523 : Mixed 90524 90527 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s90527x0_1 : Sum (candidate 90527) 1 138 (-568) := checked (by decide +kernel)
private theorem p90527x0_1 : Sum (page 90527) 0 32 10167 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90527x1_2 : Sum (page 90527) 32 32 (-8166) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90527x2_3 : Sum (page 90527) 64 14 (-880) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90527x1_3 : Sum (page 90527) 32 46 (-9046) := join (a:=32) (n:=32) (m:=14) (z:=(-8166)) (w:=(-880)) p90527x1_2 p90527x2_3
private theorem p90527x0_3 : Sum (page 90527) 0 78 1121 := join (a:=0) (n:=32) (m:=46) (z:=10167) (w:=(-9046)) p90527x0_1 p90527x1_3
private theorem r90527 : Mixed 90527 90528 := rect_one (certify (K:=138) (blocks:=78) (s:=(-568)) (t:=1121) (by decide +kernel) s90527x0_1 p90527x0_3 (by decide +kernel))
private theorem g90527 : Mixed 90528 90529 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s90529x0_1 : Sum (candidate 90529) 1 138 (-546) := checked (by decide +kernel)
private theorem p90529x0_1 : Sum (page 90529) 0 32 10162 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90529x1_2 : Sum (page 90529) 32 32 (-8179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90529x2_3 : Sum (page 90529) 64 14 (-884) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90529x1_3 : Sum (page 90529) 32 46 (-9063) := join (a:=32) (n:=32) (m:=14) (z:=(-8179)) (w:=(-884)) p90529x1_2 p90529x2_3
private theorem p90529x0_3 : Sum (page 90529) 0 78 1099 := join (a:=0) (n:=32) (m:=46) (z:=10162) (w:=(-9063)) p90529x0_1 p90529x1_3
private theorem r90529 : Mixed 90529 90530 := rect_one (certify (K:=138) (blocks:=78) (s:=(-546)) (t:=1099) (by decide +kernel) s90529x0_1 p90529x0_3 (by decide +kernel))
private theorem g90529 : Mixed 90530 90533 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s90533x0_1 : Sum (candidate 90533) 1 138 (-535) := checked (by decide +kernel)
private theorem p90533x0_1 : Sum (page 90533) 0 32 10167 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90533x1_2 : Sum (page 90533) 32 32 (-8197) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90533x2_3 : Sum (page 90533) 64 14 (-882) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90533x1_3 : Sum (page 90533) 32 46 (-9079) := join (a:=32) (n:=32) (m:=14) (z:=(-8197)) (w:=(-882)) p90533x1_2 p90533x2_3
private theorem p90533x0_3 : Sum (page 90533) 0 78 1088 := join (a:=0) (n:=32) (m:=46) (z:=10167) (w:=(-9079)) p90533x0_1 p90533x1_3
private theorem r90533 : Mixed 90533 90534 := rect_one (certify (K:=138) (blocks:=78) (s:=(-535)) (t:=1088) (by decide +kernel) s90533x0_1 p90533x0_3 (by decide +kernel))
private theorem g90533 : Mixed 90534 90547 := from_sparse (skip_interval (n:=13) (w:=0x2028400602058104a02018200a02) (by decide +kernel))
private theorem s90547x0_1 : Sum (candidate 90547) 1 138 (-527) := checked (by decide +kernel)
private theorem p90547x0_1 : Sum (page 90547) 0 32 10156 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90547x1_2 : Sum (page 90547) 32 32 (-8196) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90547x2_3 : Sum (page 90547) 64 14 (-880) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90547x1_3 : Sum (page 90547) 32 46 (-9076) := join (a:=32) (n:=32) (m:=14) (z:=(-8196)) (w:=(-880)) p90547x1_2 p90547x2_3
private theorem p90547x0_3 : Sum (page 90547) 0 78 1080 := join (a:=0) (n:=32) (m:=46) (z:=10156) (w:=(-9076)) p90547x0_1 p90547x1_3
private theorem r90547 : Mixed 90547 90548 := rect_one (certify (K:=138) (blocks:=78) (s:=(-527)) (t:=1080) (by decide +kernel) s90547x0_1 p90547x0_3 (by decide +kernel))
private theorem g90547 : Mixed 90548 90583 := from_sparse (skip_interval (n:=35) (w:=0x9de04018086a100c8080604068085208048080a0405808064003809120401808a6080b8081204) (by decide +kernel))
private theorem s90583x0_1 : Sum (candidate 90583) 1 138 (-534) := checked (by decide +kernel)
private theorem p90583x0_1 : Sum (page 90583) 0 32 10174 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90583x1_2 : Sum (page 90583) 32 32 (-8196) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90583x2_3 : Sum (page 90583) 64 14 (-891) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90583x1_3 : Sum (page 90583) 32 46 (-9087) := join (a:=32) (n:=32) (m:=14) (z:=(-8196)) (w:=(-891)) p90583x1_2 p90583x2_3
private theorem p90583x0_3 : Sum (page 90583) 0 78 1087 := join (a:=0) (n:=32) (m:=46) (z:=10174) (w:=(-9087)) p90583x0_1 p90583x1_3
private theorem r90583 : Mixed 90583 90584 := rect_one (certify (K:=138) (blocks:=78) (s:=(-534)) (t:=1087) (by decide +kernel) s90583x0_1 p90583x0_3 (by decide +kernel))
private theorem g90583 : Mixed 90584 90599 := from_sparse (skip_interval (n:=15) (w:=0x80604028082220018093a04038083608) (by decide +kernel))
private theorem s90599x0_1 : Sum (candidate 90599) 1 138 (-544) := checked (by decide +kernel)
private theorem p90599x0_1 : Sum (page 90599) 0 32 10193 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90599x1_2 : Sum (page 90599) 32 32 (-8201) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90599x2_3 : Sum (page 90599) 64 14 (-895) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90599x1_3 : Sum (page 90599) 32 46 (-9096) := join (a:=32) (n:=32) (m:=14) (z:=(-8201)) (w:=(-895)) p90599x1_2 p90599x2_3
private theorem p90599x0_3 : Sum (page 90599) 0 78 1097 := join (a:=0) (n:=32) (m:=46) (z:=10193) (w:=(-9096)) p90599x0_1 p90599x1_3
private theorem r90599 : Mixed 90599 90600 := rect_one (certify (K:=138) (blocks:=78) (s:=(-544)) (t:=1097) (by decide +kernel) s90599x0_1 p90599x0_3 (by decide +kernel))
private theorem g90599 : Mixed 90600 90617 := from_sparse (skip_interval (n:=17) (w:=0x8018083e047d8080610058080a04048086208) (by decide +kernel))
private theorem s90617x0_1 : Sum (candidate 90617) 1 138 (-524) := checked (by decide +kernel)
private theorem p90617x0_1 : Sum (page 90617) 0 32 10163 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90617x1_2 : Sum (page 90617) 32 32 (-8186) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90617x2_3 : Sum (page 90617) 64 14 (-900) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90617x1_3 : Sum (page 90617) 32 46 (-9086) := join (a:=32) (n:=32) (m:=14) (z:=(-8186)) (w:=(-900)) p90617x1_2 p90617x2_3
private theorem p90617x0_3 : Sum (page 90617) 0 78 1077 := join (a:=0) (n:=32) (m:=46) (z:=10163) (w:=(-9086)) p90617x0_1 p90617x1_3
private theorem r90617 : Mixed 90617 90618 := rect_one (certify (K:=138) (blocks:=78) (s:=(-524)) (t:=1077) (by decide +kernel) s90617x0_1 p90617x0_3 (by decide +kernel))
private theorem g90617 : Mixed 90618 90619 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s90619x0_1 : Sum (candidate 90619) 1 138 (-531) := checked (by decide +kernel)
private theorem p90619x0_1 : Sum (page 90619) 0 32 10158 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90619x1_2 : Sum (page 90619) 32 32 (-8179) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90619x2_3 : Sum (page 90619) 64 14 (-895) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90619x1_3 : Sum (page 90619) 32 46 (-9074) := join (a:=32) (n:=32) (m:=14) (z:=(-8179)) (w:=(-895)) p90619x1_2 p90619x2_3
private theorem p90619x0_3 : Sum (page 90619) 0 78 1084 := join (a:=0) (n:=32) (m:=46) (z:=10158) (w:=(-9074)) p90619x0_1 p90619x1_3
private theorem r90619 : Mixed 90619 90620 := rect_one (certify (K:=138) (blocks:=78) (s:=(-531)) (t:=1084) (by decide +kernel) s90619x0_1 p90619x0_3 (by decide +kernel))
private theorem g90619 : Mixed 90620 90631 := from_sparse (skip_interval (n:=11) (w:=0x80e04018083ab1068081204) (by decide +kernel))
private theorem s90631x0_1 : Sum (candidate 90631) 1 138 (-507) := checked (by decide +kernel)
private theorem p90631x0_1 : Sum (page 90631) 0 32 10187 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90631x1_2 : Sum (page 90631) 32 32 (-8210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90631x2_3 : Sum (page 90631) 64 14 (-917) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90631x1_3 : Sum (page 90631) 32 46 (-9127) := join (a:=32) (n:=32) (m:=14) (z:=(-8210)) (w:=(-917)) p90631x1_2 p90631x2_3
private theorem p90631x0_3 : Sum (page 90631) 0 78 1060 := join (a:=0) (n:=32) (m:=46) (z:=10187) (w:=(-9127)) p90631x0_1 p90631x1_3
private theorem r90631 : Mixed 90631 90632 := rect_one (certify (K:=138) (blocks:=78) (s:=(-507)) (t:=1060) (by decide +kernel) s90631x0_1 p90631x0_3 (by decide +kernel))
private theorem g90631 : Mixed 90632 90641 := from_sparse (skip_interval (n:=9) (w:=0x1079809d204028080608) (by decide +kernel))
private theorem s90641x0_1 : Sum (candidate 90641) 1 138 (-513) := checked (by decide +kernel)
private theorem p90641x0_1 : Sum (page 90641) 0 32 10178 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90641x1_2 : Sum (page 90641) 32 32 (-8210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90641x2_3 : Sum (page 90641) 64 14 (-902) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90641x1_3 : Sum (page 90641) 32 46 (-9112) := join (a:=32) (n:=32) (m:=14) (z:=(-8210)) (w:=(-902)) p90641x1_2 p90641x2_3
private theorem p90641x0_3 : Sum (page 90641) 0 78 1066 := join (a:=0) (n:=32) (m:=46) (z:=10178) (w:=(-9112)) p90641x0_1 p90641x1_3
private theorem r90641 : Mixed 90641 90642 := rect_one (certify (K:=138) (blocks:=78) (s:=(-513)) (t:=1066) (by decide +kernel) s90641x0_1 p90641x0_3 (by decide +kernel))
private theorem g90641 : Mixed 90642 90647 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s90647x0_1 : Sum (candidate 90647) 1 138 (-500) := checked (by decide +kernel)
private theorem p90647x0_1 : Sum (page 90647) 0 32 10159 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90647x1_2 : Sum (page 90647) 32 32 (-8210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90647x2_3 : Sum (page 90647) 64 14 (-896) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90647x1_3 : Sum (page 90647) 32 46 (-9106) := join (a:=32) (n:=32) (m:=14) (z:=(-8210)) (w:=(-896)) p90647x1_2 p90647x2_3
private theorem p90647x0_3 : Sum (page 90647) 0 78 1053 := join (a:=0) (n:=32) (m:=46) (z:=10159) (w:=(-9106)) p90647x0_1 p90647x1_3
private theorem r90647 : Mixed 90647 90648 := rect_one (certify (K:=138) (blocks:=78) (s:=(-500)) (t:=1053) (by decide +kernel) s90647x0_1 p90647x0_3 (by decide +kernel))
private theorem g90647 : Mixed 90648 90659 := from_sparse (skip_interval (n:=11) (w:=0x812200280a1a04018081a08) (by decide +kernel))
private theorem s90659x0_1 : Sum (candidate 90659) 1 138 (-493) := checked (by decide +kernel)
private theorem p90659x0_1 : Sum (page 90659) 0 32 10130 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90659x1_2 : Sum (page 90659) 32 32 (-8189) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90659x2_3 : Sum (page 90659) 64 14 (-895) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p90659x1_3 : Sum (page 90659) 32 46 (-9084) := join (a:=32) (n:=32) (m:=14) (z:=(-8189)) (w:=(-895)) p90659x1_2 p90659x2_3
private theorem p90659x0_3 : Sum (page 90659) 0 78 1046 := join (a:=0) (n:=32) (m:=46) (z:=10130) (w:=(-9084)) p90659x0_1 p90659x1_3
private theorem r90659 : Mixed 90659 90660 := rect_one (certify (K:=138) (blocks:=78) (s:=(-493)) (t:=1046) (by decide +kernel) s90659x0_1 p90659x0_3 (by decide +kernel))
private theorem g90659 : Mixed 90660 90677 := from_sparse (skip_interval (n:=17) (w:=0x4048081610038080604238080a08018082204) (by decide +kernel))
private theorem h0_1 : Mixed 90121 90122 := r90121
private theorem h1_2 : Mixed 90122 90127 := g90121
private theorem h2_3 : Mixed 90127 90128 := r90127
private theorem h1_3 : Mixed 90122 90128 := mixed_join (b:=90127) h1_2 h2_3
private theorem h0_3 : Mixed 90121 90128 := mixed_join (b:=90122) h0_1 h1_3
private theorem h3_4 : Mixed 90128 90149 := g90127
private theorem h4_5 : Mixed 90149 90150 := r90149
private theorem h5_6 : Mixed 90150 90163 := g90149
private theorem h4_6 : Mixed 90149 90163 := mixed_join (b:=90150) h4_5 h5_6
private theorem h3_6 : Mixed 90128 90163 := mixed_join (b:=90149) h3_4 h4_6
private theorem h0_6 : Mixed 90121 90163 := mixed_join (b:=90128) h0_3 h3_6
private theorem h6_7 : Mixed 90163 90164 := r90163
private theorem h7_8 : Mixed 90164 90173 := g90163
private theorem h8_9 : Mixed 90173 90174 := r90173
private theorem h7_9 : Mixed 90164 90174 := mixed_join (b:=90173) h7_8 h8_9
private theorem h6_9 : Mixed 90163 90174 := mixed_join (b:=90164) h6_7 h7_9
private theorem h9_10 : Mixed 90174 90187 := g90173
private theorem h10_11 : Mixed 90187 90188 := r90187
private theorem h11_12 : Mixed 90188 90191 := g90187
private theorem h10_12 : Mixed 90187 90191 := mixed_join (b:=90188) h10_11 h11_12
private theorem h9_12 : Mixed 90174 90191 := mixed_join (b:=90187) h9_10 h10_12
private theorem h6_12 : Mixed 90163 90191 := mixed_join (b:=90174) h6_9 h9_12
private theorem h0_12 : Mixed 90121 90191 := mixed_join (b:=90163) h0_6 h6_12
private theorem h12_13 : Mixed 90191 90192 := r90191
private theorem h13_14 : Mixed 90192 90197 := g90191
private theorem h14_15 : Mixed 90197 90198 := r90197
private theorem h13_15 : Mixed 90192 90198 := mixed_join (b:=90197) h13_14 h14_15
private theorem h12_15 : Mixed 90191 90198 := mixed_join (b:=90192) h12_13 h13_15
private theorem h15_16 : Mixed 90198 90199 := g90197
private theorem h16_17 : Mixed 90199 90200 := r90199
private theorem h17_18 : Mixed 90200 90203 := g90199
private theorem h16_18 : Mixed 90199 90203 := mixed_join (b:=90200) h16_17 h17_18
private theorem h15_18 : Mixed 90198 90203 := mixed_join (b:=90199) h15_16 h16_18
private theorem h12_18 : Mixed 90191 90203 := mixed_join (b:=90198) h12_15 h15_18
private theorem h18_19 : Mixed 90203 90204 := r90203
private theorem h19_20 : Mixed 90204 90217 := g90203
private theorem h20_21 : Mixed 90217 90218 := r90217
private theorem h19_21 : Mixed 90204 90218 := mixed_join (b:=90217) h19_20 h20_21
private theorem h18_21 : Mixed 90203 90218 := mixed_join (b:=90204) h18_19 h19_21
private theorem h21_22 : Mixed 90218 90227 := g90217
private theorem h22_23 : Mixed 90227 90228 := r90227
private theorem h23_24 : Mixed 90228 90239 := g90227
private theorem h22_24 : Mixed 90227 90239 := mixed_join (b:=90228) h22_23 h23_24
private theorem h21_24 : Mixed 90218 90239 := mixed_join (b:=90227) h21_22 h22_24
private theorem h18_24 : Mixed 90203 90239 := mixed_join (b:=90218) h18_21 h21_24
private theorem h12_24 : Mixed 90191 90239 := mixed_join (b:=90203) h12_18 h18_24
private theorem h0_24 : Mixed 90121 90239 := mixed_join (b:=90191) h0_12 h12_24
private theorem h24_25 : Mixed 90239 90240 := r90239
private theorem h25_26 : Mixed 90240 90247 := g90239
private theorem h26_27 : Mixed 90247 90248 := r90247
private theorem h25_27 : Mixed 90240 90248 := mixed_join (b:=90247) h25_26 h26_27
private theorem h24_27 : Mixed 90239 90248 := mixed_join (b:=90240) h24_25 h25_27
private theorem h27_28 : Mixed 90248 90263 := g90247
private theorem h28_29 : Mixed 90263 90264 := r90263
private theorem h29_30 : Mixed 90264 90271 := g90263
private theorem h28_30 : Mixed 90263 90271 := mixed_join (b:=90264) h28_29 h29_30
private theorem h27_30 : Mixed 90248 90271 := mixed_join (b:=90263) h27_28 h28_30
private theorem h24_30 : Mixed 90239 90271 := mixed_join (b:=90248) h24_27 h27_30
private theorem h30_31 : Mixed 90271 90272 := r90271
private theorem h31_32 : Mixed 90272 90281 := g90271
private theorem h32_33 : Mixed 90281 90282 := r90281
private theorem h31_33 : Mixed 90272 90282 := mixed_join (b:=90281) h31_32 h32_33
private theorem h30_33 : Mixed 90271 90282 := mixed_join (b:=90272) h30_31 h31_33
private theorem h33_34 : Mixed 90282 90289 := g90281
private theorem h34_35 : Mixed 90289 90290 := r90289
private theorem h35_36 : Mixed 90290 90313 := g90289
private theorem h34_36 : Mixed 90289 90313 := mixed_join (b:=90290) h34_35 h35_36
private theorem h33_36 : Mixed 90282 90313 := mixed_join (b:=90289) h33_34 h34_36
private theorem h30_36 : Mixed 90271 90313 := mixed_join (b:=90282) h30_33 h33_36
private theorem h24_36 : Mixed 90239 90313 := mixed_join (b:=90271) h24_30 h30_36
private theorem h36_37 : Mixed 90313 90314 := r90313
private theorem h37_38 : Mixed 90314 90353 := g90313
private theorem h38_39 : Mixed 90353 90354 := r90353
private theorem h37_39 : Mixed 90314 90354 := mixed_join (b:=90353) h37_38 h38_39
private theorem h36_39 : Mixed 90313 90354 := mixed_join (b:=90314) h36_37 h37_39
private theorem h39_40 : Mixed 90354 90359 := g90353
private theorem h40_41 : Mixed 90359 90360 := r90359
private theorem h41_42 : Mixed 90360 90371 := g90359
private theorem h40_42 : Mixed 90359 90371 := mixed_join (b:=90360) h40_41 h41_42
private theorem h39_42 : Mixed 90354 90371 := mixed_join (b:=90359) h39_40 h40_42
private theorem h36_42 : Mixed 90313 90371 := mixed_join (b:=90354) h36_39 h39_42
private theorem h42_43 : Mixed 90371 90372 := r90371
private theorem h43_44 : Mixed 90372 90373 := g90371
private theorem h44_45 : Mixed 90373 90374 := r90373
private theorem h43_45 : Mixed 90372 90374 := mixed_join (b:=90373) h43_44 h44_45
private theorem h42_45 : Mixed 90371 90374 := mixed_join (b:=90372) h42_43 h43_45
private theorem h45_46 : Mixed 90374 90379 := g90373
private theorem h46_47 : Mixed 90379 90380 := r90379
private theorem h47_48 : Mixed 90380 90397 := g90379
private theorem h46_48 : Mixed 90379 90397 := mixed_join (b:=90380) h46_47 h47_48
private theorem h45_48 : Mixed 90374 90397 := mixed_join (b:=90379) h45_46 h46_48
private theorem h42_48 : Mixed 90371 90397 := mixed_join (b:=90374) h42_45 h45_48
private theorem h36_48 : Mixed 90313 90397 := mixed_join (b:=90371) h36_42 h42_48
private theorem h24_48 : Mixed 90239 90397 := mixed_join (b:=90313) h24_36 h36_48
private theorem h0_48 : Mixed 90121 90397 := mixed_join (b:=90239) h0_24 h24_48
private theorem h48_49 : Mixed 90397 90398 := r90397
private theorem h49_50 : Mixed 90398 90401 := g90397
private theorem h50_51 : Mixed 90401 90402 := r90401
private theorem h49_51 : Mixed 90398 90402 := mixed_join (b:=90401) h49_50 h50_51
private theorem h48_51 : Mixed 90397 90402 := mixed_join (b:=90398) h48_49 h49_51
private theorem h51_52 : Mixed 90402 90403 := g90401
private theorem h52_53 : Mixed 90403 90404 := r90403
private theorem h53_54 : Mixed 90404 90407 := g90403
private theorem h52_54 : Mixed 90403 90407 := mixed_join (b:=90404) h52_53 h53_54
private theorem h51_54 : Mixed 90402 90407 := mixed_join (b:=90403) h51_52 h52_54
private theorem h48_54 : Mixed 90397 90407 := mixed_join (b:=90402) h48_51 h51_54
private theorem h54_55 : Mixed 90407 90408 := r90407
private theorem h55_56 : Mixed 90408 90437 := g90407
private theorem h56_57 : Mixed 90437 90438 := r90437
private theorem h55_57 : Mixed 90408 90438 := mixed_join (b:=90437) h55_56 h56_57
private theorem h54_57 : Mixed 90407 90438 := mixed_join (b:=90408) h54_55 h55_57
private theorem h57_58 : Mixed 90438 90439 := g90437
private theorem h58_59 : Mixed 90439 90440 := r90439
private theorem h59_60 : Mixed 90440 90469 := g90439
private theorem h58_60 : Mixed 90439 90469 := mixed_join (b:=90440) h58_59 h59_60
private theorem h57_60 : Mixed 90438 90469 := mixed_join (b:=90439) h57_58 h58_60
private theorem h54_60 : Mixed 90407 90469 := mixed_join (b:=90438) h54_57 h57_60
private theorem h48_60 : Mixed 90397 90469 := mixed_join (b:=90407) h48_54 h54_60
private theorem h60_61 : Mixed 90469 90470 := r90469
private theorem h61_62 : Mixed 90470 90473 := g90469
private theorem h62_63 : Mixed 90473 90474 := r90473
private theorem h61_63 : Mixed 90470 90474 := mixed_join (b:=90473) h61_62 h62_63
private theorem h60_63 : Mixed 90469 90474 := mixed_join (b:=90470) h60_61 h61_63
private theorem h63_64 : Mixed 90474 90481 := g90473
private theorem h64_65 : Mixed 90481 90482 := r90481
private theorem h65_66 : Mixed 90482 90499 := g90481
private theorem h64_66 : Mixed 90481 90499 := mixed_join (b:=90482) h64_65 h65_66
private theorem h63_66 : Mixed 90474 90499 := mixed_join (b:=90481) h63_64 h64_66
private theorem h60_66 : Mixed 90469 90499 := mixed_join (b:=90474) h60_63 h63_66
private theorem h66_67 : Mixed 90499 90500 := r90499
private theorem h67_68 : Mixed 90500 90511 := g90499
private theorem h68_69 : Mixed 90511 90512 := r90511
private theorem h67_69 : Mixed 90500 90512 := mixed_join (b:=90511) h67_68 h68_69
private theorem h66_69 : Mixed 90499 90512 := mixed_join (b:=90500) h66_67 h67_69
private theorem h69_70 : Mixed 90512 90523 := g90511
private theorem h70_71 : Mixed 90523 90524 := r90523
private theorem h71_72 : Mixed 90524 90527 := g90523
private theorem h70_72 : Mixed 90523 90527 := mixed_join (b:=90524) h70_71 h71_72
private theorem h69_72 : Mixed 90512 90527 := mixed_join (b:=90523) h69_70 h70_72
private theorem h66_72 : Mixed 90499 90527 := mixed_join (b:=90512) h66_69 h69_72
private theorem h60_72 : Mixed 90469 90527 := mixed_join (b:=90499) h60_66 h66_72
private theorem h48_72 : Mixed 90397 90527 := mixed_join (b:=90469) h48_60 h60_72
private theorem h72_73 : Mixed 90527 90528 := r90527
private theorem h73_74 : Mixed 90528 90529 := g90527
private theorem h74_75 : Mixed 90529 90530 := r90529
private theorem h73_75 : Mixed 90528 90530 := mixed_join (b:=90529) h73_74 h74_75
private theorem h72_75 : Mixed 90527 90530 := mixed_join (b:=90528) h72_73 h73_75
private theorem h75_76 : Mixed 90530 90533 := g90529
private theorem h76_77 : Mixed 90533 90534 := r90533
private theorem h77_78 : Mixed 90534 90547 := g90533
private theorem h76_78 : Mixed 90533 90547 := mixed_join (b:=90534) h76_77 h77_78
private theorem h75_78 : Mixed 90530 90547 := mixed_join (b:=90533) h75_76 h76_78
private theorem h72_78 : Mixed 90527 90547 := mixed_join (b:=90530) h72_75 h75_78
private theorem h78_79 : Mixed 90547 90548 := r90547
private theorem h79_80 : Mixed 90548 90583 := g90547
private theorem h80_81 : Mixed 90583 90584 := r90583
private theorem h79_81 : Mixed 90548 90584 := mixed_join (b:=90583) h79_80 h80_81
private theorem h78_81 : Mixed 90547 90584 := mixed_join (b:=90548) h78_79 h79_81
private theorem h81_82 : Mixed 90584 90599 := g90583
private theorem h82_83 : Mixed 90599 90600 := r90599
private theorem h83_84 : Mixed 90600 90617 := g90599
private theorem h82_84 : Mixed 90599 90617 := mixed_join (b:=90600) h82_83 h83_84
private theorem h81_84 : Mixed 90584 90617 := mixed_join (b:=90599) h81_82 h82_84
private theorem h78_84 : Mixed 90547 90617 := mixed_join (b:=90584) h78_81 h81_84
private theorem h72_84 : Mixed 90527 90617 := mixed_join (b:=90547) h72_78 h78_84
private theorem h84_85 : Mixed 90617 90618 := r90617
private theorem h85_86 : Mixed 90618 90619 := g90617
private theorem h86_87 : Mixed 90619 90620 := r90619
private theorem h85_87 : Mixed 90618 90620 := mixed_join (b:=90619) h85_86 h86_87
private theorem h84_87 : Mixed 90617 90620 := mixed_join (b:=90618) h84_85 h85_87
private theorem h87_88 : Mixed 90620 90631 := g90619
private theorem h88_89 : Mixed 90631 90632 := r90631
private theorem h89_90 : Mixed 90632 90641 := g90631
private theorem h88_90 : Mixed 90631 90641 := mixed_join (b:=90632) h88_89 h89_90
private theorem h87_90 : Mixed 90620 90641 := mixed_join (b:=90631) h87_88 h88_90
private theorem h84_90 : Mixed 90617 90641 := mixed_join (b:=90620) h84_87 h87_90
private theorem h90_91 : Mixed 90641 90642 := r90641
private theorem h91_92 : Mixed 90642 90647 := g90641
private theorem h92_93 : Mixed 90647 90648 := r90647
private theorem h91_93 : Mixed 90642 90648 := mixed_join (b:=90647) h91_92 h92_93
private theorem h90_93 : Mixed 90641 90648 := mixed_join (b:=90642) h90_91 h91_93
private theorem h93_94 : Mixed 90648 90659 := g90647
private theorem h94_95 : Mixed 90659 90660 := r90659
private theorem h95_96 : Mixed 90660 90677 := g90659
private theorem h94_96 : Mixed 90659 90677 := mixed_join (b:=90660) h94_95 h95_96
private theorem h93_96 : Mixed 90648 90677 := mixed_join (b:=90659) h93_94 h94_96
private theorem h90_96 : Mixed 90641 90677 := mixed_join (b:=90648) h90_93 h93_96
private theorem h84_96 : Mixed 90617 90677 := mixed_join (b:=90641) h84_90 h90_96
private theorem h72_96 : Mixed 90527 90677 := mixed_join (b:=90617) h72_84 h84_96
private theorem h48_96 : Mixed 90397 90677 := mixed_join (b:=90527) h48_72 h72_96
private theorem h0_96 : Mixed 90121 90677 := mixed_join (b:=90397) h0_48 h48_96
public theorem rows : Mixed 90121 90677 := h0_96
end ButheNumeric.Rect.RectGroup184
