module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup051
private theorem s21191x0_1 : Sum (candidate 21191) 1 192 223 := checked (by decide +kernel)
private theorem s21191x1_2 : Sum (candidate 21191) 193 94 1024 := checked (by decide +kernel)
private theorem s21191x0_2 : Sum (candidate 21191) 1 286 1247 := join (a:=1) (n:=192) (m:=94) (z:=223) (w:=1024) s21191x0_1 s21191x1_2
private theorem p21191x0_1 : Sum (page 21191) 0 32 43454 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21191x1_2 : Sum (page 21191) 32 32 (-35003) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21191x2_3 : Sum (page 21191) 64 32 (-44729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21191x1_3 : Sum (page 21191) 32 64 (-79732) := join (a:=32) (n:=32) (m:=32) (z:=(-35003)) (w:=(-44729)) p21191x1_2 p21191x2_3
private theorem p21191x0_3 : Sum (page 21191) 0 96 (-36278) := join (a:=0) (n:=32) (m:=64) (z:=43454) (w:=(-79732)) p21191x0_1 p21191x1_3
private theorem p21191x3_4 : Sum (page 21191) 96 32 31708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21191x4_5 : Sum (page 21191) 128 32 4749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21191x5_6 : Sum (page 21191) 160 1 5153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21191x4_6 : Sum (page 21191) 128 33 9902 := join (a:=128) (n:=32) (m:=1) (z:=4749) (w:=5153) p21191x4_5 p21191x5_6
private theorem p21191x3_6 : Sum (page 21191) 96 65 41610 := join (a:=96) (n:=32) (m:=33) (z:=31708) (w:=9902) p21191x3_4 p21191x4_6
private theorem p21191x0_6 : Sum (page 21191) 0 161 5332 := join (a:=0) (n:=96) (m:=65) (z:=(-36278)) (w:=41610) p21191x0_3 p21191x3_6
private theorem r21191 : Mixed 21191 21192 := rect_one (certify (K:=286) (blocks:=161) (s:=1247) (t:=5332) (by decide +kernel) s21191x0_2 p21191x0_6 (by decide +kernel))
private theorem g21191 : Mixed 21192 21193 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s21193x0_1 : Sum (candidate 21193) 1 192 251 := checked (by decide +kernel)
private theorem s21193x1_2 : Sum (candidate 21193) 193 94 1009 := checked (by decide +kernel)
private theorem s21193x0_2 : Sum (candidate 21193) 1 286 1260 := join (a:=1) (n:=192) (m:=94) (z:=251) (w:=1009) s21193x0_1 s21193x1_2
private theorem p21193x0_1 : Sum (page 21193) 0 32 43456 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21193x1_2 : Sum (page 21193) 32 32 (-35002) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21193x2_3 : Sum (page 21193) 64 32 (-44725) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21193x1_3 : Sum (page 21193) 32 64 (-79727) := join (a:=32) (n:=32) (m:=32) (z:=(-35002)) (w:=(-44725)) p21193x1_2 p21193x2_3
private theorem p21193x0_3 : Sum (page 21193) 0 96 (-36271) := join (a:=0) (n:=32) (m:=64) (z:=43456) (w:=(-79727)) p21193x0_1 p21193x1_3
private theorem p21193x3_4 : Sum (page 21193) 96 32 31693 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21193x4_5 : Sum (page 21193) 128 32 4744 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21193x5_6 : Sum (page 21193) 160 1 5153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21193x4_6 : Sum (page 21193) 128 33 9897 := join (a:=128) (n:=32) (m:=1) (z:=4744) (w:=5153) p21193x4_5 p21193x5_6
private theorem p21193x3_6 : Sum (page 21193) 96 65 41590 := join (a:=96) (n:=32) (m:=33) (z:=31693) (w:=9897) p21193x3_4 p21193x4_6
private theorem p21193x0_6 : Sum (page 21193) 0 161 5319 := join (a:=0) (n:=96) (m:=65) (z:=(-36271)) (w:=41590) p21193x0_3 p21193x3_6
private theorem r21193 : Mixed 21193 21194 := rect_one (certify (K:=286) (blocks:=161) (s:=1260) (t:=5319) (by decide +kernel) s21193x0_2 p21193x0_6 (by decide +kernel))
private theorem g21193 : Mixed 21194 21211 := from_sparse (skip_interval (n:=17) (w:=0x23f8200602028100e02018402202058103602) (by decide +kernel))
private theorem s21211x0_1 : Sum (candidate 21211) 1 192 158 := checked (by decide +kernel)
private theorem s21211x1_2 : Sum (candidate 21211) 193 93 1032 := checked (by decide +kernel)
private theorem s21211x0_2 : Sum (candidate 21211) 1 285 1190 := join (a:=1) (n:=192) (m:=93) (z:=158) (w:=1032) s21211x0_1 s21211x1_2
private theorem p21211x0_1 : Sum (page 21211) 0 32 43429 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21211x1_2 : Sum (page 21211) 32 32 (-34945) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21211x2_3 : Sum (page 21211) 64 32 (-44699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21211x1_3 : Sum (page 21211) 32 64 (-79644) := join (a:=32) (n:=32) (m:=32) (z:=(-34945)) (w:=(-44699)) p21211x1_2 p21211x2_3
private theorem p21211x0_3 : Sum (page 21211) 0 96 (-36215) := join (a:=0) (n:=32) (m:=64) (z:=43429) (w:=(-79644)) p21211x0_1 p21211x1_3
private theorem p21211x3_4 : Sum (page 21211) 96 32 31737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21211x4_5 : Sum (page 21211) 128 32 4696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21211x5_6 : Sum (page 21211) 160 1 5148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21211x4_6 : Sum (page 21211) 128 33 9844 := join (a:=128) (n:=32) (m:=1) (z:=4696) (w:=5148) p21211x4_5 p21211x5_6
private theorem p21211x3_6 : Sum (page 21211) 96 65 41581 := join (a:=96) (n:=32) (m:=33) (z:=31737) (w:=9844) p21211x3_4 p21211x4_6
private theorem p21211x0_6 : Sum (page 21211) 0 161 5366 := join (a:=0) (n:=96) (m:=65) (z:=(-36215)) (w:=41581) p21211x0_3 p21211x3_6
private theorem r21211 : Mixed 21211 21212 := rect_one (certify (K:=285) (blocks:=161) (s:=1190) (t:=5366) (by decide +kernel) s21211x0_2 p21211x0_6 (by decide +kernel))
private theorem g21211 : Mixed 21212 21221 := from_sparse (skip_interval (n:=9) (w:=0x4018086220028081204) (by decide +kernel))
private theorem s21221x0_1 : Sum (candidate 21221) 1 192 382 := checked (by decide +kernel)
private theorem s21221x1_2 : Sum (candidate 21221) 193 93 919 := checked (by decide +kernel)
private theorem s21221x0_2 : Sum (candidate 21221) 1 285 1301 := join (a:=1) (n:=192) (m:=93) (z:=382) (w:=919) s21221x0_1 s21221x1_2
private theorem p21221x0_1 : Sum (page 21221) 0 32 43416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21221x1_2 : Sum (page 21221) 32 32 (-35053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21221x2_3 : Sum (page 21221) 64 32 (-44630) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21221x1_3 : Sum (page 21221) 32 64 (-79683) := join (a:=32) (n:=32) (m:=32) (z:=(-35053)) (w:=(-44630)) p21221x1_2 p21221x2_3
private theorem p21221x0_3 : Sum (page 21221) 0 96 (-36267) := join (a:=0) (n:=32) (m:=64) (z:=43416) (w:=(-79683)) p21221x0_1 p21221x1_3
private theorem p21221x3_4 : Sum (page 21221) 96 32 31679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21221x4_5 : Sum (page 21221) 128 32 4687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21221x5_6 : Sum (page 21221) 160 1 5156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21221x4_6 : Sum (page 21221) 128 33 9843 := join (a:=128) (n:=32) (m:=1) (z:=4687) (w:=5156) p21221x4_5 p21221x5_6
private theorem p21221x3_6 : Sum (page 21221) 96 65 41522 := join (a:=96) (n:=32) (m:=33) (z:=31679) (w:=9843) p21221x3_4 p21221x4_6
private theorem p21221x0_6 : Sum (page 21221) 0 161 5255 := join (a:=0) (n:=96) (m:=65) (z:=(-36267)) (w:=41522) p21221x0_3 p21221x3_6
private theorem r21221 : Mixed 21221 21222 := rect_one (certify (K:=285) (blocks:=161) (s:=1301) (t:=5255) (by decide +kernel) s21221x0_2 p21221x0_6 (by decide +kernel))
private theorem g21221 : Mixed 21222 21227 := from_sparse (skip_interval (n:=5) (w:=0x2018202602) (by decide +kernel))
private theorem s21227x0_1 : Sum (candidate 21227) 1 192 331 := checked (by decide +kernel)
private theorem s21227x1_2 : Sum (candidate 21227) 193 93 955 := checked (by decide +kernel)
private theorem s21227x0_2 : Sum (candidate 21227) 1 285 1286 := join (a:=1) (n:=192) (m:=93) (z:=331) (w:=955) s21227x0_1 s21227x1_2
private theorem p21227x0_1 : Sum (page 21227) 0 32 43381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21227x1_2 : Sum (page 21227) 32 32 (-34926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21227x2_3 : Sum (page 21227) 64 32 (-44604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21227x1_3 : Sum (page 21227) 32 64 (-79530) := join (a:=32) (n:=32) (m:=32) (z:=(-34926)) (w:=(-44604)) p21227x1_2 p21227x2_3
private theorem p21227x0_3 : Sum (page 21227) 0 96 (-36149) := join (a:=0) (n:=32) (m:=64) (z:=43381) (w:=(-79530)) p21227x0_1 p21227x1_3
private theorem p21227x3_4 : Sum (page 21227) 96 32 31630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21227x4_5 : Sum (page 21227) 128 32 4629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21227x5_6 : Sum (page 21227) 160 1 5160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21227x4_6 : Sum (page 21227) 128 33 9789 := join (a:=128) (n:=32) (m:=1) (z:=4629) (w:=5160) p21227x4_5 p21227x5_6
private theorem p21227x3_6 : Sum (page 21227) 96 65 41419 := join (a:=96) (n:=32) (m:=33) (z:=31630) (w:=9789) p21227x3_4 p21227x4_6
private theorem p21227x0_6 : Sum (page 21227) 0 161 5270 := join (a:=0) (n:=96) (m:=65) (z:=(-36149)) (w:=41419) p21227x0_3 p21227x3_6
private theorem r21227 : Mixed 21227 21228 := rect_one (certify (K:=285) (blocks:=161) (s:=1286) (t:=5270) (by decide +kernel) s21227x0_2 p21227x0_6 (by decide +kernel))
private theorem g21227 : Mixed 21228 21247 := from_sparse (skip_interval (n:=19) (w:=0x80a04018081608218080604028082210048081a04) (by decide +kernel))
private theorem s21247x0_1 : Sum (candidate 21247) 1 192 233 := checked (by decide +kernel)
private theorem s21247x1_2 : Sum (candidate 21247) 193 93 1060 := checked (by decide +kernel)
private theorem s21247x0_2 : Sum (candidate 21247) 1 285 1293 := join (a:=1) (n:=192) (m:=93) (z:=233) (w:=1060) s21247x0_1 s21247x1_2
private theorem p21247x0_1 : Sum (page 21247) 0 32 43360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21247x1_2 : Sum (page 21247) 32 32 (-34896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21247x2_3 : Sum (page 21247) 64 32 (-44671) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21247x1_3 : Sum (page 21247) 32 64 (-79567) := join (a:=32) (n:=32) (m:=32) (z:=(-34896)) (w:=(-44671)) p21247x1_2 p21247x2_3
private theorem p21247x0_3 : Sum (page 21247) 0 96 (-36207) := join (a:=0) (n:=32) (m:=64) (z:=43360) (w:=(-79567)) p21247x0_1 p21247x1_3
private theorem p21247x3_4 : Sum (page 21247) 96 32 31603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21247x4_5 : Sum (page 21247) 128 32 4715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21247x5_6 : Sum (page 21247) 160 1 5152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21247x4_6 : Sum (page 21247) 128 33 9867 := join (a:=128) (n:=32) (m:=1) (z:=4715) (w:=5152) p21247x4_5 p21247x5_6
private theorem p21247x3_6 : Sum (page 21247) 96 65 41470 := join (a:=96) (n:=32) (m:=33) (z:=31603) (w:=9867) p21247x3_4 p21247x4_6
private theorem p21247x0_6 : Sum (page 21247) 0 161 5263 := join (a:=0) (n:=96) (m:=65) (z:=(-36207)) (w:=41470) p21247x0_3 p21247x3_6
private theorem r21247 : Mixed 21247 21248 := rect_one (certify (K:=285) (blocks:=161) (s:=1293) (t:=5263) (by decide +kernel) s21247x0_2 p21247x0_6 (by decide +kernel))
private theorem g21247 : Mixed 21248 21269 := from_sparse (skip_interval (n:=21) (w:=0x4048080a10058080604038083a08018086a04278083653) (by decide +kernel))
private theorem s21269x0_1 : Sum (candidate 21269) 1 192 125 := checked (by decide +kernel)
private theorem s21269x1_2 : Sum (candidate 21269) 193 93 1095 := checked (by decide +kernel)
private theorem s21269x0_2 : Sum (candidate 21269) 1 285 1220 := join (a:=1) (n:=192) (m:=93) (z:=125) (w:=1095) s21269x0_1 s21269x1_2
private theorem p21269x0_1 : Sum (page 21269) 0 32 43272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21269x1_2 : Sum (page 21269) 32 32 (-34949) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21269x2_3 : Sum (page 21269) 64 32 (-44517) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21269x1_3 : Sum (page 21269) 32 64 (-79466) := join (a:=32) (n:=32) (m:=32) (z:=(-34949)) (w:=(-44517)) p21269x1_2 p21269x2_3
private theorem p21269x0_3 : Sum (page 21269) 0 96 (-36194) := join (a:=0) (n:=32) (m:=64) (z:=43272) (w:=(-79466)) p21269x0_1 p21269x1_3
private theorem p21269x3_4 : Sum (page 21269) 96 32 31668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21269x4_5 : Sum (page 21269) 128 32 4724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21269x5_6 : Sum (page 21269) 160 1 5138 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21269x4_6 : Sum (page 21269) 128 33 9862 := join (a:=128) (n:=32) (m:=1) (z:=4724) (w:=5138) p21269x4_5 p21269x5_6
private theorem p21269x3_6 : Sum (page 21269) 96 65 41530 := join (a:=96) (n:=32) (m:=33) (z:=31668) (w:=9862) p21269x3_4 p21269x4_6
private theorem p21269x0_6 : Sum (page 21269) 0 161 5336 := join (a:=0) (n:=96) (m:=65) (z:=(-36194)) (w:=41530) p21269x0_3 p21269x3_6
private theorem r21269 : Mixed 21269 21270 := rect_one (certify (K:=285) (blocks:=161) (s:=1220) (t:=5336) (by decide +kernel) s21269x0_2 p21269x0_6 (by decide +kernel))
private theorem g21269 : Mixed 21270 21277 := from_sparse (skip_interval (n:=7) (w:=0x10320201820b202) (by decide +kernel))
private theorem s21277x0_1 : Sum (candidate 21277) 1 192 233 := checked (by decide +kernel)
private theorem s21277x1_2 : Sum (candidate 21277) 193 93 1056 := checked (by decide +kernel)
private theorem s21277x0_2 : Sum (candidate 21277) 1 285 1289 := join (a:=1) (n:=192) (m:=93) (z:=233) (w:=1056) s21277x0_1 s21277x1_2
private theorem p21277x0_1 : Sum (page 21277) 0 32 43292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21277x1_2 : Sum (page 21277) 32 32 (-34841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21277x2_3 : Sum (page 21277) 64 32 (-44585) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21277x1_3 : Sum (page 21277) 32 64 (-79426) := join (a:=32) (n:=32) (m:=32) (z:=(-34841)) (w:=(-44585)) p21277x1_2 p21277x2_3
private theorem p21277x0_3 : Sum (page 21277) 0 96 (-36134) := join (a:=0) (n:=32) (m:=64) (z:=43292) (w:=(-79426)) p21277x0_1 p21277x1_3
private theorem p21277x3_4 : Sum (page 21277) 96 32 31581 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21277x4_5 : Sum (page 21277) 128 32 4679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21277x5_6 : Sum (page 21277) 160 1 5141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21277x4_6 : Sum (page 21277) 128 33 9820 := join (a:=128) (n:=32) (m:=1) (z:=4679) (w:=5141) p21277x4_5 p21277x5_6
private theorem p21277x3_6 : Sum (page 21277) 96 65 41401 := join (a:=96) (n:=32) (m:=33) (z:=31581) (w:=9820) p21277x3_4 p21277x4_6
private theorem p21277x0_6 : Sum (page 21277) 0 161 5267 := join (a:=0) (n:=96) (m:=65) (z:=(-36134)) (w:=41401) p21277x0_3 p21277x3_6
private theorem r21277 : Mixed 21277 21278 := rect_one (certify (K:=285) (blocks:=161) (s:=1289) (t:=5267) (by decide +kernel) s21277x0_2 p21277x0_6 (by decide +kernel))
private theorem g21277 : Mixed 21278 21283 := from_sparse (skip_interval (n:=5) (w:=0x2068800602) (by decide +kernel))
private theorem s21283x0_1 : Sum (candidate 21283) 1 192 338 := checked (by decide +kernel)
private theorem s21283x1_2 : Sum (candidate 21283) 193 92 1017 := checked (by decide +kernel)
private theorem s21283x0_2 : Sum (candidate 21283) 1 284 1355 := join (a:=1) (n:=192) (m:=92) (z:=338) (w:=1017) s21283x0_1 s21283x1_2
private theorem p21283x0_1 : Sum (page 21283) 0 32 43257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21283x1_2 : Sum (page 21283) 32 32 (-34912) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21283x2_3 : Sum (page 21283) 64 32 (-44547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21283x1_3 : Sum (page 21283) 32 64 (-79459) := join (a:=32) (n:=32) (m:=32) (z:=(-34912)) (w:=(-44547)) p21283x1_2 p21283x2_3
private theorem p21283x0_3 : Sum (page 21283) 0 96 (-36202) := join (a:=0) (n:=32) (m:=64) (z:=43257) (w:=(-79459)) p21283x0_1 p21283x1_3
private theorem p21283x3_4 : Sum (page 21283) 96 32 31571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21283x4_5 : Sum (page 21283) 128 32 4676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21283x5_6 : Sum (page 21283) 160 1 5133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21283x4_6 : Sum (page 21283) 128 33 9809 := join (a:=128) (n:=32) (m:=1) (z:=4676) (w:=5133) p21283x4_5 p21283x5_6
private theorem p21283x3_6 : Sum (page 21283) 96 65 41380 := join (a:=96) (n:=32) (m:=33) (z:=31571) (w:=9809) p21283x3_4 p21283x4_6
private theorem p21283x0_6 : Sum (page 21283) 0 161 5178 := join (a:=0) (n:=96) (m:=65) (z:=(-36202)) (w:=41380) p21283x0_3 p21283x3_6
private theorem r21283 : Mixed 21283 21284 := rect_one (certify (K:=284) (blocks:=161) (s:=1355) (t:=5178) (by decide +kernel) s21283x0_2 p21283x0_6 (by decide +kernel))
private theorem g21283 : Mixed 21284 21313 := from_sparse (skip_interval (n:=29) (w:=0x40328080604058080a08288080e041d808061002808d604018087a08038081204) (by decide +kernel))
private theorem s21313x0_1 : Sum (candidate 21313) 1 192 217 := checked (by decide +kernel)
private theorem s21313x1_2 : Sum (candidate 21313) 193 92 1016 := checked (by decide +kernel)
private theorem s21313x0_2 : Sum (candidate 21313) 1 284 1233 := join (a:=1) (n:=192) (m:=92) (z:=217) (w:=1016) s21313x0_1 s21313x1_2
private theorem p21313x0_1 : Sum (page 21313) 0 32 43252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21313x1_2 : Sum (page 21313) 32 32 (-34866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21313x2_3 : Sum (page 21313) 64 32 (-44460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21313x1_3 : Sum (page 21313) 32 64 (-79326) := join (a:=32) (n:=32) (m:=32) (z:=(-34866)) (w:=(-44460)) p21313x1_2 p21313x2_3
private theorem p21313x0_3 : Sum (page 21313) 0 96 (-36074) := join (a:=0) (n:=32) (m:=64) (z:=43252) (w:=(-79326)) p21313x0_1 p21313x1_3
private theorem p21313x3_4 : Sum (page 21313) 96 32 31567 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21313x4_5 : Sum (page 21313) 128 32 4666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21313x5_6 : Sum (page 21313) 160 1 5141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21313x4_6 : Sum (page 21313) 128 33 9807 := join (a:=128) (n:=32) (m:=1) (z:=4666) (w:=5141) p21313x4_5 p21313x5_6
private theorem p21313x3_6 : Sum (page 21313) 96 65 41374 := join (a:=96) (n:=32) (m:=33) (z:=31567) (w:=9807) p21313x3_4 p21313x4_6
private theorem p21313x0_6 : Sum (page 21313) 0 161 5300 := join (a:=0) (n:=96) (m:=65) (z:=(-36074)) (w:=41374) p21313x0_3 p21313x3_6
private theorem r21313 : Mixed 21313 21314 := rect_one (certify (K:=284) (blocks:=161) (s:=1233) (t:=5300) (by decide +kernel) s21313x0_2 p21313x0_6 (by decide +kernel))
private theorem g21313 : Mixed 21314 21317 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s21317x0_1 : Sum (candidate 21317) 1 192 237 := checked (by decide +kernel)
private theorem s21317x1_2 : Sum (candidate 21317) 193 92 960 := checked (by decide +kernel)
private theorem s21317x0_2 : Sum (candidate 21317) 1 284 1197 := join (a:=1) (n:=192) (m:=92) (z:=237) (w:=960) s21317x0_1 s21317x1_2
private theorem p21317x0_1 : Sum (page 21317) 0 32 43160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21317x1_2 : Sum (page 21317) 32 32 (-34756) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21317x2_3 : Sum (page 21317) 64 32 (-44478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21317x1_3 : Sum (page 21317) 32 64 (-79234) := join (a:=32) (n:=32) (m:=32) (z:=(-34756)) (w:=(-44478)) p21317x1_2 p21317x2_3
private theorem p21317x0_3 : Sum (page 21317) 0 96 (-36074) := join (a:=0) (n:=32) (m:=64) (z:=43160) (w:=(-79234)) p21317x0_1 p21317x1_3
private theorem p21317x3_4 : Sum (page 21317) 96 32 31575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21317x4_5 : Sum (page 21317) 128 32 4699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21317x5_6 : Sum (page 21317) 160 1 5136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21317x4_6 : Sum (page 21317) 128 33 9835 := join (a:=128) (n:=32) (m:=1) (z:=4699) (w:=5136) p21317x4_5 p21317x5_6
private theorem p21317x3_6 : Sum (page 21317) 96 65 41410 := join (a:=96) (n:=32) (m:=33) (z:=31575) (w:=9835) p21317x3_4 p21317x4_6
private theorem p21317x0_6 : Sum (page 21317) 0 161 5336 := join (a:=0) (n:=96) (m:=65) (z:=(-36074)) (w:=41410) p21317x0_3 p21317x3_6
private theorem r21317 : Mixed 21317 21318 := rect_one (certify (K:=284) (blocks:=161) (s:=1197) (t:=5336) (by decide +kernel) s21317x0_2 p21317x0_6 (by decide +kernel))
private theorem g21317 : Mixed 21318 21319 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s21319x0_1 : Sum (candidate 21319) 1 192 190 := checked (by decide +kernel)
private theorem s21319x1_2 : Sum (candidate 21319) 193 92 981 := checked (by decide +kernel)
private theorem s21319x0_2 : Sum (candidate 21319) 1 284 1171 := join (a:=1) (n:=192) (m:=92) (z:=190) (w:=981) s21319x0_1 s21319x1_2
private theorem p21319x0_1 : Sum (page 21319) 0 32 43219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21319x1_2 : Sum (page 21319) 32 32 (-34768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21319x2_3 : Sum (page 21319) 64 32 (-44499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21319x1_3 : Sum (page 21319) 32 64 (-79267) := join (a:=32) (n:=32) (m:=32) (z:=(-34768)) (w:=(-44499)) p21319x1_2 p21319x2_3
private theorem p21319x0_3 : Sum (page 21319) 0 96 (-36048) := join (a:=0) (n:=32) (m:=64) (z:=43219) (w:=(-79267)) p21319x0_1 p21319x1_3
private theorem p21319x3_4 : Sum (page 21319) 96 32 31582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21319x4_5 : Sum (page 21319) 128 32 4695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21319x5_6 : Sum (page 21319) 160 1 5133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21319x4_6 : Sum (page 21319) 128 33 9828 := join (a:=128) (n:=32) (m:=1) (z:=4695) (w:=5133) p21319x4_5 p21319x5_6
private theorem p21319x3_6 : Sum (page 21319) 96 65 41410 := join (a:=96) (n:=32) (m:=33) (z:=31582) (w:=9828) p21319x3_4 p21319x4_6
private theorem p21319x0_6 : Sum (page 21319) 0 161 5362 := join (a:=0) (n:=96) (m:=65) (z:=(-36048)) (w:=41410) p21319x0_3 p21319x3_6
private theorem r21319 : Mixed 21319 21320 := rect_one (certify (K:=284) (blocks:=161) (s:=1171) (t:=5362) (by decide +kernel) s21319x0_2 p21319x0_6 (by decide +kernel))
private theorem g21319 : Mixed 21320 21323 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s21323x0_1 : Sum (candidate 21323) 1 192 209 := checked (by decide +kernel)
private theorem s21323x1_2 : Sum (candidate 21323) 193 92 994 := checked (by decide +kernel)
private theorem s21323x0_2 : Sum (candidate 21323) 1 284 1203 := join (a:=1) (n:=192) (m:=92) (z:=209) (w:=994) s21323x0_1 s21323x1_2
private theorem p21323x0_1 : Sum (page 21323) 0 32 43209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21323x1_2 : Sum (page 21323) 32 32 (-34807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21323x2_3 : Sum (page 21323) 64 32 (-44470) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21323x1_3 : Sum (page 21323) 32 64 (-79277) := join (a:=32) (n:=32) (m:=32) (z:=(-34807)) (w:=(-44470)) p21323x1_2 p21323x2_3
private theorem p21323x0_3 : Sum (page 21323) 0 96 (-36068) := join (a:=0) (n:=32) (m:=64) (z:=43209) (w:=(-79277)) p21323x0_1 p21323x1_3
private theorem p21323x3_4 : Sum (page 21323) 96 32 31557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21323x4_5 : Sum (page 21323) 128 32 4704 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21323x5_6 : Sum (page 21323) 160 1 5137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21323x4_6 : Sum (page 21323) 128 33 9841 := join (a:=128) (n:=32) (m:=1) (z:=4704) (w:=5137) p21323x4_5 p21323x5_6
private theorem p21323x3_6 : Sum (page 21323) 96 65 41398 := join (a:=96) (n:=32) (m:=33) (z:=31557) (w:=9841) p21323x3_4 p21323x4_6
private theorem p21323x0_6 : Sum (page 21323) 0 161 5330 := join (a:=0) (n:=96) (m:=65) (z:=(-36068)) (w:=41398) p21323x0_3 p21323x3_6
private theorem r21323 : Mixed 21323 21324 := rect_one (certify (K:=284) (blocks:=161) (s:=1203) (t:=5330) (by decide +kernel) s21323x0_2 p21323x0_6 (by decide +kernel))
private theorem g21323 : Mixed 21324 21341 := from_sparse (skip_interval (n:=17) (w:=0x4048082608028080604298080e10018083204) (by decide +kernel))
private theorem s21341x0_1 : Sum (candidate 21341) 1 192 204 := checked (by decide +kernel)
private theorem s21341x1_2 : Sum (candidate 21341) 193 92 1123 := checked (by decide +kernel)
private theorem s21341x0_2 : Sum (candidate 21341) 1 284 1327 := join (a:=1) (n:=192) (m:=92) (z:=204) (w:=1123) s21341x0_1 s21341x1_2
private theorem p21341x0_1 : Sum (page 21341) 0 32 43175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21341x1_2 : Sum (page 21341) 32 32 (-34734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21341x2_3 : Sum (page 21341) 64 32 (-44492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21341x1_3 : Sum (page 21341) 32 64 (-79226) := join (a:=32) (n:=32) (m:=32) (z:=(-34734)) (w:=(-44492)) p21341x1_2 p21341x2_3
private theorem p21341x0_3 : Sum (page 21341) 0 96 (-36051) := join (a:=0) (n:=32) (m:=64) (z:=43175) (w:=(-79226)) p21341x0_1 p21341x1_3
private theorem p21341x3_4 : Sum (page 21341) 96 32 31471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21341x4_5 : Sum (page 21341) 128 32 4667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21341x5_6 : Sum (page 21341) 160 1 5119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21341x4_6 : Sum (page 21341) 128 33 9786 := join (a:=128) (n:=32) (m:=1) (z:=4667) (w:=5119) p21341x4_5 p21341x5_6
private theorem p21341x3_6 : Sum (page 21341) 96 65 41257 := join (a:=96) (n:=32) (m:=33) (z:=31471) (w:=9786) p21341x3_4 p21341x4_6
private theorem p21341x0_6 : Sum (page 21341) 0 161 5206 := join (a:=0) (n:=96) (m:=65) (z:=(-36051)) (w:=41257) p21341x0_3 p21341x3_6
private theorem r21341 : Mixed 21341 21342 := rect_one (certify (K:=284) (blocks:=161) (s:=1327) (t:=5206) (by decide +kernel) s21341x0_2 p21341x0_6 (by decide +kernel))
private theorem g21341 : Mixed 21342 21347 := from_sparse (skip_interval (n:=5) (w:=0x2018800e02) (by decide +kernel))
private theorem s21347x0_1 : Sum (candidate 21347) 1 192 265 := checked (by decide +kernel)
private theorem s21347x1_2 : Sum (candidate 21347) 193 92 1120 := checked (by decide +kernel)
private theorem s21347x0_2 : Sum (candidate 21347) 1 284 1385 := join (a:=1) (n:=192) (m:=92) (z:=265) (w:=1120) s21347x0_1 s21347x1_2
private theorem p21347x0_1 : Sum (page 21347) 0 32 43076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21347x1_2 : Sum (page 21347) 32 32 (-34734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21347x2_3 : Sum (page 21347) 64 32 (-44385) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21347x1_3 : Sum (page 21347) 32 64 (-79119) := join (a:=32) (n:=32) (m:=32) (z:=(-34734)) (w:=(-44385)) p21347x1_2 p21347x2_3
private theorem p21347x0_3 : Sum (page 21347) 0 96 (-36043) := join (a:=0) (n:=32) (m:=64) (z:=43076) (w:=(-79119)) p21347x0_1 p21347x1_3
private theorem p21347x3_4 : Sum (page 21347) 96 32 31426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21347x4_5 : Sum (page 21347) 128 32 4646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21347x5_6 : Sum (page 21347) 160 1 5119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21347x4_6 : Sum (page 21347) 128 33 9765 := join (a:=128) (n:=32) (m:=1) (z:=4646) (w:=5119) p21347x4_5 p21347x5_6
private theorem p21347x3_6 : Sum (page 21347) 96 65 41191 := join (a:=96) (n:=32) (m:=33) (z:=31426) (w:=9765) p21347x3_4 p21347x4_6
private theorem p21347x0_6 : Sum (page 21347) 0 161 5148 := join (a:=0) (n:=96) (m:=65) (z:=(-36043)) (w:=41191) p21347x0_3 p21347x3_6
private theorem r21347 : Mixed 21347 21348 := rect_one (certify (K:=284) (blocks:=161) (s:=1385) (t:=5148) (by decide +kernel) s21347x0_2 p21347x0_6 (by decide +kernel))
private theorem g21347 : Mixed 21348 21377 := from_sparse (skip_interval (n:=29) (w:=0x800480816040380806080b8080a04018085210068083604028090608018084a04) (by decide +kernel))
private theorem s21377x0_1 : Sum (candidate 21377) 1 192 169 := checked (by decide +kernel)
private theorem s21377x1_2 : Sum (candidate 21377) 193 91 997 := checked (by decide +kernel)
private theorem s21377x0_2 : Sum (candidate 21377) 1 283 1166 := join (a:=1) (n:=192) (m:=91) (z:=169) (w:=997) s21377x0_1 s21377x1_2
private theorem p21377x0_1 : Sum (page 21377) 0 32 43110 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21377x1_2 : Sum (page 21377) 32 32 (-34739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21377x2_3 : Sum (page 21377) 64 32 (-44270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21377x1_3 : Sum (page 21377) 32 64 (-79009) := join (a:=32) (n:=32) (m:=32) (z:=(-34739)) (w:=(-44270)) p21377x1_2 p21377x2_3
private theorem p21377x0_3 : Sum (page 21377) 0 96 (-35899) := join (a:=0) (n:=32) (m:=64) (z:=43110) (w:=(-79009)) p21377x0_1 p21377x1_3
private theorem p21377x3_4 : Sum (page 21377) 96 32 31479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21377x4_5 : Sum (page 21377) 128 32 4643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21377x5_6 : Sum (page 21377) 160 1 5121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21377x4_6 : Sum (page 21377) 128 33 9764 := join (a:=128) (n:=32) (m:=1) (z:=4643) (w:=5121) p21377x4_5 p21377x5_6
private theorem p21377x3_6 : Sum (page 21377) 96 65 41243 := join (a:=96) (n:=32) (m:=33) (z:=31479) (w:=9764) p21377x3_4 p21377x4_6
private theorem p21377x0_6 : Sum (page 21377) 0 161 5344 := join (a:=0) (n:=96) (m:=65) (z:=(-35899)) (w:=41243) p21377x0_3 p21377x3_6
private theorem r21377 : Mixed 21377 21378 := rect_one (certify (K:=283) (blocks:=161) (s:=1166) (t:=5344) (by decide +kernel) s21377x0_2 p21377x0_6 (by decide +kernel))
private theorem g21377 : Mixed 21378 21379 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s21379x0_1 : Sum (candidate 21379) 1 192 209 := checked (by decide +kernel)
private theorem s21379x1_2 : Sum (candidate 21379) 193 91 997 := checked (by decide +kernel)
private theorem s21379x0_2 : Sum (candidate 21379) 1 283 1206 := join (a:=1) (n:=192) (m:=91) (z:=209) (w:=997) s21379x0_1 s21379x1_2
private theorem p21379x0_1 : Sum (page 21379) 0 32 43046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21379x1_2 : Sum (page 21379) 32 32 (-34732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21379x2_3 : Sum (page 21379) 64 32 (-44253) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21379x1_3 : Sum (page 21379) 32 64 (-78985) := join (a:=32) (n:=32) (m:=32) (z:=(-34732)) (w:=(-44253)) p21379x1_2 p21379x2_3
private theorem p21379x0_3 : Sum (page 21379) 0 96 (-35939) := join (a:=0) (n:=32) (m:=64) (z:=43046) (w:=(-78985)) p21379x0_1 p21379x1_3
private theorem p21379x3_4 : Sum (page 21379) 96 32 31466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21379x4_5 : Sum (page 21379) 128 32 4660 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21379x5_6 : Sum (page 21379) 160 1 5117 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21379x4_6 : Sum (page 21379) 128 33 9777 := join (a:=128) (n:=32) (m:=1) (z:=4660) (w:=5117) p21379x4_5 p21379x5_6
private theorem p21379x3_6 : Sum (page 21379) 96 65 41243 := join (a:=96) (n:=32) (m:=33) (z:=31466) (w:=9777) p21379x3_4 p21379x4_6
private theorem p21379x0_6 : Sum (page 21379) 0 161 5304 := join (a:=0) (n:=96) (m:=65) (z:=(-35939)) (w:=41243) p21379x0_3 p21379x3_6
private theorem r21379 : Mixed 21379 21380 := rect_one (certify (K:=283) (blocks:=161) (s:=1206) (t:=5304) (by decide +kernel) s21379x0_2 p21379x0_6 (by decide +kernel))
private theorem g21379 : Mixed 21380 21383 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s21383x0_1 : Sum (candidate 21383) 1 192 301 := checked (by decide +kernel)
private theorem s21383x1_2 : Sum (candidate 21383) 193 91 1006 := checked (by decide +kernel)
private theorem s21383x0_2 : Sum (candidate 21383) 1 283 1307 := join (a:=1) (n:=192) (m:=91) (z:=301) (w:=1006) s21383x0_1 s21383x1_2
private theorem p21383x0_1 : Sum (page 21383) 0 32 43068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21383x1_2 : Sum (page 21383) 32 32 (-34699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21383x2_3 : Sum (page 21383) 64 32 (-44411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21383x1_3 : Sum (page 21383) 32 64 (-79110) := join (a:=32) (n:=32) (m:=32) (z:=(-34699)) (w:=(-44411)) p21383x1_2 p21383x2_3
private theorem p21383x0_3 : Sum (page 21383) 0 96 (-36042) := join (a:=0) (n:=32) (m:=64) (z:=43068) (w:=(-79110)) p21383x0_1 p21383x1_3
private theorem p21383x3_4 : Sum (page 21383) 96 32 31460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21383x4_5 : Sum (page 21383) 128 32 4663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21383x5_6 : Sum (page 21383) 160 1 5122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21383x4_6 : Sum (page 21383) 128 33 9785 := join (a:=128) (n:=32) (m:=1) (z:=4663) (w:=5122) p21383x4_5 p21383x5_6
private theorem p21383x3_6 : Sum (page 21383) 96 65 41245 := join (a:=96) (n:=32) (m:=33) (z:=31460) (w:=9785) p21383x3_4 p21383x4_6
private theorem p21383x0_6 : Sum (page 21383) 0 161 5203 := join (a:=0) (n:=96) (m:=65) (z:=(-36042)) (w:=41245) p21383x0_3 p21383x3_6
private theorem r21383 : Mixed 21383 21384 := rect_one (certify (K:=283) (blocks:=161) (s:=1307) (t:=5203) (by decide +kernel) s21383x0_2 p21383x0_6 (by decide +kernel))
private theorem g21383 : Mixed 21384 21391 := from_sparse (skip_interval (n:=7) (w:=0x89204018080a08) (by decide +kernel))
private theorem s21391x0_1 : Sum (candidate 21391) 1 192 280 := checked (by decide +kernel)
private theorem s21391x1_2 : Sum (candidate 21391) 193 91 990 := checked (by decide +kernel)
private theorem s21391x0_2 : Sum (candidate 21391) 1 283 1270 := join (a:=1) (n:=192) (m:=91) (z:=280) (w:=990) s21391x0_1 s21391x1_2
private theorem p21391x0_1 : Sum (page 21391) 0 32 43061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21391x1_2 : Sum (page 21391) 32 32 (-34705) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21391x2_3 : Sum (page 21391) 64 32 (-44376) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21391x1_3 : Sum (page 21391) 32 64 (-79081) := join (a:=32) (n:=32) (m:=32) (z:=(-34705)) (w:=(-44376)) p21391x1_2 p21391x2_3
private theorem p21391x0_3 : Sum (page 21391) 0 96 (-36020) := join (a:=0) (n:=32) (m:=64) (z:=43061) (w:=(-79081)) p21391x0_1 p21391x1_3
private theorem p21391x3_4 : Sum (page 21391) 96 32 31435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21391x4_5 : Sum (page 21391) 128 32 4703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21391x5_6 : Sum (page 21391) 160 1 5122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21391x4_6 : Sum (page 21391) 128 33 9825 := join (a:=128) (n:=32) (m:=1) (z:=4703) (w:=5122) p21391x4_5 p21391x5_6
private theorem p21391x3_6 : Sum (page 21391) 96 65 41260 := join (a:=96) (n:=32) (m:=33) (z:=31435) (w:=9825) p21391x3_4 p21391x4_6
private theorem p21391x0_6 : Sum (page 21391) 0 161 5240 := join (a:=0) (n:=96) (m:=65) (z:=(-36020)) (w:=41260) p21391x0_3 p21391x3_6
private theorem r21391 : Mixed 21391 21392 := rect_one (certify (K:=283) (blocks:=161) (s:=1270) (t:=5240) (by decide +kernel) s21391x0_2 p21391x0_6 (by decide +kernel))
private theorem g21391 : Mixed 21392 21397 := from_sparse (skip_interval (n:=5) (w:=0x4028081210) (by decide +kernel))
private theorem s21397x0_1 : Sum (candidate 21397) 1 192 310 := checked (by decide +kernel)
private theorem s21397x1_2 : Sum (candidate 21397) 193 91 951 := checked (by decide +kernel)
private theorem s21397x0_2 : Sum (candidate 21397) 1 283 1261 := join (a:=1) (n:=192) (m:=91) (z:=310) (w:=951) s21397x0_1 s21397x1_2
private theorem p21397x0_1 : Sum (page 21397) 0 32 43049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21397x1_2 : Sum (page 21397) 32 32 (-34676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21397x2_3 : Sum (page 21397) 64 32 (-44318) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21397x1_3 : Sum (page 21397) 32 64 (-78994) := join (a:=32) (n:=32) (m:=32) (z:=(-34676)) (w:=(-44318)) p21397x1_2 p21397x2_3
private theorem p21397x0_3 : Sum (page 21397) 0 96 (-35945) := join (a:=0) (n:=32) (m:=64) (z:=43049) (w:=(-78994)) p21397x0_1 p21397x1_3
private theorem p21397x3_4 : Sum (page 21397) 96 32 31377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21397x4_5 : Sum (page 21397) 128 32 4701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21397x5_6 : Sum (page 21397) 160 1 5116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21397x4_6 : Sum (page 21397) 128 33 9817 := join (a:=128) (n:=32) (m:=1) (z:=4701) (w:=5116) p21397x4_5 p21397x5_6
private theorem p21397x3_6 : Sum (page 21397) 96 65 41194 := join (a:=96) (n:=32) (m:=33) (z:=31377) (w:=9817) p21397x3_4 p21397x4_6
private theorem p21397x0_6 : Sum (page 21397) 0 161 5249 := join (a:=0) (n:=96) (m:=65) (z:=(-35945)) (w:=41194) p21397x0_3 p21397x3_6
private theorem r21397 : Mixed 21397 21398 := rect_one (certify (K:=283) (blocks:=161) (s:=1261) (t:=5249) (by decide +kernel) s21397x0_2 p21397x0_6 (by decide +kernel))
private theorem g21397 : Mixed 21398 21401 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s21401x0_1 : Sum (candidate 21401) 1 192 236 := checked (by decide +kernel)
private theorem s21401x1_2 : Sum (candidate 21401) 193 91 1034 := checked (by decide +kernel)
private theorem s21401x0_2 : Sum (candidate 21401) 1 283 1270 := join (a:=1) (n:=192) (m:=91) (z:=236) (w:=1034) s21401x0_1 s21401x1_2
private theorem p21401x0_1 : Sum (page 21401) 0 32 43055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21401x1_2 : Sum (page 21401) 32 32 (-34714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21401x2_3 : Sum (page 21401) 64 32 (-44270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21401x1_3 : Sum (page 21401) 32 64 (-78984) := join (a:=32) (n:=32) (m:=32) (z:=(-34714)) (w:=(-44270)) p21401x1_2 p21401x2_3
private theorem p21401x0_3 : Sum (page 21401) 0 96 (-35929) := join (a:=0) (n:=32) (m:=64) (z:=43055) (w:=(-78984)) p21401x0_1 p21401x1_3
private theorem p21401x3_4 : Sum (page 21401) 96 32 31373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21401x4_5 : Sum (page 21401) 128 32 4684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21401x5_6 : Sum (page 21401) 160 1 5112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21401x4_6 : Sum (page 21401) 128 33 9796 := join (a:=128) (n:=32) (m:=1) (z:=4684) (w:=5112) p21401x4_5 p21401x5_6
private theorem p21401x3_6 : Sum (page 21401) 96 65 41169 := join (a:=96) (n:=32) (m:=33) (z:=31373) (w:=9796) p21401x3_4 p21401x4_6
private theorem p21401x0_6 : Sum (page 21401) 0 161 5240 := join (a:=0) (n:=96) (m:=65) (z:=(-35929)) (w:=41169) p21401x0_3 p21401x3_6
private theorem r21401 : Mixed 21401 21402 := rect_one (certify (K:=283) (blocks:=161) (s:=1270) (t:=5240) (by decide +kernel) s21401x0_2 p21401x0_6 (by decide +kernel))
private theorem g21401 : Mixed 21402 21407 := from_sparse (skip_interval (n:=5) (w:=0x2018102202) (by decide +kernel))
private theorem s21407x0_1 : Sum (candidate 21407) 1 192 219 := checked (by decide +kernel)
private theorem s21407x1_2 : Sum (candidate 21407) 193 91 1011 := checked (by decide +kernel)
private theorem s21407x0_2 : Sum (candidate 21407) 1 283 1230 := join (a:=1) (n:=192) (m:=91) (z:=219) (w:=1011) s21407x0_1 s21407x1_2
private theorem p21407x0_1 : Sum (page 21407) 0 32 42977 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21407x1_2 : Sum (page 21407) 32 32 (-34631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21407x2_3 : Sum (page 21407) 64 32 (-44229) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21407x1_3 : Sum (page 21407) 32 64 (-78860) := join (a:=32) (n:=32) (m:=32) (z:=(-34631)) (w:=(-44229)) p21407x1_2 p21407x2_3
private theorem p21407x0_3 : Sum (page 21407) 0 96 (-35883) := join (a:=0) (n:=32) (m:=64) (z:=42977) (w:=(-78860)) p21407x0_1 p21407x1_3
private theorem p21407x3_4 : Sum (page 21407) 96 32 31436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21407x4_5 : Sum (page 21407) 128 32 4627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21407x5_6 : Sum (page 21407) 160 1 5100 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21407x4_6 : Sum (page 21407) 128 33 9727 := join (a:=128) (n:=32) (m:=1) (z:=4627) (w:=5100) p21407x4_5 p21407x5_6
private theorem p21407x3_6 : Sum (page 21407) 96 65 41163 := join (a:=96) (n:=32) (m:=33) (z:=31436) (w:=9727) p21407x3_4 p21407x4_6
private theorem p21407x0_6 : Sum (page 21407) 0 161 5280 := join (a:=0) (n:=96) (m:=65) (z:=(-35883)) (w:=41163) p21407x0_3 p21407x3_6
private theorem r21407 : Mixed 21407 21408 := rect_one (certify (K:=283) (blocks:=161) (s:=1230) (t:=5280) (by decide +kernel) s21407x0_2 p21407x0_6 (by decide +kernel))
private theorem g21407 : Mixed 21408 21419 := from_sparse (skip_interval (n:=11) (w:=0x806080280862040d8089e20) (by decide +kernel))
private theorem s21419x0_1 : Sum (candidate 21419) 1 192 265 := checked (by decide +kernel)
private theorem s21419x1_2 : Sum (candidate 21419) 193 91 1009 := checked (by decide +kernel)
private theorem s21419x0_2 : Sum (candidate 21419) 1 283 1274 := join (a:=1) (n:=192) (m:=91) (z:=265) (w:=1009) s21419x0_1 s21419x1_2
private theorem p21419x0_1 : Sum (page 21419) 0 32 42950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21419x1_2 : Sum (page 21419) 32 32 (-34632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21419x2_3 : Sum (page 21419) 64 32 (-44265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21419x1_3 : Sum (page 21419) 32 64 (-78897) := join (a:=32) (n:=32) (m:=32) (z:=(-34632)) (w:=(-44265)) p21419x1_2 p21419x2_3
private theorem p21419x0_3 : Sum (page 21419) 0 96 (-35947) := join (a:=0) (n:=32) (m:=64) (z:=42950) (w:=(-78897)) p21419x0_1 p21419x1_3
private theorem p21419x3_4 : Sum (page 21419) 96 32 31394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21419x4_5 : Sum (page 21419) 128 32 4688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21419x5_6 : Sum (page 21419) 160 1 5101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21419x4_6 : Sum (page 21419) 128 33 9789 := join (a:=128) (n:=32) (m:=1) (z:=4688) (w:=5101) p21419x4_5 p21419x5_6
private theorem p21419x3_6 : Sum (page 21419) 96 65 41183 := join (a:=96) (n:=32) (m:=33) (z:=31394) (w:=9789) p21419x3_4 p21419x4_6
private theorem p21419x0_6 : Sum (page 21419) 0 161 5236 := join (a:=0) (n:=96) (m:=65) (z:=(-35947)) (w:=41183) p21419x0_3 p21419x3_6
private theorem r21419 : Mixed 21419 21420 := rect_one (certify (K:=283) (blocks:=161) (s:=1274) (t:=5236) (by decide +kernel) s21419x0_2 p21419x0_6 (by decide +kernel))
private theorem g21419 : Mixed 21420 21433 := from_sparse (skip_interval (n:=13) (w:=0x80e8081204038083210018083e04) (by decide +kernel))
private theorem s21433x0_1 : Sum (candidate 21433) 1 192 228 := checked (by decide +kernel)
private theorem s21433x1_2 : Sum (candidate 21433) 193 91 1123 := checked (by decide +kernel)
private theorem s21433x0_2 : Sum (candidate 21433) 1 283 1351 := join (a:=1) (n:=192) (m:=91) (z:=228) (w:=1123) s21433x0_1 s21433x1_2
private theorem p21433x0_1 : Sum (page 21433) 0 32 42958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21433x1_2 : Sum (page 21433) 32 32 (-34669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21433x2_3 : Sum (page 21433) 64 32 (-44294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21433x1_3 : Sum (page 21433) 32 64 (-78963) := join (a:=32) (n:=32) (m:=32) (z:=(-34669)) (w:=(-44294)) p21433x1_2 p21433x2_3
private theorem p21433x0_3 : Sum (page 21433) 0 96 (-36005) := join (a:=0) (n:=32) (m:=64) (z:=42958) (w:=(-78963)) p21433x0_1 p21433x1_3
private theorem p21433x3_4 : Sum (page 21433) 96 32 31420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21433x4_5 : Sum (page 21433) 128 32 4646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21433x5_6 : Sum (page 21433) 160 1 5098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21433x4_6 : Sum (page 21433) 128 33 9744 := join (a:=128) (n:=32) (m:=1) (z:=4646) (w:=5098) p21433x4_5 p21433x5_6
private theorem p21433x3_6 : Sum (page 21433) 96 65 41164 := join (a:=96) (n:=32) (m:=33) (z:=31420) (w:=9744) p21433x3_4 p21433x4_6
private theorem p21433x0_6 : Sum (page 21433) 0 161 5159 := join (a:=0) (n:=96) (m:=65) (z:=(-36005)) (w:=41164) p21433x0_3 p21433x3_6
private theorem r21433 : Mixed 21433 21434 := rect_one (certify (K:=283) (blocks:=161) (s:=1351) (t:=5159) (by decide +kernel) s21433x0_2 p21433x0_6 (by decide +kernel))
private theorem g21433 : Mixed 21434 21467 := from_sparse (skip_interval (n:=33) (w:=0x228820fe02058100602158400a020181026022c8201202028105202019001602068100602) (by decide +kernel))
private theorem s21467x0_1 : Sum (candidate 21467) 1 192 184 := checked (by decide +kernel)
private theorem s21467x1_2 : Sum (candidate 21467) 193 92 1097 := checked (by decide +kernel)
private theorem s21467x0_2 : Sum (candidate 21467) 1 284 1281 := join (a:=1) (n:=192) (m:=92) (z:=184) (w:=1097) s21467x0_1 s21467x1_2
private theorem p21467x0_1 : Sum (page 21467) 0 32 42890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21467x1_2 : Sum (page 21467) 32 32 (-34480) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21467x0_2 : Sum (page 21467) 0 64 8410 := join (a:=0) (n:=32) (m:=32) (z:=42890) (w:=(-34480)) p21467x0_1 p21467x1_2
private theorem p21467x2_3 : Sum (page 21467) 64 32 (-44198) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21467x3_4 : Sum (page 21467) 96 32 31325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21467x4_5 : Sum (page 21467) 128 32 4603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21467x3_5 : Sum (page 21467) 96 64 35928 := join (a:=96) (n:=32) (m:=32) (z:=31325) (w:=4603) p21467x3_4 p21467x4_5
private theorem p21467x2_5 : Sum (page 21467) 64 96 (-8270) := join (a:=64) (n:=32) (m:=64) (z:=(-44198)) (w:=35928) p21467x2_3 p21467x3_5
private theorem p21467x0_5 : Sum (page 21467) 0 160 140 := join (a:=0) (n:=64) (m:=96) (z:=8410) (w:=(-8270)) p21467x0_2 p21467x2_5
private theorem r21467 : Mixed 21467 21468 := rect_one (certify (K:=284) (blocks:=160) (s:=1281) (t:=140) (by decide +kernel) s21467x0_2 p21467x0_5 (by decide +kernel))
private theorem g21467 : Mixed 21468 21481 := from_sparse (skip_interval (n:=13) (w:=0x81780806040c808da20018080e04) (by decide +kernel))
private theorem s21481x0_1 : Sum (candidate 21481) 1 192 209 := checked (by decide +kernel)
private theorem s21481x1_2 : Sum (candidate 21481) 193 92 1014 := checked (by decide +kernel)
private theorem s21481x0_2 : Sum (candidate 21481) 1 284 1223 := join (a:=1) (n:=192) (m:=92) (z:=209) (w:=1014) s21481x0_1 s21481x1_2
private theorem p21481x0_1 : Sum (page 21481) 0 32 42891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21481x1_2 : Sum (page 21481) 32 32 (-34604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21481x0_2 : Sum (page 21481) 0 64 8287 := join (a:=0) (n:=32) (m:=32) (z:=42891) (w:=(-34604)) p21481x0_1 p21481x1_2
private theorem p21481x2_3 : Sum (page 21481) 64 32 (-44063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21481x3_4 : Sum (page 21481) 96 32 31292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21481x4_5 : Sum (page 21481) 128 32 4682 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21481x3_5 : Sum (page 21481) 96 64 35974 := join (a:=96) (n:=32) (m:=32) (z:=31292) (w:=4682) p21481x3_4 p21481x4_5
private theorem p21481x2_5 : Sum (page 21481) 64 96 (-8089) := join (a:=64) (n:=32) (m:=64) (z:=(-44063)) (w:=35974) p21481x2_3 p21481x3_5
private theorem p21481x0_5 : Sum (page 21481) 0 160 198 := join (a:=0) (n:=64) (m:=96) (z:=8287) (w:=(-8089)) p21481x0_2 p21481x2_5
private theorem r21481 : Mixed 21481 21482 := rect_one (certify (K:=284) (blocks:=160) (s:=1223) (t:=198) (by decide +kernel) s21481x0_2 p21481x0_5 (by decide +kernel))
private theorem g21481 : Mixed 21482 21487 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s21487x0_1 : Sum (candidate 21487) 1 192 171 := checked (by decide +kernel)
private theorem s21487x1_2 : Sum (candidate 21487) 193 92 1009 := checked (by decide +kernel)
private theorem s21487x0_2 : Sum (candidate 21487) 1 284 1180 := join (a:=1) (n:=192) (m:=92) (z:=171) (w:=1009) s21487x0_1 s21487x1_2
private theorem p21487x0_1 : Sum (page 21487) 0 32 42876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21487x1_2 : Sum (page 21487) 32 32 (-34574) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21487x0_2 : Sum (page 21487) 0 64 8302 := join (a:=0) (n:=32) (m:=32) (z:=42876) (w:=(-34574)) p21487x0_1 p21487x1_2
private theorem p21487x2_3 : Sum (page 21487) 64 32 (-44078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21487x3_4 : Sum (page 21487) 96 32 31310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21487x4_5 : Sum (page 21487) 128 32 4707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21487x3_5 : Sum (page 21487) 96 64 36017 := join (a:=96) (n:=32) (m:=32) (z:=31310) (w:=4707) p21487x3_4 p21487x4_5
private theorem p21487x2_5 : Sum (page 21487) 64 96 (-8061) := join (a:=64) (n:=32) (m:=64) (z:=(-44078)) (w:=36017) p21487x2_3 p21487x3_5
private theorem p21487x0_5 : Sum (page 21487) 0 160 241 := join (a:=0) (n:=64) (m:=96) (z:=8302) (w:=(-8061)) p21487x0_2 p21487x2_5
private theorem r21487 : Mixed 21487 21488 := rect_one (certify (K:=284) (blocks:=160) (s:=1180) (t:=241) (by decide +kernel) s21487x0_2 p21487x0_5 (by decide +kernel))
private theorem g21487 : Mixed 21488 21491 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s21491x0_1 : Sum (candidate 21491) 1 192 141 := checked (by decide +kernel)
private theorem s21491x1_2 : Sum (candidate 21491) 193 92 1032 := checked (by decide +kernel)
private theorem s21491x0_2 : Sum (candidate 21491) 1 284 1173 := join (a:=1) (n:=192) (m:=92) (z:=141) (w:=1032) s21491x0_1 s21491x1_2
private theorem p21491x0_1 : Sum (page 21491) 0 32 42802 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21491x1_2 : Sum (page 21491) 32 32 (-34445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21491x0_2 : Sum (page 21491) 0 64 8357 := join (a:=0) (n:=32) (m:=32) (z:=42802) (w:=(-34445)) p21491x0_1 p21491x1_2
private theorem p21491x2_3 : Sum (page 21491) 64 32 (-44114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21491x3_4 : Sum (page 21491) 96 32 31307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21491x4_5 : Sum (page 21491) 128 32 4698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21491x3_5 : Sum (page 21491) 96 64 36005 := join (a:=96) (n:=32) (m:=32) (z:=31307) (w:=4698) p21491x3_4 p21491x4_5
private theorem p21491x2_5 : Sum (page 21491) 64 96 (-8109) := join (a:=64) (n:=32) (m:=64) (z:=(-44114)) (w:=36005) p21491x2_3 p21491x3_5
private theorem p21491x0_5 : Sum (page 21491) 0 160 248 := join (a:=0) (n:=64) (m:=96) (z:=8357) (w:=(-8109)) p21491x0_2 p21491x2_5
private theorem r21491 : Mixed 21491 21492 := rect_one (certify (K:=284) (blocks:=160) (s:=1173) (t:=248) (by decide +kernel) s21491x0_2 p21491x0_5 (by decide +kernel))
private theorem g21491 : Mixed 21492 21493 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s21493x0_1 : Sum (candidate 21493) 1 192 148 := checked (by decide +kernel)
private theorem s21493x1_2 : Sum (candidate 21493) 193 91 1018 := checked (by decide +kernel)
private theorem s21493x0_2 : Sum (candidate 21493) 1 283 1166 := join (a:=1) (n:=192) (m:=91) (z:=148) (w:=1018) s21493x0_1 s21493x1_2
private theorem p21493x0_1 : Sum (page 21493) 0 32 42809 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21493x1_2 : Sum (page 21493) 32 32 (-34535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21493x0_2 : Sum (page 21493) 0 64 8274 := join (a:=0) (n:=32) (m:=32) (z:=42809) (w:=(-34535)) p21493x0_1 p21493x1_2
private theorem p21493x2_3 : Sum (page 21493) 64 32 (-44048) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21493x3_4 : Sum (page 21493) 96 32 31326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21493x4_5 : Sum (page 21493) 128 32 4698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21493x3_5 : Sum (page 21493) 96 64 36024 := join (a:=96) (n:=32) (m:=32) (z:=31326) (w:=4698) p21493x3_4 p21493x4_5
private theorem p21493x2_5 : Sum (page 21493) 64 96 (-8024) := join (a:=64) (n:=32) (m:=64) (z:=(-44048)) (w:=36024) p21493x2_3 p21493x3_5
private theorem p21493x0_5 : Sum (page 21493) 0 160 250 := join (a:=0) (n:=64) (m:=96) (z:=8274) (w:=(-8024)) p21493x0_2 p21493x2_5
private theorem r21493 : Mixed 21493 21494 := rect_one (certify (K:=283) (blocks:=160) (s:=1166) (t:=250) (by decide +kernel) s21493x0_2 p21493x0_5 (by decide +kernel))
private theorem g21493 : Mixed 21494 21499 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s21499x0_1 : Sum (candidate 21499) 1 192 136 := checked (by decide +kernel)
private theorem s21499x1_2 : Sum (candidate 21499) 193 91 1024 := checked (by decide +kernel)
private theorem s21499x0_2 : Sum (candidate 21499) 1 283 1160 := join (a:=1) (n:=192) (m:=91) (z:=136) (w:=1024) s21499x0_1 s21499x1_2
private theorem p21499x0_1 : Sum (page 21499) 0 32 42881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21499x1_2 : Sum (page 21499) 32 32 (-34513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21499x0_2 : Sum (page 21499) 0 64 8368 := join (a:=0) (n:=32) (m:=32) (z:=42881) (w:=(-34513)) p21499x0_1 p21499x1_2
private theorem p21499x2_3 : Sum (page 21499) 64 32 (-44022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21499x3_4 : Sum (page 21499) 96 32 31257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21499x4_5 : Sum (page 21499) 128 32 4653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21499x3_5 : Sum (page 21499) 96 64 35910 := join (a:=96) (n:=32) (m:=32) (z:=31257) (w:=4653) p21499x3_4 p21499x4_5
private theorem p21499x2_5 : Sum (page 21499) 64 96 (-8112) := join (a:=64) (n:=32) (m:=64) (z:=(-44022)) (w:=35910) p21499x2_3 p21499x3_5
private theorem p21499x0_5 : Sum (page 21499) 0 160 256 := join (a:=0) (n:=64) (m:=96) (z:=8368) (w:=(-8112)) p21499x0_2 p21499x2_5
private theorem r21499 : Mixed 21499 21500 := rect_one (certify (K:=283) (blocks:=160) (s:=1160) (t:=256) (by decide +kernel) s21499x0_2 p21499x0_5 (by decide +kernel))
private theorem g21499 : Mixed 21500 21503 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s21503x0_1 : Sum (candidate 21503) 1 192 276 := checked (by decide +kernel)
private theorem s21503x1_2 : Sum (candidate 21503) 193 91 1028 := checked (by decide +kernel)
private theorem s21503x0_2 : Sum (candidate 21503) 1 283 1304 := join (a:=1) (n:=192) (m:=91) (z:=276) (w:=1028) s21503x0_1 s21503x1_2
private theorem p21503x0_1 : Sum (page 21503) 0 32 42774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21503x1_2 : Sum (page 21503) 32 32 (-34565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21503x0_2 : Sum (page 21503) 0 64 8209 := join (a:=0) (n:=32) (m:=32) (z:=42774) (w:=(-34565)) p21503x0_1 p21503x1_2
private theorem p21503x2_3 : Sum (page 21503) 64 32 (-44001) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21503x3_4 : Sum (page 21503) 96 32 31209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21503x4_5 : Sum (page 21503) 128 32 4695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21503x3_5 : Sum (page 21503) 96 64 35904 := join (a:=96) (n:=32) (m:=32) (z:=31209) (w:=4695) p21503x3_4 p21503x4_5
private theorem p21503x2_5 : Sum (page 21503) 64 96 (-8097) := join (a:=64) (n:=32) (m:=64) (z:=(-44001)) (w:=35904) p21503x2_3 p21503x3_5
private theorem p21503x0_5 : Sum (page 21503) 0 160 112 := join (a:=0) (n:=64) (m:=96) (z:=8209) (w:=(-8097)) p21503x0_2 p21503x2_5
private theorem r21503 : Mixed 21503 21504 := rect_one (certify (K:=283) (blocks:=160) (s:=1304) (t:=112) (by decide +kernel) s21503x0_2 p21503x0_5 (by decide +kernel))
private theorem g21503 : Mixed 21504 21517 := from_sparse (skip_interval (n:=13) (w:=0x4028080608188091204018080a15) (by decide +kernel))
private theorem s21517x0_1 : Sum (candidate 21517) 1 192 259 := checked (by decide +kernel)
private theorem s21517x1_2 : Sum (candidate 21517) 193 91 1053 := checked (by decide +kernel)
private theorem s21517x0_2 : Sum (candidate 21517) 1 283 1312 := join (a:=1) (n:=192) (m:=91) (z:=259) (w:=1053) s21517x0_1 s21517x1_2
private theorem p21517x0_1 : Sum (page 21517) 0 32 42834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21517x1_2 : Sum (page 21517) 32 32 (-34478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21517x0_2 : Sum (page 21517) 0 64 8356 := join (a:=0) (n:=32) (m:=32) (z:=42834) (w:=(-34478)) p21517x0_1 p21517x1_2
private theorem p21517x2_3 : Sum (page 21517) 64 32 (-44118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21517x3_4 : Sum (page 21517) 96 32 31267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21517x4_5 : Sum (page 21517) 128 32 4599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21517x3_5 : Sum (page 21517) 96 64 35866 := join (a:=96) (n:=32) (m:=32) (z:=31267) (w:=4599) p21517x3_4 p21517x4_5
private theorem p21517x2_5 : Sum (page 21517) 64 96 (-8252) := join (a:=64) (n:=32) (m:=64) (z:=(-44118)) (w:=35866) p21517x2_3 p21517x3_5
private theorem p21517x0_5 : Sum (page 21517) 0 160 104 := join (a:=0) (n:=64) (m:=96) (z:=8356) (w:=(-8252)) p21517x0_2 p21517x2_5
private theorem r21517 : Mixed 21517 21518 := rect_one (certify (K:=283) (blocks:=160) (s:=1312) (t:=104) (by decide +kernel) s21517x0_2 p21517x0_5 (by decide +kernel))
private theorem g21517 : Mixed 21518 21521 := from_sparse (skip_interval (n:=3) (w:=0x403602) (by decide +kernel))
private theorem s21521x0_1 : Sum (candidate 21521) 1 192 325 := checked (by decide +kernel)
private theorem s21521x1_2 : Sum (candidate 21521) 193 91 1097 := checked (by decide +kernel)
private theorem s21521x0_2 : Sum (candidate 21521) 1 283 1422 := join (a:=1) (n:=192) (m:=91) (z:=325) (w:=1097) s21521x0_1 s21521x1_2
private theorem p21521x0_1 : Sum (page 21521) 0 32 42791 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21521x1_2 : Sum (page 21521) 32 32 (-34507) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21521x0_2 : Sum (page 21521) 0 64 8284 := join (a:=0) (n:=32) (m:=32) (z:=42791) (w:=(-34507)) p21521x0_1 p21521x1_2
private theorem p21521x2_3 : Sum (page 21521) 64 32 (-44071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21521x3_4 : Sum (page 21521) 96 32 31215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21521x4_5 : Sum (page 21521) 128 32 4566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21521x3_5 : Sum (page 21521) 96 64 35781 := join (a:=96) (n:=32) (m:=32) (z:=31215) (w:=4566) p21521x3_4 p21521x4_5
private theorem p21521x2_5 : Sum (page 21521) 64 96 (-8290) := join (a:=64) (n:=32) (m:=64) (z:=(-44071)) (w:=35781) p21521x2_3 p21521x3_5
private theorem p21521x0_5 : Sum (page 21521) 0 160 (-6) := join (a:=0) (n:=64) (m:=96) (z:=8284) (w:=(-8290)) p21521x0_2 p21521x2_5
private theorem r21521 : Mixed 21521 21522 := rect_one (certify (K:=283) (blocks:=160) (s:=1422) (t:=(-6)) (by decide +kernel) s21521x0_2 p21521x0_5 (by decide +kernel))
private theorem g21521 : Mixed 21522 21523 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s21523x0_1 : Sum (candidate 21523) 1 192 298 := checked (by decide +kernel)
private theorem s21523x1_2 : Sum (candidate 21523) 193 91 1106 := checked (by decide +kernel)
private theorem s21523x0_2 : Sum (candidate 21523) 1 283 1404 := join (a:=1) (n:=192) (m:=91) (z:=298) (w:=1106) s21523x0_1 s21523x1_2
private theorem p21523x0_1 : Sum (page 21523) 0 32 42768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21523x1_2 : Sum (page 21523) 32 32 (-34499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21523x0_2 : Sum (page 21523) 0 64 8269 := join (a:=0) (n:=32) (m:=32) (z:=42768) (w:=(-34499)) p21523x0_1 p21523x1_2
private theorem p21523x2_3 : Sum (page 21523) 64 32 (-44032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21523x3_4 : Sum (page 21523) 96 32 31215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21523x4_5 : Sum (page 21523) 128 32 4560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21523x3_5 : Sum (page 21523) 96 64 35775 := join (a:=96) (n:=32) (m:=32) (z:=31215) (w:=4560) p21523x3_4 p21523x4_5
private theorem p21523x2_5 : Sum (page 21523) 64 96 (-8257) := join (a:=64) (n:=32) (m:=64) (z:=(-44032)) (w:=35775) p21523x2_3 p21523x3_5
private theorem p21523x0_5 : Sum (page 21523) 0 160 12 := join (a:=0) (n:=64) (m:=96) (z:=8269) (w:=(-8257)) p21523x0_2 p21523x2_5
private theorem r21523 : Mixed 21523 21524 := rect_one (certify (K:=283) (blocks:=160) (s:=1404) (t:=12) (by decide +kernel) s21523x0_2 p21523x0_5 (by decide +kernel))
private theorem g21523 : Mixed 21524 21529 := from_sparse (skip_interval (n:=5) (w:=0x8058080604) (by decide +kernel))
private theorem s21529x0_1 : Sum (candidate 21529) 1 192 212 := checked (by decide +kernel)
private theorem s21529x1_2 : Sum (candidate 21529) 193 91 1080 := checked (by decide +kernel)
private theorem s21529x0_2 : Sum (candidate 21529) 1 283 1292 := join (a:=1) (n:=192) (m:=91) (z:=212) (w:=1080) s21529x0_1 s21529x1_2
private theorem p21529x0_1 : Sum (page 21529) 0 32 42796 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21529x1_2 : Sum (page 21529) 32 32 (-34523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21529x0_2 : Sum (page 21529) 0 64 8273 := join (a:=0) (n:=32) (m:=32) (z:=42796) (w:=(-34523)) p21529x0_1 p21529x1_2
private theorem p21529x2_3 : Sum (page 21529) 64 32 (-43962) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21529x3_4 : Sum (page 21529) 96 32 31232 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21529x4_5 : Sum (page 21529) 128 32 4581 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21529x3_5 : Sum (page 21529) 96 64 35813 := join (a:=96) (n:=32) (m:=32) (z:=31232) (w:=4581) p21529x3_4 p21529x4_5
private theorem p21529x2_5 : Sum (page 21529) 64 96 (-8149) := join (a:=64) (n:=32) (m:=64) (z:=(-43962)) (w:=35813) p21529x2_3 p21529x3_5
private theorem p21529x0_5 : Sum (page 21529) 0 160 124 := join (a:=0) (n:=64) (m:=96) (z:=8273) (w:=(-8149)) p21529x0_2 p21529x2_5
private theorem r21529 : Mixed 21529 21530 := rect_one (certify (K:=283) (blocks:=160) (s:=1292) (t:=124) (by decide +kernel) s21529x0_2 p21529x0_5 (by decide +kernel))
private theorem g21529 : Mixed 21530 21557 := from_sparse (skip_interval (n:=27) (w:=0x101202038402e02018103a02028200602068100e02048800a021e8100602) (by decide +kernel))
private theorem s21557x0_1 : Sum (candidate 21557) 1 192 3 := checked (by decide +kernel)
private theorem s21557x1_2 : Sum (candidate 21557) 193 91 1220 := checked (by decide +kernel)
private theorem s21557x0_2 : Sum (candidate 21557) 1 283 1223 := join (a:=1) (n:=192) (m:=91) (z:=3) (w:=1220) s21557x0_1 s21557x1_2
private theorem p21557x0_1 : Sum (page 21557) 0 32 42747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21557x1_2 : Sum (page 21557) 32 32 (-34414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21557x0_2 : Sum (page 21557) 0 64 8333 := join (a:=0) (n:=32) (m:=32) (z:=42747) (w:=(-34414)) p21557x0_1 p21557x1_2
private theorem p21557x2_3 : Sum (page 21557) 64 32 (-44019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21557x3_4 : Sum (page 21557) 96 32 31167 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21557x4_5 : Sum (page 21557) 128 32 4712 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21557x3_5 : Sum (page 21557) 96 64 35879 := join (a:=96) (n:=32) (m:=32) (z:=31167) (w:=4712) p21557x3_4 p21557x4_5
private theorem p21557x2_5 : Sum (page 21557) 64 96 (-8140) := join (a:=64) (n:=32) (m:=64) (z:=(-44019)) (w:=35879) p21557x2_3 p21557x3_5
private theorem p21557x0_5 : Sum (page 21557) 0 160 193 := join (a:=0) (n:=64) (m:=96) (z:=8333) (w:=(-8140)) p21557x0_2 p21557x2_5
private theorem r21557 : Mixed 21557 21558 := rect_one (certify (K:=283) (blocks:=160) (s:=1223) (t:=193) (by decide +kernel) s21557x0_2 p21557x0_5 (by decide +kernel))
private theorem g21557 : Mixed 21558 21559 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s21559x0_1 : Sum (candidate 21559) 1 192 55 := checked (by decide +kernel)
private theorem s21559x1_2 : Sum (candidate 21559) 193 91 1210 := checked (by decide +kernel)
private theorem s21559x0_2 : Sum (candidate 21559) 1 283 1265 := join (a:=1) (n:=192) (m:=91) (z:=55) (w:=1210) s21559x0_1 s21559x1_2
private theorem p21559x0_1 : Sum (page 21559) 0 32 42736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21559x1_2 : Sum (page 21559) 32 32 (-34401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21559x0_2 : Sum (page 21559) 0 64 8335 := join (a:=0) (n:=32) (m:=32) (z:=42736) (w:=(-34401)) p21559x0_1 p21559x1_2
private theorem p21559x2_3 : Sum (page 21559) 64 32 (-44019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21559x3_4 : Sum (page 21559) 96 32 31121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21559x4_5 : Sum (page 21559) 128 32 4714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21559x3_5 : Sum (page 21559) 96 64 35835 := join (a:=96) (n:=32) (m:=32) (z:=31121) (w:=4714) p21559x3_4 p21559x4_5
private theorem p21559x2_5 : Sum (page 21559) 64 96 (-8184) := join (a:=64) (n:=32) (m:=64) (z:=(-44019)) (w:=35835) p21559x2_3 p21559x3_5
private theorem p21559x0_5 : Sum (page 21559) 0 160 151 := join (a:=0) (n:=64) (m:=96) (z:=8335) (w:=(-8184)) p21559x0_2 p21559x2_5
private theorem r21559 : Mixed 21559 21560 := rect_one (certify (K:=283) (blocks:=160) (s:=1265) (t:=151) (by decide +kernel) s21559x0_2 p21559x0_5 (by decide +kernel))
private theorem g21559 : Mixed 21560 21563 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s21563x0_1 : Sum (candidate 21563) 1 192 3 := checked (by decide +kernel)
private theorem s21563x1_2 : Sum (candidate 21563) 193 91 1186 := checked (by decide +kernel)
private theorem s21563x0_2 : Sum (candidate 21563) 1 283 1189 := join (a:=1) (n:=192) (m:=91) (z:=3) (w:=1186) s21563x0_1 s21563x1_2
private theorem p21563x0_1 : Sum (page 21563) 0 32 42708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21563x1_2 : Sum (page 21563) 32 32 (-34432) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21563x0_2 : Sum (page 21563) 0 64 8276 := join (a:=0) (n:=32) (m:=32) (z:=42708) (w:=(-34432)) p21563x0_1 p21563x1_2
private theorem p21563x2_3 : Sum (page 21563) 64 32 (-43939) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21563x3_4 : Sum (page 21563) 96 32 31183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21563x4_5 : Sum (page 21563) 128 32 4707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21563x3_5 : Sum (page 21563) 96 64 35890 := join (a:=96) (n:=32) (m:=32) (z:=31183) (w:=4707) p21563x3_4 p21563x4_5
private theorem p21563x2_5 : Sum (page 21563) 64 96 (-8049) := join (a:=64) (n:=32) (m:=64) (z:=(-43939)) (w:=35890) p21563x2_3 p21563x3_5
private theorem p21563x0_5 : Sum (page 21563) 0 160 227 := join (a:=0) (n:=64) (m:=96) (z:=8276) (w:=(-8049)) p21563x0_2 p21563x2_5
private theorem r21563 : Mixed 21563 21564 := rect_one (certify (K:=283) (blocks:=160) (s:=1189) (t:=227) (by decide +kernel) s21563x0_2 p21563x0_5 (by decide +kernel))
private theorem g21563 : Mixed 21564 21569 := from_sparse (skip_interval (n:=5) (w:=0x40018080a04) (by decide +kernel))
private theorem s21569x0_1 : Sum (candidate 21569) 1 192 84 := checked (by decide +kernel)
private theorem s21569x1_2 : Sum (candidate 21569) 193 90 1163 := checked (by decide +kernel)
private theorem s21569x0_2 : Sum (candidate 21569) 1 282 1247 := join (a:=1) (n:=192) (m:=90) (z:=84) (w:=1163) s21569x0_1 s21569x1_2
private theorem p21569x0_1 : Sum (page 21569) 0 32 42677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21569x1_2 : Sum (page 21569) 32 32 (-34470) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21569x0_2 : Sum (page 21569) 0 64 8207 := join (a:=0) (n:=32) (m:=32) (z:=42677) (w:=(-34470)) p21569x0_1 p21569x1_2
private theorem p21569x2_3 : Sum (page 21569) 64 32 (-43894) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21569x3_4 : Sum (page 21569) 96 32 31205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21569x4_5 : Sum (page 21569) 128 32 4646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21569x3_5 : Sum (page 21569) 96 64 35851 := join (a:=96) (n:=32) (m:=32) (z:=31205) (w:=4646) p21569x3_4 p21569x4_5
private theorem p21569x2_5 : Sum (page 21569) 64 96 (-8043) := join (a:=64) (n:=32) (m:=64) (z:=(-43894)) (w:=35851) p21569x2_3 p21569x3_5
private theorem p21569x0_5 : Sum (page 21569) 0 160 164 := join (a:=0) (n:=64) (m:=96) (z:=8207) (w:=(-8043)) p21569x0_2 p21569x2_5
private theorem r21569 : Mixed 21569 21570 := rect_one (certify (K:=282) (blocks:=160) (s:=1247) (t:=164) (by decide +kernel) s21569x0_2 p21569x0_5 (by decide +kernel))
private theorem g21569 : Mixed 21570 21577 := from_sparse (skip_interval (n:=7) (w:=0x2032020d8101602) (by decide +kernel))
private theorem s21577x0_1 : Sum (candidate 21577) 1 192 88 := checked (by decide +kernel)
private theorem s21577x1_2 : Sum (candidate 21577) 193 90 1124 := checked (by decide +kernel)
private theorem s21577x0_2 : Sum (candidate 21577) 1 282 1212 := join (a:=1) (n:=192) (m:=90) (z:=88) (w:=1124) s21577x0_1 s21577x1_2
private theorem p21577x0_1 : Sum (page 21577) 0 32 42609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21577x1_2 : Sum (page 21577) 32 32 (-34346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21577x0_2 : Sum (page 21577) 0 64 8263 := join (a:=0) (n:=32) (m:=32) (z:=42609) (w:=(-34346)) p21577x0_1 p21577x1_2
private theorem p21577x2_3 : Sum (page 21577) 64 32 (-43850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21577x3_4 : Sum (page 21577) 96 32 31147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21577x4_5 : Sum (page 21577) 128 32 4639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21577x3_5 : Sum (page 21577) 96 64 35786 := join (a:=96) (n:=32) (m:=32) (z:=31147) (w:=4639) p21577x3_4 p21577x4_5
private theorem p21577x2_5 : Sum (page 21577) 64 96 (-8064) := join (a:=64) (n:=32) (m:=64) (z:=(-43850)) (w:=35786) p21577x2_3 p21577x3_5
private theorem p21577x0_5 : Sum (page 21577) 0 160 199 := join (a:=0) (n:=64) (m:=96) (z:=8263) (w:=(-8064)) p21577x0_2 p21577x2_5
private theorem r21577 : Mixed 21577 21578 := rect_one (certify (K:=282) (blocks:=160) (s:=1212) (t:=199) (by decide +kernel) s21577x0_2 p21577x0_5 (by decide +kernel))
private theorem g21577 : Mixed 21578 21587 := from_sparse (skip_interval (n:=9) (w:=0x201840e202038100602) (by decide +kernel))
private theorem s21587x0_1 : Sum (candidate 21587) 1 192 192 := checked (by decide +kernel)
private theorem s21587x1_2 : Sum (candidate 21587) 193 90 1154 := checked (by decide +kernel)
private theorem s21587x0_2 : Sum (candidate 21587) 1 282 1346 := join (a:=1) (n:=192) (m:=90) (z:=192) (w:=1154) s21587x0_1 s21587x1_2
private theorem p21587x0_1 : Sum (page 21587) 0 32 42680 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21587x1_2 : Sum (page 21587) 32 32 (-34408) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21587x0_2 : Sum (page 21587) 0 64 8272 := join (a:=0) (n:=32) (m:=32) (z:=42680) (w:=(-34408)) p21587x0_1 p21587x1_2
private theorem p21587x2_3 : Sum (page 21587) 64 32 (-43867) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21587x3_4 : Sum (page 21587) 96 32 31100 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21587x4_5 : Sum (page 21587) 128 32 4560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21587x3_5 : Sum (page 21587) 96 64 35660 := join (a:=96) (n:=32) (m:=32) (z:=31100) (w:=4560) p21587x3_4 p21587x4_5
private theorem p21587x2_5 : Sum (page 21587) 64 96 (-8207) := join (a:=64) (n:=32) (m:=64) (z:=(-43867)) (w:=35660) p21587x2_3 p21587x3_5
private theorem p21587x0_5 : Sum (page 21587) 0 160 65 := join (a:=0) (n:=64) (m:=96) (z:=8272) (w:=(-8207)) p21587x0_2 p21587x2_5
private theorem r21587 : Mixed 21587 21588 := rect_one (certify (K:=282) (blocks:=160) (s:=1346) (t:=65) (by decide +kernel) s21587x0_2 p21587x0_5 (by decide +kernel))
private theorem g21587 : Mixed 21588 21589 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s21589x0_1 : Sum (candidate 21589) 1 192 260 := checked (by decide +kernel)
private theorem s21589x1_2 : Sum (candidate 21589) 193 90 1126 := checked (by decide +kernel)
private theorem s21589x0_2 : Sum (candidate 21589) 1 282 1386 := join (a:=1) (n:=192) (m:=90) (z:=260) (w:=1126) s21589x0_1 s21589x1_2
private theorem p21589x0_1 : Sum (page 21589) 0 32 42603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21589x1_2 : Sum (page 21589) 32 32 (-34344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21589x0_2 : Sum (page 21589) 0 64 8259 := join (a:=0) (n:=32) (m:=32) (z:=42603) (w:=(-34344)) p21589x0_1 p21589x1_2
private theorem p21589x2_3 : Sum (page 21589) 64 32 (-43874) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21589x3_4 : Sum (page 21589) 96 32 31097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21589x4_5 : Sum (page 21589) 128 32 4543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21589x3_5 : Sum (page 21589) 96 64 35640 := join (a:=96) (n:=32) (m:=32) (z:=31097) (w:=4543) p21589x3_4 p21589x4_5
private theorem p21589x2_5 : Sum (page 21589) 64 96 (-8234) := join (a:=64) (n:=32) (m:=64) (z:=(-43874)) (w:=35640) p21589x2_3 p21589x3_5
private theorem p21589x0_5 : Sum (page 21589) 0 160 25 := join (a:=0) (n:=64) (m:=96) (z:=8259) (w:=(-8234)) p21589x0_2 p21589x2_5
private theorem r21589 : Mixed 21589 21590 := rect_one (certify (K:=282) (blocks:=160) (s:=1386) (t:=25) (by decide +kernel) s21589x0_2 p21589x0_5 (by decide +kernel))
private theorem g21589 : Mixed 21590 21599 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02058201202) (by decide +kernel))
private theorem s21599x0_1 : Sum (candidate 21599) 1 192 432 := checked (by decide +kernel)
private theorem s21599x1_2 : Sum (candidate 21599) 193 90 1044 := checked (by decide +kernel)
private theorem s21599x0_2 : Sum (candidate 21599) 1 282 1476 := join (a:=1) (n:=192) (m:=90) (z:=432) (w:=1044) s21599x0_1 s21599x1_2
private theorem p21599x0_1 : Sum (page 21599) 0 32 42665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21599x1_2 : Sum (page 21599) 32 32 (-34458) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21599x0_2 : Sum (page 21599) 0 64 8207 := join (a:=0) (n:=32) (m:=32) (z:=42665) (w:=(-34458)) p21599x0_1 p21599x1_2
private theorem p21599x2_3 : Sum (page 21599) 64 32 (-43951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21599x3_4 : Sum (page 21599) 96 32 31128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21599x4_5 : Sum (page 21599) 128 32 4551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21599x3_5 : Sum (page 21599) 96 64 35679 := join (a:=96) (n:=32) (m:=32) (z:=31128) (w:=4551) p21599x3_4 p21599x4_5
private theorem p21599x2_5 : Sum (page 21599) 64 96 (-8272) := join (a:=64) (n:=32) (m:=64) (z:=(-43951)) (w:=35679) p21599x2_3 p21599x3_5
private theorem p21599x0_5 : Sum (page 21599) 0 160 (-65) := join (a:=0) (n:=64) (m:=96) (z:=8207) (w:=(-8272)) p21599x0_2 p21599x2_5
private theorem r21599 : Mixed 21599 21600 := rect_one (certify (K:=282) (blocks:=160) (s:=1476) (t:=(-65)) (by decide +kernel) s21599x0_2 p21599x0_5 (by decide +kernel))
private theorem g21599 : Mixed 21600 21601 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s21601x0_1 : Sum (candidate 21601) 1 192 431 := checked (by decide +kernel)
private theorem s21601x1_2 : Sum (candidate 21601) 193 90 1030 := checked (by decide +kernel)
private theorem s21601x0_2 : Sum (candidate 21601) 1 282 1461 := join (a:=1) (n:=192) (m:=90) (z:=431) (w:=1030) s21601x0_1 s21601x1_2
private theorem p21601x0_1 : Sum (page 21601) 0 32 42649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21601x1_2 : Sum (page 21601) 32 32 (-34457) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21601x0_2 : Sum (page 21601) 0 64 8192 := join (a:=0) (n:=32) (m:=32) (z:=42649) (w:=(-34457)) p21601x0_1 p21601x1_2
private theorem p21601x2_3 : Sum (page 21601) 64 32 (-43931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21601x3_4 : Sum (page 21601) 96 32 31132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21601x4_5 : Sum (page 21601) 128 32 4557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21601x3_5 : Sum (page 21601) 96 64 35689 := join (a:=96) (n:=32) (m:=32) (z:=31132) (w:=4557) p21601x3_4 p21601x4_5
private theorem p21601x2_5 : Sum (page 21601) 64 96 (-8242) := join (a:=64) (n:=32) (m:=64) (z:=(-43931)) (w:=35689) p21601x2_3 p21601x3_5
private theorem p21601x0_5 : Sum (page 21601) 0 160 (-50) := join (a:=0) (n:=64) (m:=96) (z:=8192) (w:=(-8242)) p21601x0_2 p21601x2_5
private theorem r21601 : Mixed 21601 21602 := rect_one (certify (K:=282) (blocks:=160) (s:=1461) (t:=(-50)) (by decide +kernel) s21601x0_2 p21601x0_5 (by decide +kernel))
private theorem g21601 : Mixed 21602 21611 := from_sparse (skip_interval (n:=9) (w:=0x2048202202028100602) (by decide +kernel))
private theorem s21611x0_1 : Sum (candidate 21611) 1 192 131 := checked (by decide +kernel)
private theorem s21611x1_2 : Sum (candidate 21611) 193 90 980 := checked (by decide +kernel)
private theorem s21611x0_2 : Sum (candidate 21611) 1 282 1111 := join (a:=1) (n:=192) (m:=90) (z:=131) (w:=980) s21611x0_1 s21611x1_2
private theorem p21611x0_1 : Sum (page 21611) 0 32 42682 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21611x1_2 : Sum (page 21611) 32 32 (-34257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21611x0_2 : Sum (page 21611) 0 64 8425 := join (a:=0) (n:=32) (m:=32) (z:=42682) (w:=(-34257)) p21611x0_1 p21611x1_2
private theorem p21611x2_3 : Sum (page 21611) 64 32 (-43810) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21611x3_4 : Sum (page 21611) 96 32 31106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21611x4_5 : Sum (page 21611) 128 32 4579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21611x3_5 : Sum (page 21611) 96 64 35685 := join (a:=96) (n:=32) (m:=32) (z:=31106) (w:=4579) p21611x3_4 p21611x4_5
private theorem p21611x2_5 : Sum (page 21611) 64 96 (-8125) := join (a:=64) (n:=32) (m:=64) (z:=(-43810)) (w:=35685) p21611x2_3 p21611x3_5
private theorem p21611x0_5 : Sum (page 21611) 0 160 300 := join (a:=0) (n:=64) (m:=96) (z:=8425) (w:=(-8125)) p21611x0_2 p21611x2_5
private theorem r21611 : Mixed 21611 21612 := rect_one (certify (K:=282) (blocks:=160) (s:=1111) (t:=300) (by decide +kernel) s21611x0_2 p21611x0_5 (by decide +kernel))
private theorem g21611 : Mixed 21612 21613 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s21613x0_1 : Sum (candidate 21613) 1 192 155 := checked (by decide +kernel)
private theorem s21613x1_2 : Sum (candidate 21613) 193 90 1015 := checked (by decide +kernel)
private theorem s21613x0_2 : Sum (candidate 21613) 1 282 1170 := join (a:=1) (n:=192) (m:=90) (z:=155) (w:=1015) s21613x0_1 s21613x1_2
private theorem p21613x0_1 : Sum (page 21613) 0 32 42630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21613x1_2 : Sum (page 21613) 32 32 (-34245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21613x0_2 : Sum (page 21613) 0 64 8385 := join (a:=0) (n:=32) (m:=32) (z:=42630) (w:=(-34245)) p21613x0_1 p21613x1_2
private theorem p21613x2_3 : Sum (page 21613) 64 32 (-43826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21613x3_4 : Sum (page 21613) 96 32 31086 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21613x4_5 : Sum (page 21613) 128 32 4596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21613x3_5 : Sum (page 21613) 96 64 35682 := join (a:=96) (n:=32) (m:=32) (z:=31086) (w:=4596) p21613x3_4 p21613x4_5
private theorem p21613x2_5 : Sum (page 21613) 64 96 (-8144) := join (a:=64) (n:=32) (m:=64) (z:=(-43826)) (w:=35682) p21613x2_3 p21613x3_5
private theorem p21613x0_5 : Sum (page 21613) 0 160 241 := join (a:=0) (n:=64) (m:=96) (z:=8385) (w:=(-8144)) p21613x0_2 p21613x2_5
private theorem r21613 : Mixed 21613 21614 := rect_one (certify (K:=282) (blocks:=160) (s:=1170) (t:=241) (by decide +kernel) s21613x0_2 p21613x0_5 (by decide +kernel))
private theorem g21613 : Mixed 21614 21617 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s21617x0_1 : Sum (candidate 21617) 1 192 73 := checked (by decide +kernel)
private theorem s21617x1_2 : Sum (candidate 21617) 193 90 1078 := checked (by decide +kernel)
private theorem s21617x0_2 : Sum (candidate 21617) 1 282 1151 := join (a:=1) (n:=192) (m:=90) (z:=73) (w:=1078) s21617x0_1 s21617x1_2
private theorem p21617x0_1 : Sum (page 21617) 0 32 42572 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21617x1_2 : Sum (page 21617) 32 32 (-34315) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21617x0_2 : Sum (page 21617) 0 64 8257 := join (a:=0) (n:=32) (m:=32) (z:=42572) (w:=(-34315)) p21617x0_1 p21617x1_2
private theorem p21617x2_3 : Sum (page 21617) 64 32 (-43793) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21617x3_4 : Sum (page 21617) 96 32 31102 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21617x4_5 : Sum (page 21617) 128 32 4694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21617x3_5 : Sum (page 21617) 96 64 35796 := join (a:=96) (n:=32) (m:=32) (z:=31102) (w:=4694) p21617x3_4 p21617x4_5
private theorem p21617x2_5 : Sum (page 21617) 64 96 (-7997) := join (a:=64) (n:=32) (m:=64) (z:=(-43793)) (w:=35796) p21617x2_3 p21617x3_5
private theorem p21617x0_5 : Sum (page 21617) 0 160 260 := join (a:=0) (n:=64) (m:=96) (z:=8257) (w:=(-7997)) p21617x0_2 p21617x2_5
private theorem r21617 : Mixed 21617 21618 := rect_one (certify (K:=282) (blocks:=160) (s:=1151) (t:=260) (by decide +kernel) s21617x0_2 p21617x0_5 (by decide +kernel))
private theorem g21617 : Mixed 21618 21647 := from_sparse (skip_interval (n:=29) (w:=0x2048102e02088200602038100a0201a00c20215810b2023e8200e02018101a02) (by decide +kernel))
private theorem s21647x0_1 : Sum (candidate 21647) 1 192 148 := checked (by decide +kernel)
private theorem s21647x1_2 : Sum (candidate 21647) 193 89 1213 := checked (by decide +kernel)
private theorem s21647x0_2 : Sum (candidate 21647) 1 281 1361 := join (a:=1) (n:=192) (m:=89) (z:=148) (w:=1213) s21647x0_1 s21647x1_2
private theorem p21647x0_1 : Sum (page 21647) 0 32 42531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21647x1_2 : Sum (page 21647) 32 32 (-34323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21647x0_2 : Sum (page 21647) 0 64 8208 := join (a:=0) (n:=32) (m:=32) (z:=42531) (w:=(-34323)) p21647x0_1 p21647x1_2
private theorem p21647x2_3 : Sum (page 21647) 64 32 (-43821) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21647x3_4 : Sum (page 21647) 96 32 31045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21647x4_5 : Sum (page 21647) 128 32 4613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21647x3_5 : Sum (page 21647) 96 64 35658 := join (a:=96) (n:=32) (m:=32) (z:=31045) (w:=4613) p21647x3_4 p21647x4_5
private theorem p21647x2_5 : Sum (page 21647) 64 96 (-8163) := join (a:=64) (n:=32) (m:=64) (z:=(-43821)) (w:=35658) p21647x2_3 p21647x3_5
private theorem p21647x0_5 : Sum (page 21647) 0 160 45 := join (a:=0) (n:=64) (m:=96) (z:=8208) (w:=(-8163)) p21647x0_2 p21647x2_5
private theorem r21647 : Mixed 21647 21648 := rect_one (certify (K:=281) (blocks:=160) (s:=1361) (t:=45) (by decide +kernel) s21647x0_2 p21647x0_5 (by decide +kernel))
private theorem g21647 : Mixed 21648 21649 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem h0_1 : Mixed 21191 21192 := r21191
private theorem h1_2 : Mixed 21192 21193 := g21191
private theorem h2_3 : Mixed 21193 21194 := r21193
private theorem h1_3 : Mixed 21192 21194 := mixed_join (b:=21193) h1_2 h2_3
private theorem h0_3 : Mixed 21191 21194 := mixed_join (b:=21192) h0_1 h1_3
private theorem h3_4 : Mixed 21194 21211 := g21193
private theorem h4_5 : Mixed 21211 21212 := r21211
private theorem h5_6 : Mixed 21212 21221 := g21211
private theorem h4_6 : Mixed 21211 21221 := mixed_join (b:=21212) h4_5 h5_6
private theorem h3_6 : Mixed 21194 21221 := mixed_join (b:=21211) h3_4 h4_6
private theorem h0_6 : Mixed 21191 21221 := mixed_join (b:=21194) h0_3 h3_6
private theorem h6_7 : Mixed 21221 21222 := r21221
private theorem h7_8 : Mixed 21222 21227 := g21221
private theorem h8_9 : Mixed 21227 21228 := r21227
private theorem h7_9 : Mixed 21222 21228 := mixed_join (b:=21227) h7_8 h8_9
private theorem h6_9 : Mixed 21221 21228 := mixed_join (b:=21222) h6_7 h7_9
private theorem h9_10 : Mixed 21228 21247 := g21227
private theorem h10_11 : Mixed 21247 21248 := r21247
private theorem h11_12 : Mixed 21248 21269 := g21247
private theorem h10_12 : Mixed 21247 21269 := mixed_join (b:=21248) h10_11 h11_12
private theorem h9_12 : Mixed 21228 21269 := mixed_join (b:=21247) h9_10 h10_12
private theorem h6_12 : Mixed 21221 21269 := mixed_join (b:=21228) h6_9 h9_12
private theorem h0_12 : Mixed 21191 21269 := mixed_join (b:=21221) h0_6 h6_12
private theorem h12_13 : Mixed 21269 21270 := r21269
private theorem h13_14 : Mixed 21270 21277 := g21269
private theorem h14_15 : Mixed 21277 21278 := r21277
private theorem h13_15 : Mixed 21270 21278 := mixed_join (b:=21277) h13_14 h14_15
private theorem h12_15 : Mixed 21269 21278 := mixed_join (b:=21270) h12_13 h13_15
private theorem h15_16 : Mixed 21278 21283 := g21277
private theorem h16_17 : Mixed 21283 21284 := r21283
private theorem h17_18 : Mixed 21284 21313 := g21283
private theorem h16_18 : Mixed 21283 21313 := mixed_join (b:=21284) h16_17 h17_18
private theorem h15_18 : Mixed 21278 21313 := mixed_join (b:=21283) h15_16 h16_18
private theorem h12_18 : Mixed 21269 21313 := mixed_join (b:=21278) h12_15 h15_18
private theorem h18_19 : Mixed 21313 21314 := r21313
private theorem h19_20 : Mixed 21314 21317 := g21313
private theorem h20_21 : Mixed 21317 21318 := r21317
private theorem h19_21 : Mixed 21314 21318 := mixed_join (b:=21317) h19_20 h20_21
private theorem h18_21 : Mixed 21313 21318 := mixed_join (b:=21314) h18_19 h19_21
private theorem h21_22 : Mixed 21318 21319 := g21317
private theorem h22_23 : Mixed 21319 21320 := r21319
private theorem h23_24 : Mixed 21320 21323 := g21319
private theorem h22_24 : Mixed 21319 21323 := mixed_join (b:=21320) h22_23 h23_24
private theorem h21_24 : Mixed 21318 21323 := mixed_join (b:=21319) h21_22 h22_24
private theorem h18_24 : Mixed 21313 21323 := mixed_join (b:=21318) h18_21 h21_24
private theorem h12_24 : Mixed 21269 21323 := mixed_join (b:=21313) h12_18 h18_24
private theorem h0_24 : Mixed 21191 21323 := mixed_join (b:=21269) h0_12 h12_24
private theorem h24_25 : Mixed 21323 21324 := r21323
private theorem h25_26 : Mixed 21324 21341 := g21323
private theorem h26_27 : Mixed 21341 21342 := r21341
private theorem h25_27 : Mixed 21324 21342 := mixed_join (b:=21341) h25_26 h26_27
private theorem h24_27 : Mixed 21323 21342 := mixed_join (b:=21324) h24_25 h25_27
private theorem h27_28 : Mixed 21342 21347 := g21341
private theorem h28_29 : Mixed 21347 21348 := r21347
private theorem h29_30 : Mixed 21348 21377 := g21347
private theorem h28_30 : Mixed 21347 21377 := mixed_join (b:=21348) h28_29 h29_30
private theorem h27_30 : Mixed 21342 21377 := mixed_join (b:=21347) h27_28 h28_30
private theorem h24_30 : Mixed 21323 21377 := mixed_join (b:=21342) h24_27 h27_30
private theorem h30_31 : Mixed 21377 21378 := r21377
private theorem h31_32 : Mixed 21378 21379 := g21377
private theorem h32_33 : Mixed 21379 21380 := r21379
private theorem h31_33 : Mixed 21378 21380 := mixed_join (b:=21379) h31_32 h32_33
private theorem h30_33 : Mixed 21377 21380 := mixed_join (b:=21378) h30_31 h31_33
private theorem h33_34 : Mixed 21380 21383 := g21379
private theorem h34_35 : Mixed 21383 21384 := r21383
private theorem h35_36 : Mixed 21384 21391 := g21383
private theorem h34_36 : Mixed 21383 21391 := mixed_join (b:=21384) h34_35 h35_36
private theorem h33_36 : Mixed 21380 21391 := mixed_join (b:=21383) h33_34 h34_36
private theorem h30_36 : Mixed 21377 21391 := mixed_join (b:=21380) h30_33 h33_36
private theorem h24_36 : Mixed 21323 21391 := mixed_join (b:=21377) h24_30 h30_36
private theorem h36_37 : Mixed 21391 21392 := r21391
private theorem h37_38 : Mixed 21392 21397 := g21391
private theorem h38_39 : Mixed 21397 21398 := r21397
private theorem h37_39 : Mixed 21392 21398 := mixed_join (b:=21397) h37_38 h38_39
private theorem h36_39 : Mixed 21391 21398 := mixed_join (b:=21392) h36_37 h37_39
private theorem h39_40 : Mixed 21398 21401 := g21397
private theorem h40_41 : Mixed 21401 21402 := r21401
private theorem h41_42 : Mixed 21402 21407 := g21401
private theorem h40_42 : Mixed 21401 21407 := mixed_join (b:=21402) h40_41 h41_42
private theorem h39_42 : Mixed 21398 21407 := mixed_join (b:=21401) h39_40 h40_42
private theorem h36_42 : Mixed 21391 21407 := mixed_join (b:=21398) h36_39 h39_42
private theorem h42_43 : Mixed 21407 21408 := r21407
private theorem h43_44 : Mixed 21408 21419 := g21407
private theorem h44_45 : Mixed 21419 21420 := r21419
private theorem h43_45 : Mixed 21408 21420 := mixed_join (b:=21419) h43_44 h44_45
private theorem h42_45 : Mixed 21407 21420 := mixed_join (b:=21408) h42_43 h43_45
private theorem h45_46 : Mixed 21420 21433 := g21419
private theorem h46_47 : Mixed 21433 21434 := r21433
private theorem h47_48 : Mixed 21434 21467 := g21433
private theorem h46_48 : Mixed 21433 21467 := mixed_join (b:=21434) h46_47 h47_48
private theorem h45_48 : Mixed 21420 21467 := mixed_join (b:=21433) h45_46 h46_48
private theorem h42_48 : Mixed 21407 21467 := mixed_join (b:=21420) h42_45 h45_48
private theorem h36_48 : Mixed 21391 21467 := mixed_join (b:=21407) h36_42 h42_48
private theorem h24_48 : Mixed 21323 21467 := mixed_join (b:=21391) h24_36 h36_48
private theorem h0_48 : Mixed 21191 21467 := mixed_join (b:=21323) h0_24 h24_48
private theorem h48_49 : Mixed 21467 21468 := r21467
private theorem h49_50 : Mixed 21468 21481 := g21467
private theorem h50_51 : Mixed 21481 21482 := r21481
private theorem h49_51 : Mixed 21468 21482 := mixed_join (b:=21481) h49_50 h50_51
private theorem h48_51 : Mixed 21467 21482 := mixed_join (b:=21468) h48_49 h49_51
private theorem h51_52 : Mixed 21482 21487 := g21481
private theorem h52_53 : Mixed 21487 21488 := r21487
private theorem h53_54 : Mixed 21488 21491 := g21487
private theorem h52_54 : Mixed 21487 21491 := mixed_join (b:=21488) h52_53 h53_54
private theorem h51_54 : Mixed 21482 21491 := mixed_join (b:=21487) h51_52 h52_54
private theorem h48_54 : Mixed 21467 21491 := mixed_join (b:=21482) h48_51 h51_54
private theorem h54_55 : Mixed 21491 21492 := r21491
private theorem h55_56 : Mixed 21492 21493 := g21491
private theorem h56_57 : Mixed 21493 21494 := r21493
private theorem h55_57 : Mixed 21492 21494 := mixed_join (b:=21493) h55_56 h56_57
private theorem h54_57 : Mixed 21491 21494 := mixed_join (b:=21492) h54_55 h55_57
private theorem h57_58 : Mixed 21494 21499 := g21493
private theorem h58_59 : Mixed 21499 21500 := r21499
private theorem h59_60 : Mixed 21500 21503 := g21499
private theorem h58_60 : Mixed 21499 21503 := mixed_join (b:=21500) h58_59 h59_60
private theorem h57_60 : Mixed 21494 21503 := mixed_join (b:=21499) h57_58 h58_60
private theorem h54_60 : Mixed 21491 21503 := mixed_join (b:=21494) h54_57 h57_60
private theorem h48_60 : Mixed 21467 21503 := mixed_join (b:=21491) h48_54 h54_60
private theorem h60_61 : Mixed 21503 21504 := r21503
private theorem h61_62 : Mixed 21504 21517 := g21503
private theorem h62_63 : Mixed 21517 21518 := r21517
private theorem h61_63 : Mixed 21504 21518 := mixed_join (b:=21517) h61_62 h62_63
private theorem h60_63 : Mixed 21503 21518 := mixed_join (b:=21504) h60_61 h61_63
private theorem h63_64 : Mixed 21518 21521 := g21517
private theorem h64_65 : Mixed 21521 21522 := r21521
private theorem h65_66 : Mixed 21522 21523 := g21521
private theorem h64_66 : Mixed 21521 21523 := mixed_join (b:=21522) h64_65 h65_66
private theorem h63_66 : Mixed 21518 21523 := mixed_join (b:=21521) h63_64 h64_66
private theorem h60_66 : Mixed 21503 21523 := mixed_join (b:=21518) h60_63 h63_66
private theorem h66_67 : Mixed 21523 21524 := r21523
private theorem h67_68 : Mixed 21524 21529 := g21523
private theorem h68_69 : Mixed 21529 21530 := r21529
private theorem h67_69 : Mixed 21524 21530 := mixed_join (b:=21529) h67_68 h68_69
private theorem h66_69 : Mixed 21523 21530 := mixed_join (b:=21524) h66_67 h67_69
private theorem h69_70 : Mixed 21530 21557 := g21529
private theorem h70_71 : Mixed 21557 21558 := r21557
private theorem h71_72 : Mixed 21558 21559 := g21557
private theorem h70_72 : Mixed 21557 21559 := mixed_join (b:=21558) h70_71 h71_72
private theorem h69_72 : Mixed 21530 21559 := mixed_join (b:=21557) h69_70 h70_72
private theorem h66_72 : Mixed 21523 21559 := mixed_join (b:=21530) h66_69 h69_72
private theorem h60_72 : Mixed 21503 21559 := mixed_join (b:=21523) h60_66 h66_72
private theorem h48_72 : Mixed 21467 21559 := mixed_join (b:=21503) h48_60 h60_72
private theorem h72_73 : Mixed 21559 21560 := r21559
private theorem h73_74 : Mixed 21560 21563 := g21559
private theorem h74_75 : Mixed 21563 21564 := r21563
private theorem h73_75 : Mixed 21560 21564 := mixed_join (b:=21563) h73_74 h74_75
private theorem h72_75 : Mixed 21559 21564 := mixed_join (b:=21560) h72_73 h73_75
private theorem h75_76 : Mixed 21564 21569 := g21563
private theorem h76_77 : Mixed 21569 21570 := r21569
private theorem h77_78 : Mixed 21570 21577 := g21569
private theorem h76_78 : Mixed 21569 21577 := mixed_join (b:=21570) h76_77 h77_78
private theorem h75_78 : Mixed 21564 21577 := mixed_join (b:=21569) h75_76 h76_78
private theorem h72_78 : Mixed 21559 21577 := mixed_join (b:=21564) h72_75 h75_78
private theorem h78_79 : Mixed 21577 21578 := r21577
private theorem h79_80 : Mixed 21578 21587 := g21577
private theorem h80_81 : Mixed 21587 21588 := r21587
private theorem h79_81 : Mixed 21578 21588 := mixed_join (b:=21587) h79_80 h80_81
private theorem h78_81 : Mixed 21577 21588 := mixed_join (b:=21578) h78_79 h79_81
private theorem h81_82 : Mixed 21588 21589 := g21587
private theorem h82_83 : Mixed 21589 21590 := r21589
private theorem h83_84 : Mixed 21590 21599 := g21589
private theorem h82_84 : Mixed 21589 21599 := mixed_join (b:=21590) h82_83 h83_84
private theorem h81_84 : Mixed 21588 21599 := mixed_join (b:=21589) h81_82 h82_84
private theorem h78_84 : Mixed 21577 21599 := mixed_join (b:=21588) h78_81 h81_84
private theorem h72_84 : Mixed 21559 21599 := mixed_join (b:=21577) h72_78 h78_84
private theorem h84_85 : Mixed 21599 21600 := r21599
private theorem h85_86 : Mixed 21600 21601 := g21599
private theorem h86_87 : Mixed 21601 21602 := r21601
private theorem h85_87 : Mixed 21600 21602 := mixed_join (b:=21601) h85_86 h86_87
private theorem h84_87 : Mixed 21599 21602 := mixed_join (b:=21600) h84_85 h85_87
private theorem h87_88 : Mixed 21602 21611 := g21601
private theorem h88_89 : Mixed 21611 21612 := r21611
private theorem h89_90 : Mixed 21612 21613 := g21611
private theorem h88_90 : Mixed 21611 21613 := mixed_join (b:=21612) h88_89 h89_90
private theorem h87_90 : Mixed 21602 21613 := mixed_join (b:=21611) h87_88 h88_90
private theorem h84_90 : Mixed 21599 21613 := mixed_join (b:=21602) h84_87 h87_90
private theorem h90_91 : Mixed 21613 21614 := r21613
private theorem h91_92 : Mixed 21614 21617 := g21613
private theorem h92_93 : Mixed 21617 21618 := r21617
private theorem h91_93 : Mixed 21614 21618 := mixed_join (b:=21617) h91_92 h92_93
private theorem h90_93 : Mixed 21613 21618 := mixed_join (b:=21614) h90_91 h91_93
private theorem h93_94 : Mixed 21618 21647 := g21617
private theorem h94_95 : Mixed 21647 21648 := r21647
private theorem h95_96 : Mixed 21648 21649 := g21647
private theorem h94_96 : Mixed 21647 21649 := mixed_join (b:=21648) h94_95 h95_96
private theorem h93_96 : Mixed 21618 21649 := mixed_join (b:=21647) h93_94 h94_96
private theorem h90_96 : Mixed 21613 21649 := mixed_join (b:=21618) h90_93 h93_96
private theorem h84_96 : Mixed 21599 21649 := mixed_join (b:=21613) h84_90 h90_96
private theorem h72_96 : Mixed 21559 21649 := mixed_join (b:=21599) h72_84 h84_96
private theorem h48_96 : Mixed 21467 21649 := mixed_join (b:=21559) h48_72 h72_96
private theorem h0_96 : Mixed 21191 21649 := mixed_join (b:=21467) h0_48 h48_96
public theorem rows : Mixed 21191 21649 := h0_96
end ButheNumeric.Rect.RectGroup051
