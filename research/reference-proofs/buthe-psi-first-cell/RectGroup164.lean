module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup164
private theorem s79309x0_1 : Sum (candidate 79309) 1 146 (-511) := checked (by decide +kernel)
private theorem p79309x0_1 : Sum (page 79309) 0 32 11627 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79309x1_2 : Sum (page 79309) 32 32 (-9403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79309x2_3 : Sum (page 79309) 64 20 7194 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79309x1_3 : Sum (page 79309) 32 52 (-2209) := join (a:=32) (n:=32) (m:=20) (z:=(-9403)) (w:=7194) p79309x1_2 p79309x2_3
private theorem p79309x0_3 : Sum (page 79309) 0 84 9418 := join (a:=0) (n:=32) (m:=52) (z:=11627) (w:=(-2209)) p79309x0_1 p79309x1_3
private theorem r79309 : Mixed 79309 79310 := rect_one (certify (K:=146) (blocks:=84) (s:=(-511)) (t:=9418) (by decide +kernel) s79309x0_1 p79309x0_3 (by decide +kernel))
private theorem g79309 : Mixed 79310 79319 := from_sparse (skip_interval (n:=9) (w:=0x2048100a02068400602) (by decide +kernel))
private theorem s79319x0_1 : Sum (candidate 79319) 1 146 (-513) := checked (by decide +kernel)
private theorem p79319x0_1 : Sum (page 79319) 0 32 11641 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79319x1_2 : Sum (page 79319) 32 32 (-9403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79319x2_3 : Sum (page 79319) 64 20 7182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79319x1_3 : Sum (page 79319) 32 52 (-2221) := join (a:=32) (n:=32) (m:=20) (z:=(-9403)) (w:=7182) p79319x1_2 p79319x2_3
private theorem p79319x0_3 : Sum (page 79319) 0 84 9420 := join (a:=0) (n:=32) (m:=52) (z:=11641) (w:=(-2221)) p79319x0_1 p79319x1_3
private theorem r79319 : Mixed 79319 79320 := rect_one (certify (K:=146) (blocks:=84) (s:=(-513)) (t:=9420) (by decide +kernel) s79319x0_1 p79319x0_3 (by decide +kernel))
private theorem g79319 : Mixed 79320 79333 := from_sparse (skip_interval (n:=13) (w:=0x41880806200b8083204018081608) (by decide +kernel))
private theorem s79333x0_1 : Sum (candidate 79333) 1 146 (-489) := checked (by decide +kernel)
private theorem p79333x0_1 : Sum (page 79333) 0 32 11615 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79333x1_2 : Sum (page 79333) 32 32 (-9401) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79333x2_3 : Sum (page 79333) 64 20 7182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79333x1_3 : Sum (page 79333) 32 52 (-2219) := join (a:=32) (n:=32) (m:=20) (z:=(-9401)) (w:=7182) p79333x1_2 p79333x2_3
private theorem p79333x0_3 : Sum (page 79333) 0 84 9396 := join (a:=0) (n:=32) (m:=52) (z:=11615) (w:=(-2219)) p79333x0_1 p79333x1_3
private theorem r79333 : Mixed 79333 79334 := rect_one (certify (K:=146) (blocks:=84) (s:=(-489)) (t:=9396) (by decide +kernel) s79333x0_1 p79333x0_3 (by decide +kernel))
private theorem g79333 : Mixed 79334 79337 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s79337x0_1 : Sum (candidate 79337) 1 146 (-489) := checked (by decide +kernel)
private theorem p79337x0_1 : Sum (page 79337) 0 32 11603 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79337x1_2 : Sum (page 79337) 32 32 (-9395) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79337x2_3 : Sum (page 79337) 64 20 7188 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79337x1_3 : Sum (page 79337) 32 52 (-2207) := join (a:=32) (n:=32) (m:=20) (z:=(-9395)) (w:=7188) p79337x1_2 p79337x2_3
private theorem p79337x0_3 : Sum (page 79337) 0 84 9396 := join (a:=0) (n:=32) (m:=52) (z:=11603) (w:=(-2207)) p79337x0_1 p79337x1_3
private theorem r79337 : Mixed 79337 79338 := rect_one (certify (K:=146) (blocks:=84) (s:=(-489)) (t:=9396) (by decide +kernel) s79337x0_1 p79337x0_3 (by decide +kernel))
private theorem g79337 : Mixed 79338 79349 := from_sparse (skip_interval (n:=11) (w:=0x100602028401602018101a02) (by decide +kernel))
private theorem s79349x0_1 : Sum (candidate 79349) 1 146 (-502) := checked (by decide +kernel)
private theorem p79349x0_1 : Sum (page 79349) 0 32 11601 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79349x1_2 : Sum (page 79349) 32 32 (-9362) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79349x2_3 : Sum (page 79349) 64 20 7170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79349x1_3 : Sum (page 79349) 32 52 (-2192) := join (a:=32) (n:=32) (m:=20) (z:=(-9362)) (w:=7170) p79349x1_2 p79349x2_3
private theorem p79349x0_3 : Sum (page 79349) 0 84 9409 := join (a:=0) (n:=32) (m:=52) (z:=11601) (w:=(-2192)) p79349x0_1 p79349x1_3
private theorem r79349 : Mixed 79349 79350 := rect_one (certify (K:=146) (blocks:=84) (s:=(-502)) (t:=9409) (by decide +kernel) s79349x0_1 p79349x0_3 (by decide +kernel))
private theorem g79349 : Mixed 79350 79357 := from_sparse (skip_interval (n:=7) (w:=0x100a020d8209202) (by decide +kernel))
private theorem s79357x0_1 : Sum (candidate 79357) 1 146 (-528) := checked (by decide +kernel)
private theorem p79357x0_1 : Sum (page 79357) 0 32 11598 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79357x1_2 : Sum (page 79357) 32 32 (-9339) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79357x2_3 : Sum (page 79357) 64 20 7176 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79357x1_3 : Sum (page 79357) 32 52 (-2163) := join (a:=32) (n:=32) (m:=20) (z:=(-9339)) (w:=7176) p79357x1_2 p79357x2_3
private theorem p79357x0_3 : Sum (page 79357) 0 84 9435 := join (a:=0) (n:=32) (m:=52) (z:=11598) (w:=(-2163)) p79357x0_1 p79357x1_3
private theorem r79357 : Mixed 79357 79358 := rect_one (certify (K:=146) (blocks:=84) (s:=(-528)) (t:=9435) (by decide +kernel) s79357x0_1 p79357x0_3 (by decide +kernel))
private theorem g79357 : Mixed 79358 79367 := from_sparse (skip_interval (n:=9) (w:=0x20181026021ea6c0602) (by decide +kernel))
private theorem s79367x0_1 : Sum (candidate 79367) 1 146 (-523) := checked (by decide +kernel)
private theorem p79367x0_1 : Sum (page 79367) 0 32 11585 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79367x1_2 : Sum (page 79367) 32 32 (-9309) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79367x2_3 : Sum (page 79367) 64 20 7154 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79367x1_3 : Sum (page 79367) 32 52 (-2155) := join (a:=32) (n:=32) (m:=20) (z:=(-9309)) (w:=7154) p79367x1_2 p79367x2_3
private theorem p79367x0_3 : Sum (page 79367) 0 84 9430 := join (a:=0) (n:=32) (m:=52) (z:=11585) (w:=(-2155)) p79367x0_1 p79367x1_3
private theorem r79367 : Mixed 79367 79368 := rect_one (certify (K:=146) (blocks:=84) (s:=(-523)) (t:=9430) (by decide +kernel) s79367x0_1 p79367x0_3 (by decide +kernel))
private theorem g79367 : Mixed 79368 79379 := from_sparse (skip_interval (n:=11) (w:=0x806103f8080e04048091608) (by decide +kernel))
private theorem s79379x0_1 : Sum (candidate 79379) 1 146 (-515) := checked (by decide +kernel)
private theorem p79379x0_1 : Sum (page 79379) 0 32 11557 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79379x1_2 : Sum (page 79379) 32 32 (-9306) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79379x2_3 : Sum (page 79379) 64 20 7171 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79379x1_3 : Sum (page 79379) 32 52 (-2135) := join (a:=32) (n:=32) (m:=20) (z:=(-9306)) (w:=7171) p79379x1_2 p79379x2_3
private theorem p79379x0_3 : Sum (page 79379) 0 84 9422 := join (a:=0) (n:=32) (m:=52) (z:=11557) (w:=(-2135)) p79379x0_1 p79379x1_3
private theorem r79379 : Mixed 79379 79380 := rect_one (certify (K:=146) (blocks:=84) (s:=(-515)) (t:=9422) (by decide +kernel) s79379x0_1 p79379x0_3 (by decide +kernel))
private theorem g79379 : Mixed 79380 79393 := from_sparse (skip_interval (n:=13) (w:=0x20068081204038080a08018094604) (by decide +kernel))
private theorem s79393x0_1 : Sum (candidate 79393) 1 146 (-485) := checked (by decide +kernel)
private theorem p79393x0_1 : Sum (page 79393) 0 32 11578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79393x1_2 : Sum (page 79393) 32 32 (-9326) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79393x2_3 : Sum (page 79393) 64 20 7140 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79393x1_3 : Sum (page 79393) 32 52 (-2186) := join (a:=32) (n:=32) (m:=20) (z:=(-9326)) (w:=7140) p79393x1_2 p79393x2_3
private theorem p79393x0_3 : Sum (page 79393) 0 84 9392 := join (a:=0) (n:=32) (m:=52) (z:=11578) (w:=(-2186)) p79393x0_1 p79393x1_3
private theorem r79393 : Mixed 79393 79394 := rect_one (certify (K:=146) (blocks:=84) (s:=(-485)) (t:=9392) (by decide +kernel) s79393x0_1 p79393x0_3 (by decide +kernel))
private theorem g79393 : Mixed 79394 79397 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s79397x0_1 : Sum (candidate 79397) 1 146 (-484) := checked (by decide +kernel)
private theorem p79397x0_1 : Sum (page 79397) 0 32 11560 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79397x1_2 : Sum (page 79397) 32 32 (-9309) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79397x2_3 : Sum (page 79397) 64 20 7140 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79397x1_3 : Sum (page 79397) 32 52 (-2169) := join (a:=32) (n:=32) (m:=20) (z:=(-9309)) (w:=7140) p79397x1_2 p79397x2_3
private theorem p79397x0_3 : Sum (page 79397) 0 84 9391 := join (a:=0) (n:=32) (m:=52) (z:=11560) (w:=(-2169)) p79397x0_1 p79397x1_3
private theorem r79397 : Mixed 79397 79398 := rect_one (certify (K:=146) (blocks:=84) (s:=(-484)) (t:=9391) (by decide +kernel) s79397x0_1 p79397x0_3 (by decide +kernel))
private theorem g79397 : Mixed 79398 79399 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s79399x0_1 : Sum (candidate 79399) 1 146 (-490) := checked (by decide +kernel)
private theorem p79399x0_1 : Sum (page 79399) 0 32 11562 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79399x1_2 : Sum (page 79399) 32 32 (-9299) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79399x2_3 : Sum (page 79399) 64 20 7134 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79399x1_3 : Sum (page 79399) 32 52 (-2165) := join (a:=32) (n:=32) (m:=20) (z:=(-9299)) (w:=7134) p79399x1_2 p79399x2_3
private theorem p79399x0_3 : Sum (page 79399) 0 84 9397 := join (a:=0) (n:=32) (m:=52) (z:=11562) (w:=(-2165)) p79399x0_1 p79399x1_3
private theorem r79399 : Mixed 79399 79400 := rect_one (certify (K:=146) (blocks:=84) (s:=(-490)) (t:=9397) (by decide +kernel) s79399x0_1 p79399x0_3 (by decide +kernel))
private theorem g79399 : Mixed 79400 79411 := from_sparse (skip_interval (n:=11) (w:=0x816100d8080a04878080608) (by decide +kernel))
private theorem s79411x0_1 : Sum (candidate 79411) 1 146 (-484) := checked (by decide +kernel)
private theorem p79411x0_1 : Sum (page 79411) 0 32 11612 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79411x1_2 : Sum (page 79411) 32 32 (-9345) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79411x2_3 : Sum (page 79411) 64 20 7124 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79411x1_3 : Sum (page 79411) 32 52 (-2221) := join (a:=32) (n:=32) (m:=20) (z:=(-9345)) (w:=7124) p79411x1_2 p79411x2_3
private theorem p79411x0_3 : Sum (page 79411) 0 84 9391 := join (a:=0) (n:=32) (m:=52) (z:=11612) (w:=(-2221)) p79411x0_1 p79411x1_3
private theorem r79411 : Mixed 79411 79412 := rect_one (certify (K:=146) (blocks:=84) (s:=(-484)) (t:=9391) (by decide +kernel) s79411x0_1 p79411x0_3 (by decide +kernel))
private theorem g79411 : Mixed 79412 79423 := from_sparse (skip_interval (n:=11) (w:=0x85604018081a08028080604) (by decide +kernel))
private theorem s79423x0_1 : Sum (candidate 79423) 1 146 (-505) := checked (by decide +kernel)
private theorem p79423x0_1 : Sum (page 79423) 0 32 11620 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79423x1_2 : Sum (page 79423) 32 32 (-9333) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79423x2_3 : Sum (page 79423) 64 20 7125 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79423x1_3 : Sum (page 79423) 32 52 (-2208) := join (a:=32) (n:=32) (m:=20) (z:=(-9333)) (w:=7125) p79423x1_2 p79423x2_3
private theorem p79423x0_3 : Sum (page 79423) 0 84 9412 := join (a:=0) (n:=32) (m:=52) (z:=11620) (w:=(-2208)) p79423x0_1 p79423x1_3
private theorem r79423 : Mixed 79423 79424 := rect_one (certify (K:=146) (blocks:=84) (s:=(-505)) (t:=9412) (by decide +kernel) s79423x0_1 p79423x0_3 (by decide +kernel))
private theorem g79423 : Mixed 79424 79427 := from_sparse (skip_interval (n:=3) (w:=0x81240) (by decide +kernel))
private theorem s79427x0_1 : Sum (candidate 79427) 1 146 (-507) := checked (by decide +kernel)
private theorem p79427x0_1 : Sum (page 79427) 0 32 11616 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79427x1_2 : Sum (page 79427) 32 32 (-9329) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79427x2_3 : Sum (page 79427) 64 20 7127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79427x1_3 : Sum (page 79427) 32 52 (-2202) := join (a:=32) (n:=32) (m:=20) (z:=(-9329)) (w:=7127) p79427x1_2 p79427x2_3
private theorem p79427x0_3 : Sum (page 79427) 0 84 9414 := join (a:=0) (n:=32) (m:=52) (z:=11616) (w:=(-2202)) p79427x0_1 p79427x1_3
private theorem r79427 : Mixed 79427 79428 := rect_one (certify (K:=146) (blocks:=84) (s:=(-507)) (t:=9414) (by decide +kernel) s79427x0_1 p79427x0_3 (by decide +kernel))
private theorem g79427 : Mixed 79428 79433 := from_sparse (skip_interval (n:=5) (w:=0x8018086204) (by decide +kernel))
private theorem s79433x0_1 : Sum (candidate 79433) 1 146 (-520) := checked (by decide +kernel)
private theorem p79433x0_1 : Sum (page 79433) 0 32 11602 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79433x1_2 : Sum (page 79433) 32 32 (-9289) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79433x2_3 : Sum (page 79433) 64 20 7114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79433x1_3 : Sum (page 79433) 32 52 (-2175) := join (a:=32) (n:=32) (m:=20) (z:=(-9289)) (w:=7114) p79433x1_2 p79433x2_3
private theorem p79433x0_3 : Sum (page 79433) 0 84 9427 := join (a:=0) (n:=32) (m:=52) (z:=11602) (w:=(-2175)) p79433x0_1 p79433x1_3
private theorem r79433 : Mixed 79433 79434 := rect_one (certify (K:=146) (blocks:=84) (s:=(-520)) (t:=9427) (by decide +kernel) s79433x0_1 p79433x0_3 (by decide +kernel))
private theorem g79433 : Mixed 79434 79451 := from_sparse (skip_interval (n:=17) (w:=0x2018206a02028101202088402602018100a02) (by decide +kernel))
private theorem s79451x0_1 : Sum (candidate 79451) 1 146 (-514) := checked (by decide +kernel)
private theorem p79451x0_1 : Sum (page 79451) 0 32 11576 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79451x1_2 : Sum (page 79451) 32 32 (-9286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79451x2_3 : Sum (page 79451) 64 20 7131 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79451x1_3 : Sum (page 79451) 32 52 (-2155) := join (a:=32) (n:=32) (m:=20) (z:=(-9286)) (w:=7131) p79451x1_2 p79451x2_3
private theorem p79451x0_3 : Sum (page 79451) 0 84 9421 := join (a:=0) (n:=32) (m:=52) (z:=11576) (w:=(-2155)) p79451x0_1 p79451x1_3
private theorem r79451 : Mixed 79451 79452 := rect_one (certify (K:=146) (blocks:=84) (s:=(-514)) (t:=9421) (by decide +kernel) s79451x0_1 p79451x0_3 (by decide +kernel))
private theorem g79451 : Mixed 79452 79481 := from_sparse (skip_interval (n:=29) (w:=0x80480826040c8080610038081a04018080a0872808da045a8080e20018081604) (by decide +kernel))
private theorem s79481x0_1 : Sum (candidate 79481) 1 146 (-536) := checked (by decide +kernel)
private theorem p79481x0_1 : Sum (page 79481) 0 32 11582 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79481x1_2 : Sum (page 79481) 32 32 (-9253) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79481x2_3 : Sum (page 79481) 64 20 7114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79481x1_3 : Sum (page 79481) 32 52 (-2139) := join (a:=32) (n:=32) (m:=20) (z:=(-9253)) (w:=7114) p79481x1_2 p79481x2_3
private theorem p79481x0_3 : Sum (page 79481) 0 84 9443 := join (a:=0) (n:=32) (m:=52) (z:=11582) (w:=(-2139)) p79481x0_1 p79481x1_3
private theorem r79481 : Mixed 79481 79482 := rect_one (certify (K:=146) (blocks:=84) (s:=(-536)) (t:=9443) (by decide +kernel) s79481x0_1 p79481x0_3 (by decide +kernel))
private theorem g79481 : Mixed 79482 79493 := from_sparse (skip_interval (n:=11) (w:=0x1006020ea00ca02018107a02) (by decide +kernel))
private theorem s79493x0_1 : Sum (candidate 79493) 1 146 (-519) := checked (by decide +kernel)
private theorem p79493x0_1 : Sum (page 79493) 0 32 11585 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79493x1_2 : Sum (page 79493) 32 32 (-9266) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79493x2_3 : Sum (page 79493) 64 20 7107 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79493x1_3 : Sum (page 79493) 32 52 (-2159) := join (a:=32) (n:=32) (m:=20) (z:=(-9266)) (w:=7107) p79493x1_2 p79493x2_3
private theorem p79493x0_3 : Sum (page 79493) 0 84 9426 := join (a:=0) (n:=32) (m:=52) (z:=11585) (w:=(-2159)) p79493x0_1 p79493x1_3
private theorem r79493 : Mixed 79493 79494 := rect_one (certify (K:=146) (blocks:=84) (s:=(-519)) (t:=9426) (by decide +kernel) s79493x0_1 p79493x0_3 (by decide +kernel))
private theorem g79493 : Mixed 79494 79507 := from_sparse (skip_interval (n:=13) (w:=0x2028400602358100e02048200a02) (by decide +kernel))
private theorem s79507x0_1 : Sum (candidate 79507) 1 146 (-529) := checked (by decide +kernel)
private theorem p79507x0_1 : Sum (page 79507) 0 32 11596 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79507x1_2 : Sum (page 79507) 32 32 (-9274) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79507x2_3 : Sum (page 79507) 64 20 7114 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79507x1_3 : Sum (page 79507) 32 52 (-2160) := join (a:=32) (n:=32) (m:=20) (z:=(-9274)) (w:=7114) p79507x1_2 p79507x2_3
private theorem p79507x0_3 : Sum (page 79507) 0 84 9436 := join (a:=0) (n:=32) (m:=52) (z:=11596) (w:=(-2160)) p79507x0_1 p79507x1_3
private theorem r79507 : Mixed 79507 79508 := rect_one (certify (K:=146) (blocks:=84) (s:=(-529)) (t:=9436) (by decide +kernel) s79507x0_1 p79507x0_3 (by decide +kernel))
private theorem g79507 : Mixed 79508 79531 := from_sparse (skip_interval (n:=23) (w:=0x886080180832048c80806200580906040d8080e080b8080604) (by decide +kernel))
private theorem s79531x0_1 : Sum (candidate 79531) 1 146 (-466) := checked (by decide +kernel)
private theorem p79531x0_1 : Sum (page 79531) 0 32 11540 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79531x1_2 : Sum (page 79531) 32 32 (-9307) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79531x2_3 : Sum (page 79531) 64 20 7140 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79531x1_3 : Sum (page 79531) 32 52 (-2167) := join (a:=32) (n:=32) (m:=20) (z:=(-9307)) (w:=7140) p79531x1_2 p79531x2_3
private theorem p79531x0_3 : Sum (page 79531) 0 84 9373 := join (a:=0) (n:=32) (m:=52) (z:=11540) (w:=(-2167)) p79531x0_1 p79531x1_3
private theorem r79531 : Mixed 79531 79532 := rect_one (certify (K:=146) (blocks:=84) (s:=(-466)) (t:=9373) (by decide +kernel) s79531x0_1 p79531x0_3 (by decide +kernel))
private theorem g79531 : Mixed 79532 79537 := from_sparse (skip_interval (n:=5) (w:=0x10028081204) (by decide +kernel))
private theorem s79537x0_1 : Sum (candidate 79537) 1 146 (-502) := checked (by decide +kernel)
private theorem p79537x0_1 : Sum (page 79537) 0 32 11574 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79537x1_2 : Sum (page 79537) 32 32 (-9291) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79537x2_3 : Sum (page 79537) 64 20 7126 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79537x1_3 : Sum (page 79537) 32 52 (-2165) := join (a:=32) (n:=32) (m:=20) (z:=(-9291)) (w:=7126) p79537x1_2 p79537x2_3
private theorem p79537x0_3 : Sum (page 79537) 0 84 9409 := join (a:=0) (n:=32) (m:=52) (z:=11574) (w:=(-2165)) p79537x0_1 p79537x1_3
private theorem r79537 : Mixed 79537 79538 := rect_one (certify (K:=146) (blocks:=84) (s:=(-502)) (t:=9409) (by decide +kernel) s79537x0_1 p79537x0_3 (by decide +kernel))
private theorem g79537 : Mixed 79538 79549 := from_sparse (skip_interval (n:=11) (w:=0x101a02018202202038100602) (by decide +kernel))
private theorem s79549x0_1 : Sum (candidate 79549) 1 146 (-490) := checked (by decide +kernel)
private theorem p79549x0_1 : Sum (page 79549) 0 32 11589 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79549x1_2 : Sum (page 79549) 32 32 (-9309) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79549x2_3 : Sum (page 79549) 64 20 7117 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79549x1_3 : Sum (page 79549) 32 52 (-2192) := join (a:=32) (n:=32) (m:=20) (z:=(-9309)) (w:=7117) p79549x1_2 p79549x2_3
private theorem p79549x0_3 : Sum (page 79549) 0 84 9397 := join (a:=0) (n:=32) (m:=52) (z:=11589) (w:=(-2192)) p79549x0_1 p79549x1_3
private theorem r79549 : Mixed 79549 79550 := rect_one (certify (K:=146) (blocks:=84) (s:=(-490)) (t:=9397) (by decide +kernel) s79549x0_1 p79549x0_3 (by decide +kernel))
private theorem g79549 : Mixed 79550 79559 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02099001202) (by decide +kernel))
private theorem s79559x0_1 : Sum (candidate 79559) 1 146 (-462) := checked (by decide +kernel)
private theorem p79559x0_1 : Sum (page 79559) 0 32 11587 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79559x1_2 : Sum (page 79559) 32 32 (-9367) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79559x2_3 : Sum (page 79559) 64 20 7149 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79559x1_3 : Sum (page 79559) 32 52 (-2218) := join (a:=32) (n:=32) (m:=20) (z:=(-9367)) (w:=7149) p79559x1_2 p79559x2_3
private theorem p79559x0_3 : Sum (page 79559) 0 84 9369 := join (a:=0) (n:=32) (m:=52) (z:=11587) (w:=(-2218)) p79559x0_1 p79559x1_3
private theorem r79559 : Mixed 79559 79560 := rect_one (certify (K:=146) (blocks:=84) (s:=(-462)) (t:=9369) (by decide +kernel) s79559x0_1 p79559x0_3 (by decide +kernel))
private theorem g79559 : Mixed 79560 79561 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s79561x0_1 : Sum (candidate 79561) 1 146 (-438) := checked (by decide +kernel)
private theorem p79561x0_1 : Sum (page 79561) 0 32 11574 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79561x1_2 : Sum (page 79561) 32 32 (-9373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79561x2_3 : Sum (page 79561) 64 20 7144 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79561x1_3 : Sum (page 79561) 32 52 (-2229) := join (a:=32) (n:=32) (m:=20) (z:=(-9373)) (w:=7144) p79561x1_2 p79561x2_3
private theorem p79561x0_3 : Sum (page 79561) 0 84 9345 := join (a:=0) (n:=32) (m:=52) (z:=11574) (w:=(-2229)) p79561x0_1 p79561x1_3
private theorem r79561 : Mixed 79561 79562 := rect_one (certify (K:=146) (blocks:=84) (s:=(-438)) (t:=9345) (by decide +kernel) s79561x0_1 p79561x0_3 (by decide +kernel))
private theorem g79561 : Mixed 79562 79579 := from_sparse (skip_interval (n:=17) (w:=0x2088200602068105e020d841f602028100602) (by decide +kernel))
private theorem s79579x0_1 : Sum (candidate 79579) 1 146 (-436) := checked (by decide +kernel)
private theorem p79579x0_1 : Sum (page 79579) 0 32 11552 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79579x1_2 : Sum (page 79579) 32 32 (-9384) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79579x2_3 : Sum (page 79579) 64 20 7175 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79579x1_3 : Sum (page 79579) 32 52 (-2209) := join (a:=32) (n:=32) (m:=20) (z:=(-9384)) (w:=7175) p79579x1_2 p79579x2_3
private theorem p79579x0_3 : Sum (page 79579) 0 84 9343 := join (a:=0) (n:=32) (m:=52) (z:=11552) (w:=(-2209)) p79579x0_1 p79579x1_3
private theorem r79579 : Mixed 79579 79580 := rect_one (certify (K:=146) (blocks:=84) (s:=(-436)) (t:=9343) (by decide +kernel) s79579x0_1 p79579x0_3 (by decide +kernel))
private theorem g79579 : Mixed 79580 79589 := from_sparse (skip_interval (n:=9) (w:=0x4048080a20038080604) (by decide +kernel))
private theorem s79589x0_1 : Sum (candidate 79589) 1 146 (-403) := checked (by decide +kernel)
private theorem p79589x0_1 : Sum (page 79589) 0 32 11538 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79589x1_2 : Sum (page 79589) 32 32 (-9382) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79589x2_3 : Sum (page 79589) 64 20 7154 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79589x1_3 : Sum (page 79589) 32 52 (-2228) := join (a:=32) (n:=32) (m:=20) (z:=(-9382)) (w:=7154) p79589x1_2 p79589x2_3
private theorem p79589x0_3 : Sum (page 79589) 0 84 9310 := join (a:=0) (n:=32) (m:=52) (z:=11538) (w:=(-2228)) p79589x0_1 p79589x1_3
private theorem r79589 : Mixed 79589 79590 := rect_one (certify (K:=146) (blocks:=84) (s:=(-403)) (t:=9310) (by decide +kernel) s79589x0_1 p79589x0_3 (by decide +kernel))
private theorem g79589 : Mixed 79590 79601 := from_sparse (skip_interval (n:=11) (w:=0x400602038100a02018202602) (by decide +kernel))
private theorem s79601x0_1 : Sum (candidate 79601) 1 146 (-396) := checked (by decide +kernel)
private theorem p79601x0_1 : Sum (page 79601) 0 32 11526 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79601x1_2 : Sum (page 79601) 32 32 (-9383) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79601x2_3 : Sum (page 79601) 64 20 7160 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79601x1_3 : Sum (page 79601) 32 52 (-2223) := join (a:=32) (n:=32) (m:=20) (z:=(-9383)) (w:=7160) p79601x1_2 p79601x2_3
private theorem p79601x0_3 : Sum (page 79601) 0 84 9303 := join (a:=0) (n:=32) (m:=52) (z:=11526) (w:=(-2223)) p79601x0_1 p79601x1_3
private theorem r79601 : Mixed 79601 79602 := rect_one (certify (K:=146) (blocks:=84) (s:=(-396)) (t:=9303) (by decide +kernel) s79601x0_1 p79601x0_3 (by decide +kernel))
private theorem g79601 : Mixed 79602 79609 := from_sparse (skip_interval (n:=7) (w:=0x201602048102e02) (by decide +kernel))
private theorem s79609x0_1 : Sum (candidate 79609) 1 146 (-416) := checked (by decide +kernel)
private theorem p79609x0_1 : Sum (page 79609) 0 32 11527 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79609x1_2 : Sum (page 79609) 32 32 (-9380) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79609x2_3 : Sum (page 79609) 64 20 7176 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79609x1_3 : Sum (page 79609) 32 52 (-2204) := join (a:=32) (n:=32) (m:=20) (z:=(-9380)) (w:=7176) p79609x1_2 p79609x2_3
private theorem p79609x0_3 : Sum (page 79609) 0 84 9323 := join (a:=0) (n:=32) (m:=52) (z:=11527) (w:=(-2204)) p79609x0_1 p79609x1_3
private theorem r79609 : Mixed 79609 79610 := rect_one (certify (K:=146) (blocks:=84) (s:=(-416)) (t:=9323) (by decide +kernel) s79609x0_1 p79609x0_3 (by decide +kernel))
private theorem g79609 : Mixed 79610 79613 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s79613x0_1 : Sum (candidate 79613) 1 146 (-384) := checked (by decide +kernel)
private theorem p79613x0_1 : Sum (page 79613) 0 32 11487 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79613x1_2 : Sum (page 79613) 32 32 (-9375) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79613x2_3 : Sum (page 79613) 64 20 7179 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79613x1_3 : Sum (page 79613) 32 52 (-2196) := join (a:=32) (n:=32) (m:=20) (z:=(-9375)) (w:=7179) p79613x1_2 p79613x2_3
private theorem p79613x0_3 : Sum (page 79613) 0 84 9291 := join (a:=0) (n:=32) (m:=52) (z:=11487) (w:=(-2196)) p79613x0_1 p79613x1_3
private theorem r79613 : Mixed 79613 79614 := rect_one (certify (K:=146) (blocks:=84) (s:=(-384)) (t:=9291) (by decide +kernel) s79613x0_1 p79613x0_3 (by decide +kernel))
private theorem g79613 : Mixed 79614 79621 := from_sparse (skip_interval (n:=7) (w:=0x10ce0201c000a02) (by decide +kernel))
private theorem s79621x0_1 : Sum (candidate 79621) 1 146 (-403) := checked (by decide +kernel)
private theorem p79621x0_1 : Sum (page 79621) 0 32 11512 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79621x1_2 : Sum (page 79621) 32 32 (-9398) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79621x2_3 : Sum (page 79621) 64 20 7196 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79621x1_3 : Sum (page 79621) 32 52 (-2202) := join (a:=32) (n:=32) (m:=20) (z:=(-9398)) (w:=7196) p79621x1_2 p79621x2_3
private theorem p79621x0_3 : Sum (page 79621) 0 84 9310 := join (a:=0) (n:=32) (m:=52) (z:=11512) (w:=(-2202)) p79621x0_1 p79621x1_3
private theorem r79621 : Mixed 79621 79622 := rect_one (certify (K:=146) (blocks:=84) (s:=(-403)) (t:=9310) (by decide +kernel) s79621x0_1 p79621x0_3 (by decide +kernel))
private theorem g79621 : Mixed 79622 79627 := from_sparse (skip_interval (n:=5) (w:=0x23e820a202) (by decide +kernel))
private theorem s79627x0_1 : Sum (candidate 79627) 1 146 (-410) := checked (by decide +kernel)
private theorem p79627x0_1 : Sum (page 79627) 0 32 11532 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79627x1_2 : Sum (page 79627) 32 32 (-9408) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79627x2_3 : Sum (page 79627) 64 20 7193 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79627x1_3 : Sum (page 79627) 32 52 (-2215) := join (a:=32) (n:=32) (m:=20) (z:=(-9408)) (w:=7193) p79627x1_2 p79627x2_3
private theorem p79627x0_3 : Sum (page 79627) 0 84 9317 := join (a:=0) (n:=32) (m:=52) (z:=11532) (w:=(-2215)) p79627x0_1 p79627x1_3
private theorem r79627 : Mixed 79627 79628 := rect_one (certify (K:=146) (blocks:=84) (s:=(-410)) (t:=9317) (by decide +kernel) s79627x0_1 p79627x0_3 (by decide +kernel))
private theorem g79627 : Mixed 79628 79631 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s79631x0_1 : Sum (candidate 79631) 1 145 (-469) := checked (by decide +kernel)
private theorem p79631x0_1 : Sum (page 79631) 0 32 11530 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79631x1_2 : Sum (page 79631) 32 32 (-9410) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79631x2_3 : Sum (page 79631) 64 20 7195 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79631x1_3 : Sum (page 79631) 32 52 (-2215) := join (a:=32) (n:=32) (m:=20) (z:=(-9410)) (w:=7195) p79631x1_2 p79631x2_3
private theorem p79631x0_3 : Sum (page 79631) 0 84 9315 := join (a:=0) (n:=32) (m:=52) (z:=11530) (w:=(-2215)) p79631x0_1 p79631x1_3
private theorem r79631 : Mixed 79631 79632 := rect_one (certify (K:=145) (blocks:=84) (s:=(-469)) (t:=9315) (by decide +kernel) s79631x0_1 p79631x0_3 (by decide +kernel))
private theorem g79631 : Mixed 79632 79633 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s79633x0_1 : Sum (candidate 79633) 1 145 (-471) := checked (by decide +kernel)
private theorem p79633x0_1 : Sum (page 79633) 0 32 11542 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79633x1_2 : Sum (page 79633) 32 32 (-9418) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79633x2_3 : Sum (page 79633) 64 20 7193 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79633x1_3 : Sum (page 79633) 32 52 (-2225) := join (a:=32) (n:=32) (m:=20) (z:=(-9418)) (w:=7193) p79633x1_2 p79633x2_3
private theorem p79633x0_3 : Sum (page 79633) 0 84 9317 := join (a:=0) (n:=32) (m:=52) (z:=11542) (w:=(-2225)) p79633x0_1 p79633x1_3
private theorem r79633 : Mixed 79633 79634 := rect_one (certify (K:=145) (blocks:=84) (s:=(-471)) (t:=9317) (by decide +kernel) s79633x0_1 p79633x0_3 (by decide +kernel))
private theorem g79633 : Mixed 79634 79657 := from_sparse (skip_interval (n:=23) (w:=0x200a020181016020b8800602028109202048200e02308100602) (by decide +kernel))
private theorem s79657x0_1 : Sum (candidate 79657) 1 145 (-494) := checked (by decide +kernel)
private theorem p79657x0_1 : Sum (page 79657) 0 32 11571 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79657x1_2 : Sum (page 79657) 32 32 (-9413) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79657x2_3 : Sum (page 79657) 64 20 7182 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79657x1_3 : Sum (page 79657) 32 52 (-2231) := join (a:=32) (n:=32) (m:=20) (z:=(-9413)) (w:=7182) p79657x1_2 p79657x2_3
private theorem p79657x0_3 : Sum (page 79657) 0 84 9340 := join (a:=0) (n:=32) (m:=52) (z:=11571) (w:=(-2231)) p79657x0_1 p79657x1_3
private theorem r79657 : Mixed 79657 79658 := rect_one (certify (K:=145) (blocks:=84) (s:=(-494)) (t:=9340) (by decide +kernel) s79657x0_1 p79657x0_3 (by decide +kernel))
private theorem g79657 : Mixed 79658 79669 := from_sparse (skip_interval (n:=11) (w:=0x100e02018403a02128101202) (by decide +kernel))
private theorem s79669x0_1 : Sum (candidate 79669) 1 145 (-467) := checked (by decide +kernel)
private theorem p79669x0_1 : Sum (page 79669) 0 32 11575 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79669x1_2 : Sum (page 79669) 32 32 (-9417) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79669x2_3 : Sum (page 79669) 64 20 7155 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79669x1_3 : Sum (page 79669) 32 52 (-2262) := join (a:=32) (n:=32) (m:=20) (z:=(-9417)) (w:=7155) p79669x1_2 p79669x2_3
private theorem p79669x0_3 : Sum (page 79669) 0 84 9313 := join (a:=0) (n:=32) (m:=52) (z:=11575) (w:=(-2262)) p79669x0_1 p79669x1_3
private theorem r79669 : Mixed 79669 79670 := rect_one (certify (K:=145) (blocks:=84) (s:=(-467)) (t:=9313) (by decide +kernel) s79669x0_1 p79669x0_3 (by decide +kernel))
private theorem g79669 : Mixed 79670 79687 := from_sparse (skip_interval (n:=17) (w:=0x20281006020390022020d8103202058200602) (by decide +kernel))
private theorem s79687x0_1 : Sum (candidate 79687) 1 145 (-569) := checked (by decide +kernel)
private theorem p79687x0_1 : Sum (page 79687) 0 32 11592 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79687x1_2 : Sum (page 79687) 32 32 (-9349) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79687x2_3 : Sum (page 79687) 64 20 7172 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79687x1_3 : Sum (page 79687) 32 52 (-2177) := join (a:=32) (n:=32) (m:=20) (z:=(-9349)) (w:=7172) p79687x1_2 p79687x2_3
private theorem p79687x0_3 : Sum (page 79687) 0 84 9415 := join (a:=0) (n:=32) (m:=52) (z:=11592) (w:=(-2177)) p79687x0_1 p79687x1_3
private theorem r79687 : Mixed 79687 79688 := rect_one (certify (K:=145) (blocks:=84) (s:=(-569)) (t:=9415) (by decide +kernel) s79687x0_1 p79687x0_3 (by decide +kernel))
private theorem g79687 : Mixed 79688 79691 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s79691x0_1 : Sum (candidate 79691) 1 145 (-568) := checked (by decide +kernel)
private theorem p79691x0_1 : Sum (page 79691) 0 32 11599 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79691x1_2 : Sum (page 79691) 32 32 (-9346) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79691x2_3 : Sum (page 79691) 64 20 7161 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79691x1_3 : Sum (page 79691) 32 52 (-2185) := join (a:=32) (n:=32) (m:=20) (z:=(-9346)) (w:=7161) p79691x1_2 p79691x2_3
private theorem p79691x0_3 : Sum (page 79691) 0 84 9414 := join (a:=0) (n:=32) (m:=52) (z:=11599) (w:=(-2185)) p79691x0_1 p79691x1_3
private theorem r79691 : Mixed 79691 79692 := rect_one (certify (K:=145) (blocks:=84) (s:=(-568)) (t:=9414) (by decide +kernel) s79691x0_1 p79691x0_3 (by decide +kernel))
private theorem g79691 : Mixed 79692 79693 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s79693x0_1 : Sum (candidate 79693) 1 145 (-570) := checked (by decide +kernel)
private theorem p79693x0_1 : Sum (page 79693) 0 32 11597 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79693x1_2 : Sum (page 79693) 32 32 (-9345) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79693x2_3 : Sum (page 79693) 64 20 7164 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79693x1_3 : Sum (page 79693) 32 52 (-2181) := join (a:=32) (n:=32) (m:=20) (z:=(-9345)) (w:=7164) p79693x1_2 p79693x2_3
private theorem p79693x0_3 : Sum (page 79693) 0 84 9416 := join (a:=0) (n:=32) (m:=52) (z:=11597) (w:=(-2181)) p79693x0_1 p79693x1_3
private theorem r79693 : Mixed 79693 79694 := rect_one (certify (K:=145) (blocks:=84) (s:=(-570)) (t:=9416) (by decide +kernel) s79693x0_1 p79693x0_3 (by decide +kernel))
private theorem g79693 : Mixed 79694 79697 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s79697x0_1 : Sum (candidate 79697) 1 145 (-599) := checked (by decide +kernel)
private theorem p79697x0_1 : Sum (page 79697) 0 32 11627 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79697x1_2 : Sum (page 79697) 32 32 (-9347) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79697x2_3 : Sum (page 79697) 64 20 7165 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79697x1_3 : Sum (page 79697) 32 52 (-2182) := join (a:=32) (n:=32) (m:=20) (z:=(-9347)) (w:=7165) p79697x1_2 p79697x2_3
private theorem p79697x0_3 : Sum (page 79697) 0 84 9445 := join (a:=0) (n:=32) (m:=52) (z:=11627) (w:=(-2182)) p79697x0_1 p79697x1_3
private theorem r79697 : Mixed 79697 79698 := rect_one (certify (K:=145) (blocks:=84) (s:=(-599)) (t:=9445) (by decide +kernel) s79697x0_1 p79697x0_3 (by decide +kernel))
private theorem g79697 : Mixed 79698 79699 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s79699x0_1 : Sum (candidate 79699) 1 145 (-590) := checked (by decide +kernel)
private theorem p79699x0_1 : Sum (page 79699) 0 32 11634 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79699x1_2 : Sum (page 79699) 32 32 (-9358) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79699x2_3 : Sum (page 79699) 64 20 7160 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79699x1_3 : Sum (page 79699) 32 52 (-2198) := join (a:=32) (n:=32) (m:=20) (z:=(-9358)) (w:=7160) p79699x1_2 p79699x2_3
private theorem p79699x0_3 : Sum (page 79699) 0 84 9436 := join (a:=0) (n:=32) (m:=52) (z:=11634) (w:=(-2198)) p79699x0_1 p79699x1_3
private theorem r79699 : Mixed 79699 79700 := rect_one (certify (K:=145) (blocks:=84) (s:=(-590)) (t:=9436) (by decide +kernel) s79699x0_1 p79699x0_3 (by decide +kernel))
private theorem g79699 : Mixed 79700 79757 := from_sparse (skip_interval (n:=57) (w:=0x4018095a08038081204088080a80018082e043c8080608028088e040d8081a101e8080604188083a08018081604028081220278080e04018080a08068080604) (by decide +kernel))
private theorem s79757x0_1 : Sum (candidate 79757) 1 147 (-568) := checked (by decide +kernel)
private theorem p79757x0_1 : Sum (page 79757) 0 32 11436 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79757x1_2 : Sum (page 79757) 32 32 (-9158) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79757x2_3 : Sum (page 79757) 64 19 1966 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79757x1_3 : Sum (page 79757) 32 51 (-7192) := join (a:=32) (n:=32) (m:=19) (z:=(-9158)) (w:=1966) p79757x1_2 p79757x2_3
private theorem p79757x0_3 : Sum (page 79757) 0 83 4244 := join (a:=0) (n:=32) (m:=51) (z:=11436) (w:=(-7192)) p79757x0_1 p79757x1_3
private theorem r79757 : Mixed 79757 79758 := rect_one (certify (K:=147) (blocks:=83) (s:=(-568)) (t:=4244) (by decide +kernel) s79757x0_1 p79757x0_3 (by decide +kernel))
private theorem g79757 : Mixed 79758 79769 := from_sparse (skip_interval (n:=11) (w:=0x20120202810a602018405e02) (by decide +kernel))
private theorem s79769x0_1 : Sum (candidate 79769) 1 147 (-591) := checked (by decide +kernel)
private theorem p79769x0_1 : Sum (page 79769) 0 32 11498 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79769x1_2 : Sum (page 79769) 32 32 (-9177) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79769x2_3 : Sum (page 79769) 64 19 1946 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79769x1_3 : Sum (page 79769) 32 51 (-7231) := join (a:=32) (n:=32) (m:=19) (z:=(-9177)) (w:=1946) p79769x1_2 p79769x2_3
private theorem p79769x0_3 : Sum (page 79769) 0 83 4267 := join (a:=0) (n:=32) (m:=51) (z:=11498) (w:=(-7231)) p79769x0_1 p79769x1_3
private theorem r79769 : Mixed 79769 79770 := rect_one (certify (K:=147) (blocks:=83) (s:=(-591)) (t:=4267) (by decide +kernel) s79769x0_1 p79769x0_3 (by decide +kernel))
private theorem g79769 : Mixed 79770 79777 := from_sparse (skip_interval (n:=7) (w:=0x80320201811e202) (by decide +kernel))
private theorem s79777x0_1 : Sum (candidate 79777) 1 147 (-578) := checked (by decide +kernel)
private theorem p79777x0_1 : Sum (page 79777) 0 32 11476 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79777x1_2 : Sum (page 79777) 32 32 (-9176) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79777x2_3 : Sum (page 79777) 64 19 1954 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79777x1_3 : Sum (page 79777) 32 51 (-7222) := join (a:=32) (n:=32) (m:=19) (z:=(-9176)) (w:=1954) p79777x1_2 p79777x2_3
private theorem p79777x0_3 : Sum (page 79777) 0 83 4254 := join (a:=0) (n:=32) (m:=51) (z:=11476) (w:=(-7222)) p79777x0_1 p79777x1_3
private theorem r79777 : Mixed 79777 79778 := rect_one (certify (K:=147) (blocks:=83) (s:=(-578)) (t:=4254) (by decide +kernel) s79777x0_1 p79777x0_3 (by decide +kernel))
private theorem g79777 : Mixed 79778 79801 := from_sparse (skip_interval (n:=23) (w:=0x218e02018100a02038400602248102e02288201602068100602) (by decide +kernel))
private theorem s79801x0_1 : Sum (candidate 79801) 1 147 (-577) := checked (by decide +kernel)
private theorem p79801x0_1 : Sum (page 79801) 0 32 11543 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79801x1_2 : Sum (page 79801) 32 32 (-9209) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79801x2_3 : Sum (page 79801) 64 19 1919 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79801x1_3 : Sum (page 79801) 32 51 (-7290) := join (a:=32) (n:=32) (m:=19) (z:=(-9209)) (w:=1919) p79801x1_2 p79801x2_3
private theorem p79801x0_3 : Sum (page 79801) 0 83 4253 := join (a:=0) (n:=32) (m:=51) (z:=11543) (w:=(-7290)) p79801x0_1 p79801x1_3
private theorem r79801 : Mixed 79801 79802 := rect_one (certify (K:=147) (blocks:=83) (s:=(-577)) (t:=4253) (by decide +kernel) s79801x0_1 p79801x0_3 (by decide +kernel))
private theorem g79801 : Mixed 79802 79811 := from_sparse (skip_interval (n:=9) (w:=0x2019000e02028101202) (by decide +kernel))
private theorem s79811x0_1 : Sum (candidate 79811) 1 147 (-570) := checked (by decide +kernel)
private theorem p79811x0_1 : Sum (page 79811) 0 32 11511 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79811x1_2 : Sum (page 79811) 32 32 (-9193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79811x2_3 : Sum (page 79811) 64 19 1928 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79811x1_3 : Sum (page 79811) 32 51 (-7265) := join (a:=32) (n:=32) (m:=19) (z:=(-9193)) (w:=1928) p79811x1_2 p79811x2_3
private theorem p79811x0_3 : Sum (page 79811) 0 83 4246 := join (a:=0) (n:=32) (m:=51) (z:=11511) (w:=(-7265)) p79811x0_1 p79811x1_3
private theorem r79811 : Mixed 79811 79812 := rect_one (certify (K:=147) (blocks:=83) (s:=(-570)) (t:=4246) (by decide +kernel) s79811x0_1 p79811x0_3 (by decide +kernel))
private theorem g79811 : Mixed 79812 79813 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s79813x0_1 : Sum (candidate 79813) 1 147 (-582) := checked (by decide +kernel)
private theorem p79813x0_1 : Sum (page 79813) 0 32 11513 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79813x1_2 : Sum (page 79813) 32 32 (-9191) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79813x2_3 : Sum (page 79813) 64 19 1936 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79813x1_3 : Sum (page 79813) 32 51 (-7255) := join (a:=32) (n:=32) (m:=19) (z:=(-9191)) (w:=1936) p79813x1_2 p79813x2_3
private theorem p79813x0_3 : Sum (page 79813) 0 83 4258 := join (a:=0) (n:=32) (m:=51) (z:=11513) (w:=(-7255)) p79813x0_1 p79813x1_3
private theorem r79813 : Mixed 79813 79814 := rect_one (certify (K:=147) (blocks:=83) (s:=(-582)) (t:=4258) (by decide +kernel) s79813x0_1 p79813x0_3 (by decide +kernel))
private theorem g79813 : Mixed 79814 79817 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s79817x0_1 : Sum (candidate 79817) 1 147 (-578) := checked (by decide +kernel)
private theorem p79817x0_1 : Sum (page 79817) 0 32 11540 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79817x1_2 : Sum (page 79817) 32 32 (-9205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79817x2_3 : Sum (page 79817) 64 19 1919 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79817x1_3 : Sum (page 79817) 32 51 (-7286) := join (a:=32) (n:=32) (m:=19) (z:=(-9205)) (w:=1919) p79817x1_2 p79817x2_3
private theorem p79817x0_3 : Sum (page 79817) 0 83 4254 := join (a:=0) (n:=32) (m:=51) (z:=11540) (w:=(-7286)) p79817x0_1 p79817x1_3
private theorem r79817 : Mixed 79817 79818 := rect_one (certify (K:=147) (blocks:=83) (s:=(-578)) (t:=4254) (by decide +kernel) s79817x0_1 p79817x0_3 (by decide +kernel))
private theorem g79817 : Mixed 79818 79823 := from_sparse (skip_interval (n:=5) (w:=0x2048102602) (by decide +kernel))
private theorem s79823x0_1 : Sum (candidate 79823) 1 147 (-547) := checked (by decide +kernel)
private theorem p79823x0_1 : Sum (page 79823) 0 32 11550 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79823x1_2 : Sum (page 79823) 32 32 (-9233) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79823x2_3 : Sum (page 79823) 64 19 1906 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p79823x1_3 : Sum (page 79823) 32 51 (-7327) := join (a:=32) (n:=32) (m:=19) (z:=(-9233)) (w:=1906) p79823x1_2 p79823x2_3
private theorem p79823x0_3 : Sum (page 79823) 0 83 4223 := join (a:=0) (n:=32) (m:=51) (z:=11550) (w:=(-7327)) p79823x0_1 p79823x1_3
private theorem r79823 : Mixed 79823 79824 := rect_one (certify (K:=147) (blocks:=83) (s:=(-547)) (t:=4223) (by decide +kernel) s79823x0_1 p79823x0_3 (by decide +kernel))
private theorem g79823 : Mixed 79824 79829 := from_sparse (skip_interval (n:=5) (w:=0x4018083210) (by decide +kernel))
private theorem h0_1 : Mixed 79309 79310 := r79309
private theorem h1_2 : Mixed 79310 79319 := g79309
private theorem h2_3 : Mixed 79319 79320 := r79319
private theorem h1_3 : Mixed 79310 79320 := mixed_join (b:=79319) h1_2 h2_3
private theorem h0_3 : Mixed 79309 79320 := mixed_join (b:=79310) h0_1 h1_3
private theorem h3_4 : Mixed 79320 79333 := g79319
private theorem h4_5 : Mixed 79333 79334 := r79333
private theorem h5_6 : Mixed 79334 79337 := g79333
private theorem h4_6 : Mixed 79333 79337 := mixed_join (b:=79334) h4_5 h5_6
private theorem h3_6 : Mixed 79320 79337 := mixed_join (b:=79333) h3_4 h4_6
private theorem h0_6 : Mixed 79309 79337 := mixed_join (b:=79320) h0_3 h3_6
private theorem h6_7 : Mixed 79337 79338 := r79337
private theorem h7_8 : Mixed 79338 79349 := g79337
private theorem h8_9 : Mixed 79349 79350 := r79349
private theorem h7_9 : Mixed 79338 79350 := mixed_join (b:=79349) h7_8 h8_9
private theorem h6_9 : Mixed 79337 79350 := mixed_join (b:=79338) h6_7 h7_9
private theorem h9_10 : Mixed 79350 79357 := g79349
private theorem h10_11 : Mixed 79357 79358 := r79357
private theorem h11_12 : Mixed 79358 79367 := g79357
private theorem h10_12 : Mixed 79357 79367 := mixed_join (b:=79358) h10_11 h11_12
private theorem h9_12 : Mixed 79350 79367 := mixed_join (b:=79357) h9_10 h10_12
private theorem h6_12 : Mixed 79337 79367 := mixed_join (b:=79350) h6_9 h9_12
private theorem h0_12 : Mixed 79309 79367 := mixed_join (b:=79337) h0_6 h6_12
private theorem h12_13 : Mixed 79367 79368 := r79367
private theorem h13_14 : Mixed 79368 79379 := g79367
private theorem h14_15 : Mixed 79379 79380 := r79379
private theorem h13_15 : Mixed 79368 79380 := mixed_join (b:=79379) h13_14 h14_15
private theorem h12_15 : Mixed 79367 79380 := mixed_join (b:=79368) h12_13 h13_15
private theorem h15_16 : Mixed 79380 79393 := g79379
private theorem h16_17 : Mixed 79393 79394 := r79393
private theorem h17_18 : Mixed 79394 79397 := g79393
private theorem h16_18 : Mixed 79393 79397 := mixed_join (b:=79394) h16_17 h17_18
private theorem h15_18 : Mixed 79380 79397 := mixed_join (b:=79393) h15_16 h16_18
private theorem h12_18 : Mixed 79367 79397 := mixed_join (b:=79380) h12_15 h15_18
private theorem h18_19 : Mixed 79397 79398 := r79397
private theorem h19_20 : Mixed 79398 79399 := g79397
private theorem h20_21 : Mixed 79399 79400 := r79399
private theorem h19_21 : Mixed 79398 79400 := mixed_join (b:=79399) h19_20 h20_21
private theorem h18_21 : Mixed 79397 79400 := mixed_join (b:=79398) h18_19 h19_21
private theorem h21_22 : Mixed 79400 79411 := g79399
private theorem h22_23 : Mixed 79411 79412 := r79411
private theorem h23_24 : Mixed 79412 79423 := g79411
private theorem h22_24 : Mixed 79411 79423 := mixed_join (b:=79412) h22_23 h23_24
private theorem h21_24 : Mixed 79400 79423 := mixed_join (b:=79411) h21_22 h22_24
private theorem h18_24 : Mixed 79397 79423 := mixed_join (b:=79400) h18_21 h21_24
private theorem h12_24 : Mixed 79367 79423 := mixed_join (b:=79397) h12_18 h18_24
private theorem h0_24 : Mixed 79309 79423 := mixed_join (b:=79367) h0_12 h12_24
private theorem h24_25 : Mixed 79423 79424 := r79423
private theorem h25_26 : Mixed 79424 79427 := g79423
private theorem h26_27 : Mixed 79427 79428 := r79427
private theorem h25_27 : Mixed 79424 79428 := mixed_join (b:=79427) h25_26 h26_27
private theorem h24_27 : Mixed 79423 79428 := mixed_join (b:=79424) h24_25 h25_27
private theorem h27_28 : Mixed 79428 79433 := g79427
private theorem h28_29 : Mixed 79433 79434 := r79433
private theorem h29_30 : Mixed 79434 79451 := g79433
private theorem h28_30 : Mixed 79433 79451 := mixed_join (b:=79434) h28_29 h29_30
private theorem h27_30 : Mixed 79428 79451 := mixed_join (b:=79433) h27_28 h28_30
private theorem h24_30 : Mixed 79423 79451 := mixed_join (b:=79428) h24_27 h27_30
private theorem h30_31 : Mixed 79451 79452 := r79451
private theorem h31_32 : Mixed 79452 79481 := g79451
private theorem h32_33 : Mixed 79481 79482 := r79481
private theorem h31_33 : Mixed 79452 79482 := mixed_join (b:=79481) h31_32 h32_33
private theorem h30_33 : Mixed 79451 79482 := mixed_join (b:=79452) h30_31 h31_33
private theorem h33_34 : Mixed 79482 79493 := g79481
private theorem h34_35 : Mixed 79493 79494 := r79493
private theorem h35_36 : Mixed 79494 79507 := g79493
private theorem h34_36 : Mixed 79493 79507 := mixed_join (b:=79494) h34_35 h35_36
private theorem h33_36 : Mixed 79482 79507 := mixed_join (b:=79493) h33_34 h34_36
private theorem h30_36 : Mixed 79451 79507 := mixed_join (b:=79482) h30_33 h33_36
private theorem h24_36 : Mixed 79423 79507 := mixed_join (b:=79451) h24_30 h30_36
private theorem h36_37 : Mixed 79507 79508 := r79507
private theorem h37_38 : Mixed 79508 79531 := g79507
private theorem h38_39 : Mixed 79531 79532 := r79531
private theorem h37_39 : Mixed 79508 79532 := mixed_join (b:=79531) h37_38 h38_39
private theorem h36_39 : Mixed 79507 79532 := mixed_join (b:=79508) h36_37 h37_39
private theorem h39_40 : Mixed 79532 79537 := g79531
private theorem h40_41 : Mixed 79537 79538 := r79537
private theorem h41_42 : Mixed 79538 79549 := g79537
private theorem h40_42 : Mixed 79537 79549 := mixed_join (b:=79538) h40_41 h41_42
private theorem h39_42 : Mixed 79532 79549 := mixed_join (b:=79537) h39_40 h40_42
private theorem h36_42 : Mixed 79507 79549 := mixed_join (b:=79532) h36_39 h39_42
private theorem h42_43 : Mixed 79549 79550 := r79549
private theorem h43_44 : Mixed 79550 79559 := g79549
private theorem h44_45 : Mixed 79559 79560 := r79559
private theorem h43_45 : Mixed 79550 79560 := mixed_join (b:=79559) h43_44 h44_45
private theorem h42_45 : Mixed 79549 79560 := mixed_join (b:=79550) h42_43 h43_45
private theorem h45_46 : Mixed 79560 79561 := g79559
private theorem h46_47 : Mixed 79561 79562 := r79561
private theorem h47_48 : Mixed 79562 79579 := g79561
private theorem h46_48 : Mixed 79561 79579 := mixed_join (b:=79562) h46_47 h47_48
private theorem h45_48 : Mixed 79560 79579 := mixed_join (b:=79561) h45_46 h46_48
private theorem h42_48 : Mixed 79549 79579 := mixed_join (b:=79560) h42_45 h45_48
private theorem h36_48 : Mixed 79507 79579 := mixed_join (b:=79549) h36_42 h42_48
private theorem h24_48 : Mixed 79423 79579 := mixed_join (b:=79507) h24_36 h36_48
private theorem h0_48 : Mixed 79309 79579 := mixed_join (b:=79423) h0_24 h24_48
private theorem h48_49 : Mixed 79579 79580 := r79579
private theorem h49_50 : Mixed 79580 79589 := g79579
private theorem h50_51 : Mixed 79589 79590 := r79589
private theorem h49_51 : Mixed 79580 79590 := mixed_join (b:=79589) h49_50 h50_51
private theorem h48_51 : Mixed 79579 79590 := mixed_join (b:=79580) h48_49 h49_51
private theorem h51_52 : Mixed 79590 79601 := g79589
private theorem h52_53 : Mixed 79601 79602 := r79601
private theorem h53_54 : Mixed 79602 79609 := g79601
private theorem h52_54 : Mixed 79601 79609 := mixed_join (b:=79602) h52_53 h53_54
private theorem h51_54 : Mixed 79590 79609 := mixed_join (b:=79601) h51_52 h52_54
private theorem h48_54 : Mixed 79579 79609 := mixed_join (b:=79590) h48_51 h51_54
private theorem h54_55 : Mixed 79609 79610 := r79609
private theorem h55_56 : Mixed 79610 79613 := g79609
private theorem h56_57 : Mixed 79613 79614 := r79613
private theorem h55_57 : Mixed 79610 79614 := mixed_join (b:=79613) h55_56 h56_57
private theorem h54_57 : Mixed 79609 79614 := mixed_join (b:=79610) h54_55 h55_57
private theorem h57_58 : Mixed 79614 79621 := g79613
private theorem h58_59 : Mixed 79621 79622 := r79621
private theorem h59_60 : Mixed 79622 79627 := g79621
private theorem h58_60 : Mixed 79621 79627 := mixed_join (b:=79622) h58_59 h59_60
private theorem h57_60 : Mixed 79614 79627 := mixed_join (b:=79621) h57_58 h58_60
private theorem h54_60 : Mixed 79609 79627 := mixed_join (b:=79614) h54_57 h57_60
private theorem h48_60 : Mixed 79579 79627 := mixed_join (b:=79609) h48_54 h54_60
private theorem h60_61 : Mixed 79627 79628 := r79627
private theorem h61_62 : Mixed 79628 79631 := g79627
private theorem h62_63 : Mixed 79631 79632 := r79631
private theorem h61_63 : Mixed 79628 79632 := mixed_join (b:=79631) h61_62 h62_63
private theorem h60_63 : Mixed 79627 79632 := mixed_join (b:=79628) h60_61 h61_63
private theorem h63_64 : Mixed 79632 79633 := g79631
private theorem h64_65 : Mixed 79633 79634 := r79633
private theorem h65_66 : Mixed 79634 79657 := g79633
private theorem h64_66 : Mixed 79633 79657 := mixed_join (b:=79634) h64_65 h65_66
private theorem h63_66 : Mixed 79632 79657 := mixed_join (b:=79633) h63_64 h64_66
private theorem h60_66 : Mixed 79627 79657 := mixed_join (b:=79632) h60_63 h63_66
private theorem h66_67 : Mixed 79657 79658 := r79657
private theorem h67_68 : Mixed 79658 79669 := g79657
private theorem h68_69 : Mixed 79669 79670 := r79669
private theorem h67_69 : Mixed 79658 79670 := mixed_join (b:=79669) h67_68 h68_69
private theorem h66_69 : Mixed 79657 79670 := mixed_join (b:=79658) h66_67 h67_69
private theorem h69_70 : Mixed 79670 79687 := g79669
private theorem h70_71 : Mixed 79687 79688 := r79687
private theorem h71_72 : Mixed 79688 79691 := g79687
private theorem h70_72 : Mixed 79687 79691 := mixed_join (b:=79688) h70_71 h71_72
private theorem h69_72 : Mixed 79670 79691 := mixed_join (b:=79687) h69_70 h70_72
private theorem h66_72 : Mixed 79657 79691 := mixed_join (b:=79670) h66_69 h69_72
private theorem h60_72 : Mixed 79627 79691 := mixed_join (b:=79657) h60_66 h66_72
private theorem h48_72 : Mixed 79579 79691 := mixed_join (b:=79627) h48_60 h60_72
private theorem h72_73 : Mixed 79691 79692 := r79691
private theorem h73_74 : Mixed 79692 79693 := g79691
private theorem h74_75 : Mixed 79693 79694 := r79693
private theorem h73_75 : Mixed 79692 79694 := mixed_join (b:=79693) h73_74 h74_75
private theorem h72_75 : Mixed 79691 79694 := mixed_join (b:=79692) h72_73 h73_75
private theorem h75_76 : Mixed 79694 79697 := g79693
private theorem h76_77 : Mixed 79697 79698 := r79697
private theorem h77_78 : Mixed 79698 79699 := g79697
private theorem h76_78 : Mixed 79697 79699 := mixed_join (b:=79698) h76_77 h77_78
private theorem h75_78 : Mixed 79694 79699 := mixed_join (b:=79697) h75_76 h76_78
private theorem h72_78 : Mixed 79691 79699 := mixed_join (b:=79694) h72_75 h75_78
private theorem h78_79 : Mixed 79699 79700 := r79699
private theorem h79_80 : Mixed 79700 79757 := g79699
private theorem h80_81 : Mixed 79757 79758 := r79757
private theorem h79_81 : Mixed 79700 79758 := mixed_join (b:=79757) h79_80 h80_81
private theorem h78_81 : Mixed 79699 79758 := mixed_join (b:=79700) h78_79 h79_81
private theorem h81_82 : Mixed 79758 79769 := g79757
private theorem h82_83 : Mixed 79769 79770 := r79769
private theorem h83_84 : Mixed 79770 79777 := g79769
private theorem h82_84 : Mixed 79769 79777 := mixed_join (b:=79770) h82_83 h83_84
private theorem h81_84 : Mixed 79758 79777 := mixed_join (b:=79769) h81_82 h82_84
private theorem h78_84 : Mixed 79699 79777 := mixed_join (b:=79758) h78_81 h81_84
private theorem h72_84 : Mixed 79691 79777 := mixed_join (b:=79699) h72_78 h78_84
private theorem h84_85 : Mixed 79777 79778 := r79777
private theorem h85_86 : Mixed 79778 79801 := g79777
private theorem h86_87 : Mixed 79801 79802 := r79801
private theorem h85_87 : Mixed 79778 79802 := mixed_join (b:=79801) h85_86 h86_87
private theorem h84_87 : Mixed 79777 79802 := mixed_join (b:=79778) h84_85 h85_87
private theorem h87_88 : Mixed 79802 79811 := g79801
private theorem h88_89 : Mixed 79811 79812 := r79811
private theorem h89_90 : Mixed 79812 79813 := g79811
private theorem h88_90 : Mixed 79811 79813 := mixed_join (b:=79812) h88_89 h89_90
private theorem h87_90 : Mixed 79802 79813 := mixed_join (b:=79811) h87_88 h88_90
private theorem h84_90 : Mixed 79777 79813 := mixed_join (b:=79802) h84_87 h87_90
private theorem h90_91 : Mixed 79813 79814 := r79813
private theorem h91_92 : Mixed 79814 79817 := g79813
private theorem h92_93 : Mixed 79817 79818 := r79817
private theorem h91_93 : Mixed 79814 79818 := mixed_join (b:=79817) h91_92 h92_93
private theorem h90_93 : Mixed 79813 79818 := mixed_join (b:=79814) h90_91 h91_93
private theorem h93_94 : Mixed 79818 79823 := g79817
private theorem h94_95 : Mixed 79823 79824 := r79823
private theorem h95_96 : Mixed 79824 79829 := g79823
private theorem h94_96 : Mixed 79823 79829 := mixed_join (b:=79824) h94_95 h95_96
private theorem h93_96 : Mixed 79818 79829 := mixed_join (b:=79823) h93_94 h94_96
private theorem h90_96 : Mixed 79813 79829 := mixed_join (b:=79818) h90_93 h93_96
private theorem h84_96 : Mixed 79777 79829 := mixed_join (b:=79813) h84_90 h90_96
private theorem h72_96 : Mixed 79691 79829 := mixed_join (b:=79777) h72_84 h84_96
private theorem h48_96 : Mixed 79579 79829 := mixed_join (b:=79691) h48_72 h72_96
private theorem h0_96 : Mixed 79309 79829 := mixed_join (b:=79579) h0_48 h48_96
public theorem rows : Mixed 79309 79829 := h0_96
end ButheNumeric.Rect.RectGroup164
