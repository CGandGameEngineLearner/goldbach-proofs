module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup121
private theorem s56437x0_1 : Sum (candidate 56437) 1 174 125 := checked (by decide +kernel)
private theorem p56437x0_1 : Sum (page 56437) 0 32 16266 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56437x1_2 : Sum (page 56437) 32 32 (-13181) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56437x0_2 : Sum (page 56437) 0 64 3085 := join (a:=0) (n:=32) (m:=32) (z:=16266) (w:=(-13181)) p56437x0_1 p56437x1_2
private theorem p56437x2_3 : Sum (page 56437) 64 32 (-16633) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56437x3_4 : Sum (page 56437) 96 3 11162 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56437x2_4 : Sum (page 56437) 64 35 (-5471) := join (a:=64) (n:=32) (m:=3) (z:=(-16633)) (w:=11162) p56437x2_3 p56437x3_4
private theorem p56437x0_4 : Sum (page 56437) 0 99 (-2386) := join (a:=0) (n:=64) (m:=35) (z:=3085) (w:=(-5471)) p56437x0_2 p56437x2_4
private theorem r56437 : Mixed 56437 56438 := rect_one (certify (K:=174) (blocks:=99) (s:=125) (t:=(-2386)) (by decide +kernel) s56437x0_1 p56437x0_4 (by decide +kernel))
private theorem g56437 : Mixed 56438 56443 := from_sparse (skip_interval (n:=5) (w:=0x2038201202) (by decide +kernel))
private theorem s56443x0_1 : Sum (candidate 56443) 1 174 137 := checked (by decide +kernel)
private theorem p56443x0_1 : Sum (page 56443) 0 32 16294 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56443x1_2 : Sum (page 56443) 32 32 (-13201) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56443x0_2 : Sum (page 56443) 0 64 3093 := join (a:=0) (n:=32) (m:=32) (z:=16294) (w:=(-13201)) p56443x0_1 p56443x1_2
private theorem p56443x2_3 : Sum (page 56443) 64 32 (-16651) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56443x3_4 : Sum (page 56443) 96 3 11160 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56443x2_4 : Sum (page 56443) 64 35 (-5491) := join (a:=64) (n:=32) (m:=3) (z:=(-16651)) (w:=11160) p56443x2_3 p56443x3_4
private theorem p56443x0_4 : Sum (page 56443) 0 99 (-2398) := join (a:=0) (n:=64) (m:=35) (z:=3093) (w:=(-5491)) p56443x0_2 p56443x2_4
private theorem r56443 : Mixed 56443 56444 := rect_one (certify (K:=174) (blocks:=99) (s:=137) (t:=(-2398)) (by decide +kernel) s56443x0_1 p56443x0_4 (by decide +kernel))
private theorem g56443 : Mixed 56444 56453 := from_sparse (skip_interval (n:=9) (w:=0x4018082680178080604) (by decide +kernel))
private theorem s56453x0_1 : Sum (candidate 56453) 1 174 90 := checked (by decide +kernel)
private theorem p56453x0_1 : Sum (page 56453) 0 32 16296 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56453x1_2 : Sum (page 56453) 32 32 (-13119) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56453x0_2 : Sum (page 56453) 0 64 3177 := join (a:=0) (n:=32) (m:=32) (z:=16296) (w:=(-13119)) p56453x0_1 p56453x1_2
private theorem p56453x2_3 : Sum (page 56453) 64 32 (-16688) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56453x3_4 : Sum (page 56453) 96 3 11160 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56453x2_4 : Sum (page 56453) 64 35 (-5528) := join (a:=64) (n:=32) (m:=3) (z:=(-16688)) (w:=11160) p56453x2_3 p56453x3_4
private theorem p56453x0_4 : Sum (page 56453) 0 99 (-2351) := join (a:=0) (n:=64) (m:=35) (z:=3177) (w:=(-5528)) p56453x0_2 p56453x2_4
private theorem r56453 : Mixed 56453 56454 := rect_one (certify (K:=174) (blocks:=99) (s:=90) (t:=(-2351)) (by decide +kernel) s56453x0_1 p56453x0_4 (by decide +kernel))
private theorem g56453 : Mixed 56454 56467 := from_sparse (skip_interval (n:=13) (w:=0x2028400602418101a02288200a02) (by decide +kernel))
private theorem s56467x0_1 : Sum (candidate 56467) 1 174 109 := checked (by decide +kernel)
private theorem p56467x0_1 : Sum (page 56467) 0 32 16318 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56467x1_2 : Sum (page 56467) 32 32 (-13149) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56467x0_2 : Sum (page 56467) 0 64 3169 := join (a:=0) (n:=32) (m:=32) (z:=16318) (w:=(-13149)) p56467x0_1 p56467x1_2
private theorem p56467x2_3 : Sum (page 56467) 64 32 (-16686) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56467x3_4 : Sum (page 56467) 96 3 11147 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56467x2_4 : Sum (page 56467) 64 35 (-5539) := join (a:=64) (n:=32) (m:=3) (z:=(-16686)) (w:=11147) p56467x2_3 p56467x3_4
private theorem p56467x0_4 : Sum (page 56467) 0 99 (-2370) := join (a:=0) (n:=64) (m:=35) (z:=3169) (w:=(-5539)) p56467x0_2 p56467x2_4
private theorem r56467 : Mixed 56467 56468 := rect_one (certify (K:=174) (blocks:=99) (s:=109) (t:=(-2370)) (by decide +kernel) s56467x0_1 p56467x0_4 (by decide +kernel))
private theorem g56467 : Mixed 56468 56473 := from_sparse (skip_interval (n:=5) (w:=0x84a8080604) (by decide +kernel))
private theorem s56473x0_1 : Sum (candidate 56473) 1 174 120 := checked (by decide +kernel)
private theorem p56473x0_1 : Sum (page 56473) 0 32 16326 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56473x1_2 : Sum (page 56473) 32 32 (-13177) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56473x0_2 : Sum (page 56473) 0 64 3149 := join (a:=0) (n:=32) (m:=32) (z:=16326) (w:=(-13177)) p56473x0_1 p56473x1_2
private theorem p56473x2_3 : Sum (page 56473) 64 32 (-16677) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56473x3_4 : Sum (page 56473) 96 3 11147 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56473x2_4 : Sum (page 56473) 64 35 (-5530) := join (a:=64) (n:=32) (m:=3) (z:=(-16677)) (w:=11147) p56473x2_3 p56473x3_4
private theorem p56473x0_4 : Sum (page 56473) 0 99 (-2381) := join (a:=0) (n:=64) (m:=35) (z:=3149) (w:=(-5530)) p56473x0_2 p56473x2_4
private theorem r56473 : Mixed 56473 56474 := rect_one (certify (K:=174) (blocks:=99) (s:=120) (t:=(-2381)) (by decide +kernel) s56473x0_1 p56473x0_4 (by decide +kernel))
private theorem g56473 : Mixed 56474 56477 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s56477x0_1 : Sum (candidate 56477) 1 174 138 := checked (by decide +kernel)
private theorem p56477x0_1 : Sum (page 56477) 0 32 16317 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56477x1_2 : Sum (page 56477) 32 32 (-13186) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56477x0_2 : Sum (page 56477) 0 64 3131 := join (a:=0) (n:=32) (m:=32) (z:=16317) (w:=(-13186)) p56477x0_1 p56477x1_2
private theorem p56477x2_3 : Sum (page 56477) 64 32 (-16676) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56477x3_4 : Sum (page 56477) 96 3 11146 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56477x2_4 : Sum (page 56477) 64 35 (-5530) := join (a:=64) (n:=32) (m:=3) (z:=(-16676)) (w:=11146) p56477x2_3 p56477x3_4
private theorem p56477x0_4 : Sum (page 56477) 0 99 (-2399) := join (a:=0) (n:=64) (m:=35) (z:=3131) (w:=(-5530)) p56477x0_2 p56477x2_4
private theorem r56477 : Mixed 56477 56478 := rect_one (certify (K:=174) (blocks:=99) (s:=138) (t:=(-2399)) (by decide +kernel) s56477x0_1 p56477x0_4 (by decide +kernel))
private theorem g56477 : Mixed 56478 56479 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s56479x0_1 : Sum (candidate 56479) 1 174 126 := checked (by decide +kernel)
private theorem p56479x0_1 : Sum (page 56479) 0 32 16321 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56479x1_2 : Sum (page 56479) 32 32 (-13187) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56479x0_2 : Sum (page 56479) 0 64 3134 := join (a:=0) (n:=32) (m:=32) (z:=16321) (w:=(-13187)) p56479x0_1 p56479x1_2
private theorem p56479x2_3 : Sum (page 56479) 64 32 (-16668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56479x3_4 : Sum (page 56479) 96 3 11147 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56479x2_4 : Sum (page 56479) 64 35 (-5521) := join (a:=64) (n:=32) (m:=3) (z:=(-16668)) (w:=11147) p56479x2_3 p56479x3_4
private theorem p56479x0_4 : Sum (page 56479) 0 99 (-2387) := join (a:=0) (n:=64) (m:=35) (z:=3134) (w:=(-5521)) p56479x0_2 p56479x2_4
private theorem r56479 : Mixed 56479 56480 := rect_one (certify (K:=174) (blocks:=99) (s:=126) (t:=(-2387)) (by decide +kernel) s56479x0_1 p56479x0_4 (by decide +kernel))
private theorem g56479 : Mixed 56480 56489 := from_sparse (skip_interval (n:=9) (w:=0x8018080a04038080620) (by decide +kernel))
private theorem s56489x0_1 : Sum (candidate 56489) 1 174 172 := checked (by decide +kernel)
private theorem p56489x0_1 : Sum (page 56489) 0 32 16296 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56489x1_2 : Sum (page 56489) 32 32 (-13168) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56489x0_2 : Sum (page 56489) 0 64 3128 := join (a:=0) (n:=32) (m:=32) (z:=16296) (w:=(-13168)) p56489x0_1 p56489x1_2
private theorem p56489x2_3 : Sum (page 56489) 64 32 (-16697) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56489x3_4 : Sum (page 56489) 96 3 11136 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56489x2_4 : Sum (page 56489) 64 35 (-5561) := join (a:=64) (n:=32) (m:=3) (z:=(-16697)) (w:=11136) p56489x2_3 p56489x3_4
private theorem p56489x0_4 : Sum (page 56489) 0 99 (-2433) := join (a:=0) (n:=64) (m:=35) (z:=3128) (w:=(-5561)) p56489x0_2 p56489x2_4
private theorem r56489 : Mixed 56489 56490 := rect_one (certify (K:=174) (blocks:=99) (s:=172) (t:=(-2433)) (by decide +kernel) s56489x0_1 p56489x0_4 (by decide +kernel))
private theorem g56489 : Mixed 56490 56501 := from_sparse (skip_interval (n:=11) (w:=0x100602188400a02048102202) (by decide +kernel))
private theorem s56501x0_1 : Sum (candidate 56501) 1 174 193 := checked (by decide +kernel)
private theorem p56501x0_1 : Sum (page 56501) 0 32 16288 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56501x1_2 : Sum (page 56501) 32 32 (-13135) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56501x0_2 : Sum (page 56501) 0 64 3153 := join (a:=0) (n:=32) (m:=32) (z:=16288) (w:=(-13135)) p56501x0_1 p56501x1_2
private theorem p56501x2_3 : Sum (page 56501) 64 32 (-16730) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56501x3_4 : Sum (page 56501) 96 3 11123 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56501x2_4 : Sum (page 56501) 64 35 (-5607) := join (a:=64) (n:=32) (m:=3) (z:=(-16730)) (w:=11123) p56501x2_3 p56501x3_4
private theorem p56501x0_4 : Sum (page 56501) 0 99 (-2454) := join (a:=0) (n:=64) (m:=35) (z:=3153) (w:=(-5607)) p56501x0_2 p56501x2_4
private theorem r56501 : Mixed 56501 56502 := rect_one (certify (K:=174) (blocks:=99) (s:=193) (t:=(-2454)) (by decide +kernel) s56501x0_1 p56501x0_4 (by decide +kernel))
private theorem g56501 : Mixed 56502 56503 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s56503x0_1 : Sum (candidate 56503) 1 174 178 := checked (by decide +kernel)
private theorem p56503x0_1 : Sum (page 56503) 0 32 16288 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56503x1_2 : Sum (page 56503) 32 32 (-13139) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56503x0_2 : Sum (page 56503) 0 64 3149 := join (a:=0) (n:=32) (m:=32) (z:=16288) (w:=(-13139)) p56503x0_1 p56503x1_2
private theorem p56503x2_3 : Sum (page 56503) 64 32 (-16715) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56503x3_4 : Sum (page 56503) 96 3 11127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56503x2_4 : Sum (page 56503) 64 35 (-5588) := join (a:=64) (n:=32) (m:=3) (z:=(-16715)) (w:=11127) p56503x2_3 p56503x3_4
private theorem p56503x0_4 : Sum (page 56503) 0 99 (-2439) := join (a:=0) (n:=64) (m:=35) (z:=3149) (w:=(-5588)) p56503x0_2 p56503x2_4
private theorem r56503 : Mixed 56503 56504 := rect_one (certify (K:=174) (blocks:=99) (s:=178) (t:=(-2439)) (by decide +kernel) s56503x0_1 p56503x0_4 (by decide +kernel))
private theorem g56503 : Mixed 56504 56509 := from_sparse (skip_interval (n:=5) (w:=0x43c8080608) (by decide +kernel))
private theorem s56509x0_1 : Sum (candidate 56509) 1 174 136 := checked (by decide +kernel)
private theorem p56509x0_1 : Sum (page 56509) 0 32 16286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56509x1_2 : Sum (page 56509) 32 32 (-13085) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56509x0_2 : Sum (page 56509) 0 64 3201 := join (a:=0) (n:=32) (m:=32) (z:=16286) (w:=(-13085)) p56509x0_1 p56509x1_2
private theorem p56509x2_3 : Sum (page 56509) 64 32 (-16719) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56509x3_4 : Sum (page 56509) 96 3 11121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56509x2_4 : Sum (page 56509) 64 35 (-5598) := join (a:=64) (n:=32) (m:=3) (z:=(-16719)) (w:=11121) p56509x2_3 p56509x3_4
private theorem p56509x0_4 : Sum (page 56509) 0 99 (-2397) := join (a:=0) (n:=64) (m:=35) (z:=3201) (w:=(-5598)) p56509x0_2 p56509x2_4
private theorem r56509 : Mixed 56509 56510 := rect_one (certify (K:=174) (blocks:=99) (s:=136) (t:=(-2397)) (by decide +kernel) s56509x0_1 p56509x0_4 (by decide +kernel))
private theorem g56509 : Mixed 56510 56519 := from_sparse (skip_interval (n:=9) (w:=0x2018100a020f9003602) (by decide +kernel))
private theorem s56519x0_1 : Sum (candidate 56519) 1 174 158 := checked (by decide +kernel)
private theorem p56519x0_1 : Sum (page 56519) 0 32 16292 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56519x1_2 : Sum (page 56519) 32 32 (-13096) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56519x0_2 : Sum (page 56519) 0 64 3196 := join (a:=0) (n:=32) (m:=32) (z:=16292) (w:=(-13096)) p56519x0_1 p56519x1_2
private theorem p56519x2_3 : Sum (page 56519) 64 32 (-16747) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56519x3_4 : Sum (page 56519) 96 3 11132 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56519x2_4 : Sum (page 56519) 64 35 (-5615) := join (a:=64) (n:=32) (m:=3) (z:=(-16747)) (w:=11132) p56519x2_3 p56519x3_4
private theorem p56519x0_4 : Sum (page 56519) 0 99 (-2419) := join (a:=0) (n:=64) (m:=35) (z:=3196) (w:=(-5615)) p56519x0_2 p56519x2_4
private theorem r56519 : Mixed 56519 56520 := rect_one (certify (K:=174) (blocks:=99) (s:=158) (t:=(-2419)) (by decide +kernel) s56519x0_1 p56519x0_4 (by decide +kernel))
private theorem g56519 : Mixed 56520 56527 := from_sparse (skip_interval (n:=7) (w:=0x83204018083a08) (by decide +kernel))
private theorem s56527x0_1 : Sum (candidate 56527) 1 174 136 := checked (by decide +kernel)
private theorem p56527x0_1 : Sum (page 56527) 0 32 16266 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56527x1_2 : Sum (page 56527) 32 32 (-13037) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56527x0_2 : Sum (page 56527) 0 64 3229 := join (a:=0) (n:=32) (m:=32) (z:=16266) (w:=(-13037)) p56527x0_1 p56527x1_2
private theorem p56527x2_3 : Sum (page 56527) 64 32 (-16752) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56527x3_4 : Sum (page 56527) 96 3 11126 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56527x2_4 : Sum (page 56527) 64 35 (-5626) := join (a:=64) (n:=32) (m:=3) (z:=(-16752)) (w:=11126) p56527x2_3 p56527x3_4
private theorem p56527x0_4 : Sum (page 56527) 0 99 (-2397) := join (a:=0) (n:=64) (m:=35) (z:=3229) (w:=(-5626)) p56527x0_2 p56527x2_4
private theorem r56527 : Mixed 56527 56528 := rect_one (certify (K:=174) (blocks:=99) (s:=136) (t:=(-2397)) (by decide +kernel) s56527x0_1 p56527x0_4 (by decide +kernel))
private theorem g56527 : Mixed 56528 56531 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s56531x0_1 : Sum (candidate 56531) 1 174 184 := checked (by decide +kernel)
private theorem p56531x0_1 : Sum (page 56531) 0 32 16260 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56531x1_2 : Sum (page 56531) 32 32 (-13077) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56531x0_2 : Sum (page 56531) 0 64 3183 := join (a:=0) (n:=32) (m:=32) (z:=16260) (w:=(-13077)) p56531x0_1 p56531x1_2
private theorem p56531x2_3 : Sum (page 56531) 64 32 (-16753) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56531x3_4 : Sum (page 56531) 96 3 11125 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56531x2_4 : Sum (page 56531) 64 35 (-5628) := join (a:=64) (n:=32) (m:=3) (z:=(-16753)) (w:=11125) p56531x2_3 p56531x3_4
private theorem p56531x0_4 : Sum (page 56531) 0 99 (-2445) := join (a:=0) (n:=64) (m:=35) (z:=3183) (w:=(-5628)) p56531x0_2 p56531x2_4
private theorem r56531 : Mixed 56531 56532 := rect_one (certify (K:=174) (blocks:=99) (s:=184) (t:=(-2445)) (by decide +kernel) s56531x0_1 p56531x0_4 (by decide +kernel))
private theorem g56531 : Mixed 56532 56533 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s56533x0_1 : Sum (candidate 56533) 1 174 177 := checked (by decide +kernel)
private theorem p56533x0_1 : Sum (page 56533) 0 32 16260 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56533x1_2 : Sum (page 56533) 32 32 (-13079) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56533x0_2 : Sum (page 56533) 0 64 3181 := join (a:=0) (n:=32) (m:=32) (z:=16260) (w:=(-13079)) p56533x0_1 p56533x1_2
private theorem p56533x2_3 : Sum (page 56533) 64 32 (-16741) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56533x3_4 : Sum (page 56533) 96 3 11122 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56533x2_4 : Sum (page 56533) 64 35 (-5619) := join (a:=64) (n:=32) (m:=3) (z:=(-16741)) (w:=11122) p56533x2_3 p56533x3_4
private theorem p56533x0_4 : Sum (page 56533) 0 99 (-2438) := join (a:=0) (n:=64) (m:=35) (z:=3181) (w:=(-5619)) p56533x0_2 p56533x2_4
private theorem r56533 : Mixed 56533 56534 := rect_one (certify (K:=174) (blocks:=99) (s:=177) (t:=(-2438)) (by decide +kernel) s56533x0_1 p56533x0_4 (by decide +kernel))
private theorem g56533 : Mixed 56534 56543 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02068200602) (by decide +kernel))
private theorem s56543x0_1 : Sum (candidate 56543) 1 174 170 := checked (by decide +kernel)
private theorem p56543x0_1 : Sum (page 56543) 0 32 16291 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56543x1_2 : Sum (page 56543) 32 32 (-13050) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56543x0_2 : Sum (page 56543) 0 64 3241 := join (a:=0) (n:=32) (m:=32) (z:=16291) (w:=(-13050)) p56543x0_1 p56543x1_2
private theorem p56543x2_3 : Sum (page 56543) 64 32 (-16796) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56543x3_4 : Sum (page 56543) 96 3 11124 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56543x2_4 : Sum (page 56543) 64 35 (-5672) := join (a:=64) (n:=32) (m:=3) (z:=(-16796)) (w:=11124) p56543x2_3 p56543x3_4
private theorem p56543x0_4 : Sum (page 56543) 0 99 (-2431) := join (a:=0) (n:=64) (m:=35) (z:=3241) (w:=(-5672)) p56543x0_2 p56543x2_4
private theorem r56543 : Mixed 56543 56544 := rect_one (certify (K:=174) (blocks:=99) (s:=170) (t:=(-2431)) (by decide +kernel) s56543x0_1 p56543x0_4 (by decide +kernel))
private theorem g56543 : Mixed 56544 56569 := from_sparse (skip_interval (n:=25) (w:=0x8038083604068094610018082e04028080608058098204048080a20) (by decide +kernel))
private theorem s56569x0_1 : Sum (candidate 56569) 1 174 245 := checked (by decide +kernel)
private theorem p56569x0_1 : Sum (page 56569) 0 32 16289 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56569x1_2 : Sum (page 56569) 32 32 (-13122) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56569x0_2 : Sum (page 56569) 0 64 3167 := join (a:=0) (n:=32) (m:=32) (z:=16289) (w:=(-13122)) p56569x0_1 p56569x1_2
private theorem p56569x2_3 : Sum (page 56569) 64 32 (-16791) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56569x3_4 : Sum (page 56569) 96 3 11118 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56569x2_4 : Sum (page 56569) 64 35 (-5673) := join (a:=64) (n:=32) (m:=3) (z:=(-16791)) (w:=11118) p56569x2_3 p56569x3_4
private theorem p56569x0_4 : Sum (page 56569) 0 99 (-2506) := join (a:=0) (n:=64) (m:=35) (z:=3167) (w:=(-5673)) p56569x0_2 p56569x2_4
private theorem r56569 : Mixed 56569 56570 := rect_one (certify (K:=174) (blocks:=99) (s:=245) (t:=(-2506)) (by decide +kernel) s56569x0_1 p56569x0_4 (by decide +kernel))
private theorem g56569 : Mixed 56570 56591 := from_sparse (skip_interval (n:=21) (w:=0x2018108e02028201202038103a0201b743202058100602) (by decide +kernel))
private theorem s56591x0_1 : Sum (candidate 56591) 1 174 217 := checked (by decide +kernel)
private theorem p56591x0_1 : Sum (page 56591) 0 32 16279 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56591x1_2 : Sum (page 56591) 32 32 (-13168) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56591x0_2 : Sum (page 56591) 0 64 3111 := join (a:=0) (n:=32) (m:=32) (z:=16279) (w:=(-13168)) p56591x0_1 p56591x1_2
private theorem p56591x2_3 : Sum (page 56591) 64 32 (-16708) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56591x3_4 : Sum (page 56591) 96 3 11119 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56591x2_4 : Sum (page 56591) 64 35 (-5589) := join (a:=64) (n:=32) (m:=3) (z:=(-16708)) (w:=11119) p56591x2_3 p56591x3_4
private theorem p56591x0_4 : Sum (page 56591) 0 99 (-2478) := join (a:=0) (n:=64) (m:=35) (z:=3111) (w:=(-5589)) p56591x0_2 p56591x2_4
private theorem r56591 : Mixed 56591 56592 := rect_one (certify (K:=174) (blocks:=99) (s:=217) (t:=(-2478)) (by decide +kernel) s56591x0_1 p56591x0_4 (by decide +kernel))
private theorem g56591 : Mixed 56592 56597 := from_sparse (skip_interval (n:=5) (w:=0x4018082210) (by decide +kernel))
private theorem s56597x0_1 : Sum (candidate 56597) 1 174 207 := checked (by decide +kernel)
private theorem p56597x0_1 : Sum (page 56597) 0 32 16237 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56597x1_2 : Sum (page 56597) 32 32 (-13110) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56597x0_2 : Sum (page 56597) 0 64 3127 := join (a:=0) (n:=32) (m:=32) (z:=16237) (w:=(-13110)) p56597x0_1 p56597x1_2
private theorem p56597x2_3 : Sum (page 56597) 64 32 (-16711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56597x3_4 : Sum (page 56597) 96 3 11116 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56597x2_4 : Sum (page 56597) 64 35 (-5595) := join (a:=64) (n:=32) (m:=3) (z:=(-16711)) (w:=11116) p56597x2_3 p56597x3_4
private theorem p56597x0_4 : Sum (page 56597) 0 99 (-2468) := join (a:=0) (n:=64) (m:=35) (z:=3127) (w:=(-5595)) p56597x0_2 p56597x2_4
private theorem r56597 : Mixed 56597 56598 := rect_one (certify (K:=174) (blocks:=99) (s:=207) (t:=(-2468)) (by decide +kernel) s56597x0_1 p56597x0_4 (by decide +kernel))
private theorem g56597 : Mixed 56598 56599 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s56599x0_1 : Sum (candidate 56599) 1 174 212 := checked (by decide +kernel)
private theorem p56599x0_1 : Sum (page 56599) 0 32 16259 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56599x1_2 : Sum (page 56599) 32 32 (-13140) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56599x0_2 : Sum (page 56599) 0 64 3119 := join (a:=0) (n:=32) (m:=32) (z:=16259) (w:=(-13140)) p56599x0_1 p56599x1_2
private theorem p56599x2_3 : Sum (page 56599) 64 32 (-16711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56599x3_4 : Sum (page 56599) 96 3 11119 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56599x2_4 : Sum (page 56599) 64 35 (-5592) := join (a:=64) (n:=32) (m:=3) (z:=(-16711)) (w:=11119) p56599x2_3 p56599x3_4
private theorem p56599x0_4 : Sum (page 56599) 0 99 (-2473) := join (a:=0) (n:=64) (m:=35) (z:=3119) (w:=(-5592)) p56599x0_2 p56599x2_4
private theorem r56599 : Mixed 56599 56600 := rect_one (certify (K:=174) (blocks:=99) (s:=212) (t:=(-2473)) (by decide +kernel) s56599x0_1 p56599x0_4 (by decide +kernel))
private theorem g56599 : Mixed 56600 56611 := from_sparse (skip_interval (n:=11) (w:=0x80e20018080a04358081208) (by decide +kernel))
private theorem s56611x0_1 : Sum (candidate 56611) 1 174 261 := checked (by decide +kernel)
private theorem p56611x0_1 : Sum (page 56611) 0 32 16251 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56611x1_2 : Sum (page 56611) 32 32 (-13214) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56611x0_2 : Sum (page 56611) 0 64 3037 := join (a:=0) (n:=32) (m:=32) (z:=16251) (w:=(-13214)) p56611x0_1 p56611x1_2
private theorem p56611x2_3 : Sum (page 56611) 64 32 (-16689) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56611x3_4 : Sum (page 56611) 96 3 11130 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56611x2_4 : Sum (page 56611) 64 35 (-5559) := join (a:=64) (n:=32) (m:=3) (z:=(-16689)) (w:=11130) p56611x2_3 p56611x3_4
private theorem p56611x0_4 : Sum (page 56611) 0 99 (-2522) := join (a:=0) (n:=64) (m:=35) (z:=3037) (w:=(-5559)) p56611x0_2 p56611x2_4
private theorem r56611 : Mixed 56611 56612 := rect_one (certify (K:=174) (blocks:=99) (s:=261) (t:=(-2522)) (by decide +kernel) s56611x0_1 p56611x0_4 (by decide +kernel))
private theorem g56611 : Mixed 56612 56629 := from_sparse (skip_interval (n:=17) (w:=0x4088080610038085204748081608028080604) (by decide +kernel))
private theorem s56629x0_1 : Sum (candidate 56629) 1 174 256 := checked (by decide +kernel)
private theorem p56629x0_1 : Sum (page 56629) 0 32 16228 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56629x1_2 : Sum (page 56629) 32 32 (-13156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56629x0_2 : Sum (page 56629) 0 64 3072 := join (a:=0) (n:=32) (m:=32) (z:=16228) (w:=(-13156)) p56629x0_1 p56629x1_2
private theorem p56629x2_3 : Sum (page 56629) 64 32 (-16716) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56629x3_4 : Sum (page 56629) 96 3 11127 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56629x2_4 : Sum (page 56629) 64 35 (-5589) := join (a:=64) (n:=32) (m:=3) (z:=(-16716)) (w:=11127) p56629x2_3 p56629x3_4
private theorem p56629x0_4 : Sum (page 56629) 0 99 (-2517) := join (a:=0) (n:=64) (m:=35) (z:=3072) (w:=(-5589)) p56629x0_2 p56629x2_4
private theorem r56629 : Mixed 56629 56630 := rect_one (certify (K:=174) (blocks:=99) (s:=256) (t:=(-2517)) (by decide +kernel) s56629x0_1 p56629x0_4 (by decide +kernel))
private theorem g56629 : Mixed 56630 56633 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s56633x0_1 : Sum (candidate 56633) 1 174 253 := checked (by decide +kernel)
private theorem p56633x0_1 : Sum (page 56633) 0 32 16272 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56633x1_2 : Sum (page 56633) 32 32 (-13188) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56633x0_2 : Sum (page 56633) 0 64 3084 := join (a:=0) (n:=32) (m:=32) (z:=16272) (w:=(-13188)) p56633x0_1 p56633x1_2
private theorem p56633x2_3 : Sum (page 56633) 64 32 (-16726) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56633x3_4 : Sum (page 56633) 96 3 11128 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56633x2_4 : Sum (page 56633) 64 35 (-5598) := join (a:=64) (n:=32) (m:=3) (z:=(-16726)) (w:=11128) p56633x2_3 p56633x3_4
private theorem p56633x0_4 : Sum (page 56633) 0 99 (-2514) := join (a:=0) (n:=64) (m:=35) (z:=3084) (w:=(-5598)) p56633x0_2 p56633x2_4
private theorem r56633 : Mixed 56633 56634 := rect_one (certify (K:=174) (blocks:=99) (s:=253) (t:=(-2514)) (by decide +kernel) s56633x0_1 p56633x0_4 (by decide +kernel))
private theorem g56633 : Mixed 56634 56659 := from_sparse (skip_interval (n:=25) (w:=0x21a84012025a8100e02018204a02028100602069001602048100a02) (by decide +kernel))
private theorem s56659x0_1 : Sum (candidate 56659) 1 174 178 := checked (by decide +kernel)
private theorem p56659x0_1 : Sum (page 56659) 0 32 16241 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56659x1_2 : Sum (page 56659) 32 32 (-13117) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56659x0_2 : Sum (page 56659) 0 64 3124 := join (a:=0) (n:=32) (m:=32) (z:=16241) (w:=(-13117)) p56659x0_1 p56659x1_2
private theorem p56659x2_3 : Sum (page 56659) 64 32 (-16694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56659x3_4 : Sum (page 56659) 96 3 11131 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56659x2_4 : Sum (page 56659) 64 35 (-5563) := join (a:=64) (n:=32) (m:=3) (z:=(-16694)) (w:=11131) p56659x2_3 p56659x3_4
private theorem p56659x0_4 : Sum (page 56659) 0 99 (-2439) := join (a:=0) (n:=64) (m:=35) (z:=3124) (w:=(-5563)) p56659x0_2 p56659x2_4
private theorem r56659 : Mixed 56659 56660 := rect_one (certify (K:=174) (blocks:=99) (s:=178) (t:=(-2439)) (by decide +kernel) s56659x0_1 p56659x0_4 (by decide +kernel))
private theorem g56659 : Mixed 56660 56663 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s56663x0_1 : Sum (candidate 56663) 1 174 131 := checked (by decide +kernel)
private theorem p56663x0_1 : Sum (page 56663) 0 32 16259 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56663x1_2 : Sum (page 56663) 32 32 (-13083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56663x0_2 : Sum (page 56663) 0 64 3176 := join (a:=0) (n:=32) (m:=32) (z:=16259) (w:=(-13083)) p56663x0_1 p56663x1_2
private theorem p56663x2_3 : Sum (page 56663) 64 32 (-16706) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56663x3_4 : Sum (page 56663) 96 3 11138 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56663x2_4 : Sum (page 56663) 64 35 (-5568) := join (a:=64) (n:=32) (m:=3) (z:=(-16706)) (w:=11138) p56663x2_3 p56663x3_4
private theorem p56663x0_4 : Sum (page 56663) 0 99 (-2392) := join (a:=0) (n:=64) (m:=35) (z:=3176) (w:=(-5568)) p56663x0_2 p56663x2_4
private theorem r56663 : Mixed 56663 56664 := rect_one (certify (K:=174) (blocks:=99) (s:=131) (t:=(-2392)) (by decide +kernel) s56663x0_1 p56663x0_4 (by decide +kernel))
private theorem g56663 : Mixed 56664 56671 := from_sparse (skip_interval (n:=7) (w:=0x87a04018080a08) (by decide +kernel))
private theorem s56671x0_1 : Sum (candidate 56671) 1 174 109 := checked (by decide +kernel)
private theorem p56671x0_1 : Sum (page 56671) 0 32 16256 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56671x1_2 : Sum (page 56671) 32 32 (-13044) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56671x0_2 : Sum (page 56671) 0 64 3212 := join (a:=0) (n:=32) (m:=32) (z:=16256) (w:=(-13044)) p56671x0_1 p56671x1_2
private theorem p56671x2_3 : Sum (page 56671) 64 32 (-16718) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56671x3_4 : Sum (page 56671) 96 3 11136 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56671x2_4 : Sum (page 56671) 64 35 (-5582) := join (a:=64) (n:=32) (m:=3) (z:=(-16718)) (w:=11136) p56671x2_3 p56671x3_4
private theorem p56671x0_4 : Sum (page 56671) 0 99 (-2370) := join (a:=0) (n:=64) (m:=35) (z:=3212) (w:=(-5582)) p56671x0_2 p56671x2_4
private theorem r56671 : Mixed 56671 56672 := rect_one (certify (K:=174) (blocks:=99) (s:=109) (t:=(-2370)) (by decide +kernel) s56671x0_1 p56671x0_4 (by decide +kernel))
private theorem g56671 : Mixed 56672 56681 := from_sparse (skip_interval (n:=9) (w:=0x8018093a040c8083620) (by decide +kernel))
private theorem s56681x0_1 : Sum (candidate 56681) 1 174 99 := checked (by decide +kernel)
private theorem p56681x0_1 : Sum (page 56681) 0 32 16263 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56681x1_2 : Sum (page 56681) 32 32 (-13004) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56681x0_2 : Sum (page 56681) 0 64 3259 := join (a:=0) (n:=32) (m:=32) (z:=16263) (w:=(-13004)) p56681x0_1 p56681x1_2
private theorem p56681x2_3 : Sum (page 56681) 64 32 (-16744) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56681x3_4 : Sum (page 56681) 96 3 11125 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56681x2_4 : Sum (page 56681) 64 35 (-5619) := join (a:=64) (n:=32) (m:=3) (z:=(-16744)) (w:=11125) p56681x2_3 p56681x3_4
private theorem p56681x0_4 : Sum (page 56681) 0 99 (-2360) := join (a:=0) (n:=64) (m:=35) (z:=3259) (w:=(-5619)) p56681x0_2 p56681x2_4
private theorem r56681 : Mixed 56681 56682 := rect_one (certify (K:=174) (blocks:=99) (s:=99) (t:=(-2360)) (by decide +kernel) s56681x0_1 p56681x0_4 (by decide +kernel))
private theorem g56681 : Mixed 56682 56687 := from_sparse (skip_interval (n:=5) (w:=0x2018101602) (by decide +kernel))
private theorem s56687x0_1 : Sum (candidate 56687) 1 174 52 := checked (by decide +kernel)
private theorem p56687x0_1 : Sum (page 56687) 0 32 16252 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56687x1_2 : Sum (page 56687) 32 32 (-12984) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56687x0_2 : Sum (page 56687) 0 64 3268 := join (a:=0) (n:=32) (m:=32) (z:=16252) (w:=(-12984)) p56687x0_1 p56687x1_2
private theorem p56687x2_3 : Sum (page 56687) 64 32 (-16702) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56687x3_4 : Sum (page 56687) 96 3 11121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56687x2_4 : Sum (page 56687) 64 35 (-5581) := join (a:=64) (n:=32) (m:=3) (z:=(-16702)) (w:=11121) p56687x2_3 p56687x3_4
private theorem p56687x0_4 : Sum (page 56687) 0 99 (-2313) := join (a:=0) (n:=64) (m:=35) (z:=3268) (w:=(-5581)) p56687x0_2 p56687x2_4
private theorem r56687 : Mixed 56687 56688 := rect_one (certify (K:=174) (blocks:=99) (s:=52) (t:=(-2313)) (by decide +kernel) s56687x0_1 p56687x0_4 (by decide +kernel))
private theorem g56687 : Mixed 56688 56701 := from_sparse (skip_interval (n:=13) (w:=0x41d808060802808620404808a610) (by decide +kernel))
private theorem s56701x0_1 : Sum (candidate 56701) 1 173 80 := checked (by decide +kernel)
private theorem p56701x0_1 : Sum (page 56701) 0 32 16188 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56701x1_2 : Sum (page 56701) 32 32 (-12976) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56701x0_2 : Sum (page 56701) 0 64 3212 := join (a:=0) (n:=32) (m:=32) (z:=16188) (w:=(-12976)) p56701x0_1 p56701x1_2
private theorem p56701x2_3 : Sum (page 56701) 64 32 (-16660) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56701x3_4 : Sum (page 56701) 96 3 11120 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56701x2_4 : Sum (page 56701) 64 35 (-5540) := join (a:=64) (n:=32) (m:=3) (z:=(-16660)) (w:=11120) p56701x2_3 p56701x3_4
private theorem p56701x0_4 : Sum (page 56701) 0 99 (-2328) := join (a:=0) (n:=64) (m:=35) (z:=3212) (w:=(-5540)) p56701x0_2 p56701x2_4
private theorem r56701 : Mixed 56701 56702 := rect_one (certify (K:=173) (blocks:=99) (s:=80) (t:=(-2328)) (by decide +kernel) s56701x0_1 p56701x0_4 (by decide +kernel))
private theorem g56701 : Mixed 56702 56711 := from_sparse (skip_interval (n:=9) (w:=0x2048100e0202a000602) (by decide +kernel))
private theorem s56711x0_1 : Sum (candidate 56711) 1 173 114 := checked (by decide +kernel)
private theorem p56711x0_1 : Sum (page 56711) 0 32 16208 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56711x1_2 : Sum (page 56711) 32 32 (-13024) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56711x0_2 : Sum (page 56711) 0 64 3184 := join (a:=0) (n:=32) (m:=32) (z:=16208) (w:=(-13024)) p56711x0_1 p56711x1_2
private theorem p56711x2_3 : Sum (page 56711) 64 32 (-16656) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56711x3_4 : Sum (page 56711) 96 3 11110 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56711x2_4 : Sum (page 56711) 64 35 (-5546) := join (a:=64) (n:=32) (m:=3) (z:=(-16656)) (w:=11110) p56711x2_3 p56711x3_4
private theorem p56711x0_4 : Sum (page 56711) 0 99 (-2362) := join (a:=0) (n:=64) (m:=35) (z:=3184) (w:=(-5546)) p56711x0_2 p56711x2_4
private theorem r56711 : Mixed 56711 56712 := rect_one (certify (K:=173) (blocks:=99) (s:=114) (t:=(-2362)) (by decide +kernel) s56711x0_1 p56711x0_4 (by decide +kernel))
private theorem g56711 : Mixed 56712 56713 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s56713x0_1 : Sum (candidate 56713) 1 173 121 := checked (by decide +kernel)
private theorem p56713x0_1 : Sum (page 56713) 0 32 16202 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56713x1_2 : Sum (page 56713) 32 32 (-13019) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56713x0_2 : Sum (page 56713) 0 64 3183 := join (a:=0) (n:=32) (m:=32) (z:=16202) (w:=(-13019)) p56713x0_1 p56713x1_2
private theorem p56713x2_3 : Sum (page 56713) 64 32 (-16658) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56713x3_4 : Sum (page 56713) 96 3 11106 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56713x2_4 : Sum (page 56713) 64 35 (-5552) := join (a:=64) (n:=32) (m:=3) (z:=(-16658)) (w:=11106) p56713x2_3 p56713x3_4
private theorem p56713x0_4 : Sum (page 56713) 0 99 (-2369) := join (a:=0) (n:=64) (m:=35) (z:=3183) (w:=(-5552)) p56713x0_2 p56713x2_4
private theorem r56713 : Mixed 56713 56714 := rect_one (certify (K:=173) (blocks:=99) (s:=121) (t:=(-2369)) (by decide +kernel) s56713x0_1 p56713x0_4 (by decide +kernel))
private theorem g56713 : Mixed 56714 56731 := from_sparse (skip_interval (n:=17) (w:=0x20882036020c8110602018401a02158100602) (by decide +kernel))
private theorem s56731x0_1 : Sum (candidate 56731) 1 173 169 := checked (by decide +kernel)
private theorem p56731x0_1 : Sum (page 56731) 0 32 16249 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56731x1_2 : Sum (page 56731) 32 32 (-13093) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56731x0_2 : Sum (page 56731) 0 64 3156 := join (a:=0) (n:=32) (m:=32) (z:=16249) (w:=(-13093)) p56731x0_1 p56731x1_2
private theorem p56731x2_3 : Sum (page 56731) 64 32 (-16671) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56731x3_4 : Sum (page 56731) 96 3 11098 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56731x2_4 : Sum (page 56731) 64 35 (-5573) := join (a:=64) (n:=32) (m:=3) (z:=(-16671)) (w:=11098) p56731x2_3 p56731x3_4
private theorem p56731x0_4 : Sum (page 56731) 0 99 (-2417) := join (a:=0) (n:=64) (m:=35) (z:=3156) (w:=(-5573)) p56731x0_2 p56731x2_4
private theorem r56731 : Mixed 56731 56732 := rect_one (certify (K:=173) (blocks:=99) (s:=169) (t:=(-2417)) (by decide +kernel) s56731x0_1 p56731x0_4 (by decide +kernel))
private theorem g56731 : Mixed 56732 56737 := from_sparse (skip_interval (n:=5) (w:=0x20028080604) (by decide +kernel))
private theorem s56737x0_1 : Sum (candidate 56737) 1 173 173 := checked (by decide +kernel)
private theorem p56737x0_1 : Sum (page 56737) 0 32 16239 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56737x1_2 : Sum (page 56737) 32 32 (-13090) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56737x0_2 : Sum (page 56737) 0 64 3149 := join (a:=0) (n:=32) (m:=32) (z:=16239) (w:=(-13090)) p56737x0_1 p56737x1_2
private theorem p56737x2_3 : Sum (page 56737) 64 32 (-16671) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56737x3_4 : Sum (page 56737) 96 3 11101 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56737x2_4 : Sum (page 56737) 64 35 (-5570) := join (a:=64) (n:=32) (m:=3) (z:=(-16671)) (w:=11101) p56737x2_3 p56737x3_4
private theorem p56737x0_4 : Sum (page 56737) 0 99 (-2421) := join (a:=0) (n:=64) (m:=35) (z:=3149) (w:=(-5570)) p56737x0_2 p56737x2_4
private theorem r56737 : Mixed 56737 56738 := rect_one (certify (K:=173) (blocks:=99) (s:=173) (t:=(-2421)) (by decide +kernel) s56737x0_1 p56737x0_4 (by decide +kernel))
private theorem g56737 : Mixed 56738 56747 := from_sparse (skip_interval (n:=9) (w:=0x20482166020b8100602) (by decide +kernel))
private theorem s56747x0_1 : Sum (candidate 56747) 1 173 164 := checked (by decide +kernel)
private theorem p56747x0_1 : Sum (page 56747) 0 32 16206 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56747x1_2 : Sum (page 56747) 32 32 (-13099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56747x0_2 : Sum (page 56747) 0 64 3107 := join (a:=0) (n:=32) (m:=32) (z:=16206) (w:=(-13099)) p56747x0_1 p56747x1_2
private theorem p56747x2_3 : Sum (page 56747) 64 32 (-16626) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56747x3_4 : Sum (page 56747) 96 3 11107 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56747x2_4 : Sum (page 56747) 64 35 (-5519) := join (a:=64) (n:=32) (m:=3) (z:=(-16626)) (w:=11107) p56747x2_3 p56747x3_4
private theorem p56747x0_4 : Sum (page 56747) 0 99 (-2412) := join (a:=0) (n:=64) (m:=35) (z:=3107) (w:=(-5519)) p56747x0_2 p56747x2_4
private theorem r56747 : Mixed 56747 56748 := rect_one (certify (K:=173) (blocks:=99) (s:=164) (t:=(-2412)) (by decide +kernel) s56747x0_1 p56747x0_4 (by decide +kernel))
private theorem g56747 : Mixed 56748 56767 := from_sparse (skip_interval (n:=19) (w:=0x80a04048083e08698080604028082610018080e04) (by decide +kernel))
private theorem s56767x0_1 : Sum (candidate 56767) 1 173 238 := checked (by decide +kernel)
private theorem p56767x0_1 : Sum (page 56767) 0 32 16204 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56767x1_2 : Sum (page 56767) 32 32 (-13132) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56767x0_2 : Sum (page 56767) 0 64 3072 := join (a:=0) (n:=32) (m:=32) (z:=16204) (w:=(-13132)) p56767x0_1 p56767x1_2
private theorem p56767x2_3 : Sum (page 56767) 64 32 (-16658) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56767x3_4 : Sum (page 56767) 96 3 11100 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56767x2_4 : Sum (page 56767) 64 35 (-5558) := join (a:=64) (n:=32) (m:=3) (z:=(-16658)) (w:=11100) p56767x2_3 p56767x3_4
private theorem p56767x0_4 : Sum (page 56767) 0 99 (-2486) := join (a:=0) (n:=64) (m:=35) (z:=3072) (w:=(-5558)) p56767x0_2 p56767x2_4
private theorem r56767 : Mixed 56767 56768 := rect_one (certify (K:=173) (blocks:=99) (s:=238) (t:=(-2486)) (by decide +kernel) s56767x0_1 p56767x0_4 (by decide +kernel))
private theorem g56767 : Mixed 56768 56773 := from_sparse (skip_interval (n:=5) (w:=0x4058080640) (by decide +kernel))
private theorem s56773x0_1 : Sum (candidate 56773) 1 173 230 := checked (by decide +kernel)
private theorem p56773x0_1 : Sum (page 56773) 0 32 16234 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56773x1_2 : Sum (page 56773) 32 32 (-13151) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56773x0_2 : Sum (page 56773) 0 64 3083 := join (a:=0) (n:=32) (m:=32) (z:=16234) (w:=(-13151)) p56773x0_1 p56773x1_2
private theorem p56773x2_3 : Sum (page 56773) 64 32 (-16656) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56773x3_4 : Sum (page 56773) 96 3 11095 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56773x2_4 : Sum (page 56773) 64 35 (-5561) := join (a:=64) (n:=32) (m:=3) (z:=(-16656)) (w:=11095) p56773x2_3 p56773x3_4
private theorem p56773x0_4 : Sum (page 56773) 0 99 (-2478) := join (a:=0) (n:=64) (m:=35) (z:=3083) (w:=(-5561)) p56773x0_2 p56773x2_4
private theorem r56773 : Mixed 56773 56774 := rect_one (certify (K:=173) (blocks:=99) (s:=230) (t:=(-2478)) (by decide +kernel) s56773x0_1 p56773x0_4 (by decide +kernel))
private theorem g56773 : Mixed 56774 56779 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s56779x0_1 : Sum (candidate 56779) 1 173 240 := checked (by decide +kernel)
private theorem p56779x0_1 : Sum (page 56779) 0 32 16194 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56779x1_2 : Sum (page 56779) 32 32 (-13108) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56779x0_2 : Sum (page 56779) 0 64 3086 := join (a:=0) (n:=32) (m:=32) (z:=16194) (w:=(-13108)) p56779x0_1 p56779x1_2
private theorem p56779x2_3 : Sum (page 56779) 64 32 (-16662) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56779x3_4 : Sum (page 56779) 96 3 11088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56779x2_4 : Sum (page 56779) 64 35 (-5574) := join (a:=64) (n:=32) (m:=3) (z:=(-16662)) (w:=11088) p56779x2_3 p56779x3_4
private theorem p56779x0_4 : Sum (page 56779) 0 99 (-2488) := join (a:=0) (n:=64) (m:=35) (z:=3086) (w:=(-5574)) p56779x0_2 p56779x2_4
private theorem r56779 : Mixed 56779 56780 := rect_one (certify (K:=173) (blocks:=99) (s:=240) (t:=(-2488)) (by decide +kernel) s56779x0_1 p56779x0_4 (by decide +kernel))
private theorem g56779 : Mixed 56780 56783 := from_sparse (skip_interval (n:=3) (w:=0x8a204) (by decide +kernel))
private theorem s56783x0_1 : Sum (candidate 56783) 1 173 208 := checked (by decide +kernel)
private theorem p56783x0_1 : Sum (page 56783) 0 32 16158 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56783x1_2 : Sum (page 56783) 32 32 (-13056) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56783x0_2 : Sum (page 56783) 0 64 3102 := join (a:=0) (n:=32) (m:=32) (z:=16158) (w:=(-13056)) p56783x0_1 p56783x1_2
private theorem p56783x2_3 : Sum (page 56783) 64 32 (-16646) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56783x3_4 : Sum (page 56783) 96 3 11088 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56783x2_4 : Sum (page 56783) 64 35 (-5558) := join (a:=64) (n:=32) (m:=3) (z:=(-16646)) (w:=11088) p56783x2_3 p56783x3_4
private theorem p56783x0_4 : Sum (page 56783) 0 99 (-2456) := join (a:=0) (n:=64) (m:=35) (z:=3102) (w:=(-5558)) p56783x0_2 p56783x2_4
private theorem r56783 : Mixed 56783 56784 := rect_one (certify (K:=173) (blocks:=99) (s:=208) (t:=(-2456)) (by decide +kernel) s56783x0_1 p56783x0_4 (by decide +kernel))
private theorem g56783 : Mixed 56784 56807 := from_sparse (skip_interval (n:=23) (w:=0x80604158089e20048081a0402808060818808da04018080a10) (by decide +kernel))
private theorem s56807x0_1 : Sum (candidate 56807) 1 173 214 := checked (by decide +kernel)
private theorem p56807x0_1 : Sum (page 56807) 0 32 16179 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56807x1_2 : Sum (page 56807) 32 32 (-13060) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56807x0_2 : Sum (page 56807) 0 64 3119 := join (a:=0) (n:=32) (m:=32) (z:=16179) (w:=(-13060)) p56807x0_1 p56807x1_2
private theorem p56807x2_3 : Sum (page 56807) 64 32 (-16651) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56807x3_4 : Sum (page 56807) 96 3 11070 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56807x2_4 : Sum (page 56807) 64 35 (-5581) := join (a:=64) (n:=32) (m:=3) (z:=(-16651)) (w:=11070) p56807x2_3 p56807x3_4
private theorem p56807x0_4 : Sum (page 56807) 0 99 (-2462) := join (a:=0) (n:=64) (m:=35) (z:=3119) (w:=(-5581)) p56807x0_2 p56807x2_4
private theorem r56807 : Mixed 56807 56808 := rect_one (certify (K:=173) (blocks:=99) (s:=214) (t:=(-2462)) (by decide +kernel) s56807x0_1 p56807x0_4 (by decide +kernel))
private theorem g56807 : Mixed 56808 56809 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s56809x0_1 : Sum (candidate 56809) 1 173 209 := checked (by decide +kernel)
private theorem p56809x0_1 : Sum (page 56809) 0 32 16180 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56809x1_2 : Sum (page 56809) 32 32 (-13070) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56809x0_2 : Sum (page 56809) 0 64 3110 := join (a:=0) (n:=32) (m:=32) (z:=16180) (w:=(-13070)) p56809x0_1 p56809x1_2
private theorem p56809x2_3 : Sum (page 56809) 64 32 (-16639) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56809x3_4 : Sum (page 56809) 96 3 11072 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56809x2_4 : Sum (page 56809) 64 35 (-5567) := join (a:=64) (n:=32) (m:=3) (z:=(-16639)) (w:=11072) p56809x2_3 p56809x3_4
private theorem p56809x0_4 : Sum (page 56809) 0 99 (-2457) := join (a:=0) (n:=64) (m:=35) (z:=3110) (w:=(-5567)) p56809x0_2 p56809x2_4
private theorem r56809 : Mixed 56809 56810 := rect_one (certify (K:=173) (blocks:=99) (s:=209) (t:=(-2457)) (by decide +kernel) s56809x0_1 p56809x0_4 (by decide +kernel))
private theorem g56809 : Mixed 56810 56813 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s56813x0_1 : Sum (candidate 56813) 1 173 203 := checked (by decide +kernel)
private theorem p56813x0_1 : Sum (page 56813) 0 32 16178 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56813x1_2 : Sum (page 56813) 32 32 (-13057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56813x0_2 : Sum (page 56813) 0 64 3121 := join (a:=0) (n:=32) (m:=32) (z:=16178) (w:=(-13057)) p56813x0_1 p56813x1_2
private theorem p56813x2_3 : Sum (page 56813) 64 32 (-16633) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56813x3_4 : Sum (page 56813) 96 3 11061 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56813x2_4 : Sum (page 56813) 64 35 (-5572) := join (a:=64) (n:=32) (m:=3) (z:=(-16633)) (w:=11061) p56813x2_3 p56813x3_4
private theorem p56813x0_4 : Sum (page 56813) 0 99 (-2451) := join (a:=0) (n:=64) (m:=35) (z:=3121) (w:=(-5572)) p56813x0_2 p56813x2_4
private theorem r56813 : Mixed 56813 56814 := rect_one (certify (K:=173) (blocks:=99) (s:=203) (t:=(-2451)) (by decide +kernel) s56813x0_1 p56813x0_4 (by decide +kernel))
private theorem g56813 : Mixed 56814 56821 := from_sparse (skip_interval (n:=7) (w:=0x100e02048400a02) (by decide +kernel))
private theorem s56821x0_1 : Sum (candidate 56821) 1 173 172 := checked (by decide +kernel)
private theorem p56821x0_1 : Sum (page 56821) 0 32 16220 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56821x1_2 : Sum (page 56821) 32 32 (-13063) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56821x0_2 : Sum (page 56821) 0 64 3157 := join (a:=0) (n:=32) (m:=32) (z:=16220) (w:=(-13063)) p56821x0_1 p56821x1_2
private theorem p56821x2_3 : Sum (page 56821) 64 32 (-16644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56821x3_4 : Sum (page 56821) 96 3 11067 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56821x2_4 : Sum (page 56821) 64 35 (-5577) := join (a:=64) (n:=32) (m:=3) (z:=(-16644)) (w:=11067) p56821x2_3 p56821x3_4
private theorem p56821x0_4 : Sum (page 56821) 0 99 (-2420) := join (a:=0) (n:=64) (m:=35) (z:=3157) (w:=(-5577)) p56821x0_2 p56821x2_4
private theorem r56821 : Mixed 56821 56822 := rect_one (certify (K:=173) (blocks:=99) (s:=172) (t:=(-2420)) (by decide +kernel) s56821x0_1 p56821x0_4 (by decide +kernel))
private theorem g56821 : Mixed 56822 56827 := from_sparse (skip_interval (n:=5) (w:=0x20c8200602) (by decide +kernel))
private theorem s56827x0_1 : Sum (candidate 56827) 1 173 157 := checked (by decide +kernel)
private theorem p56827x0_1 : Sum (page 56827) 0 32 16226 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56827x1_2 : Sum (page 56827) 32 32 (-13075) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56827x0_2 : Sum (page 56827) 0 64 3151 := join (a:=0) (n:=32) (m:=32) (z:=16226) (w:=(-13075)) p56827x0_1 p56827x1_2
private theorem p56827x2_3 : Sum (page 56827) 64 32 (-16615) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56827x3_4 : Sum (page 56827) 96 3 11059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56827x2_4 : Sum (page 56827) 64 35 (-5556) := join (a:=64) (n:=32) (m:=3) (z:=(-16615)) (w:=11059) p56827x2_3 p56827x3_4
private theorem p56827x0_4 : Sum (page 56827) 0 99 (-2405) := join (a:=0) (n:=64) (m:=35) (z:=3151) (w:=(-5556)) p56827x0_2 p56827x2_4
private theorem r56827 : Mixed 56827 56828 := rect_one (certify (K:=173) (blocks:=99) (s:=157) (t:=(-2405)) (by decide +kernel) s56827x0_1 p56827x0_4 (by decide +kernel))
private theorem g56827 : Mixed 56828 56843 := from_sparse (skip_interval (n:=15) (w:=0x806083880816040d8080e6f088080604) (by decide +kernel))
private theorem s56843x0_1 : Sum (candidate 56843) 1 173 124 := checked (by decide +kernel)
private theorem p56843x0_1 : Sum (page 56843) 0 32 16190 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56843x1_2 : Sum (page 56843) 32 32 (-13059) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56843x0_2 : Sum (page 56843) 0 64 3131 := join (a:=0) (n:=32) (m:=32) (z:=16190) (w:=(-13059)) p56843x0_1 p56843x1_2
private theorem p56843x2_3 : Sum (page 56843) 64 32 (-16571) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56843x3_4 : Sum (page 56843) 96 3 11068 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56843x2_4 : Sum (page 56843) 64 35 (-5503) := join (a:=64) (n:=32) (m:=3) (z:=(-16571)) (w:=11068) p56843x2_3 p56843x3_4
private theorem p56843x0_4 : Sum (page 56843) 0 99 (-2372) := join (a:=0) (n:=64) (m:=35) (z:=3131) (w:=(-5503)) p56843x0_2 p56843x2_4
private theorem r56843 : Mixed 56843 56844 := rect_one (certify (K:=173) (blocks:=99) (s:=124) (t:=(-2372)) (by decide +kernel) s56843x0_1 p56843x0_4 (by decide +kernel))
private theorem g56843 : Mixed 56844 56857 := from_sparse (skip_interval (n:=13) (w:=0x8028081204458081a10018080a04) (by decide +kernel))
private theorem s56857x0_1 : Sum (candidate 56857) 1 173 151 := checked (by decide +kernel)
private theorem p56857x0_1 : Sum (page 56857) 0 32 16218 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56857x1_2 : Sum (page 56857) 32 32 (-13081) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56857x0_2 : Sum (page 56857) 0 64 3137 := join (a:=0) (n:=32) (m:=32) (z:=16218) (w:=(-13081)) p56857x0_1 p56857x1_2
private theorem p56857x2_3 : Sum (page 56857) 64 32 (-16592) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56857x3_4 : Sum (page 56857) 96 3 11056 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56857x2_4 : Sum (page 56857) 64 35 (-5536) := join (a:=64) (n:=32) (m:=3) (z:=(-16592)) (w:=11056) p56857x2_3 p56857x3_4
private theorem p56857x0_4 : Sum (page 56857) 0 99 (-2399) := join (a:=0) (n:=64) (m:=35) (z:=3137) (w:=(-5536)) p56857x0_2 p56857x2_4
private theorem r56857 : Mixed 56857 56858 := rect_one (certify (K:=173) (blocks:=99) (s:=151) (t:=(-2399)) (by decide +kernel) s56857x0_1 p56857x0_4 (by decide +kernel))
private theorem g56857 : Mixed 56858 56873 := from_sparse (skip_interval (n:=15) (w:=0x2012020e810260201880ca02038100602) (by decide +kernel))
private theorem s56873x0_1 : Sum (candidate 56873) 1 173 166 := checked (by decide +kernel)
private theorem p56873x0_1 : Sum (page 56873) 0 32 16200 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56873x1_2 : Sum (page 56873) 32 32 (-13041) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56873x0_2 : Sum (page 56873) 0 64 3159 := join (a:=0) (n:=32) (m:=32) (z:=16200) (w:=(-13041)) p56873x0_1 p56873x1_2
private theorem p56873x2_3 : Sum (page 56873) 64 32 (-16632) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56873x3_4 : Sum (page 56873) 96 3 11059 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56873x2_4 : Sum (page 56873) 64 35 (-5573) := join (a:=64) (n:=32) (m:=3) (z:=(-16632)) (w:=11059) p56873x2_3 p56873x3_4
private theorem p56873x0_4 : Sum (page 56873) 0 99 (-2414) := join (a:=0) (n:=64) (m:=35) (z:=3159) (w:=(-5573)) p56873x0_2 p56873x2_4
private theorem r56873 : Mixed 56873 56874 := rect_one (certify (K:=173) (blocks:=99) (s:=166) (t:=(-2414)) (by decide +kernel) s56873x0_1 p56873x0_4 (by decide +kernel))
private theorem g56873 : Mixed 56874 56891 := from_sparse (skip_interval (n:=17) (w:=0x20d8214602028100602058402e0201810b602) (by decide +kernel))
private theorem s56891x0_1 : Sum (candidate 56891) 1 173 164 := checked (by decide +kernel)
private theorem p56891x0_1 : Sum (page 56891) 0 32 16131 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56891x1_2 : Sum (page 56891) 32 32 (-12966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56891x0_2 : Sum (page 56891) 0 64 3165 := join (a:=0) (n:=32) (m:=32) (z:=16131) (w:=(-12966)) p56891x0_1 p56891x1_2
private theorem p56891x2_3 : Sum (page 56891) 64 32 (-16629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56891x3_4 : Sum (page 56891) 96 3 11052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56891x2_4 : Sum (page 56891) 64 35 (-5577) := join (a:=64) (n:=32) (m:=3) (z:=(-16629)) (w:=11052) p56891x2_3 p56891x3_4
private theorem p56891x0_4 : Sum (page 56891) 0 99 (-2412) := join (a:=0) (n:=64) (m:=35) (z:=3165) (w:=(-5577)) p56891x0_2 p56891x2_4
private theorem r56891 : Mixed 56891 56892 := rect_one (certify (K:=173) (blocks:=99) (s:=164) (t:=(-2412)) (by decide +kernel) s56891x0_1 p56891x0_4 (by decide +kernel))
private theorem g56891 : Mixed 56892 56893 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s56893x0_1 : Sum (candidate 56893) 1 173 160 := checked (by decide +kernel)
private theorem p56893x0_1 : Sum (page 56893) 0 32 16125 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56893x1_2 : Sum (page 56893) 32 32 (-12962) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56893x0_2 : Sum (page 56893) 0 64 3163 := join (a:=0) (n:=32) (m:=32) (z:=16125) (w:=(-12962)) p56893x0_1 p56893x1_2
private theorem p56893x2_3 : Sum (page 56893) 64 32 (-16623) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56893x3_4 : Sum (page 56893) 96 3 11052 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p56893x2_4 : Sum (page 56893) 64 35 (-5571) := join (a:=64) (n:=32) (m:=3) (z:=(-16623)) (w:=11052) p56893x2_3 p56893x3_4
private theorem p56893x0_4 : Sum (page 56893) 0 99 (-2408) := join (a:=0) (n:=64) (m:=35) (z:=3163) (w:=(-5571)) p56893x0_2 p56893x2_4
private theorem r56893 : Mixed 56893 56894 := rect_one (certify (K:=173) (blocks:=99) (s:=160) (t:=(-2408)) (by decide +kernel) s56893x0_1 p56893x0_4 (by decide +kernel))
private theorem g56893 : Mixed 56894 56897 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem h0_1 : Mixed 56437 56438 := r56437
private theorem h1_2 : Mixed 56438 56443 := g56437
private theorem h2_3 : Mixed 56443 56444 := r56443
private theorem h1_3 : Mixed 56438 56444 := mixed_join (b:=56443) h1_2 h2_3
private theorem h0_3 : Mixed 56437 56444 := mixed_join (b:=56438) h0_1 h1_3
private theorem h3_4 : Mixed 56444 56453 := g56443
private theorem h4_5 : Mixed 56453 56454 := r56453
private theorem h5_6 : Mixed 56454 56467 := g56453
private theorem h4_6 : Mixed 56453 56467 := mixed_join (b:=56454) h4_5 h5_6
private theorem h3_6 : Mixed 56444 56467 := mixed_join (b:=56453) h3_4 h4_6
private theorem h0_6 : Mixed 56437 56467 := mixed_join (b:=56444) h0_3 h3_6
private theorem h6_7 : Mixed 56467 56468 := r56467
private theorem h7_8 : Mixed 56468 56473 := g56467
private theorem h8_9 : Mixed 56473 56474 := r56473
private theorem h7_9 : Mixed 56468 56474 := mixed_join (b:=56473) h7_8 h8_9
private theorem h6_9 : Mixed 56467 56474 := mixed_join (b:=56468) h6_7 h7_9
private theorem h9_10 : Mixed 56474 56477 := g56473
private theorem h10_11 : Mixed 56477 56478 := r56477
private theorem h11_12 : Mixed 56478 56479 := g56477
private theorem h10_12 : Mixed 56477 56479 := mixed_join (b:=56478) h10_11 h11_12
private theorem h9_12 : Mixed 56474 56479 := mixed_join (b:=56477) h9_10 h10_12
private theorem h6_12 : Mixed 56467 56479 := mixed_join (b:=56474) h6_9 h9_12
private theorem h0_12 : Mixed 56437 56479 := mixed_join (b:=56467) h0_6 h6_12
private theorem h12_13 : Mixed 56479 56480 := r56479
private theorem h13_14 : Mixed 56480 56489 := g56479
private theorem h14_15 : Mixed 56489 56490 := r56489
private theorem h13_15 : Mixed 56480 56490 := mixed_join (b:=56489) h13_14 h14_15
private theorem h12_15 : Mixed 56479 56490 := mixed_join (b:=56480) h12_13 h13_15
private theorem h15_16 : Mixed 56490 56501 := g56489
private theorem h16_17 : Mixed 56501 56502 := r56501
private theorem h17_18 : Mixed 56502 56503 := g56501
private theorem h16_18 : Mixed 56501 56503 := mixed_join (b:=56502) h16_17 h17_18
private theorem h15_18 : Mixed 56490 56503 := mixed_join (b:=56501) h15_16 h16_18
private theorem h12_18 : Mixed 56479 56503 := mixed_join (b:=56490) h12_15 h15_18
private theorem h18_19 : Mixed 56503 56504 := r56503
private theorem h19_20 : Mixed 56504 56509 := g56503
private theorem h20_21 : Mixed 56509 56510 := r56509
private theorem h19_21 : Mixed 56504 56510 := mixed_join (b:=56509) h19_20 h20_21
private theorem h18_21 : Mixed 56503 56510 := mixed_join (b:=56504) h18_19 h19_21
private theorem h21_22 : Mixed 56510 56519 := g56509
private theorem h22_23 : Mixed 56519 56520 := r56519
private theorem h23_24 : Mixed 56520 56527 := g56519
private theorem h22_24 : Mixed 56519 56527 := mixed_join (b:=56520) h22_23 h23_24
private theorem h21_24 : Mixed 56510 56527 := mixed_join (b:=56519) h21_22 h22_24
private theorem h18_24 : Mixed 56503 56527 := mixed_join (b:=56510) h18_21 h21_24
private theorem h12_24 : Mixed 56479 56527 := mixed_join (b:=56503) h12_18 h18_24
private theorem h0_24 : Mixed 56437 56527 := mixed_join (b:=56479) h0_12 h12_24
private theorem h24_25 : Mixed 56527 56528 := r56527
private theorem h25_26 : Mixed 56528 56531 := g56527
private theorem h26_27 : Mixed 56531 56532 := r56531
private theorem h25_27 : Mixed 56528 56532 := mixed_join (b:=56531) h25_26 h26_27
private theorem h24_27 : Mixed 56527 56532 := mixed_join (b:=56528) h24_25 h25_27
private theorem h27_28 : Mixed 56532 56533 := g56531
private theorem h28_29 : Mixed 56533 56534 := r56533
private theorem h29_30 : Mixed 56534 56543 := g56533
private theorem h28_30 : Mixed 56533 56543 := mixed_join (b:=56534) h28_29 h29_30
private theorem h27_30 : Mixed 56532 56543 := mixed_join (b:=56533) h27_28 h28_30
private theorem h24_30 : Mixed 56527 56543 := mixed_join (b:=56532) h24_27 h27_30
private theorem h30_31 : Mixed 56543 56544 := r56543
private theorem h31_32 : Mixed 56544 56569 := g56543
private theorem h32_33 : Mixed 56569 56570 := r56569
private theorem h31_33 : Mixed 56544 56570 := mixed_join (b:=56569) h31_32 h32_33
private theorem h30_33 : Mixed 56543 56570 := mixed_join (b:=56544) h30_31 h31_33
private theorem h33_34 : Mixed 56570 56591 := g56569
private theorem h34_35 : Mixed 56591 56592 := r56591
private theorem h35_36 : Mixed 56592 56597 := g56591
private theorem h34_36 : Mixed 56591 56597 := mixed_join (b:=56592) h34_35 h35_36
private theorem h33_36 : Mixed 56570 56597 := mixed_join (b:=56591) h33_34 h34_36
private theorem h30_36 : Mixed 56543 56597 := mixed_join (b:=56570) h30_33 h33_36
private theorem h24_36 : Mixed 56527 56597 := mixed_join (b:=56543) h24_30 h30_36
private theorem h36_37 : Mixed 56597 56598 := r56597
private theorem h37_38 : Mixed 56598 56599 := g56597
private theorem h38_39 : Mixed 56599 56600 := r56599
private theorem h37_39 : Mixed 56598 56600 := mixed_join (b:=56599) h37_38 h38_39
private theorem h36_39 : Mixed 56597 56600 := mixed_join (b:=56598) h36_37 h37_39
private theorem h39_40 : Mixed 56600 56611 := g56599
private theorem h40_41 : Mixed 56611 56612 := r56611
private theorem h41_42 : Mixed 56612 56629 := g56611
private theorem h40_42 : Mixed 56611 56629 := mixed_join (b:=56612) h40_41 h41_42
private theorem h39_42 : Mixed 56600 56629 := mixed_join (b:=56611) h39_40 h40_42
private theorem h36_42 : Mixed 56597 56629 := mixed_join (b:=56600) h36_39 h39_42
private theorem h42_43 : Mixed 56629 56630 := r56629
private theorem h43_44 : Mixed 56630 56633 := g56629
private theorem h44_45 : Mixed 56633 56634 := r56633
private theorem h43_45 : Mixed 56630 56634 := mixed_join (b:=56633) h43_44 h44_45
private theorem h42_45 : Mixed 56629 56634 := mixed_join (b:=56630) h42_43 h43_45
private theorem h45_46 : Mixed 56634 56659 := g56633
private theorem h46_47 : Mixed 56659 56660 := r56659
private theorem h47_48 : Mixed 56660 56663 := g56659
private theorem h46_48 : Mixed 56659 56663 := mixed_join (b:=56660) h46_47 h47_48
private theorem h45_48 : Mixed 56634 56663 := mixed_join (b:=56659) h45_46 h46_48
private theorem h42_48 : Mixed 56629 56663 := mixed_join (b:=56634) h42_45 h45_48
private theorem h36_48 : Mixed 56597 56663 := mixed_join (b:=56629) h36_42 h42_48
private theorem h24_48 : Mixed 56527 56663 := mixed_join (b:=56597) h24_36 h36_48
private theorem h0_48 : Mixed 56437 56663 := mixed_join (b:=56527) h0_24 h24_48
private theorem h48_49 : Mixed 56663 56664 := r56663
private theorem h49_50 : Mixed 56664 56671 := g56663
private theorem h50_51 : Mixed 56671 56672 := r56671
private theorem h49_51 : Mixed 56664 56672 := mixed_join (b:=56671) h49_50 h50_51
private theorem h48_51 : Mixed 56663 56672 := mixed_join (b:=56664) h48_49 h49_51
private theorem h51_52 : Mixed 56672 56681 := g56671
private theorem h52_53 : Mixed 56681 56682 := r56681
private theorem h53_54 : Mixed 56682 56687 := g56681
private theorem h52_54 : Mixed 56681 56687 := mixed_join (b:=56682) h52_53 h53_54
private theorem h51_54 : Mixed 56672 56687 := mixed_join (b:=56681) h51_52 h52_54
private theorem h48_54 : Mixed 56663 56687 := mixed_join (b:=56672) h48_51 h51_54
private theorem h54_55 : Mixed 56687 56688 := r56687
private theorem h55_56 : Mixed 56688 56701 := g56687
private theorem h56_57 : Mixed 56701 56702 := r56701
private theorem h55_57 : Mixed 56688 56702 := mixed_join (b:=56701) h55_56 h56_57
private theorem h54_57 : Mixed 56687 56702 := mixed_join (b:=56688) h54_55 h55_57
private theorem h57_58 : Mixed 56702 56711 := g56701
private theorem h58_59 : Mixed 56711 56712 := r56711
private theorem h59_60 : Mixed 56712 56713 := g56711
private theorem h58_60 : Mixed 56711 56713 := mixed_join (b:=56712) h58_59 h59_60
private theorem h57_60 : Mixed 56702 56713 := mixed_join (b:=56711) h57_58 h58_60
private theorem h54_60 : Mixed 56687 56713 := mixed_join (b:=56702) h54_57 h57_60
private theorem h48_60 : Mixed 56663 56713 := mixed_join (b:=56687) h48_54 h54_60
private theorem h60_61 : Mixed 56713 56714 := r56713
private theorem h61_62 : Mixed 56714 56731 := g56713
private theorem h62_63 : Mixed 56731 56732 := r56731
private theorem h61_63 : Mixed 56714 56732 := mixed_join (b:=56731) h61_62 h62_63
private theorem h60_63 : Mixed 56713 56732 := mixed_join (b:=56714) h60_61 h61_63
private theorem h63_64 : Mixed 56732 56737 := g56731
private theorem h64_65 : Mixed 56737 56738 := r56737
private theorem h65_66 : Mixed 56738 56747 := g56737
private theorem h64_66 : Mixed 56737 56747 := mixed_join (b:=56738) h64_65 h65_66
private theorem h63_66 : Mixed 56732 56747 := mixed_join (b:=56737) h63_64 h64_66
private theorem h60_66 : Mixed 56713 56747 := mixed_join (b:=56732) h60_63 h63_66
private theorem h66_67 : Mixed 56747 56748 := r56747
private theorem h67_68 : Mixed 56748 56767 := g56747
private theorem h68_69 : Mixed 56767 56768 := r56767
private theorem h67_69 : Mixed 56748 56768 := mixed_join (b:=56767) h67_68 h68_69
private theorem h66_69 : Mixed 56747 56768 := mixed_join (b:=56748) h66_67 h67_69
private theorem h69_70 : Mixed 56768 56773 := g56767
private theorem h70_71 : Mixed 56773 56774 := r56773
private theorem h71_72 : Mixed 56774 56779 := g56773
private theorem h70_72 : Mixed 56773 56779 := mixed_join (b:=56774) h70_71 h71_72
private theorem h69_72 : Mixed 56768 56779 := mixed_join (b:=56773) h69_70 h70_72
private theorem h66_72 : Mixed 56747 56779 := mixed_join (b:=56768) h66_69 h69_72
private theorem h60_72 : Mixed 56713 56779 := mixed_join (b:=56747) h60_66 h66_72
private theorem h48_72 : Mixed 56663 56779 := mixed_join (b:=56713) h48_60 h60_72
private theorem h72_73 : Mixed 56779 56780 := r56779
private theorem h73_74 : Mixed 56780 56783 := g56779
private theorem h74_75 : Mixed 56783 56784 := r56783
private theorem h73_75 : Mixed 56780 56784 := mixed_join (b:=56783) h73_74 h74_75
private theorem h72_75 : Mixed 56779 56784 := mixed_join (b:=56780) h72_73 h73_75
private theorem h75_76 : Mixed 56784 56807 := g56783
private theorem h76_77 : Mixed 56807 56808 := r56807
private theorem h77_78 : Mixed 56808 56809 := g56807
private theorem h76_78 : Mixed 56807 56809 := mixed_join (b:=56808) h76_77 h77_78
private theorem h75_78 : Mixed 56784 56809 := mixed_join (b:=56807) h75_76 h76_78
private theorem h72_78 : Mixed 56779 56809 := mixed_join (b:=56784) h72_75 h75_78
private theorem h78_79 : Mixed 56809 56810 := r56809
private theorem h79_80 : Mixed 56810 56813 := g56809
private theorem h80_81 : Mixed 56813 56814 := r56813
private theorem h79_81 : Mixed 56810 56814 := mixed_join (b:=56813) h79_80 h80_81
private theorem h78_81 : Mixed 56809 56814 := mixed_join (b:=56810) h78_79 h79_81
private theorem h81_82 : Mixed 56814 56821 := g56813
private theorem h82_83 : Mixed 56821 56822 := r56821
private theorem h83_84 : Mixed 56822 56827 := g56821
private theorem h82_84 : Mixed 56821 56827 := mixed_join (b:=56822) h82_83 h83_84
private theorem h81_84 : Mixed 56814 56827 := mixed_join (b:=56821) h81_82 h82_84
private theorem h78_84 : Mixed 56809 56827 := mixed_join (b:=56814) h78_81 h81_84
private theorem h72_84 : Mixed 56779 56827 := mixed_join (b:=56809) h72_78 h78_84
private theorem h84_85 : Mixed 56827 56828 := r56827
private theorem h85_86 : Mixed 56828 56843 := g56827
private theorem h86_87 : Mixed 56843 56844 := r56843
private theorem h85_87 : Mixed 56828 56844 := mixed_join (b:=56843) h85_86 h86_87
private theorem h84_87 : Mixed 56827 56844 := mixed_join (b:=56828) h84_85 h85_87
private theorem h87_88 : Mixed 56844 56857 := g56843
private theorem h88_89 : Mixed 56857 56858 := r56857
private theorem h89_90 : Mixed 56858 56873 := g56857
private theorem h88_90 : Mixed 56857 56873 := mixed_join (b:=56858) h88_89 h89_90
private theorem h87_90 : Mixed 56844 56873 := mixed_join (b:=56857) h87_88 h88_90
private theorem h84_90 : Mixed 56827 56873 := mixed_join (b:=56844) h84_87 h87_90
private theorem h90_91 : Mixed 56873 56874 := r56873
private theorem h91_92 : Mixed 56874 56891 := g56873
private theorem h92_93 : Mixed 56891 56892 := r56891
private theorem h91_93 : Mixed 56874 56892 := mixed_join (b:=56891) h91_92 h92_93
private theorem h90_93 : Mixed 56873 56892 := mixed_join (b:=56874) h90_91 h91_93
private theorem h93_94 : Mixed 56892 56893 := g56891
private theorem h94_95 : Mixed 56893 56894 := r56893
private theorem h95_96 : Mixed 56894 56897 := g56893
private theorem h94_96 : Mixed 56893 56897 := mixed_join (b:=56894) h94_95 h95_96
private theorem h93_96 : Mixed 56892 56897 := mixed_join (b:=56893) h93_94 h94_96
private theorem h90_96 : Mixed 56873 56897 := mixed_join (b:=56892) h90_93 h93_96
private theorem h84_96 : Mixed 56827 56897 := mixed_join (b:=56873) h84_90 h90_96
private theorem h72_96 : Mixed 56779 56897 := mixed_join (b:=56827) h72_84 h84_96
private theorem h48_96 : Mixed 56663 56897 := mixed_join (b:=56779) h48_72 h72_96
private theorem h0_96 : Mixed 56437 56897 := mixed_join (b:=56663) h0_48 h48_96
public theorem rows : Mixed 56437 56897 := h0_96
end ButheNumeric.Rect.RectGroup121
