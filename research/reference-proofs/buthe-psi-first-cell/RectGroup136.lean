module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup136
private theorem s64283x0_1 : Sum (candidate 64283) 1 163 (-594) := checked (by decide +kernel)
private theorem p64283x0_1 : Sum (page 64283) 0 32 14367 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64283x1_2 : Sum (page 64283) 32 32 (-11589) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64283x2_3 : Sum (page 64283) 64 29 (-19787) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64283x1_3 : Sum (page 64283) 32 61 (-31376) := join (a:=32) (n:=32) (m:=29) (z:=(-11589)) (w:=(-19787)) p64283x1_2 p64283x2_3
private theorem p64283x0_3 : Sum (page 64283) 0 93 (-17009) := join (a:=0) (n:=32) (m:=61) (z:=14367) (w:=(-31376)) p64283x0_1 p64283x1_3
private theorem r64283 : Mixed 64283 64284 := rect_one (certify (K:=163) (blocks:=93) (s:=(-594)) (t:=(-17009)) (by decide +kernel) s64283x0_1 p64283x0_3 (by decide +kernel))
private theorem g64283 : Mixed 64284 64301 := from_sparse (skip_interval (n:=17) (w:=0x401808e208028080604778086a200d8080a04) (by decide +kernel))
private theorem s64301x0_1 : Sum (candidate 64301) 1 163 (-572) := checked (by decide +kernel)
private theorem p64301x0_1 : Sum (page 64301) 0 32 14340 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64301x1_2 : Sum (page 64301) 32 32 (-11594) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64301x2_3 : Sum (page 64301) 64 29 (-19777) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64301x1_3 : Sum (page 64301) 32 61 (-31371) := join (a:=32) (n:=32) (m:=29) (z:=(-11594)) (w:=(-19777)) p64301x1_2 p64301x2_3
private theorem p64301x0_3 : Sum (page 64301) 0 93 (-17031) := join (a:=0) (n:=32) (m:=61) (z:=14340) (w:=(-31371)) p64301x0_1 p64301x1_3
private theorem r64301 : Mixed 64301 64302 := rect_one (certify (K:=163) (blocks:=93) (s:=(-572)) (t:=(-17031)) (by decide +kernel) s64301x0_1 p64301x0_3 (by decide +kernel))
private theorem g64301 : Mixed 64302 64303 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s64303x0_1 : Sum (candidate 64303) 1 163 (-596) := checked (by decide +kernel)
private theorem p64303x0_1 : Sum (page 64303) 0 32 14336 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64303x1_2 : Sum (page 64303) 32 32 (-11580) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64303x2_3 : Sum (page 64303) 64 29 (-19763) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64303x1_3 : Sum (page 64303) 32 61 (-31343) := join (a:=32) (n:=32) (m:=29) (z:=(-11580)) (w:=(-19763)) p64303x1_2 p64303x2_3
private theorem p64303x0_3 : Sum (page 64303) 0 93 (-17007) := join (a:=0) (n:=32) (m:=61) (z:=14336) (w:=(-31343)) p64303x0_1 p64303x1_3
private theorem r64303 : Mixed 64303 64304 := rect_one (certify (K:=163) (blocks:=93) (s:=(-596)) (t:=(-17007)) (by decide +kernel) s64303x0_1 p64303x0_3 (by decide +kernel))
private theorem g64303 : Mixed 64304 64319 := from_sparse (skip_interval (n:=15) (w:=0x80604028089208018080e04358081210) (by decide +kernel))
private theorem s64319x0_1 : Sum (candidate 64319) 1 163 (-602) := checked (by decide +kernel)
private theorem p64319x0_1 : Sum (page 64319) 0 32 14293 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64319x1_2 : Sum (page 64319) 32 32 (-11541) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64319x2_3 : Sum (page 64319) 64 29 (-19753) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64319x1_3 : Sum (page 64319) 32 61 (-31294) := join (a:=32) (n:=32) (m:=29) (z:=(-11541)) (w:=(-19753)) p64319x1_2 p64319x2_3
private theorem p64319x0_3 : Sum (page 64319) 0 93 (-17001) := join (a:=0) (n:=32) (m:=61) (z:=14293) (w:=(-31294)) p64319x0_1 p64319x1_3
private theorem r64319 : Mixed 64319 64320 := rect_one (certify (K:=163) (blocks:=93) (s:=(-602)) (t:=(-17001)) (by decide +kernel) s64319x0_1 p64319x0_3 (by decide +kernel))
private theorem g64319 : Mixed 64320 64327 := from_sparse (skip_interval (n:=7) (w:=0x83204048090640) (by decide +kernel))
private theorem s64327x0_1 : Sum (candidate 64327) 1 163 (-599) := checked (by decide +kernel)
private theorem p64327x0_1 : Sum (page 64327) 0 32 14297 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64327x1_2 : Sum (page 64327) 32 32 (-11555) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64327x2_3 : Sum (page 64327) 64 29 (-19746) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64327x1_3 : Sum (page 64327) 32 61 (-31301) := join (a:=32) (n:=32) (m:=29) (z:=(-11555)) (w:=(-19746)) p64327x1_2 p64327x2_3
private theorem p64327x0_3 : Sum (page 64327) 0 93 (-17004) := join (a:=0) (n:=32) (m:=61) (z:=14297) (w:=(-31301)) p64327x0_1 p64327x1_3
private theorem r64327 : Mixed 64327 64328 := rect_one (certify (K:=163) (blocks:=93) (s:=(-599)) (t:=(-17004)) (by decide +kernel) s64327x0_1 p64327x0_3 (by decide +kernel))
private theorem g64327 : Mixed 64328 64333 := from_sparse (skip_interval (n:=5) (w:=0x40b8080608) (by decide +kernel))
private theorem s64333x0_1 : Sum (candidate 64333) 1 163 (-587) := checked (by decide +kernel)
private theorem p64333x0_1 : Sum (page 64333) 0 32 14289 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64333x1_2 : Sum (page 64333) 32 32 (-11535) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64333x2_3 : Sum (page 64333) 64 29 (-19770) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64333x1_3 : Sum (page 64333) 32 61 (-31305) := join (a:=32) (n:=32) (m:=29) (z:=(-11535)) (w:=(-19770)) p64333x1_2 p64333x2_3
private theorem p64333x0_3 : Sum (page 64333) 0 93 (-17016) := join (a:=0) (n:=32) (m:=61) (z:=14289) (w:=(-31305)) p64333x0_1 p64333x1_3
private theorem r64333 : Mixed 64333 64334 := rect_one (certify (K:=163) (blocks:=93) (s:=(-587)) (t:=(-17016)) (by decide +kernel) s64333x0_1 p64333x0_3 (by decide +kernel))
private theorem g64333 : Mixed 64334 64373 := from_sparse (skip_interval (n:=39) (w:=0x1006021d8417e02018101a02058201202458100a02018800e02728100602028205e020d8101602188400602) (by decide +kernel))
private theorem s64373x0_1 : Sum (candidate 64373) 1 163 (-569) := checked (by decide +kernel)
private theorem p64373x0_1 : Sum (page 64373) 0 32 14284 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64373x1_2 : Sum (page 64373) 32 32 (-11554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64373x2_3 : Sum (page 64373) 64 29 (-19764) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64373x1_3 : Sum (page 64373) 32 61 (-31318) := join (a:=32) (n:=32) (m:=29) (z:=(-11554)) (w:=(-19764)) p64373x1_2 p64373x2_3
private theorem p64373x0_3 : Sum (page 64373) 0 93 (-17034) := join (a:=0) (n:=32) (m:=61) (z:=14284) (w:=(-31318)) p64373x0_1 p64373x1_3
private theorem r64373 : Mixed 64373 64374 := rect_one (certify (K:=163) (blocks:=93) (s:=(-569)) (t:=(-17034)) (by decide +kernel) s64373x0_1 p64373x0_3 (by decide +kernel))
private theorem g64373 : Mixed 64374 64381 := from_sparse (skip_interval (n:=7) (w:=0x100e0204820ce02) (by decide +kernel))
private theorem s64381x0_1 : Sum (candidate 64381) 1 163 (-560) := checked (by decide +kernel)
private theorem p64381x0_1 : Sum (page 64381) 0 32 14306 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64381x1_2 : Sum (page 64381) 32 32 (-11568) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64381x2_3 : Sum (page 64381) 64 29 (-19781) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64381x1_3 : Sum (page 64381) 32 61 (-31349) := join (a:=32) (n:=32) (m:=29) (z:=(-11568)) (w:=(-19781)) p64381x1_2 p64381x2_3
private theorem p64381x0_3 : Sum (page 64381) 0 93 (-17043) := join (a:=0) (n:=32) (m:=61) (z:=14306) (w:=(-31349)) p64381x0_1 p64381x1_3
private theorem r64381 : Mixed 64381 64382 := rect_one (certify (K:=163) (blocks:=93) (s:=(-560)) (t:=(-17043)) (by decide +kernel) s64381x0_1 p64381x0_3 (by decide +kernel))
private theorem g64381 : Mixed 64382 64399 := from_sparse (skip_interval (n:=17) (w:=0x223811e60203820260201810860202a000602) (by decide +kernel))
private theorem s64399x0_1 : Sum (candidate 64399) 1 163 (-683) := checked (by decide +kernel)
private theorem p64399x0_1 : Sum (page 64399) 0 32 14314 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64399x1_2 : Sum (page 64399) 32 32 (-11466) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64399x2_3 : Sum (page 64399) 64 29 (-19768) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64399x1_3 : Sum (page 64399) 32 61 (-31234) := join (a:=32) (n:=32) (m:=29) (z:=(-11466)) (w:=(-19768)) p64399x1_2 p64399x2_3
private theorem p64399x0_3 : Sum (page 64399) 0 93 (-16920) := join (a:=0) (n:=32) (m:=61) (z:=14314) (w:=(-31234)) p64399x0_1 p64399x1_3
private theorem r64399 : Mixed 64399 64400 := rect_one (certify (K:=163) (blocks:=93) (s:=(-683)) (t:=(-16920)) (by decide +kernel) s64399x0_1 p64399x0_3 (by decide +kernel))
private theorem g64399 : Mixed 64400 64403 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s64403x0_1 : Sum (candidate 64403) 1 163 (-673) := checked (by decide +kernel)
private theorem p64403x0_1 : Sum (page 64403) 0 32 14289 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64403x1_2 : Sum (page 64403) 32 32 (-11466) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64403x2_3 : Sum (page 64403) 64 29 (-19753) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64403x1_3 : Sum (page 64403) 32 61 (-31219) := join (a:=32) (n:=32) (m:=29) (z:=(-11466)) (w:=(-19753)) p64403x1_2 p64403x2_3
private theorem p64403x0_3 : Sum (page 64403) 0 93 (-16930) := join (a:=0) (n:=32) (m:=61) (z:=14289) (w:=(-31219)) p64403x0_1 p64403x1_3
private theorem r64403 : Mixed 64403 64404 := rect_one (certify (K:=163) (blocks:=93) (s:=(-673)) (t:=(-16930)) (by decide +kernel) s64403x0_1 p64403x0_3 (by decide +kernel))
private theorem g64403 : Mixed 64404 64433 := from_sparse (skip_interval (n:=29) (w:=0x100480826040580806080b8080e04018084a20028081204148083a08018080a04) (by decide +kernel))
private theorem s64433x0_1 : Sum (candidate 64433) 1 162 (-524) := checked (by decide +kernel)
private theorem p64433x0_1 : Sum (page 64433) 0 32 14299 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64433x1_2 : Sum (page 64433) 32 32 (-11514) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64433x2_3 : Sum (page 64433) 64 29 (-19756) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64433x1_3 : Sum (page 64433) 32 61 (-31270) := join (a:=32) (n:=32) (m:=29) (z:=(-11514)) (w:=(-19756)) p64433x1_2 p64433x2_3
private theorem p64433x0_3 : Sum (page 64433) 0 93 (-16971) := join (a:=0) (n:=32) (m:=61) (z:=14299) (w:=(-31270)) p64433x0_1 p64433x1_3
private theorem r64433 : Mixed 64433 64434 := rect_one (certify (K:=162) (blocks:=93) (s:=(-524)) (t:=(-16971)) (by decide +kernel) s64433x0_1 p64433x0_3 (by decide +kernel))
private theorem g64433 : Mixed 64434 64439 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s64439x0_1 : Sum (candidate 64439) 1 162 (-501) := checked (by decide +kernel)
private theorem p64439x0_1 : Sum (page 64439) 0 32 14271 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64439x1_2 : Sum (page 64439) 32 32 (-11533) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64439x2_3 : Sum (page 64439) 64 29 (-19732) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64439x1_3 : Sum (page 64439) 32 61 (-31265) := join (a:=32) (n:=32) (m:=29) (z:=(-11533)) (w:=(-19732)) p64439x1_2 p64439x2_3
private theorem p64439x0_3 : Sum (page 64439) 0 93 (-16994) := join (a:=0) (n:=32) (m:=61) (z:=14271) (w:=(-31265)) p64439x0_1 p64439x1_3
private theorem r64439 : Mixed 64439 64440 := rect_one (certify (K:=162) (blocks:=93) (s:=(-501)) (t:=(-16994)) (by decide +kernel) s64439x0_1 p64439x0_3 (by decide +kernel))
private theorem g64439 : Mixed 64440 64451 := from_sparse (skip_interval (n:=11) (w:=0x836406f8080a04018081a08) (by decide +kernel))
private theorem s64451x0_1 : Sum (candidate 64451) 1 162 (-511) := checked (by decide +kernel)
private theorem p64451x0_1 : Sum (page 64451) 0 32 14267 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64451x1_2 : Sum (page 64451) 32 32 (-11532) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64451x2_3 : Sum (page 64451) 64 29 (-19719) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64451x1_3 : Sum (page 64451) 32 61 (-31251) := join (a:=32) (n:=32) (m:=29) (z:=(-11532)) (w:=(-19719)) p64451x1_2 p64451x2_3
private theorem p64451x0_3 : Sum (page 64451) 0 93 (-16984) := join (a:=0) (n:=32) (m:=61) (z:=14267) (w:=(-31251)) p64451x0_1 p64451x1_3
private theorem r64451 : Mixed 64451 64452 := rect_one (certify (K:=162) (blocks:=93) (s:=(-511)) (t:=(-16984)) (by decide +kernel) s64451x0_1 p64451x0_3 (by decide +kernel))
private theorem g64451 : Mixed 64452 64453 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s64453x0_1 : Sum (candidate 64453) 1 162 (-510) := checked (by decide +kernel)
private theorem p64453x0_1 : Sum (page 64453) 0 32 14260 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64453x1_2 : Sum (page 64453) 32 32 (-11525) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64453x2_3 : Sum (page 64453) 64 29 (-19720) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64453x1_3 : Sum (page 64453) 32 61 (-31245) := join (a:=32) (n:=32) (m:=29) (z:=(-11525)) (w:=(-19720)) p64453x1_2 p64453x2_3
private theorem p64453x0_3 : Sum (page 64453) 0 93 (-16985) := join (a:=0) (n:=32) (m:=61) (z:=14260) (w:=(-31245)) p64453x0_1 p64453x1_3
private theorem r64453 : Mixed 64453 64454 := rect_one (certify (K:=162) (blocks:=93) (s:=(-510)) (t:=(-16985)) (by decide +kernel) s64453x0_1 p64453x0_3 (by decide +kernel))
private theorem g64453 : Mixed 64454 64483 := from_sparse (skip_interval (n:=29) (w:=0x20888006020381032020182016020b8101202028400e02018109202158200602) (by decide +kernel))
private theorem s64483x0_1 : Sum (candidate 64483) 1 162 (-506) := checked (by decide +kernel)
private theorem p64483x0_1 : Sum (page 64483) 0 32 14276 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64483x1_2 : Sum (page 64483) 32 32 (-11575) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64483x2_3 : Sum (page 64483) 64 29 (-19690) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64483x1_3 : Sum (page 64483) 32 61 (-31265) := join (a:=32) (n:=32) (m:=29) (z:=(-11575)) (w:=(-19690)) p64483x1_2 p64483x2_3
private theorem p64483x0_3 : Sum (page 64483) 0 93 (-16989) := join (a:=0) (n:=32) (m:=61) (z:=14276) (w:=(-31265)) p64483x0_1 p64483x1_3
private theorem r64483 : Mixed 64483 64484 := rect_one (certify (K:=162) (blocks:=93) (s:=(-506)) (t:=(-16989)) (by decide +kernel) s64483x0_1 p64483x0_3 (by decide +kernel))
private theorem g64483 : Mixed 64484 64489 := from_sparse (skip_interval (n:=5) (w:=0x81d8081204) (by decide +kernel))
private theorem s64489x0_1 : Sum (candidate 64489) 1 162 (-519) := checked (by decide +kernel)
private theorem p64489x0_1 : Sum (page 64489) 0 32 14288 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64489x1_2 : Sum (page 64489) 32 32 (-11544) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64489x2_3 : Sum (page 64489) 64 29 (-19720) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64489x1_3 : Sum (page 64489) 32 61 (-31264) := join (a:=32) (n:=32) (m:=29) (z:=(-11544)) (w:=(-19720)) p64489x1_2 p64489x2_3
private theorem p64489x0_3 : Sum (page 64489) 0 93 (-16976) := join (a:=0) (n:=32) (m:=61) (z:=14288) (w:=(-31264)) p64489x0_1 p64489x1_3
private theorem r64489 : Mixed 64489 64490 := rect_one (certify (K:=162) (blocks:=93) (s:=(-519)) (t:=(-16976)) (by decide +kernel) s64489x0_1 p64489x0_3 (by decide +kernel))
private theorem g64489 : Mixed 64490 64499 := from_sparse (skip_interval (n:=9) (w:=0x2018400a023c8100602) (by decide +kernel))
private theorem s64499x0_1 : Sum (candidate 64499) 1 162 (-515) := checked (by decide +kernel)
private theorem p64499x0_1 : Sum (page 64499) 0 32 14256 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64499x1_2 : Sum (page 64499) 32 32 (-11524) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64499x2_3 : Sum (page 64499) 64 29 (-19712) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64499x1_3 : Sum (page 64499) 32 61 (-31236) := join (a:=32) (n:=32) (m:=29) (z:=(-11524)) (w:=(-19712)) p64499x1_2 p64499x2_3
private theorem p64499x0_3 : Sum (page 64499) 0 93 (-16980) := join (a:=0) (n:=32) (m:=61) (z:=14256) (w:=(-31236)) p64499x0_1 p64499x1_3
private theorem r64499 : Mixed 64499 64500 := rect_one (certify (K:=162) (blocks:=93) (s:=(-515)) (t:=(-16980)) (by decide +kernel) s64499x0_1 p64499x0_3 (by decide +kernel))
private theorem g64499 : Mixed 64500 64513 := from_sparse (skip_interval (n:=13) (w:=0x3f0f80806047d8080a080d8086a04) (by decide +kernel))
private theorem s64513x0_1 : Sum (candidate 64513) 1 162 (-539) := checked (by decide +kernel)
private theorem p64513x0_1 : Sum (page 64513) 0 32 14303 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64513x1_2 : Sum (page 64513) 32 32 (-11487) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64513x2_3 : Sum (page 64513) 64 29 (-19772) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64513x1_3 : Sum (page 64513) 32 61 (-31259) := join (a:=32) (n:=32) (m:=29) (z:=(-11487)) (w:=(-19772)) p64513x1_2 p64513x2_3
private theorem p64513x0_3 : Sum (page 64513) 0 93 (-16956) := join (a:=0) (n:=32) (m:=61) (z:=14303) (w:=(-31259)) p64513x0_1 p64513x1_3
private theorem r64513 : Mixed 64513 64514 := rect_one (certify (K:=162) (blocks:=93) (s:=(-539)) (t:=(-16956)) (by decide +kernel) s64513x0_1 p64513x0_3 (by decide +kernel))
private theorem g64513 : Mixed 64514 64553 := from_sparse (skip_interval (n:=39) (w:=0x200602088100e02018802602748101202058200a02018105e025684006020c810e202048200e024a8100602) (by decide +kernel))
private theorem s64553x0_1 : Sum (candidate 64553) 1 162 (-570) := checked (by decide +kernel)
private theorem p64553x0_1 : Sum (page 64553) 0 32 14276 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64553x1_2 : Sum (page 64553) 32 32 (-11479) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64553x2_3 : Sum (page 64553) 64 29 (-19722) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64553x1_3 : Sum (page 64553) 32 61 (-31201) := join (a:=32) (n:=32) (m:=29) (z:=(-11479)) (w:=(-19722)) p64553x1_2 p64553x2_3
private theorem p64553x0_3 : Sum (page 64553) 0 93 (-16925) := join (a:=0) (n:=32) (m:=61) (z:=14276) (w:=(-31201)) p64553x0_1 p64553x1_3
private theorem r64553 : Mixed 64553 64554 := rect_one (certify (K:=162) (blocks:=93) (s:=(-570)) (t:=(-16925)) (by decide +kernel) s64553x0_1 p64553x0_3 (by decide +kernel))
private theorem g64553 : Mixed 64554 64567 := from_sparse (skip_interval (n:=13) (w:=0x2028100602038401602288100a02) (by decide +kernel))
private theorem s64567x0_1 : Sum (candidate 64567) 1 162 (-572) := checked (by decide +kernel)
private theorem p64567x0_1 : Sum (page 64567) 0 32 14249 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64567x1_2 : Sum (page 64567) 32 32 (-11472) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64567x2_3 : Sum (page 64567) 64 29 (-19700) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64567x1_3 : Sum (page 64567) 32 61 (-31172) := join (a:=32) (n:=32) (m:=29) (z:=(-11472)) (w:=(-19700)) p64567x1_2 p64567x2_3
private theorem p64567x0_3 : Sum (page 64567) 0 93 (-16923) := join (a:=0) (n:=32) (m:=61) (z:=14249) (w:=(-31172)) p64567x0_1 p64567x1_3
private theorem r64567 : Mixed 64567 64568 := rect_one (certify (K:=162) (blocks:=93) (s:=(-572)) (t:=(-16923)) (by decide +kernel) s64567x0_1 p64567x0_3 (by decide +kernel))
private theorem g64567 : Mixed 64568 64577 := from_sparse (skip_interval (n:=9) (w:=0x40048083e04068080608) (by decide +kernel))
private theorem s64577x0_1 : Sum (candidate 64577) 1 162 (-560) := checked (by decide +kernel)
private theorem p64577x0_1 : Sum (page 64577) 0 32 14258 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64577x1_2 : Sum (page 64577) 32 32 (-11510) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64577x2_3 : Sum (page 64577) 64 29 (-19683) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64577x1_3 : Sum (page 64577) 32 61 (-31193) := join (a:=32) (n:=32) (m:=29) (z:=(-11510)) (w:=(-19683)) p64577x1_2 p64577x2_3
private theorem p64577x0_3 : Sum (page 64577) 0 93 (-16935) := join (a:=0) (n:=32) (m:=61) (z:=14258) (w:=(-31193)) p64577x0_1 p64577x1_3
private theorem r64577 : Mixed 64577 64578 := rect_one (certify (K:=162) (blocks:=93) (s:=(-560)) (t:=(-16935)) (by decide +kernel) s64577x0_1 p64577x0_3 (by decide +kernel))
private theorem g64577 : Mixed 64578 64579 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s64579x0_1 : Sum (candidate 64579) 1 162 (-553) := checked (by decide +kernel)
private theorem p64579x0_1 : Sum (page 64579) 0 32 14248 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64579x1_2 : Sum (page 64579) 32 32 (-11497) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64579x2_3 : Sum (page 64579) 64 29 (-19693) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64579x1_3 : Sum (page 64579) 32 61 (-31190) := join (a:=32) (n:=32) (m:=29) (z:=(-11497)) (w:=(-19693)) p64579x1_2 p64579x2_3
private theorem p64579x0_3 : Sum (page 64579) 0 93 (-16942) := join (a:=0) (n:=32) (m:=61) (z:=14248) (w:=(-31190)) p64579x0_1 p64579x1_3
private theorem r64579 : Mixed 64579 64580 := rect_one (certify (K:=162) (blocks:=93) (s:=(-553)) (t:=(-16942)) (by decide +kernel) s64579x0_1 p64579x0_3 (by decide +kernel))
private theorem g64579 : Mixed 64580 64591 := from_sparse (skip_interval (n:=11) (w:=0x80e04018080a08088080604) (by decide +kernel))
private theorem s64591x0_1 : Sum (candidate 64591) 1 162 (-580) := checked (by decide +kernel)
private theorem p64591x0_1 : Sum (page 64591) 0 32 14239 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64591x1_2 : Sum (page 64591) 32 32 (-11451) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64591x2_3 : Sum (page 64591) 64 29 (-19703) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64591x1_3 : Sum (page 64591) 32 61 (-31154) := join (a:=32) (n:=32) (m:=29) (z:=(-11451)) (w:=(-19703)) p64591x1_2 p64591x2_3
private theorem p64591x0_3 : Sum (page 64591) 0 93 (-16915) := join (a:=0) (n:=32) (m:=61) (z:=14239) (w:=(-31154)) p64591x0_1 p64591x1_3
private theorem r64591 : Mixed 64591 64592 := rect_one (certify (K:=162) (blocks:=93) (s:=(-580)) (t:=(-16915)) (by decide +kernel) s64591x0_1 p64591x0_3 (by decide +kernel))
private theorem g64591 : Mixed 64592 64601 := from_sparse (skip_interval (n:=9) (w:=0x8018081a04028081210) (by decide +kernel))
private theorem s64601x0_1 : Sum (candidate 64601) 1 162 (-617) := checked (by decide +kernel)
private theorem p64601x0_1 : Sum (page 64601) 0 32 14230 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64601x1_2 : Sum (page 64601) 32 32 (-11426) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64601x2_3 : Sum (page 64601) 64 29 (-19682) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64601x1_3 : Sum (page 64601) 32 61 (-31108) := join (a:=32) (n:=32) (m:=29) (z:=(-11426)) (w:=(-19682)) p64601x1_2 p64601x2_3
private theorem p64601x0_3 : Sum (page 64601) 0 93 (-16878) := join (a:=0) (n:=32) (m:=61) (z:=14230) (w:=(-31108)) p64601x0_1 p64601x1_3
private theorem r64601 : Mixed 64601 64602 := rect_one (certify (K:=162) (blocks:=93) (s:=(-617)) (t:=(-16878)) (by decide +kernel) s64601x0_1 p64601x0_3 (by decide +kernel))
private theorem g64601 : Mixed 64602 64609 := from_sparse (skip_interval (n:=7) (w:=0x802e02018100e02) (by decide +kernel))
private theorem s64609x0_1 : Sum (candidate 64609) 1 162 (-599) := checked (by decide +kernel)
private theorem p64609x0_1 : Sum (page 64609) 0 32 14226 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64609x1_2 : Sum (page 64609) 32 32 (-11464) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64609x2_3 : Sum (page 64609) 64 29 (-19658) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64609x1_3 : Sum (page 64609) 32 61 (-31122) := join (a:=32) (n:=32) (m:=29) (z:=(-11464)) (w:=(-19658)) p64609x1_2 p64609x2_3
private theorem p64609x0_3 : Sum (page 64609) 0 93 (-16896) := join (a:=0) (n:=32) (m:=61) (z:=14226) (w:=(-31122)) p64609x0_1 p64609x1_3
private theorem r64609 : Mixed 64609 64610 := rect_one (certify (K:=162) (blocks:=93) (s:=(-599)) (t:=(-16896)) (by decide +kernel) s64609x0_1 p64609x0_3 (by decide +kernel))
private theorem g64609 : Mixed 64610 64613 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s64613x0_1 : Sum (candidate 64613) 1 162 (-575) := checked (by decide +kernel)
private theorem p64613x0_1 : Sum (page 64613) 0 32 14222 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64613x1_2 : Sum (page 64613) 32 32 (-11507) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64613x2_3 : Sum (page 64613) 64 29 (-19635) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64613x1_3 : Sum (page 64613) 32 61 (-31142) := join (a:=32) (n:=32) (m:=29) (z:=(-11507)) (w:=(-19635)) p64613x1_2 p64613x2_3
private theorem p64613x0_3 : Sum (page 64613) 0 93 (-16920) := join (a:=0) (n:=32) (m:=61) (z:=14222) (w:=(-31142)) p64613x0_1 p64613x1_3
private theorem r64613 : Mixed 64613 64614 := rect_one (certify (K:=162) (blocks:=93) (s:=(-575)) (t:=(-16920)) (by decide +kernel) s64613x0_1 p64613x0_3 (by decide +kernel))
private theorem g64613 : Mixed 64614 64621 := from_sparse (skip_interval (n:=7) (w:=0x116602018200a02) (by decide +kernel))
private theorem s64621x0_1 : Sum (candidate 64621) 1 162 (-580) := checked (by decide +kernel)
private theorem p64621x0_1 : Sum (page 64621) 0 32 14225 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64621x1_2 : Sum (page 64621) 32 32 (-11496) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64621x2_3 : Sum (page 64621) 64 29 (-19644) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64621x1_3 : Sum (page 64621) 32 61 (-31140) := join (a:=32) (n:=32) (m:=29) (z:=(-11496)) (w:=(-19644)) p64621x1_2 p64621x2_3
private theorem p64621x0_3 : Sum (page 64621) 0 93 (-16915) := join (a:=0) (n:=32) (m:=61) (z:=14225) (w:=(-31140)) p64621x0_1 p64621x1_3
private theorem r64621 : Mixed 64621 64622 := rect_one (certify (K:=162) (blocks:=93) (s:=(-580)) (t:=(-16915)) (by decide +kernel) s64621x0_1 p64621x0_3 (by decide +kernel))
private theorem g64621 : Mixed 64622 64627 := from_sparse (skip_interval (n:=5) (w:=0x23e8400602) (by decide +kernel))
private theorem s64627x0_1 : Sum (candidate 64627) 1 162 (-566) := checked (by decide +kernel)
private theorem p64627x0_1 : Sum (page 64627) 0 32 14232 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64627x1_2 : Sum (page 64627) 32 32 (-11491) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64627x2_3 : Sum (page 64627) 64 29 (-19670) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64627x1_3 : Sum (page 64627) 32 61 (-31161) := join (a:=32) (n:=32) (m:=29) (z:=(-11491)) (w:=(-19670)) p64627x1_2 p64627x2_3
private theorem p64627x0_3 : Sum (page 64627) 0 93 (-16929) := join (a:=0) (n:=32) (m:=61) (z:=14232) (w:=(-31161)) p64627x0_1 p64627x1_3
private theorem r64627 : Mixed 64627 64628 := rect_one (certify (K:=162) (blocks:=93) (s:=(-566)) (t:=(-16929)) (by decide +kernel) s64627x0_1 p64627x0_3 (by decide +kernel))
private theorem g64627 : Mixed 64628 64633 := from_sparse (skip_interval (n:=5) (w:=0x8188081204) (by decide +kernel))
private theorem s64633x0_1 : Sum (candidate 64633) 1 162 (-540) := checked (by decide +kernel)
private theorem p64633x0_1 : Sum (page 64633) 0 32 14194 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64633x1_2 : Sum (page 64633) 32 32 (-11488) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64633x2_3 : Sum (page 64633) 64 29 (-19661) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64633x1_3 : Sum (page 64633) 32 61 (-31149) := join (a:=32) (n:=32) (m:=29) (z:=(-11488)) (w:=(-19661)) p64633x1_2 p64633x2_3
private theorem p64633x0_3 : Sum (page 64633) 0 93 (-16955) := join (a:=0) (n:=32) (m:=61) (z:=14194) (w:=(-31149)) p64633x0_1 p64633x1_3
private theorem r64633 : Mixed 64633 64634 := rect_one (certify (K:=162) (blocks:=93) (s:=(-540)) (t:=(-16955)) (by decide +kernel) s64633x0_1 p64633x0_3 (by decide +kernel))
private theorem g64633 : Mixed 64634 64661 := from_sparse (skip_interval (n:=27) (w:=0x100602098400a0201810220206820120202810fe0201a004a02368100602) (by decide +kernel))
private theorem s64661x0_1 : Sum (candidate 64661) 1 162 (-659) := checked (by decide +kernel)
private theorem p64661x0_1 : Sum (page 64661) 0 32 14287 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64661x1_2 : Sum (page 64661) 32 32 (-11456) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64661x2_3 : Sum (page 64661) 64 29 (-19667) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64661x1_3 : Sum (page 64661) 32 61 (-31123) := join (a:=32) (n:=32) (m:=29) (z:=(-11456)) (w:=(-19667)) p64661x1_2 p64661x2_3
private theorem p64661x0_3 : Sum (page 64661) 0 93 (-16836) := join (a:=0) (n:=32) (m:=61) (z:=14287) (w:=(-31123)) p64661x0_1 p64661x1_3
private theorem r64661 : Mixed 64661 64662 := rect_one (certify (K:=162) (blocks:=93) (s:=(-659)) (t:=(-16836)) (by decide +kernel) s64661x0_1 p64661x0_3 (by decide +kernel))
private theorem g64661 : Mixed 64662 64663 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s64663x0_1 : Sum (candidate 64663) 1 162 (-663) := checked (by decide +kernel)
private theorem p64663x0_1 : Sum (page 64663) 0 32 14285 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64663x1_2 : Sum (page 64663) 32 32 (-11445) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64663x2_3 : Sum (page 64663) 64 29 (-19672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64663x1_3 : Sum (page 64663) 32 61 (-31117) := join (a:=32) (n:=32) (m:=29) (z:=(-11445)) (w:=(-19672)) p64663x1_2 p64663x2_3
private theorem p64663x0_3 : Sum (page 64663) 0 93 (-16832) := join (a:=0) (n:=32) (m:=61) (z:=14285) (w:=(-31117)) p64663x0_1 p64663x1_3
private theorem r64663 : Mixed 64663 64664 := rect_one (certify (K:=162) (blocks:=93) (s:=(-663)) (t:=(-16832)) (by decide +kernel) s64663x0_1 p64663x0_3 (by decide +kernel))
private theorem g64663 : Mixed 64664 64667 := from_sparse (skip_interval (n:=3) (w:=0x83608) (by decide +kernel))
private theorem s64667x0_1 : Sum (candidate 64667) 1 162 (-616) := checked (by decide +kernel)
private theorem p64667x0_1 : Sum (page 64667) 0 32 14285 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64667x1_2 : Sum (page 64667) 32 32 (-11470) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64667x2_3 : Sum (page 64667) 64 29 (-19694) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64667x1_3 : Sum (page 64667) 32 61 (-31164) := join (a:=32) (n:=32) (m:=29) (z:=(-11470)) (w:=(-19694)) p64667x1_2 p64667x2_3
private theorem p64667x0_3 : Sum (page 64667) 0 93 (-16879) := join (a:=0) (n:=32) (m:=61) (z:=14285) (w:=(-31164)) p64667x0_1 p64667x1_3
private theorem r64667 : Mixed 64667 64668 := rect_one (certify (K:=162) (blocks:=93) (s:=(-616)) (t:=(-16879)) (by decide +kernel) s64667x0_1 p64667x0_3 (by decide +kernel))
private theorem g64667 : Mixed 64668 64679 := from_sparse (skip_interval (n:=11) (w:=0x806040c8080e20018081604) (by decide +kernel))
private theorem s64679x0_1 : Sum (candidate 64679) 1 162 (-613) := checked (by decide +kernel)
private theorem p64679x0_1 : Sum (page 64679) 0 32 14254 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64679x1_2 : Sum (page 64679) 32 32 (-11421) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64679x2_3 : Sum (page 64679) 64 29 (-19715) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64679x1_3 : Sum (page 64679) 32 61 (-31136) := join (a:=32) (n:=32) (m:=29) (z:=(-11421)) (w:=(-19715)) p64679x1_2 p64679x2_3
private theorem p64679x0_3 : Sum (page 64679) 0 93 (-16882) := join (a:=0) (n:=32) (m:=61) (z:=14254) (w:=(-31136)) p64679x0_1 p64679x1_3
private theorem r64679 : Mixed 64679 64680 := rect_one (certify (K:=162) (blocks:=93) (s:=(-613)) (t:=(-16882)) (by decide +kernel) s64679x0_1 p64679x0_3 (by decide +kernel))
private theorem g64679 : Mixed 64680 64693 := from_sparse (skip_interval (n:=13) (w:=0x4058080610038080a04048088e08) (by decide +kernel))
private theorem s64693x0_1 : Sum (candidate 64693) 1 162 (-633) := checked (by decide +kernel)
private theorem p64693x0_1 : Sum (page 64693) 0 32 14216 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64693x1_2 : Sum (page 64693) 32 32 (-11416) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64693x2_3 : Sum (page 64693) 64 29 (-19662) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64693x1_3 : Sum (page 64693) 32 61 (-31078) := join (a:=32) (n:=32) (m:=29) (z:=(-11416)) (w:=(-19662)) p64693x1_2 p64693x2_3
private theorem p64693x0_3 : Sum (page 64693) 0 93 (-16862) := join (a:=0) (n:=32) (m:=61) (z:=14216) (w:=(-31078)) p64693x0_1 p64693x1_3
private theorem r64693 : Mixed 64693 64694 := rect_one (certify (K:=162) (blocks:=93) (s:=(-633)) (t:=(-16862)) (by decide +kernel) s64693x0_1 p64693x0_3 (by decide +kernel))
private theorem g64693 : Mixed 64694 64709 := from_sparse (skip_interval (n:=15) (w:=0x10060202900b202048102e020f8200602) (by decide +kernel))
private theorem s64709x0_1 : Sum (candidate 64709) 1 162 (-596) := checked (by decide +kernel)
private theorem p64709x0_1 : Sum (page 64709) 0 32 14228 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64709x1_2 : Sum (page 64709) 32 32 (-11480) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64709x2_3 : Sum (page 64709) 64 29 (-19647) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64709x1_3 : Sum (page 64709) 32 61 (-31127) := join (a:=32) (n:=32) (m:=29) (z:=(-11480)) (w:=(-19647)) p64709x1_2 p64709x2_3
private theorem p64709x0_3 : Sum (page 64709) 0 93 (-16899) := join (a:=0) (n:=32) (m:=61) (z:=14228) (w:=(-31127)) p64709x0_1 p64709x1_3
private theorem r64709 : Mixed 64709 64710 := rect_one (certify (K:=162) (blocks:=93) (s:=(-596)) (t:=(-16899)) (by decide +kernel) s64709x0_1 p64709x0_3 (by decide +kernel))
private theorem g64709 : Mixed 64710 64717 := from_sparse (skip_interval (n:=7) (w:=0x100a02018214602) (by decide +kernel))
private theorem s64717x0_1 : Sum (candidate 64717) 1 162 (-548) := checked (by decide +kernel)
private theorem p64717x0_1 : Sum (page 64717) 0 32 14193 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64717x1_2 : Sum (page 64717) 32 32 (-11488) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64717x2_3 : Sum (page 64717) 64 29 (-19652) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64717x1_3 : Sum (page 64717) 32 61 (-31140) := join (a:=32) (n:=32) (m:=29) (z:=(-11488)) (w:=(-19652)) p64717x1_2 p64717x2_3
private theorem p64717x0_3 : Sum (page 64717) 0 93 (-16947) := join (a:=0) (n:=32) (m:=61) (z:=14193) (w:=(-31140)) p64717x0_1 p64717x1_3
private theorem r64717 : Mixed 64717 64718 := rect_one (certify (K:=162) (blocks:=93) (s:=(-548)) (t:=(-16947)) (by decide +kernel) s64717x0_1 p64717x0_3 (by decide +kernel))
private theorem g64717 : Mixed 64718 64747 := from_sparse (skip_interval (n:=29) (w:=0x2028200602328105202048800a020981006021882152020181076021e840a202) (by decide +kernel))
private theorem s64747x0_1 : Sum (candidate 64747) 1 162 (-600) := checked (by decide +kernel)
private theorem p64747x0_1 : Sum (page 64747) 0 32 14238 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64747x1_2 : Sum (page 64747) 32 32 (-11506) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64747x2_3 : Sum (page 64747) 64 29 (-19627) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64747x1_3 : Sum (page 64747) 32 61 (-31133) := join (a:=32) (n:=32) (m:=29) (z:=(-11506)) (w:=(-19627)) p64747x1_2 p64747x2_3
private theorem p64747x0_3 : Sum (page 64747) 0 93 (-16895) := join (a:=0) (n:=32) (m:=61) (z:=14238) (w:=(-31133)) p64747x0_1 p64747x1_3
private theorem r64747 : Mixed 64747 64748 := rect_one (certify (K:=162) (blocks:=93) (s:=(-600)) (t:=(-16895)) (by decide +kernel) s64747x0_1 p64747x0_3 (by decide +kernel))
private theorem g64747 : Mixed 64748 64763 := from_sparse (skip_interval (n:=15) (w:=0x806080f8080e04048081a10248080604) (by decide +kernel))
private theorem s64763x0_1 : Sum (candidate 64763) 1 162 (-606) := checked (by decide +kernel)
private theorem p64763x0_1 : Sum (page 64763) 0 32 14211 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64763x1_2 : Sum (page 64763) 32 32 (-11507) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64763x2_3 : Sum (page 64763) 64 29 (-19593) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64763x1_3 : Sum (page 64763) 32 61 (-31100) := join (a:=32) (n:=32) (m:=29) (z:=(-11507)) (w:=(-19593)) p64763x1_2 p64763x2_3
private theorem p64763x0_3 : Sum (page 64763) 0 93 (-16889) := join (a:=0) (n:=32) (m:=61) (z:=14211) (w:=(-31100)) p64763x0_1 p64763x1_3
private theorem r64763 : Mixed 64763 64764 := rect_one (certify (K:=162) (blocks:=93) (s:=(-606)) (t:=(-16889)) (by decide +kernel) s64763x0_1 p64763x0_3 (by decide +kernel))
private theorem g64763 : Mixed 64764 64781 := from_sparse (skip_interval (n:=17) (w:=0x401809a6080c808360403809defd018080a04) (by decide +kernel))
private theorem s64781x0_1 : Sum (candidate 64781) 1 162 (-625) := checked (by decide +kernel)
private theorem p64781x0_1 : Sum (page 64781) 0 32 14188 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64781x1_2 : Sum (page 64781) 32 32 (-11438) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64781x2_3 : Sum (page 64781) 64 29 (-19620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64781x1_3 : Sum (page 64781) 32 61 (-31058) := join (a:=32) (n:=32) (m:=29) (z:=(-11438)) (w:=(-19620)) p64781x1_2 p64781x2_3
private theorem p64781x0_3 : Sum (page 64781) 0 93 (-16870) := join (a:=0) (n:=32) (m:=61) (z:=14188) (w:=(-31058)) p64781x0_1 p64781x1_3
private theorem r64781 : Mixed 64781 64782 := rect_one (certify (K:=162) (blocks:=93) (s:=(-625)) (t:=(-16870)) (by decide +kernel) s64781x0_1 p64781x0_3 (by decide +kernel))
private theorem g64781 : Mixed 64782 64783 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s64783x0_1 : Sum (candidate 64783) 1 162 (-650) := checked (by decide +kernel)
private theorem p64783x0_1 : Sum (page 64783) 0 32 14197 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64783x1_2 : Sum (page 64783) 32 32 (-11415) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64783x2_3 : Sum (page 64783) 64 29 (-19627) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64783x1_3 : Sum (page 64783) 32 61 (-31042) := join (a:=32) (n:=32) (m:=29) (z:=(-11415)) (w:=(-19627)) p64783x1_2 p64783x2_3
private theorem p64783x0_3 : Sum (page 64783) 0 93 (-16845) := join (a:=0) (n:=32) (m:=61) (z:=14197) (w:=(-31042)) p64783x0_1 p64783x1_3
private theorem r64783 : Mixed 64783 64784 := rect_one (certify (K:=162) (blocks:=93) (s:=(-650)) (t:=(-16845)) (by decide +kernel) s64783x0_1 p64783x0_3 (by decide +kernel))
private theorem g64783 : Mixed 64784 64793 := from_sparse (skip_interval (n:=9) (w:=0x8048088604088080610) (by decide +kernel))
private theorem s64793x0_1 : Sum (candidate 64793) 1 162 (-660) := checked (by decide +kernel)
private theorem p64793x0_1 : Sum (page 64793) 0 32 14224 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64793x1_2 : Sum (page 64793) 32 32 (-11409) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64793x2_3 : Sum (page 64793) 64 29 (-19650) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64793x1_3 : Sum (page 64793) 32 61 (-31059) := join (a:=32) (n:=32) (m:=29) (z:=(-11409)) (w:=(-19650)) p64793x1_2 p64793x2_3
private theorem p64793x0_3 : Sum (page 64793) 0 93 (-16835) := join (a:=0) (n:=32) (m:=61) (z:=14224) (w:=(-31059)) p64793x0_1 p64793x1_3
private theorem r64793 : Mixed 64793 64794 := rect_one (certify (K:=162) (blocks:=93) (s:=(-660)) (t:=(-16835)) (by decide +kernel) s64793x0_1 p64793x0_3 (by decide +kernel))
private theorem g64793 : Mixed 64794 64811 := from_sparse (skip_interval (n:=17) (w:=0x204821ca02028100602058800e02018100a02) (by decide +kernel))
private theorem s64811x0_1 : Sum (candidate 64811) 1 162 (-650) := checked (by decide +kernel)
private theorem p64811x0_1 : Sum (page 64811) 0 32 14213 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64811x1_2 : Sum (page 64811) 32 32 (-11403) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64811x2_3 : Sum (page 64811) 64 29 (-19655) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64811x1_3 : Sum (page 64811) 32 61 (-31058) := join (a:=32) (n:=32) (m:=29) (z:=(-11403)) (w:=(-19655)) p64811x1_2 p64811x2_3
private theorem p64811x0_3 : Sum (page 64811) 0 93 (-16845) := join (a:=0) (n:=32) (m:=61) (z:=14213) (w:=(-31058)) p64811x0_1 p64811x1_3
private theorem r64811 : Mixed 64811 64812 := rect_one (certify (K:=162) (blocks:=93) (s:=(-650)) (t:=(-16845)) (by decide +kernel) s64811x0_1 p64811x0_3 (by decide +kernel))
private theorem g64811 : Mixed 64812 64817 := from_sparse (skip_interval (n:=5) (w:=0x10018080e04) (by decide +kernel))
private theorem s64817x0_1 : Sum (candidate 64817) 1 162 (-656) := checked (by decide +kernel)
private theorem p64817x0_1 : Sum (page 64817) 0 32 14197 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64817x1_2 : Sum (page 64817) 32 32 (-11405) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64817x2_3 : Sum (page 64817) 64 29 (-19631) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64817x1_3 : Sum (page 64817) 32 61 (-31036) := join (a:=32) (n:=32) (m:=29) (z:=(-11405)) (w:=(-19631)) p64817x1_2 p64817x2_3
private theorem p64817x0_3 : Sum (page 64817) 0 93 (-16839) := join (a:=0) (n:=32) (m:=61) (z:=14197) (w:=(-31036)) p64817x0_1 p64817x1_3
private theorem r64817 : Mixed 64817 64818 := rect_one (certify (K:=162) (blocks:=93) (s:=(-656)) (t:=(-16839)) (by decide +kernel) s64817x0_1 p64817x0_3 (by decide +kernel))
private theorem g64817 : Mixed 64818 64849 := from_sparse (skip_interval (n:=31) (w:=0x402602048107a020382006020b8100a02019001a027881036020c8201602018106a02) (by decide +kernel))
private theorem s64849x0_1 : Sum (candidate 64849) 1 161 (-540) := checked (by decide +kernel)
private theorem p64849x0_1 : Sum (page 64849) 0 32 14179 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64849x1_2 : Sum (page 64849) 32 32 (-11421) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64849x2_3 : Sum (page 64849) 64 29 (-19605) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64849x1_3 : Sum (page 64849) 32 61 (-31026) := join (a:=32) (n:=32) (m:=29) (z:=(-11421)) (w:=(-19605)) p64849x1_2 p64849x2_3
private theorem p64849x0_3 : Sum (page 64849) 0 93 (-16847) := join (a:=0) (n:=32) (m:=61) (z:=14179) (w:=(-31026)) p64849x0_1 p64849x1_3
private theorem r64849 : Mixed 64849 64850 := rect_one (certify (K:=161) (blocks:=93) (s:=(-540)) (t:=(-16847)) (by decide +kernel) s64849x0_1 p64849x0_3 (by decide +kernel))
private theorem g64849 : Mixed 64850 64853 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s64853x0_1 : Sum (candidate 64853) 1 161 (-539) := checked (by decide +kernel)
private theorem p64853x0_1 : Sum (page 64853) 0 32 14166 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64853x1_2 : Sum (page 64853) 32 32 (-11421) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64853x2_3 : Sum (page 64853) 64 29 (-19593) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64853x1_3 : Sum (page 64853) 32 61 (-31014) := join (a:=32) (n:=32) (m:=29) (z:=(-11421)) (w:=(-19593)) p64853x1_2 p64853x2_3
private theorem p64853x0_3 : Sum (page 64853) 0 93 (-16848) := join (a:=0) (n:=32) (m:=61) (z:=14166) (w:=(-31014)) p64853x0_1 p64853x1_3
private theorem r64853 : Mixed 64853 64854 := rect_one (certify (K:=161) (blocks:=93) (s:=(-539)) (t:=(-16848)) (by decide +kernel) s64853x0_1 p64853x0_3 (by decide +kernel))
private theorem g64853 : Mixed 64854 64871 := from_sparse (skip_interval (n:=17) (w:=0x2018101602028801202128109e02018200a02) (by decide +kernel))
private theorem s64871x0_1 : Sum (candidate 64871) 1 161 (-484) := checked (by decide +kernel)
private theorem p64871x0_1 : Sum (page 64871) 0 32 14215 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64871x1_2 : Sum (page 64871) 32 32 (-11478) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64871x2_3 : Sum (page 64871) 64 29 (-19640) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64871x1_3 : Sum (page 64871) 32 61 (-31118) := join (a:=32) (n:=32) (m:=29) (z:=(-11478)) (w:=(-19640)) p64871x1_2 p64871x2_3
private theorem p64871x0_3 : Sum (page 64871) 0 93 (-16903) := join (a:=0) (n:=32) (m:=61) (z:=14215) (w:=(-31118)) p64871x0_1 p64871x1_3
private theorem r64871 : Mixed 64871 64872 := rect_one (certify (K:=161) (blocks:=93) (s:=(-484)) (t:=(-16903)) (by decide +kernel) s64871x0_1 p64871x0_3 (by decide +kernel))
private theorem g64871 : Mixed 64872 64877 := from_sparse (skip_interval (n:=5) (w:=0x4018083a08) (by decide +kernel))
private theorem s64877x0_1 : Sum (candidate 64877) 1 161 (-467) := checked (by decide +kernel)
private theorem p64877x0_1 : Sum (page 64877) 0 32 14224 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64877x1_2 : Sum (page 64877) 32 32 (-11502) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64877x2_3 : Sum (page 64877) 64 29 (-19642) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64877x1_3 : Sum (page 64877) 32 61 (-31144) := join (a:=32) (n:=32) (m:=29) (z:=(-11502)) (w:=(-19642)) p64877x1_2 p64877x2_3
private theorem p64877x0_3 : Sum (page 64877) 0 93 (-16920) := join (a:=0) (n:=32) (m:=61) (z:=14224) (w:=(-31144)) p64877x0_1 p64877x1_3
private theorem r64877 : Mixed 64877 64878 := rect_one (certify (K:=161) (blocks:=93) (s:=(-467)) (t:=(-16920)) (by decide +kernel) s64877x0_1 p64877x0_3 (by decide +kernel))
private theorem g64877 : Mixed 64878 64879 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s64879x0_1 : Sum (candidate 64879) 1 163 (-681) := checked (by decide +kernel)
private theorem p64879x0_1 : Sum (page 64879) 0 32 14229 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64879x1_2 : Sum (page 64879) 32 32 (-11496) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64879x2_3 : Sum (page 64879) 64 28 (-13624) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p64879x1_3 : Sum (page 64879) 32 60 (-25120) := join (a:=32) (n:=32) (m:=28) (z:=(-11496)) (w:=(-13624)) p64879x1_2 p64879x2_3
private theorem p64879x0_3 : Sum (page 64879) 0 92 (-10891) := join (a:=0) (n:=32) (m:=60) (z:=14229) (w:=(-25120)) p64879x0_1 p64879x1_3
private theorem r64879 : Mixed 64879 64880 := rect_one (certify (K:=163) (blocks:=92) (s:=(-681)) (t:=(-10891)) (by decide +kernel) s64879x0_1 p64879x0_3 (by decide +kernel))
private theorem g64879 : Mixed 64880 64891 := from_sparse (skip_interval (n:=11) (w:=0x81608018080a0403808b210) (by decide +kernel))
private theorem h0_1 : Mixed 64283 64284 := r64283
private theorem h1_2 : Mixed 64284 64301 := g64283
private theorem h2_3 : Mixed 64301 64302 := r64301
private theorem h1_3 : Mixed 64284 64302 := mixed_join (b:=64301) h1_2 h2_3
private theorem h0_3 : Mixed 64283 64302 := mixed_join (b:=64284) h0_1 h1_3
private theorem h3_4 : Mixed 64302 64303 := g64301
private theorem h4_5 : Mixed 64303 64304 := r64303
private theorem h5_6 : Mixed 64304 64319 := g64303
private theorem h4_6 : Mixed 64303 64319 := mixed_join (b:=64304) h4_5 h5_6
private theorem h3_6 : Mixed 64302 64319 := mixed_join (b:=64303) h3_4 h4_6
private theorem h0_6 : Mixed 64283 64319 := mixed_join (b:=64302) h0_3 h3_6
private theorem h6_7 : Mixed 64319 64320 := r64319
private theorem h7_8 : Mixed 64320 64327 := g64319
private theorem h8_9 : Mixed 64327 64328 := r64327
private theorem h7_9 : Mixed 64320 64328 := mixed_join (b:=64327) h7_8 h8_9
private theorem h6_9 : Mixed 64319 64328 := mixed_join (b:=64320) h6_7 h7_9
private theorem h9_10 : Mixed 64328 64333 := g64327
private theorem h10_11 : Mixed 64333 64334 := r64333
private theorem h11_12 : Mixed 64334 64373 := g64333
private theorem h10_12 : Mixed 64333 64373 := mixed_join (b:=64334) h10_11 h11_12
private theorem h9_12 : Mixed 64328 64373 := mixed_join (b:=64333) h9_10 h10_12
private theorem h6_12 : Mixed 64319 64373 := mixed_join (b:=64328) h6_9 h9_12
private theorem h0_12 : Mixed 64283 64373 := mixed_join (b:=64319) h0_6 h6_12
private theorem h12_13 : Mixed 64373 64374 := r64373
private theorem h13_14 : Mixed 64374 64381 := g64373
private theorem h14_15 : Mixed 64381 64382 := r64381
private theorem h13_15 : Mixed 64374 64382 := mixed_join (b:=64381) h13_14 h14_15
private theorem h12_15 : Mixed 64373 64382 := mixed_join (b:=64374) h12_13 h13_15
private theorem h15_16 : Mixed 64382 64399 := g64381
private theorem h16_17 : Mixed 64399 64400 := r64399
private theorem h17_18 : Mixed 64400 64403 := g64399
private theorem h16_18 : Mixed 64399 64403 := mixed_join (b:=64400) h16_17 h17_18
private theorem h15_18 : Mixed 64382 64403 := mixed_join (b:=64399) h15_16 h16_18
private theorem h12_18 : Mixed 64373 64403 := mixed_join (b:=64382) h12_15 h15_18
private theorem h18_19 : Mixed 64403 64404 := r64403
private theorem h19_20 : Mixed 64404 64433 := g64403
private theorem h20_21 : Mixed 64433 64434 := r64433
private theorem h19_21 : Mixed 64404 64434 := mixed_join (b:=64433) h19_20 h20_21
private theorem h18_21 : Mixed 64403 64434 := mixed_join (b:=64404) h18_19 h19_21
private theorem h21_22 : Mixed 64434 64439 := g64433
private theorem h22_23 : Mixed 64439 64440 := r64439
private theorem h23_24 : Mixed 64440 64451 := g64439
private theorem h22_24 : Mixed 64439 64451 := mixed_join (b:=64440) h22_23 h23_24
private theorem h21_24 : Mixed 64434 64451 := mixed_join (b:=64439) h21_22 h22_24
private theorem h18_24 : Mixed 64403 64451 := mixed_join (b:=64434) h18_21 h21_24
private theorem h12_24 : Mixed 64373 64451 := mixed_join (b:=64403) h12_18 h18_24
private theorem h0_24 : Mixed 64283 64451 := mixed_join (b:=64373) h0_12 h12_24
private theorem h24_25 : Mixed 64451 64452 := r64451
private theorem h25_26 : Mixed 64452 64453 := g64451
private theorem h26_27 : Mixed 64453 64454 := r64453
private theorem h25_27 : Mixed 64452 64454 := mixed_join (b:=64453) h25_26 h26_27
private theorem h24_27 : Mixed 64451 64454 := mixed_join (b:=64452) h24_25 h25_27
private theorem h27_28 : Mixed 64454 64483 := g64453
private theorem h28_29 : Mixed 64483 64484 := r64483
private theorem h29_30 : Mixed 64484 64489 := g64483
private theorem h28_30 : Mixed 64483 64489 := mixed_join (b:=64484) h28_29 h29_30
private theorem h27_30 : Mixed 64454 64489 := mixed_join (b:=64483) h27_28 h28_30
private theorem h24_30 : Mixed 64451 64489 := mixed_join (b:=64454) h24_27 h27_30
private theorem h30_31 : Mixed 64489 64490 := r64489
private theorem h31_32 : Mixed 64490 64499 := g64489
private theorem h32_33 : Mixed 64499 64500 := r64499
private theorem h31_33 : Mixed 64490 64500 := mixed_join (b:=64499) h31_32 h32_33
private theorem h30_33 : Mixed 64489 64500 := mixed_join (b:=64490) h30_31 h31_33
private theorem h33_34 : Mixed 64500 64513 := g64499
private theorem h34_35 : Mixed 64513 64514 := r64513
private theorem h35_36 : Mixed 64514 64553 := g64513
private theorem h34_36 : Mixed 64513 64553 := mixed_join (b:=64514) h34_35 h35_36
private theorem h33_36 : Mixed 64500 64553 := mixed_join (b:=64513) h33_34 h34_36
private theorem h30_36 : Mixed 64489 64553 := mixed_join (b:=64500) h30_33 h33_36
private theorem h24_36 : Mixed 64451 64553 := mixed_join (b:=64489) h24_30 h30_36
private theorem h36_37 : Mixed 64553 64554 := r64553
private theorem h37_38 : Mixed 64554 64567 := g64553
private theorem h38_39 : Mixed 64567 64568 := r64567
private theorem h37_39 : Mixed 64554 64568 := mixed_join (b:=64567) h37_38 h38_39
private theorem h36_39 : Mixed 64553 64568 := mixed_join (b:=64554) h36_37 h37_39
private theorem h39_40 : Mixed 64568 64577 := g64567
private theorem h40_41 : Mixed 64577 64578 := r64577
private theorem h41_42 : Mixed 64578 64579 := g64577
private theorem h40_42 : Mixed 64577 64579 := mixed_join (b:=64578) h40_41 h41_42
private theorem h39_42 : Mixed 64568 64579 := mixed_join (b:=64577) h39_40 h40_42
private theorem h36_42 : Mixed 64553 64579 := mixed_join (b:=64568) h36_39 h39_42
private theorem h42_43 : Mixed 64579 64580 := r64579
private theorem h43_44 : Mixed 64580 64591 := g64579
private theorem h44_45 : Mixed 64591 64592 := r64591
private theorem h43_45 : Mixed 64580 64592 := mixed_join (b:=64591) h43_44 h44_45
private theorem h42_45 : Mixed 64579 64592 := mixed_join (b:=64580) h42_43 h43_45
private theorem h45_46 : Mixed 64592 64601 := g64591
private theorem h46_47 : Mixed 64601 64602 := r64601
private theorem h47_48 : Mixed 64602 64609 := g64601
private theorem h46_48 : Mixed 64601 64609 := mixed_join (b:=64602) h46_47 h47_48
private theorem h45_48 : Mixed 64592 64609 := mixed_join (b:=64601) h45_46 h46_48
private theorem h42_48 : Mixed 64579 64609 := mixed_join (b:=64592) h42_45 h45_48
private theorem h36_48 : Mixed 64553 64609 := mixed_join (b:=64579) h36_42 h42_48
private theorem h24_48 : Mixed 64451 64609 := mixed_join (b:=64553) h24_36 h36_48
private theorem h0_48 : Mixed 64283 64609 := mixed_join (b:=64451) h0_24 h24_48
private theorem h48_49 : Mixed 64609 64610 := r64609
private theorem h49_50 : Mixed 64610 64613 := g64609
private theorem h50_51 : Mixed 64613 64614 := r64613
private theorem h49_51 : Mixed 64610 64614 := mixed_join (b:=64613) h49_50 h50_51
private theorem h48_51 : Mixed 64609 64614 := mixed_join (b:=64610) h48_49 h49_51
private theorem h51_52 : Mixed 64614 64621 := g64613
private theorem h52_53 : Mixed 64621 64622 := r64621
private theorem h53_54 : Mixed 64622 64627 := g64621
private theorem h52_54 : Mixed 64621 64627 := mixed_join (b:=64622) h52_53 h53_54
private theorem h51_54 : Mixed 64614 64627 := mixed_join (b:=64621) h51_52 h52_54
private theorem h48_54 : Mixed 64609 64627 := mixed_join (b:=64614) h48_51 h51_54
private theorem h54_55 : Mixed 64627 64628 := r64627
private theorem h55_56 : Mixed 64628 64633 := g64627
private theorem h56_57 : Mixed 64633 64634 := r64633
private theorem h55_57 : Mixed 64628 64634 := mixed_join (b:=64633) h55_56 h56_57
private theorem h54_57 : Mixed 64627 64634 := mixed_join (b:=64628) h54_55 h55_57
private theorem h57_58 : Mixed 64634 64661 := g64633
private theorem h58_59 : Mixed 64661 64662 := r64661
private theorem h59_60 : Mixed 64662 64663 := g64661
private theorem h58_60 : Mixed 64661 64663 := mixed_join (b:=64662) h58_59 h59_60
private theorem h57_60 : Mixed 64634 64663 := mixed_join (b:=64661) h57_58 h58_60
private theorem h54_60 : Mixed 64627 64663 := mixed_join (b:=64634) h54_57 h57_60
private theorem h48_60 : Mixed 64609 64663 := mixed_join (b:=64627) h48_54 h54_60
private theorem h60_61 : Mixed 64663 64664 := r64663
private theorem h61_62 : Mixed 64664 64667 := g64663
private theorem h62_63 : Mixed 64667 64668 := r64667
private theorem h61_63 : Mixed 64664 64668 := mixed_join (b:=64667) h61_62 h62_63
private theorem h60_63 : Mixed 64663 64668 := mixed_join (b:=64664) h60_61 h61_63
private theorem h63_64 : Mixed 64668 64679 := g64667
private theorem h64_65 : Mixed 64679 64680 := r64679
private theorem h65_66 : Mixed 64680 64693 := g64679
private theorem h64_66 : Mixed 64679 64693 := mixed_join (b:=64680) h64_65 h65_66
private theorem h63_66 : Mixed 64668 64693 := mixed_join (b:=64679) h63_64 h64_66
private theorem h60_66 : Mixed 64663 64693 := mixed_join (b:=64668) h60_63 h63_66
private theorem h66_67 : Mixed 64693 64694 := r64693
private theorem h67_68 : Mixed 64694 64709 := g64693
private theorem h68_69 : Mixed 64709 64710 := r64709
private theorem h67_69 : Mixed 64694 64710 := mixed_join (b:=64709) h67_68 h68_69
private theorem h66_69 : Mixed 64693 64710 := mixed_join (b:=64694) h66_67 h67_69
private theorem h69_70 : Mixed 64710 64717 := g64709
private theorem h70_71 : Mixed 64717 64718 := r64717
private theorem h71_72 : Mixed 64718 64747 := g64717
private theorem h70_72 : Mixed 64717 64747 := mixed_join (b:=64718) h70_71 h71_72
private theorem h69_72 : Mixed 64710 64747 := mixed_join (b:=64717) h69_70 h70_72
private theorem h66_72 : Mixed 64693 64747 := mixed_join (b:=64710) h66_69 h69_72
private theorem h60_72 : Mixed 64663 64747 := mixed_join (b:=64693) h60_66 h66_72
private theorem h48_72 : Mixed 64609 64747 := mixed_join (b:=64663) h48_60 h60_72
private theorem h72_73 : Mixed 64747 64748 := r64747
private theorem h73_74 : Mixed 64748 64763 := g64747
private theorem h74_75 : Mixed 64763 64764 := r64763
private theorem h73_75 : Mixed 64748 64764 := mixed_join (b:=64763) h73_74 h74_75
private theorem h72_75 : Mixed 64747 64764 := mixed_join (b:=64748) h72_73 h73_75
private theorem h75_76 : Mixed 64764 64781 := g64763
private theorem h76_77 : Mixed 64781 64782 := r64781
private theorem h77_78 : Mixed 64782 64783 := g64781
private theorem h76_78 : Mixed 64781 64783 := mixed_join (b:=64782) h76_77 h77_78
private theorem h75_78 : Mixed 64764 64783 := mixed_join (b:=64781) h75_76 h76_78
private theorem h72_78 : Mixed 64747 64783 := mixed_join (b:=64764) h72_75 h75_78
private theorem h78_79 : Mixed 64783 64784 := r64783
private theorem h79_80 : Mixed 64784 64793 := g64783
private theorem h80_81 : Mixed 64793 64794 := r64793
private theorem h79_81 : Mixed 64784 64794 := mixed_join (b:=64793) h79_80 h80_81
private theorem h78_81 : Mixed 64783 64794 := mixed_join (b:=64784) h78_79 h79_81
private theorem h81_82 : Mixed 64794 64811 := g64793
private theorem h82_83 : Mixed 64811 64812 := r64811
private theorem h83_84 : Mixed 64812 64817 := g64811
private theorem h82_84 : Mixed 64811 64817 := mixed_join (b:=64812) h82_83 h83_84
private theorem h81_84 : Mixed 64794 64817 := mixed_join (b:=64811) h81_82 h82_84
private theorem h78_84 : Mixed 64783 64817 := mixed_join (b:=64794) h78_81 h81_84
private theorem h72_84 : Mixed 64747 64817 := mixed_join (b:=64783) h72_78 h78_84
private theorem h84_85 : Mixed 64817 64818 := r64817
private theorem h85_86 : Mixed 64818 64849 := g64817
private theorem h86_87 : Mixed 64849 64850 := r64849
private theorem h85_87 : Mixed 64818 64850 := mixed_join (b:=64849) h85_86 h86_87
private theorem h84_87 : Mixed 64817 64850 := mixed_join (b:=64818) h84_85 h85_87
private theorem h87_88 : Mixed 64850 64853 := g64849
private theorem h88_89 : Mixed 64853 64854 := r64853
private theorem h89_90 : Mixed 64854 64871 := g64853
private theorem h88_90 : Mixed 64853 64871 := mixed_join (b:=64854) h88_89 h89_90
private theorem h87_90 : Mixed 64850 64871 := mixed_join (b:=64853) h87_88 h88_90
private theorem h84_90 : Mixed 64817 64871 := mixed_join (b:=64850) h84_87 h87_90
private theorem h90_91 : Mixed 64871 64872 := r64871
private theorem h91_92 : Mixed 64872 64877 := g64871
private theorem h92_93 : Mixed 64877 64878 := r64877
private theorem h91_93 : Mixed 64872 64878 := mixed_join (b:=64877) h91_92 h92_93
private theorem h90_93 : Mixed 64871 64878 := mixed_join (b:=64872) h90_91 h91_93
private theorem h93_94 : Mixed 64878 64879 := g64877
private theorem h94_95 : Mixed 64879 64880 := r64879
private theorem h95_96 : Mixed 64880 64891 := g64879
private theorem h94_96 : Mixed 64879 64891 := mixed_join (b:=64880) h94_95 h95_96
private theorem h93_96 : Mixed 64878 64891 := mixed_join (b:=64879) h93_94 h94_96
private theorem h90_96 : Mixed 64871 64891 := mixed_join (b:=64878) h90_93 h93_96
private theorem h84_96 : Mixed 64817 64891 := mixed_join (b:=64871) h84_90 h90_96
private theorem h72_96 : Mixed 64747 64891 := mixed_join (b:=64817) h72_84 h84_96
private theorem h48_96 : Mixed 64609 64891 := mixed_join (b:=64747) h48_72 h72_96
private theorem h0_96 : Mixed 64283 64891 := mixed_join (b:=64609) h0_48 h48_96
public theorem rows : Mixed 64283 64891 := h0_96
end ButheNumeric.Rect.RectGroup136
