module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup047
private theorem s19373x0_1 : Sum (candidate 19373) 1 192 416 := checked (by decide +kernel)
private theorem s19373x1_2 : Sum (candidate 19373) 193 106 (-177) := checked (by decide +kernel)
private theorem s19373x0_2 : Sum (candidate 19373) 1 298 239 := join (a:=1) (n:=192) (m:=106) (z:=416) (w:=(-177)) s19373x0_1 s19373x1_2
private theorem p19373x0_1 : Sum (page 19373) 0 32 47546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19373x1_2 : Sum (page 19373) 32 32 (-38274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19373x2_3 : Sum (page 19373) 64 32 (-48903) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19373x1_3 : Sum (page 19373) 32 64 (-87177) := join (a:=32) (n:=32) (m:=32) (z:=(-38274)) (w:=(-48903)) p19373x1_2 p19373x2_3
private theorem p19373x0_3 : Sum (page 19373) 0 96 (-39631) := join (a:=0) (n:=32) (m:=64) (z:=47546) (w:=(-87177)) p19373x0_1 p19373x1_3
private theorem p19373x3_4 : Sum (page 19373) 96 32 34773 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19373x4_5 : Sum (page 19373) 128 32 5091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19373x5_6 : Sum (page 19373) 160 9 23965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19373x4_6 : Sum (page 19373) 128 41 29056 := join (a:=128) (n:=32) (m:=9) (z:=5091) (w:=23965) p19373x4_5 p19373x5_6
private theorem p19373x3_6 : Sum (page 19373) 96 73 63829 := join (a:=96) (n:=32) (m:=41) (z:=34773) (w:=29056) p19373x3_4 p19373x4_6
private theorem p19373x0_6 : Sum (page 19373) 0 169 24198 := join (a:=0) (n:=96) (m:=73) (z:=(-39631)) (w:=63829) p19373x0_3 p19373x3_6
private theorem r19373 : Mixed 19373 19374 := rect_one (certify (K:=298) (blocks:=169) (s:=239) (t:=24198) (by decide +kernel) s19373x0_2 p19373x0_6 (by decide +kernel))
private theorem g19373 : Mixed 19374 19379 := from_sparse (skip_interval (n:=5) (w:=0x2048403e02) (by decide +kernel))
private theorem s19379x0_1 : Sum (candidate 19379) 1 192 528 := checked (by decide +kernel)
private theorem s19379x1_2 : Sum (candidate 19379) 193 106 (-148) := checked (by decide +kernel)
private theorem s19379x0_2 : Sum (candidate 19379) 1 298 380 := join (a:=1) (n:=192) (m:=106) (z:=528) (w:=(-148)) s19379x0_1 s19379x1_2
private theorem p19379x0_1 : Sum (page 19379) 0 32 47532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19379x1_2 : Sum (page 19379) 32 32 (-38387) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19379x2_3 : Sum (page 19379) 64 32 (-48849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19379x1_3 : Sum (page 19379) 32 64 (-87236) := join (a:=32) (n:=32) (m:=32) (z:=(-38387)) (w:=(-48849)) p19379x1_2 p19379x2_3
private theorem p19379x0_3 : Sum (page 19379) 0 96 (-39704) := join (a:=0) (n:=32) (m:=64) (z:=47532) (w:=(-87236)) p19379x0_1 p19379x1_3
private theorem p19379x3_4 : Sum (page 19379) 96 32 34743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19379x4_5 : Sum (page 19379) 128 32 5045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19379x5_6 : Sum (page 19379) 160 9 23973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19379x4_6 : Sum (page 19379) 128 41 29018 := join (a:=128) (n:=32) (m:=9) (z:=5045) (w:=23973) p19379x4_5 p19379x5_6
private theorem p19379x3_6 : Sum (page 19379) 96 73 63761 := join (a:=96) (n:=32) (m:=41) (z:=34743) (w:=29018) p19379x3_4 p19379x4_6
private theorem p19379x0_6 : Sum (page 19379) 0 169 24057 := join (a:=0) (n:=96) (m:=73) (z:=(-39704)) (w:=63761) p19379x0_3 p19379x3_6
private theorem r19379 : Mixed 19379 19380 := rect_one (certify (K:=298) (blocks:=169) (s:=380) (t:=24057) (by decide +kernel) s19379x0_2 p19379x0_6 (by decide +kernel))
private theorem g19379 : Mixed 19380 19381 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s19381x0_1 : Sum (candidate 19381) 1 192 599 := checked (by decide +kernel)
private theorem s19381x1_2 : Sum (candidate 19381) 193 106 (-226) := checked (by decide +kernel)
private theorem s19381x0_2 : Sum (candidate 19381) 1 298 373 := join (a:=1) (n:=192) (m:=106) (z:=599) (w:=(-226)) s19381x0_1 s19381x1_2
private theorem p19381x0_1 : Sum (page 19381) 0 32 47523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19381x1_2 : Sum (page 19381) 32 32 (-38373) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19381x2_3 : Sum (page 19381) 64 32 (-48813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19381x1_3 : Sum (page 19381) 32 64 (-87186) := join (a:=32) (n:=32) (m:=32) (z:=(-38373)) (w:=(-48813)) p19381x1_2 p19381x2_3
private theorem p19381x0_3 : Sum (page 19381) 0 96 (-39663) := join (a:=0) (n:=32) (m:=64) (z:=47523) (w:=(-87186)) p19381x0_1 p19381x1_3
private theorem p19381x3_4 : Sum (page 19381) 96 32 34739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19381x4_5 : Sum (page 19381) 128 32 5032 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19381x5_6 : Sum (page 19381) 160 9 23956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19381x4_6 : Sum (page 19381) 128 41 28988 := join (a:=128) (n:=32) (m:=9) (z:=5032) (w:=23956) p19381x4_5 p19381x5_6
private theorem p19381x3_6 : Sum (page 19381) 96 73 63727 := join (a:=96) (n:=32) (m:=41) (z:=34739) (w:=28988) p19381x3_4 p19381x4_6
private theorem p19381x0_6 : Sum (page 19381) 0 169 24064 := join (a:=0) (n:=96) (m:=73) (z:=(-39663)) (w:=63727) p19381x0_3 p19381x3_6
private theorem r19381 : Mixed 19381 19382 := rect_one (certify (K:=298) (blocks:=169) (s:=373) (t:=24064) (by decide +kernel) s19381x0_2 p19381x0_6 (by decide +kernel))
private theorem g19381 : Mixed 19382 19387 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s19387x0_1 : Sum (candidate 19387) 1 192 493 := checked (by decide +kernel)
private theorem s19387x1_2 : Sum (candidate 19387) 193 106 (-149) := checked (by decide +kernel)
private theorem s19387x0_2 : Sum (candidate 19387) 1 298 344 := join (a:=1) (n:=192) (m:=106) (z:=493) (w:=(-149)) s19387x0_1 s19387x1_2
private theorem p19387x0_1 : Sum (page 19387) 0 32 47487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19387x1_2 : Sum (page 19387) 32 32 (-38224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19387x2_3 : Sum (page 19387) 64 32 (-48883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19387x1_3 : Sum (page 19387) 32 64 (-87107) := join (a:=32) (n:=32) (m:=32) (z:=(-38224)) (w:=(-48883)) p19387x1_2 p19387x2_3
private theorem p19387x0_3 : Sum (page 19387) 0 96 (-39620) := join (a:=0) (n:=32) (m:=64) (z:=47487) (w:=(-87107)) p19387x0_1 p19387x1_3
private theorem p19387x3_4 : Sum (page 19387) 96 32 34656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19387x4_5 : Sum (page 19387) 128 32 5103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19387x5_6 : Sum (page 19387) 160 9 23954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19387x4_6 : Sum (page 19387) 128 41 29057 := join (a:=128) (n:=32) (m:=9) (z:=5103) (w:=23954) p19387x4_5 p19387x5_6
private theorem p19387x3_6 : Sum (page 19387) 96 73 63713 := join (a:=96) (n:=32) (m:=41) (z:=34656) (w:=29057) p19387x3_4 p19387x4_6
private theorem p19387x0_6 : Sum (page 19387) 0 169 24093 := join (a:=0) (n:=96) (m:=73) (z:=(-39620)) (w:=63713) p19387x0_3 p19387x3_6
private theorem r19387 : Mixed 19387 19388 := rect_one (certify (K:=298) (blocks:=169) (s:=344) (t:=24093) (by decide +kernel) s19387x0_2 p19387x0_6 (by decide +kernel))
private theorem g19387 : Mixed 19388 19391 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s19391x0_1 : Sum (candidate 19391) 1 192 472 := checked (by decide +kernel)
private theorem s19391x1_2 : Sum (candidate 19391) 193 105 (-231) := checked (by decide +kernel)
private theorem s19391x0_2 : Sum (candidate 19391) 1 297 241 := join (a:=1) (n:=192) (m:=105) (z:=472) (w:=(-231)) s19391x0_1 s19391x1_2
private theorem p19391x0_1 : Sum (page 19391) 0 32 47541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19391x1_2 : Sum (page 19391) 32 32 (-38280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19391x2_3 : Sum (page 19391) 64 32 (-48924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19391x1_3 : Sum (page 19391) 32 64 (-87204) := join (a:=32) (n:=32) (m:=32) (z:=(-38280)) (w:=(-48924)) p19391x1_2 p19391x2_3
private theorem p19391x0_3 : Sum (page 19391) 0 96 (-39663) := join (a:=0) (n:=32) (m:=64) (z:=47541) (w:=(-87204)) p19391x0_1 p19391x1_3
private theorem p19391x3_4 : Sum (page 19391) 96 32 34652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19391x4_5 : Sum (page 19391) 128 32 5163 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19391x5_6 : Sum (page 19391) 160 9 23962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19391x4_6 : Sum (page 19391) 128 41 29125 := join (a:=128) (n:=32) (m:=9) (z:=5163) (w:=23962) p19391x4_5 p19391x5_6
private theorem p19391x3_6 : Sum (page 19391) 96 73 63777 := join (a:=96) (n:=32) (m:=41) (z:=34652) (w:=29125) p19391x3_4 p19391x4_6
private theorem p19391x0_6 : Sum (page 19391) 0 169 24114 := join (a:=0) (n:=96) (m:=73) (z:=(-39663)) (w:=63777) p19391x0_3 p19391x3_6
private theorem r19391 : Mixed 19391 19392 := rect_one (certify (K:=297) (blocks:=169) (s:=241) (t:=24114) (by decide +kernel) s19391x0_2 p19391x0_6 (by decide +kernel))
private theorem g19391 : Mixed 19392 19403 := from_sparse (skip_interval (n:=11) (w:=0x80608098080e04048081640) (by decide +kernel))
private theorem s19403x0_1 : Sum (candidate 19403) 1 192 405 := checked (by decide +kernel)
private theorem s19403x1_2 : Sum (candidate 19403) 193 105 (-309) := checked (by decide +kernel)
private theorem s19403x0_2 : Sum (candidate 19403) 1 297 96 := join (a:=1) (n:=192) (m:=105) (z:=405) (w:=(-309)) s19403x0_1 s19403x1_2
private theorem p19403x0_1 : Sum (page 19403) 0 32 47455 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19403x1_2 : Sum (page 19403) 32 32 (-38220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19403x2_3 : Sum (page 19403) 64 32 (-48840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19403x1_3 : Sum (page 19403) 32 64 (-87060) := join (a:=32) (n:=32) (m:=32) (z:=(-38220)) (w:=(-48840)) p19403x1_2 p19403x2_3
private theorem p19403x0_3 : Sum (page 19403) 0 96 (-39605) := join (a:=0) (n:=32) (m:=64) (z:=47455) (w:=(-87060)) p19403x0_1 p19403x1_3
private theorem p19403x3_4 : Sum (page 19403) 96 32 34681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19403x4_5 : Sum (page 19403) 128 32 5253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19403x5_6 : Sum (page 19403) 160 9 23930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19403x4_6 : Sum (page 19403) 128 41 29183 := join (a:=128) (n:=32) (m:=9) (z:=5253) (w:=23930) p19403x4_5 p19403x5_6
private theorem p19403x3_6 : Sum (page 19403) 96 73 63864 := join (a:=96) (n:=32) (m:=41) (z:=34681) (w:=29183) p19403x3_4 p19403x4_6
private theorem p19403x0_6 : Sum (page 19403) 0 169 24259 := join (a:=0) (n:=96) (m:=73) (z:=(-39605)) (w:=63864) p19403x0_3 p19403x3_6
private theorem r19403 : Mixed 19403 19404 := rect_one (certify (K:=297) (blocks:=169) (s:=96) (t:=24259) (by decide +kernel) s19403x0_2 p19403x0_6 (by decide +kernel))
private theorem g19403 : Mixed 19404 19417 := from_sparse (skip_interval (n:=13) (w:=0x8028083604038081a10018080a04) (by decide +kernel))
private theorem s19417x0_1 : Sum (candidate 19417) 1 192 559 := checked (by decide +kernel)
private theorem s19417x1_2 : Sum (candidate 19417) 193 105 (-284) := checked (by decide +kernel)
private theorem s19417x0_2 : Sum (candidate 19417) 1 297 275 := join (a:=1) (n:=192) (m:=105) (z:=559) (w:=(-284)) s19417x0_1 s19417x1_2
private theorem p19417x0_1 : Sum (page 19417) 0 32 47409 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19417x1_2 : Sum (page 19417) 32 32 (-38255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19417x2_3 : Sum (page 19417) 64 32 (-48791) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19417x1_3 : Sum (page 19417) 32 64 (-87046) := join (a:=32) (n:=32) (m:=32) (z:=(-38255)) (w:=(-48791)) p19417x1_2 p19417x2_3
private theorem p19417x0_3 : Sum (page 19417) 0 96 (-39637) := join (a:=0) (n:=32) (m:=64) (z:=47409) (w:=(-87046)) p19417x0_1 p19417x1_3
private theorem p19417x3_4 : Sum (page 19417) 96 32 34666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19417x4_5 : Sum (page 19417) 128 32 5150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19417x5_6 : Sum (page 19417) 160 9 23901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19417x4_6 : Sum (page 19417) 128 41 29051 := join (a:=128) (n:=32) (m:=9) (z:=5150) (w:=23901) p19417x4_5 p19417x5_6
private theorem p19417x3_6 : Sum (page 19417) 96 73 63717 := join (a:=96) (n:=32) (m:=41) (z:=34666) (w:=29051) p19417x3_4 p19417x4_6
private theorem p19417x0_6 : Sum (page 19417) 0 169 24080 := join (a:=0) (n:=96) (m:=73) (z:=(-39637)) (w:=63717) p19417x0_3 p19417x3_6
private theorem r19417 : Mixed 19417 19418 := rect_one (certify (K:=297) (blocks:=169) (s:=275) (t:=24080) (by decide +kernel) s19417x0_2 p19417x0_6 (by decide +kernel))
private theorem g19417 : Mixed 19418 19421 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s19421x0_1 : Sum (candidate 19421) 1 192 537 := checked (by decide +kernel)
private theorem s19421x1_2 : Sum (candidate 19421) 193 105 (-282) := checked (by decide +kernel)
private theorem s19421x0_2 : Sum (candidate 19421) 1 297 255 := join (a:=1) (n:=192) (m:=105) (z:=537) (w:=(-282)) s19421x0_1 s19421x1_2
private theorem p19421x0_1 : Sum (page 19421) 0 32 47465 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19421x1_2 : Sum (page 19421) 32 32 (-38209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19421x2_3 : Sum (page 19421) 64 32 (-48829) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19421x1_3 : Sum (page 19421) 32 64 (-87038) := join (a:=32) (n:=32) (m:=32) (z:=(-38209)) (w:=(-48829)) p19421x1_2 p19421x2_3
private theorem p19421x0_3 : Sum (page 19421) 0 96 (-39573) := join (a:=0) (n:=32) (m:=64) (z:=47465) (w:=(-87038)) p19421x0_1 p19421x1_3
private theorem p19421x3_4 : Sum (page 19421) 96 32 34695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19421x4_5 : Sum (page 19421) 128 32 5084 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19421x5_6 : Sum (page 19421) 160 9 23894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19421x4_6 : Sum (page 19421) 128 41 28978 := join (a:=128) (n:=32) (m:=9) (z:=5084) (w:=23894) p19421x4_5 p19421x5_6
private theorem p19421x3_6 : Sum (page 19421) 96 73 63673 := join (a:=96) (n:=32) (m:=41) (z:=34695) (w:=28978) p19421x3_4 p19421x4_6
private theorem p19421x0_6 : Sum (page 19421) 0 169 24100 := join (a:=0) (n:=96) (m:=73) (z:=(-39573)) (w:=63673) p19421x0_3 p19421x3_6
private theorem r19421 : Mixed 19421 19422 := rect_one (certify (K:=297) (blocks:=169) (s:=255) (t:=24100) (by decide +kernel) s19421x0_2 p19421x0_6 (by decide +kernel))
private theorem g19421 : Mixed 19422 19423 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s19423x0_1 : Sum (candidate 19423) 1 192 541 := checked (by decide +kernel)
private theorem s19423x1_2 : Sum (candidate 19423) 193 105 (-251) := checked (by decide +kernel)
private theorem s19423x0_2 : Sum (candidate 19423) 1 297 290 := join (a:=1) (n:=192) (m:=105) (z:=541) (w:=(-251)) s19423x0_1 s19423x1_2
private theorem p19423x0_1 : Sum (page 19423) 0 32 47428 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19423x1_2 : Sum (page 19423) 32 32 (-38207) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19423x2_3 : Sum (page 19423) 64 32 (-48828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19423x1_3 : Sum (page 19423) 32 64 (-87035) := join (a:=32) (n:=32) (m:=32) (z:=(-38207)) (w:=(-48828)) p19423x1_2 p19423x2_3
private theorem p19423x0_3 : Sum (page 19423) 0 96 (-39607) := join (a:=0) (n:=32) (m:=64) (z:=47428) (w:=(-87035)) p19423x0_1 p19423x1_3
private theorem p19423x3_4 : Sum (page 19423) 96 32 34675 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19423x4_5 : Sum (page 19423) 128 32 5113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19423x5_6 : Sum (page 19423) 160 9 23884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19423x4_6 : Sum (page 19423) 128 41 28997 := join (a:=128) (n:=32) (m:=9) (z:=5113) (w:=23884) p19423x4_5 p19423x5_6
private theorem p19423x3_6 : Sum (page 19423) 96 73 63672 := join (a:=96) (n:=32) (m:=41) (z:=34675) (w:=28997) p19423x3_4 p19423x4_6
private theorem p19423x0_6 : Sum (page 19423) 0 169 24065 := join (a:=0) (n:=96) (m:=73) (z:=(-39607)) (w:=63672) p19423x0_3 p19423x3_6
private theorem r19423 : Mixed 19423 19424 := rect_one (certify (K:=297) (blocks:=169) (s:=290) (t:=24065) (by decide +kernel) s19423x0_2 p19423x0_6 (by decide +kernel))
private theorem g19423 : Mixed 19424 19427 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s19427x0_1 : Sum (candidate 19427) 1 192 612 := checked (by decide +kernel)
private theorem s19427x1_2 : Sum (candidate 19427) 193 105 (-167) := checked (by decide +kernel)
private theorem s19427x0_2 : Sum (candidate 19427) 1 297 445 := join (a:=1) (n:=192) (m:=105) (z:=612) (w:=(-167)) s19427x0_1 s19427x1_2
private theorem p19427x0_1 : Sum (page 19427) 0 32 47380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19427x1_2 : Sum (page 19427) 32 32 (-38225) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19427x2_3 : Sum (page 19427) 64 32 (-48798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19427x1_3 : Sum (page 19427) 32 64 (-87023) := join (a:=32) (n:=32) (m:=32) (z:=(-38225)) (w:=(-48798)) p19427x1_2 p19427x2_3
private theorem p19427x0_3 : Sum (page 19427) 0 96 (-39643) := join (a:=0) (n:=32) (m:=64) (z:=47380) (w:=(-87023)) p19427x0_1 p19427x1_3
private theorem p19427x3_4 : Sum (page 19427) 96 32 34589 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19427x4_5 : Sum (page 19427) 128 32 5111 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19427x5_6 : Sum (page 19427) 160 9 23853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19427x4_6 : Sum (page 19427) 128 41 28964 := join (a:=128) (n:=32) (m:=9) (z:=5111) (w:=23853) p19427x4_5 p19427x5_6
private theorem p19427x3_6 : Sum (page 19427) 96 73 63553 := join (a:=96) (n:=32) (m:=41) (z:=34589) (w:=28964) p19427x3_4 p19427x4_6
private theorem p19427x0_6 : Sum (page 19427) 0 169 23910 := join (a:=0) (n:=96) (m:=73) (z:=(-39643)) (w:=63553) p19427x0_3 p19427x3_6
private theorem r19427 : Mixed 19427 19428 := rect_one (certify (K:=297) (blocks:=169) (s:=445) (t:=23910) (by decide +kernel) s19427x0_2 p19427x0_6 (by decide +kernel))
private theorem g19427 : Mixed 19428 19429 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s19429x0_1 : Sum (candidate 19429) 1 192 620 := checked (by decide +kernel)
private theorem s19429x1_2 : Sum (candidate 19429) 193 105 (-157) := checked (by decide +kernel)
private theorem s19429x0_2 : Sum (candidate 19429) 1 297 463 := join (a:=1) (n:=192) (m:=105) (z:=620) (w:=(-157)) s19429x0_1 s19429x1_2
private theorem p19429x0_1 : Sum (page 19429) 0 32 47414 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19429x1_2 : Sum (page 19429) 32 32 (-38280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19429x2_3 : Sum (page 19429) 64 32 (-48787) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19429x1_3 : Sum (page 19429) 32 64 (-87067) := join (a:=32) (n:=32) (m:=32) (z:=(-38280)) (w:=(-48787)) p19429x1_2 p19429x2_3
private theorem p19429x0_3 : Sum (page 19429) 0 96 (-39653) := join (a:=0) (n:=32) (m:=64) (z:=47414) (w:=(-87067)) p19429x0_1 p19429x1_3
private theorem p19429x3_4 : Sum (page 19429) 96 32 34610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19429x4_5 : Sum (page 19429) 128 32 5071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19429x5_6 : Sum (page 19429) 160 9 23864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19429x4_6 : Sum (page 19429) 128 41 28935 := join (a:=128) (n:=32) (m:=9) (z:=5071) (w:=23864) p19429x4_5 p19429x5_6
private theorem p19429x3_6 : Sum (page 19429) 96 73 63545 := join (a:=96) (n:=32) (m:=41) (z:=34610) (w:=28935) p19429x3_4 p19429x4_6
private theorem p19429x0_6 : Sum (page 19429) 0 169 23892 := join (a:=0) (n:=96) (m:=73) (z:=(-39653)) (w:=63545) p19429x0_3 p19429x3_6
private theorem r19429 : Mixed 19429 19430 := rect_one (certify (K:=297) (blocks:=169) (s:=463) (t:=23892) (by decide +kernel) s19429x0_2 p19429x0_6 (by decide +kernel))
private theorem g19429 : Mixed 19430 19433 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s19433x0_1 : Sum (candidate 19433) 1 192 485 := checked (by decide +kernel)
private theorem s19433x1_2 : Sum (candidate 19433) 193 105 (-35) := checked (by decide +kernel)
private theorem s19433x0_2 : Sum (candidate 19433) 1 297 450 := join (a:=1) (n:=192) (m:=105) (z:=485) (w:=(-35)) s19433x0_1 s19433x1_2
private theorem p19433x0_1 : Sum (page 19433) 0 32 47377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19433x1_2 : Sum (page 19433) 32 32 (-38195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19433x2_3 : Sum (page 19433) 64 32 (-48812) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19433x1_3 : Sum (page 19433) 32 64 (-87007) := join (a:=32) (n:=32) (m:=32) (z:=(-38195)) (w:=(-48812)) p19433x1_2 p19433x2_3
private theorem p19433x0_3 : Sum (page 19433) 0 96 (-39630) := join (a:=0) (n:=32) (m:=64) (z:=47377) (w:=(-87007)) p19433x0_1 p19433x1_3
private theorem p19433x3_4 : Sum (page 19433) 96 32 34583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19433x4_5 : Sum (page 19433) 128 32 5083 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19433x5_6 : Sum (page 19433) 160 9 23869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19433x4_6 : Sum (page 19433) 128 41 28952 := join (a:=128) (n:=32) (m:=9) (z:=5083) (w:=23869) p19433x4_5 p19433x5_6
private theorem p19433x3_6 : Sum (page 19433) 96 73 63535 := join (a:=96) (n:=32) (m:=41) (z:=34583) (w:=28952) p19433x3_4 p19433x4_6
private theorem p19433x0_6 : Sum (page 19433) 0 169 23905 := join (a:=0) (n:=96) (m:=73) (z:=(-39630)) (w:=63535) p19433x0_3 p19433x3_6
private theorem r19433 : Mixed 19433 19434 := rect_one (certify (K:=297) (blocks:=169) (s:=450) (t:=23905) (by decide +kernel) s19433x0_2 p19433x0_6 (by decide +kernel))
private theorem g19433 : Mixed 19434 19441 := from_sparse (skip_interval (n:=7) (w:=0x400e02018100a02) (by decide +kernel))
private theorem s19441x0_1 : Sum (candidate 19441) 1 192 431 := checked (by decide +kernel)
private theorem s19441x1_2 : Sum (candidate 19441) 193 105 (-43) := checked (by decide +kernel)
private theorem s19441x0_2 : Sum (candidate 19441) 1 297 388 := join (a:=1) (n:=192) (m:=105) (z:=431) (w:=(-43)) s19441x0_1 s19441x1_2
private theorem p19441x0_1 : Sum (page 19441) 0 32 47333 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19441x1_2 : Sum (page 19441) 32 32 (-38182) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19441x2_3 : Sum (page 19441) 64 32 (-48724) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19441x1_3 : Sum (page 19441) 32 64 (-86906) := join (a:=32) (n:=32) (m:=32) (z:=(-38182)) (w:=(-48724)) p19441x1_2 p19441x2_3
private theorem p19441x0_3 : Sum (page 19441) 0 96 (-39573) := join (a:=0) (n:=32) (m:=64) (z:=47333) (w:=(-86906)) p19441x0_1 p19441x1_3
private theorem p19441x3_4 : Sum (page 19441) 96 32 34555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19441x4_5 : Sum (page 19441) 128 32 5090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19441x5_6 : Sum (page 19441) 160 9 23895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19441x4_6 : Sum (page 19441) 128 41 28985 := join (a:=128) (n:=32) (m:=9) (z:=5090) (w:=23895) p19441x4_5 p19441x5_6
private theorem p19441x3_6 : Sum (page 19441) 96 73 63540 := join (a:=96) (n:=32) (m:=41) (z:=34555) (w:=28985) p19441x3_4 p19441x4_6
private theorem p19441x0_6 : Sum (page 19441) 0 169 23967 := join (a:=0) (n:=96) (m:=73) (z:=(-39573)) (w:=63540) p19441x0_3 p19441x3_6
private theorem r19441 : Mixed 19441 19442 := rect_one (certify (K:=297) (blocks:=169) (s:=388) (t:=23967) (by decide +kernel) s19441x0_2 p19441x0_6 (by decide +kernel))
private theorem g19441 : Mixed 19442 19447 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s19447x0_1 : Sum (candidate 19447) 1 192 395 := checked (by decide +kernel)
private theorem s19447x1_2 : Sum (candidate 19447) 193 105 (-22) := checked (by decide +kernel)
private theorem s19447x0_2 : Sum (candidate 19447) 1 297 373 := join (a:=1) (n:=192) (m:=105) (z:=395) (w:=(-22)) s19447x0_1 s19447x1_2
private theorem p19447x0_1 : Sum (page 19447) 0 32 47341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19447x1_2 : Sum (page 19447) 32 32 (-38163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19447x2_3 : Sum (page 19447) 64 32 (-48727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19447x1_3 : Sum (page 19447) 32 64 (-86890) := join (a:=32) (n:=32) (m:=32) (z:=(-38163)) (w:=(-48727)) p19447x1_2 p19447x2_3
private theorem p19447x0_3 : Sum (page 19447) 0 96 (-39549) := join (a:=0) (n:=32) (m:=64) (z:=47341) (w:=(-86890)) p19447x0_1 p19447x1_3
private theorem p19447x3_4 : Sum (page 19447) 96 32 34516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19447x4_5 : Sum (page 19447) 128 32 5145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19447x5_6 : Sum (page 19447) 160 9 23870 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19447x4_6 : Sum (page 19447) 128 41 29015 := join (a:=128) (n:=32) (m:=9) (z:=5145) (w:=23870) p19447x4_5 p19447x5_6
private theorem p19447x3_6 : Sum (page 19447) 96 73 63531 := join (a:=96) (n:=32) (m:=41) (z:=34516) (w:=29015) p19447x3_4 p19447x4_6
private theorem p19447x0_6 : Sum (page 19447) 0 169 23982 := join (a:=0) (n:=96) (m:=73) (z:=(-39549)) (w:=63531) p19447x0_3 p19447x3_6
private theorem r19447 : Mixed 19447 19448 := rect_one (certify (K:=297) (blocks:=169) (s:=373) (t:=23982) (by decide +kernel) s19447x0_2 p19447x0_6 (by decide +kernel))
private theorem g19447 : Mixed 19448 19457 := from_sparse (skip_interval (n:=9) (w:=0x130180862041a8081208) (by decide +kernel))
private theorem s19457x0_1 : Sum (candidate 19457) 1 192 314 := checked (by decide +kernel)
private theorem s19457x1_2 : Sum (candidate 19457) 193 104 (-204) := checked (by decide +kernel)
private theorem s19457x0_2 : Sum (candidate 19457) 1 296 110 := join (a:=1) (n:=192) (m:=104) (z:=314) (w:=(-204)) s19457x0_1 s19457x1_2
private theorem p19457x0_1 : Sum (page 19457) 0 32 47334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19457x1_2 : Sum (page 19457) 32 32 (-38125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19457x2_3 : Sum (page 19457) 64 32 (-48693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19457x1_3 : Sum (page 19457) 32 64 (-86818) := join (a:=32) (n:=32) (m:=32) (z:=(-38125)) (w:=(-48693)) p19457x1_2 p19457x2_3
private theorem p19457x0_3 : Sum (page 19457) 0 96 (-39484) := join (a:=0) (n:=32) (m:=64) (z:=47334) (w:=(-86818)) p19457x0_1 p19457x1_3
private theorem p19457x3_4 : Sum (page 19457) 96 32 34566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19457x4_5 : Sum (page 19457) 128 32 5192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19457x5_6 : Sum (page 19457) 160 9 23889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19457x4_6 : Sum (page 19457) 128 41 29081 := join (a:=128) (n:=32) (m:=9) (z:=5192) (w:=23889) p19457x4_5 p19457x5_6
private theorem p19457x3_6 : Sum (page 19457) 96 73 63647 := join (a:=96) (n:=32) (m:=41) (z:=34566) (w:=29081) p19457x3_4 p19457x4_6
private theorem p19457x0_6 : Sum (page 19457) 0 169 24163 := join (a:=0) (n:=96) (m:=73) (z:=(-39484)) (w:=63647) p19457x0_3 p19457x3_6
private theorem r19457 : Mixed 19457 19458 := rect_one (certify (K:=296) (blocks:=169) (s:=110) (t:=24163) (by decide +kernel) s19457x0_2 p19457x0_6 (by decide +kernel))
private theorem g19457 : Mixed 19458 19463 := from_sparse (skip_interval (n:=5) (w:=0x2018101602) (by decide +kernel))
private theorem s19463x0_1 : Sum (candidate 19463) 1 192 385 := checked (by decide +kernel)
private theorem s19463x1_2 : Sum (candidate 19463) 193 106 (-49) := checked (by decide +kernel)
private theorem s19463x0_2 : Sum (candidate 19463) 1 298 336 := join (a:=1) (n:=192) (m:=106) (z:=385) (w:=(-49)) s19463x0_1 s19463x1_2
private theorem p19463x0_1 : Sum (page 19463) 0 32 47351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19463x1_2 : Sum (page 19463) 32 32 (-38115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19463x2_3 : Sum (page 19463) 64 32 (-48750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19463x1_3 : Sum (page 19463) 32 64 (-86865) := join (a:=32) (n:=32) (m:=32) (z:=(-38115)) (w:=(-48750)) p19463x1_2 p19463x2_3
private theorem p19463x0_3 : Sum (page 19463) 0 96 (-39514) := join (a:=0) (n:=32) (m:=64) (z:=47351) (w:=(-86865)) p19463x0_1 p19463x1_3
private theorem p19463x3_4 : Sum (page 19463) 96 32 34581 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19463x4_5 : Sum (page 19463) 128 32 5177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19463x5_6 : Sum (page 19463) 160 8 23559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19463x4_6 : Sum (page 19463) 128 40 28736 := join (a:=128) (n:=32) (m:=8) (z:=5177) (w:=23559) p19463x4_5 p19463x5_6
private theorem p19463x3_6 : Sum (page 19463) 96 72 63317 := join (a:=96) (n:=32) (m:=40) (z:=34581) (w:=28736) p19463x3_4 p19463x4_6
private theorem p19463x0_6 : Sum (page 19463) 0 168 23803 := join (a:=0) (n:=96) (m:=72) (z:=(-39514)) (w:=63317) p19463x0_3 p19463x3_6
private theorem r19463 : Mixed 19463 19464 := rect_one (certify (K:=298) (blocks:=168) (s:=336) (t:=23803) (by decide +kernel) s19463x0_2 p19463x0_6 (by decide +kernel))
private theorem g19463 : Mixed 19464 19469 := from_sparse (skip_interval (n:=5) (w:=0x40d8080a08) (by decide +kernel))
private theorem s19469x0_1 : Sum (candidate 19469) 1 192 456 := checked (by decide +kernel)
private theorem s19469x1_2 : Sum (candidate 19469) 193 106 (-74) := checked (by decide +kernel)
private theorem s19469x0_2 : Sum (candidate 19469) 1 298 382 := join (a:=1) (n:=192) (m:=106) (z:=456) (w:=(-74)) s19469x0_1 s19469x1_2
private theorem p19469x0_1 : Sum (page 19469) 0 32 47265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19469x1_2 : Sum (page 19469) 32 32 (-38106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19469x2_3 : Sum (page 19469) 64 32 (-48632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19469x1_3 : Sum (page 19469) 32 64 (-86738) := join (a:=32) (n:=32) (m:=32) (z:=(-38106)) (w:=(-48632)) p19469x1_2 p19469x2_3
private theorem p19469x0_3 : Sum (page 19469) 0 96 (-39473) := join (a:=0) (n:=32) (m:=64) (z:=47265) (w:=(-86738)) p19469x0_1 p19469x1_3
private theorem p19469x3_4 : Sum (page 19469) 96 32 34541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19469x4_5 : Sum (page 19469) 128 32 5138 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19469x5_6 : Sum (page 19469) 160 8 23551 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19469x4_6 : Sum (page 19469) 128 40 28689 := join (a:=128) (n:=32) (m:=8) (z:=5138) (w:=23551) p19469x4_5 p19469x5_6
private theorem p19469x3_6 : Sum (page 19469) 96 72 63230 := join (a:=96) (n:=32) (m:=40) (z:=34541) (w:=28689) p19469x3_4 p19469x4_6
private theorem p19469x0_6 : Sum (page 19469) 0 168 23757 := join (a:=0) (n:=96) (m:=72) (z:=(-39473)) (w:=63230) p19469x0_3 p19469x3_6
private theorem r19469 : Mixed 19469 19470 := rect_one (certify (K:=298) (blocks:=168) (s:=382) (t:=23757) (by decide +kernel) s19469x0_2 p19469x0_6 (by decide +kernel))
private theorem g19469 : Mixed 19470 19471 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s19471x0_1 : Sum (candidate 19471) 1 192 612 := checked (by decide +kernel)
private theorem s19471x1_2 : Sum (candidate 19471) 193 106 (-123) := checked (by decide +kernel)
private theorem s19471x0_2 : Sum (candidate 19471) 1 298 489 := join (a:=1) (n:=192) (m:=106) (z:=612) (w:=(-123)) s19471x0_1 s19471x1_2
private theorem p19471x0_1 : Sum (page 19471) 0 32 47353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19471x1_2 : Sum (page 19471) 32 32 (-38182) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19471x2_3 : Sum (page 19471) 64 32 (-48699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19471x1_3 : Sum (page 19471) 32 64 (-86881) := join (a:=32) (n:=32) (m:=32) (z:=(-38182)) (w:=(-48699)) p19471x1_2 p19471x2_3
private theorem p19471x0_3 : Sum (page 19471) 0 96 (-39528) := join (a:=0) (n:=32) (m:=64) (z:=47353) (w:=(-86881)) p19471x0_1 p19471x1_3
private theorem p19471x3_4 : Sum (page 19471) 96 32 34570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19471x4_5 : Sum (page 19471) 128 32 5078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19471x5_6 : Sum (page 19471) 160 8 23530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19471x4_6 : Sum (page 19471) 128 40 28608 := join (a:=128) (n:=32) (m:=8) (z:=5078) (w:=23530) p19471x4_5 p19471x5_6
private theorem p19471x3_6 : Sum (page 19471) 96 72 63178 := join (a:=96) (n:=32) (m:=40) (z:=34570) (w:=28608) p19471x3_4 p19471x4_6
private theorem p19471x0_6 : Sum (page 19471) 0 168 23650 := join (a:=0) (n:=96) (m:=72) (z:=(-39528)) (w:=63178) p19471x0_3 p19471x3_6
private theorem r19471 : Mixed 19471 19472 := rect_one (certify (K:=298) (blocks:=168) (s:=489) (t:=23650) (by decide +kernel) s19471x0_2 p19471x0_6 (by decide +kernel))
private theorem g19471 : Mixed 19472 19477 := from_sparse (skip_interval (n:=5) (w:=0x40c8080610) (by decide +kernel))
private theorem s19477x0_1 : Sum (candidate 19477) 1 192 588 := checked (by decide +kernel)
private theorem s19477x1_2 : Sum (candidate 19477) 193 106 (-30) := checked (by decide +kernel)
private theorem s19477x0_2 : Sum (candidate 19477) 1 298 558 := join (a:=1) (n:=192) (m:=106) (z:=588) (w:=(-30)) s19477x0_1 s19477x1_2
private theorem p19477x0_1 : Sum (page 19477) 0 32 47327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19477x1_2 : Sum (page 19477) 32 32 (-38150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19477x2_3 : Sum (page 19477) 64 32 (-48681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19477x1_3 : Sum (page 19477) 32 64 (-86831) := join (a:=32) (n:=32) (m:=32) (z:=(-38150)) (w:=(-48681)) p19477x1_2 p19477x2_3
private theorem p19477x0_3 : Sum (page 19477) 0 96 (-39504) := join (a:=0) (n:=32) (m:=64) (z:=47327) (w:=(-86831)) p19477x0_1 p19477x1_3
private theorem p19477x3_4 : Sum (page 19477) 96 32 34523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19477x4_5 : Sum (page 19477) 128 32 5067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19477x5_6 : Sum (page 19477) 160 8 23495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19477x4_6 : Sum (page 19477) 128 40 28562 := join (a:=128) (n:=32) (m:=8) (z:=5067) (w:=23495) p19477x4_5 p19477x5_6
private theorem p19477x3_6 : Sum (page 19477) 96 72 63085 := join (a:=96) (n:=32) (m:=40) (z:=34523) (w:=28562) p19477x3_4 p19477x4_6
private theorem p19477x0_6 : Sum (page 19477) 0 168 23581 := join (a:=0) (n:=96) (m:=72) (z:=(-39504)) (w:=63085) p19477x0_3 p19477x3_6
private theorem r19477 : Mixed 19477 19478 := rect_one (certify (K:=298) (blocks:=168) (s:=558) (t:=23581) (by decide +kernel) s19477x0_2 p19477x0_6 (by decide +kernel))
private theorem g19477 : Mixed 19478 19483 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s19483x0_1 : Sum (candidate 19483) 1 192 588 := checked (by decide +kernel)
private theorem s19483x1_2 : Sum (candidate 19483) 193 106 (-79) := checked (by decide +kernel)
private theorem s19483x0_2 : Sum (candidate 19483) 1 298 509 := join (a:=1) (n:=192) (m:=106) (z:=588) (w:=(-79)) s19483x0_1 s19483x1_2
private theorem p19483x0_1 : Sum (page 19483) 0 32 47286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19483x1_2 : Sum (page 19483) 32 32 (-38092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19483x2_3 : Sum (page 19483) 64 32 (-48609) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19483x1_3 : Sum (page 19483) 32 64 (-86701) := join (a:=32) (n:=32) (m:=32) (z:=(-38092)) (w:=(-48609)) p19483x1_2 p19483x2_3
private theorem p19483x0_3 : Sum (page 19483) 0 96 (-39415) := join (a:=0) (n:=32) (m:=64) (z:=47286) (w:=(-86701)) p19483x0_1 p19483x1_3
private theorem p19483x3_4 : Sum (page 19483) 96 32 34480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19483x4_5 : Sum (page 19483) 128 32 5074 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19483x5_6 : Sum (page 19483) 160 8 23491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19483x4_6 : Sum (page 19483) 128 40 28565 := join (a:=128) (n:=32) (m:=8) (z:=5074) (w:=23491) p19483x4_5 p19483x5_6
private theorem p19483x3_6 : Sum (page 19483) 96 72 63045 := join (a:=96) (n:=32) (m:=40) (z:=34480) (w:=28565) p19483x3_4 p19483x4_6
private theorem p19483x0_6 : Sum (page 19483) 0 168 23630 := join (a:=0) (n:=96) (m:=72) (z:=(-39415)) (w:=63045) p19483x0_3 p19483x3_6
private theorem r19483 : Mixed 19483 19484 := rect_one (certify (K:=298) (blocks:=168) (s:=509) (t:=23630) (by decide +kernel) s19483x0_2 p19483x0_6 (by decide +kernel))
private theorem g19483 : Mixed 19484 19489 := from_sparse (skip_interval (n:=5) (w:=0x20068081204) (by decide +kernel))
private theorem s19489x0_1 : Sum (candidate 19489) 1 192 596 := checked (by decide +kernel)
private theorem s19489x1_2 : Sum (candidate 19489) 193 106 (-85) := checked (by decide +kernel)
private theorem s19489x0_2 : Sum (candidate 19489) 1 298 511 := join (a:=1) (n:=192) (m:=106) (z:=596) (w:=(-85)) s19489x0_1 s19489x1_2
private theorem p19489x0_1 : Sum (page 19489) 0 32 47269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19489x1_2 : Sum (page 19489) 32 32 (-38051) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19489x2_3 : Sum (page 19489) 64 32 (-48635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19489x1_3 : Sum (page 19489) 32 64 (-86686) := join (a:=32) (n:=32) (m:=32) (z:=(-38051)) (w:=(-48635)) p19489x1_2 p19489x2_3
private theorem p19489x0_3 : Sum (page 19489) 0 96 (-39417) := join (a:=0) (n:=32) (m:=64) (z:=47269) (w:=(-86686)) p19489x0_1 p19489x1_3
private theorem p19489x3_4 : Sum (page 19489) 96 32 34449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19489x4_5 : Sum (page 19489) 128 32 5125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19489x5_6 : Sum (page 19489) 160 8 23471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19489x4_6 : Sum (page 19489) 128 40 28596 := join (a:=128) (n:=32) (m:=8) (z:=5125) (w:=23471) p19489x4_5 p19489x5_6
private theorem p19489x3_6 : Sum (page 19489) 96 72 63045 := join (a:=96) (n:=32) (m:=40) (z:=34449) (w:=28596) p19489x3_4 p19489x4_6
private theorem p19489x0_6 : Sum (page 19489) 0 168 23628 := join (a:=0) (n:=96) (m:=72) (z:=(-39417)) (w:=63045) p19489x0_3 p19489x3_6
private theorem r19489 : Mixed 19489 19490 := rect_one (certify (K:=298) (blocks:=168) (s:=511) (t:=23628) (by decide +kernel) s19489x0_2 p19489x0_6 (by decide +kernel))
private theorem g19489 : Mixed 19490 19501 := from_sparse (skip_interval (n:=11) (w:=0x102202018200a02328100602) (by decide +kernel))
private theorem s19501x0_1 : Sum (candidate 19501) 1 192 530 := checked (by decide +kernel)
private theorem s19501x1_2 : Sum (candidate 19501) 193 106 (-39) := checked (by decide +kernel)
private theorem s19501x0_2 : Sum (candidate 19501) 1 298 491 := join (a:=1) (n:=192) (m:=106) (z:=530) (w:=(-39)) s19501x0_1 s19501x1_2
private theorem p19501x0_1 : Sum (page 19501) 0 32 47242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19501x1_2 : Sum (page 19501) 32 32 (-38090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19501x2_3 : Sum (page 19501) 64 32 (-48603) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19501x1_3 : Sum (page 19501) 32 64 (-86693) := join (a:=32) (n:=32) (m:=32) (z:=(-38090)) (w:=(-48603)) p19501x1_2 p19501x2_3
private theorem p19501x0_3 : Sum (page 19501) 0 96 (-39451) := join (a:=0) (n:=32) (m:=64) (z:=47242) (w:=(-86693)) p19501x0_1 p19501x1_3
private theorem p19501x3_4 : Sum (page 19501) 96 32 34506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19501x4_5 : Sum (page 19501) 128 32 5092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19501x5_6 : Sum (page 19501) 160 8 23501 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19501x4_6 : Sum (page 19501) 128 40 28593 := join (a:=128) (n:=32) (m:=8) (z:=5092) (w:=23501) p19501x4_5 p19501x5_6
private theorem p19501x3_6 : Sum (page 19501) 96 72 63099 := join (a:=96) (n:=32) (m:=40) (z:=34506) (w:=28593) p19501x3_4 p19501x4_6
private theorem p19501x0_6 : Sum (page 19501) 0 168 23648 := join (a:=0) (n:=96) (m:=72) (z:=(-39451)) (w:=63099) p19501x0_3 p19501x3_6
private theorem r19501 : Mixed 19501 19502 := rect_one (certify (K:=298) (blocks:=168) (s:=491) (t:=23648) (by decide +kernel) s19501x0_2 p19501x0_6 (by decide +kernel))
private theorem g19501 : Mixed 19502 19507 := from_sparse (skip_interval (n:=5) (w:=0x2028401202) (by decide +kernel))
private theorem s19507x0_1 : Sum (candidate 19507) 1 192 378 := checked (by decide +kernel)
private theorem s19507x1_2 : Sum (candidate 19507) 193 105 (-87) := checked (by decide +kernel)
private theorem s19507x0_2 : Sum (candidate 19507) 1 297 291 := join (a:=1) (n:=192) (m:=105) (z:=378) (w:=(-87)) s19507x0_1 s19507x1_2
private theorem p19507x0_1 : Sum (page 19507) 0 32 47202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19507x1_2 : Sum (page 19507) 32 32 (-37994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19507x2_3 : Sum (page 19507) 64 32 (-48573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19507x1_3 : Sum (page 19507) 32 64 (-86567) := join (a:=32) (n:=32) (m:=32) (z:=(-37994)) (w:=(-48573)) p19507x1_2 p19507x2_3
private theorem p19507x0_3 : Sum (page 19507) 0 96 (-39365) := join (a:=0) (n:=32) (m:=64) (z:=47202) (w:=(-86567)) p19507x0_1 p19507x1_3
private theorem p19507x3_4 : Sum (page 19507) 96 32 34445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19507x4_5 : Sum (page 19507) 128 32 5179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19507x5_6 : Sum (page 19507) 160 8 23508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19507x4_6 : Sum (page 19507) 128 40 28687 := join (a:=128) (n:=32) (m:=8) (z:=5179) (w:=23508) p19507x4_5 p19507x5_6
private theorem p19507x3_6 : Sum (page 19507) 96 72 63132 := join (a:=96) (n:=32) (m:=40) (z:=34445) (w:=28687) p19507x3_4 p19507x4_6
private theorem p19507x0_6 : Sum (page 19507) 0 168 23767 := join (a:=0) (n:=96) (m:=72) (z:=(-39365)) (w:=63132) p19507x0_3 p19507x3_6
private theorem r19507 : Mixed 19507 19508 := rect_one (certify (K:=297) (blocks:=168) (s:=291) (t:=23767) (by decide +kernel) s19507x0_2 p19507x0_6 (by decide +kernel))
private theorem g19507 : Mixed 19508 19531 := from_sparse (skip_interval (n:=23) (w:=0x8760801808320403808a240418083a04018081a08368080604) (by decide +kernel))
private theorem s19531x0_1 : Sum (candidate 19531) 1 192 427 := checked (by decide +kernel)
private theorem s19531x1_2 : Sum (candidate 19531) 193 105 39 := checked (by decide +kernel)
private theorem s19531x0_2 : Sum (candidate 19531) 1 297 466 := join (a:=1) (n:=192) (m:=105) (z:=427) (w:=39) s19531x0_1 s19531x1_2
private theorem p19531x0_1 : Sum (page 19531) 0 32 47148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19531x1_2 : Sum (page 19531) 32 32 (-38026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19531x2_3 : Sum (page 19531) 64 32 (-48523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19531x1_3 : Sum (page 19531) 32 64 (-86549) := join (a:=32) (n:=32) (m:=32) (z:=(-38026)) (w:=(-48523)) p19531x1_2 p19531x2_3
private theorem p19531x0_3 : Sum (page 19531) 0 96 (-39401) := join (a:=0) (n:=32) (m:=64) (z:=47148) (w:=(-86549)) p19531x0_1 p19531x1_3
private theorem p19531x3_4 : Sum (page 19531) 96 32 34436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19531x4_5 : Sum (page 19531) 128 32 5070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19531x5_6 : Sum (page 19531) 160 8 23487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19531x4_6 : Sum (page 19531) 128 40 28557 := join (a:=128) (n:=32) (m:=8) (z:=5070) (w:=23487) p19531x4_5 p19531x5_6
private theorem p19531x3_6 : Sum (page 19531) 96 72 62993 := join (a:=96) (n:=32) (m:=40) (z:=34436) (w:=28557) p19531x3_4 p19531x4_6
private theorem p19531x0_6 : Sum (page 19531) 0 168 23592 := join (a:=0) (n:=96) (m:=72) (z:=(-39401)) (w:=62993) p19531x0_3 p19531x3_6
private theorem r19531 : Mixed 19531 19532 := rect_one (certify (K:=297) (blocks:=168) (s:=466) (t:=23592) (by decide +kernel) s19531x0_2 p19531x0_6 (by decide +kernel))
private theorem g19531 : Mixed 19532 19541 := from_sparse (skip_interval (n:=9) (w:=0x4048080e10028080604) (by decide +kernel))
private theorem s19541x0_1 : Sum (candidate 19541) 1 192 480 := checked (by decide +kernel)
private theorem s19541x1_2 : Sum (candidate 19541) 193 105 12 := checked (by decide +kernel)
private theorem s19541x0_2 : Sum (candidate 19541) 1 297 492 := join (a:=1) (n:=192) (m:=105) (z:=480) (w:=12) s19541x0_1 s19541x1_2
private theorem p19541x0_1 : Sum (page 19541) 0 32 47100 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19541x1_2 : Sum (page 19541) 32 32 (-37959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19541x2_3 : Sum (page 19541) 64 32 (-48527) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19541x1_3 : Sum (page 19541) 32 64 (-86486) := join (a:=32) (n:=32) (m:=32) (z:=(-37959)) (w:=(-48527)) p19541x1_2 p19541x2_3
private theorem p19541x0_3 : Sum (page 19541) 0 96 (-39386) := join (a:=0) (n:=32) (m:=64) (z:=47100) (w:=(-86486)) p19541x0_1 p19541x1_3
private theorem p19541x3_4 : Sum (page 19541) 96 32 34406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19541x4_5 : Sum (page 19541) 128 32 5133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19541x5_6 : Sum (page 19541) 160 8 23413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19541x4_6 : Sum (page 19541) 128 40 28546 := join (a:=128) (n:=32) (m:=8) (z:=5133) (w:=23413) p19541x4_5 p19541x5_6
private theorem p19541x3_6 : Sum (page 19541) 96 72 62952 := join (a:=96) (n:=32) (m:=40) (z:=34406) (w:=28546) p19541x3_4 p19541x4_6
private theorem p19541x0_6 : Sum (page 19541) 0 168 23566 := join (a:=0) (n:=96) (m:=72) (z:=(-39386)) (w:=62952) p19541x0_3 p19541x3_6
private theorem r19541 : Mixed 19541 19542 := rect_one (certify (K:=297) (blocks:=168) (s:=492) (t:=23566) (by decide +kernel) s19541x0_2 p19541x0_6 (by decide +kernel))
private theorem g19541 : Mixed 19542 19543 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s19543x0_1 : Sum (candidate 19543) 1 192 483 := checked (by decide +kernel)
private theorem s19543x1_2 : Sum (candidate 19543) 193 105 30 := checked (by decide +kernel)
private theorem s19543x0_2 : Sum (candidate 19543) 1 297 513 := join (a:=1) (n:=192) (m:=105) (z:=483) (w:=30) s19543x0_1 s19543x1_2
private theorem p19543x0_1 : Sum (page 19543) 0 32 47149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19543x1_2 : Sum (page 19543) 32 32 (-37910) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19543x2_3 : Sum (page 19543) 64 32 (-48546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19543x1_3 : Sum (page 19543) 32 64 (-86456) := join (a:=32) (n:=32) (m:=32) (z:=(-37910)) (w:=(-48546)) p19543x1_2 p19543x2_3
private theorem p19543x0_3 : Sum (page 19543) 0 96 (-39307) := join (a:=0) (n:=32) (m:=64) (z:=47149) (w:=(-86456)) p19543x0_1 p19543x1_3
private theorem p19543x3_4 : Sum (page 19543) 96 32 34342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19543x4_5 : Sum (page 19543) 128 32 5101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19543x5_6 : Sum (page 19543) 160 8 23409 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19543x4_6 : Sum (page 19543) 128 40 28510 := join (a:=128) (n:=32) (m:=8) (z:=5101) (w:=23409) p19543x4_5 p19543x5_6
private theorem p19543x3_6 : Sum (page 19543) 96 72 62852 := join (a:=96) (n:=32) (m:=40) (z:=34342) (w:=28510) p19543x3_4 p19543x4_6
private theorem p19543x0_6 : Sum (page 19543) 0 168 23545 := join (a:=0) (n:=96) (m:=72) (z:=(-39307)) (w:=62852) p19543x0_3 p19543x3_6
private theorem r19543 : Mixed 19543 19544 := rect_one (certify (K:=297) (blocks:=168) (s:=513) (t:=23545) (by decide +kernel) s19543x0_2 p19543x0_6 (by decide +kernel))
private theorem g19543 : Mixed 19544 19553 := from_sparse (skip_interval (n:=9) (w:=0x2001808e204058080608) (by decide +kernel))
private theorem s19553x0_1 : Sum (candidate 19553) 1 192 547 := checked (by decide +kernel)
private theorem s19553x1_2 : Sum (candidate 19553) 193 105 (-64) := checked (by decide +kernel)
private theorem s19553x0_2 : Sum (candidate 19553) 1 297 483 := join (a:=1) (n:=192) (m:=105) (z:=547) (w:=(-64)) s19553x0_1 s19553x1_2
private theorem p19553x0_1 : Sum (page 19553) 0 32 47102 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19553x1_2 : Sum (page 19553) 32 32 (-37998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19553x2_3 : Sum (page 19553) 64 32 (-48439) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19553x1_3 : Sum (page 19553) 32 64 (-86437) := join (a:=32) (n:=32) (m:=32) (z:=(-37998)) (w:=(-48439)) p19553x1_2 p19553x2_3
private theorem p19553x0_3 : Sum (page 19553) 0 96 (-39335) := join (a:=0) (n:=32) (m:=64) (z:=47102) (w:=(-86437)) p19553x0_1 p19553x1_3
private theorem p19553x3_4 : Sum (page 19553) 96 32 34407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19553x4_5 : Sum (page 19553) 128 32 5108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19553x5_6 : Sum (page 19553) 160 8 23395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19553x4_6 : Sum (page 19553) 128 40 28503 := join (a:=128) (n:=32) (m:=8) (z:=5108) (w:=23395) p19553x4_5 p19553x5_6
private theorem p19553x3_6 : Sum (page 19553) 96 72 62910 := join (a:=96) (n:=32) (m:=40) (z:=34407) (w:=28503) p19553x3_4 p19553x4_6
private theorem p19553x0_6 : Sum (page 19553) 0 168 23575 := join (a:=0) (n:=96) (m:=72) (z:=(-39335)) (w:=62910) p19553x0_3 p19553x3_6
private theorem r19553 : Mixed 19553 19554 := rect_one (certify (K:=297) (blocks:=168) (s:=483) (t:=23575) (by decide +kernel) s19553x0_2 p19553x0_6 (by decide +kernel))
private theorem g19553 : Mixed 19554 19559 := from_sparse (skip_interval (n:=5) (w:=0x2048100a02) (by decide +kernel))
private theorem s19559x0_1 : Sum (candidate 19559) 1 192 446 := checked (by decide +kernel)
private theorem s19559x1_2 : Sum (candidate 19559) 193 105 (-32) := checked (by decide +kernel)
private theorem s19559x0_2 : Sum (candidate 19559) 1 297 414 := join (a:=1) (n:=192) (m:=105) (z:=446) (w:=(-32)) s19559x0_1 s19559x1_2
private theorem p19559x0_1 : Sum (page 19559) 0 32 47084 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19559x1_2 : Sum (page 19559) 32 32 (-37902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19559x2_3 : Sum (page 19559) 64 32 (-48415) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19559x1_3 : Sum (page 19559) 32 64 (-86317) := join (a:=32) (n:=32) (m:=32) (z:=(-37902)) (w:=(-48415)) p19559x1_2 p19559x2_3
private theorem p19559x0_3 : Sum (page 19559) 0 96 (-39233) := join (a:=0) (n:=32) (m:=64) (z:=47084) (w:=(-86317)) p19559x0_1 p19559x1_3
private theorem p19559x3_4 : Sum (page 19559) 96 32 34362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19559x4_5 : Sum (page 19559) 128 32 5098 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19559x5_6 : Sum (page 19559) 160 8 23417 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19559x4_6 : Sum (page 19559) 128 40 28515 := join (a:=128) (n:=32) (m:=8) (z:=5098) (w:=23417) p19559x4_5 p19559x5_6
private theorem p19559x3_6 : Sum (page 19559) 96 72 62877 := join (a:=96) (n:=32) (m:=40) (z:=34362) (w:=28515) p19559x3_4 p19559x4_6
private theorem p19559x0_6 : Sum (page 19559) 0 168 23644 := join (a:=0) (n:=96) (m:=72) (z:=(-39233)) (w:=62877) p19559x0_3 p19559x3_6
private theorem r19559 : Mixed 19559 19560 := rect_one (certify (K:=297) (blocks:=168) (s:=414) (t:=23644) (by decide +kernel) s19559x0_2 p19559x0_6 (by decide +kernel))
private theorem g19559 : Mixed 19560 19571 := from_sparse (skip_interval (n:=11) (w:=0x80610088080a04018083e08) (by decide +kernel))
private theorem s19571x0_1 : Sum (candidate 19571) 1 192 474 := checked (by decide +kernel)
private theorem s19571x1_2 : Sum (candidate 19571) 193 105 22 := checked (by decide +kernel)
private theorem s19571x0_2 : Sum (candidate 19571) 1 297 496 := join (a:=1) (n:=192) (m:=105) (z:=474) (w:=22) s19571x0_1 s19571x1_2
private theorem p19571x0_1 : Sum (page 19571) 0 32 47127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19571x1_2 : Sum (page 19571) 32 32 (-38028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19571x2_3 : Sum (page 19571) 64 32 (-48467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19571x1_3 : Sum (page 19571) 32 64 (-86495) := join (a:=32) (n:=32) (m:=32) (z:=(-38028)) (w:=(-48467)) p19571x1_2 p19571x2_3
private theorem p19571x0_3 : Sum (page 19571) 0 96 (-39368) := join (a:=0) (n:=32) (m:=64) (z:=47127) (w:=(-86495)) p19571x0_1 p19571x1_3
private theorem p19571x3_4 : Sum (page 19571) 96 32 34360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19571x4_5 : Sum (page 19571) 128 32 5139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19571x5_6 : Sum (page 19571) 160 8 23431 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19571x4_6 : Sum (page 19571) 128 40 28570 := join (a:=128) (n:=32) (m:=8) (z:=5139) (w:=23431) p19571x4_5 p19571x5_6
private theorem p19571x3_6 : Sum (page 19571) 96 72 62930 := join (a:=96) (n:=32) (m:=40) (z:=34360) (w:=28570) p19571x3_4 p19571x4_6
private theorem p19571x0_6 : Sum (page 19571) 0 168 23562 := join (a:=0) (n:=96) (m:=72) (z:=(-39368)) (w:=62930) p19571x0_3 p19571x3_6
private theorem r19571 : Mixed 19571 19572 := rect_one (certify (K:=297) (blocks:=168) (s:=496) (t:=23562) (by decide +kernel) s19571x0_2 p19571x0_6 (by decide +kernel))
private theorem g19571 : Mixed 19572 19577 := from_sparse (skip_interval (n:=5) (w:=0x80d8084a04) (by decide +kernel))
private theorem s19577x0_1 : Sum (candidate 19577) 1 192 379 := checked (by decide +kernel)
private theorem s19577x1_2 : Sum (candidate 19577) 193 104 (-77) := checked (by decide +kernel)
private theorem s19577x0_2 : Sum (candidate 19577) 1 296 302 := join (a:=1) (n:=192) (m:=104) (z:=379) (w:=(-77)) s19577x0_1 s19577x1_2
private theorem p19577x0_1 : Sum (page 19577) 0 32 47038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19577x1_2 : Sum (page 19577) 32 32 (-37798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19577x2_3 : Sum (page 19577) 64 32 (-48373) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19577x1_3 : Sum (page 19577) 32 64 (-86171) := join (a:=32) (n:=32) (m:=32) (z:=(-37798)) (w:=(-48373)) p19577x1_2 p19577x2_3
private theorem p19577x0_3 : Sum (page 19577) 0 96 (-39133) := join (a:=0) (n:=32) (m:=64) (z:=47038) (w:=(-86171)) p19577x0_1 p19577x1_3
private theorem p19577x3_4 : Sum (page 19577) 96 32 34314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19577x4_5 : Sum (page 19577) 128 32 5074 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19577x5_6 : Sum (page 19577) 160 8 23420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19577x4_6 : Sum (page 19577) 128 40 28494 := join (a:=128) (n:=32) (m:=8) (z:=5074) (w:=23420) p19577x4_5 p19577x5_6
private theorem p19577x3_6 : Sum (page 19577) 96 72 62808 := join (a:=96) (n:=32) (m:=40) (z:=34314) (w:=28494) p19577x3_4 p19577x4_6
private theorem p19577x0_6 : Sum (page 19577) 0 168 23675 := join (a:=0) (n:=96) (m:=72) (z:=(-39133)) (w:=62808) p19577x0_3 p19577x3_6
private theorem r19577 : Mixed 19577 19578 := rect_one (certify (K:=296) (blocks:=168) (s:=302) (t:=23675) (by decide +kernel) s19577x0_2 p19577x0_6 (by decide +kernel))
private theorem g19577 : Mixed 19578 19583 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s19583x0_1 : Sum (candidate 19583) 1 192 500 := checked (by decide +kernel)
private theorem s19583x1_2 : Sum (candidate 19583) 193 104 (-39) := checked (by decide +kernel)
private theorem s19583x0_2 : Sum (candidate 19583) 1 296 461 := join (a:=1) (n:=192) (m:=104) (z:=500) (w:=(-39)) s19583x0_1 s19583x1_2
private theorem p19583x0_1 : Sum (page 19583) 0 32 47056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19583x1_2 : Sum (page 19583) 32 32 (-37901) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19583x2_3 : Sum (page 19583) 64 32 (-48424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19583x1_3 : Sum (page 19583) 32 64 (-86325) := join (a:=32) (n:=32) (m:=32) (z:=(-37901)) (w:=(-48424)) p19583x1_2 p19583x2_3
private theorem p19583x0_3 : Sum (page 19583) 0 96 (-39269) := join (a:=0) (n:=32) (m:=64) (z:=47056) (w:=(-86325)) p19583x0_1 p19583x1_3
private theorem p19583x3_4 : Sum (page 19583) 96 32 34300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19583x4_5 : Sum (page 19583) 128 32 5051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19583x5_6 : Sum (page 19583) 160 8 23434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19583x4_6 : Sum (page 19583) 128 40 28485 := join (a:=128) (n:=32) (m:=8) (z:=5051) (w:=23434) p19583x4_5 p19583x5_6
private theorem p19583x3_6 : Sum (page 19583) 96 72 62785 := join (a:=96) (n:=32) (m:=40) (z:=34300) (w:=28485) p19583x3_4 p19583x4_6
private theorem p19583x0_6 : Sum (page 19583) 0 168 23516 := join (a:=0) (n:=96) (m:=72) (z:=(-39269)) (w:=62785) p19583x0_3 p19583x3_6
private theorem r19583 : Mixed 19583 19584 := rect_one (certify (K:=296) (blocks:=168) (s:=461) (t:=23516) (by decide +kernel) s19583x0_2 p19583x0_6 (by decide +kernel))
private theorem g19583 : Mixed 19584 19597 := from_sparse (skip_interval (n:=13) (w:=0x4028081208058082604018080a80) (by decide +kernel))
private theorem s19597x0_1 : Sum (candidate 19597) 1 192 516 := checked (by decide +kernel)
private theorem s19597x1_2 : Sum (candidate 19597) 193 104 (-102) := checked (by decide +kernel)
private theorem s19597x0_2 : Sum (candidate 19597) 1 296 414 := join (a:=1) (n:=192) (m:=104) (z:=516) (w:=(-102)) s19597x0_1 s19597x1_2
private theorem p19597x0_1 : Sum (page 19597) 0 32 47018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19597x1_2 : Sum (page 19597) 32 32 (-37874) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19597x2_3 : Sum (page 19597) 64 32 (-48410) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19597x1_3 : Sum (page 19597) 32 64 (-86284) := join (a:=32) (n:=32) (m:=32) (z:=(-37874)) (w:=(-48410)) p19597x1_2 p19597x2_3
private theorem p19597x0_3 : Sum (page 19597) 0 96 (-39266) := join (a:=0) (n:=32) (m:=64) (z:=47018) (w:=(-86284)) p19597x0_1 p19597x1_3
private theorem p19597x3_4 : Sum (page 19597) 96 32 34331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19597x4_5 : Sum (page 19597) 128 32 5094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19597x5_6 : Sum (page 19597) 160 8 23404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19597x4_6 : Sum (page 19597) 128 40 28498 := join (a:=128) (n:=32) (m:=8) (z:=5094) (w:=23404) p19597x4_5 p19597x5_6
private theorem p19597x3_6 : Sum (page 19597) 96 72 62829 := join (a:=96) (n:=32) (m:=40) (z:=34331) (w:=28498) p19597x3_4 p19597x4_6
private theorem p19597x0_6 : Sum (page 19597) 0 168 23563 := join (a:=0) (n:=96) (m:=72) (z:=(-39266)) (w:=62829) p19597x0_3 p19597x3_6
private theorem r19597 : Mixed 19597 19598 := rect_one (certify (K:=296) (blocks:=168) (s:=414) (t:=23563) (by decide +kernel) s19597x0_2 p19597x0_6 (by decide +kernel))
private theorem g19597 : Mixed 19598 19603 := from_sparse (skip_interval (n:=5) (w:=0x2088400602) (by decide +kernel))
private theorem s19603x0_1 : Sum (candidate 19603) 1 192 535 := checked (by decide +kernel)
private theorem s19603x1_2 : Sum (candidate 19603) 193 104 12 := checked (by decide +kernel)
private theorem s19603x0_2 : Sum (candidate 19603) 1 296 547 := join (a:=1) (n:=192) (m:=104) (z:=535) (w:=12) s19603x0_1 s19603x1_2
private theorem p19603x0_1 : Sum (page 19603) 0 32 46976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19603x1_2 : Sum (page 19603) 32 32 (-37852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19603x2_3 : Sum (page 19603) 64 32 (-48320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19603x1_3 : Sum (page 19603) 32 64 (-86172) := join (a:=32) (n:=32) (m:=32) (z:=(-37852)) (w:=(-48320)) p19603x1_2 p19603x2_3
private theorem p19603x0_3 : Sum (page 19603) 0 96 (-39196) := join (a:=0) (n:=32) (m:=64) (z:=46976) (w:=(-86172)) p19603x0_1 p19603x1_3
private theorem p19603x3_4 : Sum (page 19603) 96 32 34246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19603x4_5 : Sum (page 19603) 128 32 5053 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19603x5_6 : Sum (page 19603) 160 8 23327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19603x4_6 : Sum (page 19603) 128 40 28380 := join (a:=128) (n:=32) (m:=8) (z:=5053) (w:=23327) p19603x4_5 p19603x5_6
private theorem p19603x3_6 : Sum (page 19603) 96 72 62626 := join (a:=96) (n:=32) (m:=40) (z:=34246) (w:=28380) p19603x3_4 p19603x4_6
private theorem p19603x0_6 : Sum (page 19603) 0 168 23430 := join (a:=0) (n:=96) (m:=72) (z:=(-39196)) (w:=62626) p19603x0_3 p19603x3_6
private theorem r19603 : Mixed 19603 19604 := rect_one (certify (K:=296) (blocks:=168) (s:=547) (t:=23430) (by decide +kernel) s19603x0_2 p19603x0_6 (by decide +kernel))
private theorem g19603 : Mixed 19604 19609 := from_sparse (skip_interval (n:=5) (w:=0x8038080604) (by decide +kernel))
private theorem s19609x0_1 : Sum (candidate 19609) 1 192 419 := checked (by decide +kernel)
private theorem s19609x1_2 : Sum (candidate 19609) 193 104 (-52) := checked (by decide +kernel)
private theorem s19609x0_2 : Sum (candidate 19609) 1 296 367 := join (a:=1) (n:=192) (m:=104) (z:=419) (w:=(-52)) s19609x0_1 s19609x1_2
private theorem p19609x0_1 : Sum (page 19609) 0 32 46972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19609x1_2 : Sum (page 19609) 32 32 (-37811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19609x2_3 : Sum (page 19609) 64 32 (-48294) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19609x1_3 : Sum (page 19609) 32 64 (-86105) := join (a:=32) (n:=32) (m:=32) (z:=(-37811)) (w:=(-48294)) p19609x1_2 p19609x2_3
private theorem p19609x0_3 : Sum (page 19609) 0 96 (-39133) := join (a:=0) (n:=32) (m:=64) (z:=46972) (w:=(-86105)) p19609x0_1 p19609x1_3
private theorem p19609x3_4 : Sum (page 19609) 96 32 34284 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19609x4_5 : Sum (page 19609) 128 32 5104 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19609x5_6 : Sum (page 19609) 160 8 23355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19609x4_6 : Sum (page 19609) 128 40 28459 := join (a:=128) (n:=32) (m:=8) (z:=5104) (w:=23355) p19609x4_5 p19609x5_6
private theorem p19609x3_6 : Sum (page 19609) 96 72 62743 := join (a:=96) (n:=32) (m:=40) (z:=34284) (w:=28459) p19609x3_4 p19609x4_6
private theorem p19609x0_6 : Sum (page 19609) 0 168 23610 := join (a:=0) (n:=96) (m:=72) (z:=(-39133)) (w:=62743) p19609x0_3 p19609x3_6
private theorem r19609 : Mixed 19609 19610 := rect_one (certify (K:=296) (blocks:=168) (s:=367) (t:=23610) (by decide +kernel) s19609x0_2 p19609x0_6 (by decide +kernel))
private theorem g19609 : Mixed 19610 19661 := from_sparse (skip_interval (n:=51) (w:=0x100602058200a02018105602189001202028101a020182052022481006020e84086020d81026023e8200602038102e02018800a02058101202) (by decide +kernel))
private theorem s19661x0_1 : Sum (candidate 19661) 1 192 462 := checked (by decide +kernel)
private theorem s19661x1_2 : Sum (candidate 19661) 193 103 (-63) := checked (by decide +kernel)
private theorem s19661x0_2 : Sum (candidate 19661) 1 295 399 := join (a:=1) (n:=192) (m:=103) (z:=462) (w:=(-63)) s19661x0_1 s19661x1_2
private theorem p19661x0_1 : Sum (page 19661) 0 32 46844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19661x1_2 : Sum (page 19661) 32 32 (-37744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19661x2_3 : Sum (page 19661) 64 32 (-48135) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19661x1_3 : Sum (page 19661) 32 64 (-85879) := join (a:=32) (n:=32) (m:=32) (z:=(-37744)) (w:=(-48135)) p19661x1_2 p19661x2_3
private theorem p19661x0_3 : Sum (page 19661) 0 96 (-39035) := join (a:=0) (n:=32) (m:=64) (z:=46844) (w:=(-85879)) p19661x0_1 p19661x1_3
private theorem p19661x3_4 : Sum (page 19661) 96 32 34154 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19661x4_5 : Sum (page 19661) 128 32 5056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19661x5_6 : Sum (page 19661) 160 8 23322 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19661x4_6 : Sum (page 19661) 128 40 28378 := join (a:=128) (n:=32) (m:=8) (z:=5056) (w:=23322) p19661x4_5 p19661x5_6
private theorem p19661x3_6 : Sum (page 19661) 96 72 62532 := join (a:=96) (n:=32) (m:=40) (z:=34154) (w:=28378) p19661x3_4 p19661x4_6
private theorem p19661x0_6 : Sum (page 19661) 0 168 23497 := join (a:=0) (n:=96) (m:=72) (z:=(-39035)) (w:=62532) p19661x0_3 p19661x3_6
private theorem r19661 : Mixed 19661 19662 := rect_one (certify (K:=295) (blocks:=168) (s:=399) (t:=23497) (by decide +kernel) s19661x0_2 p19661x0_6 (by decide +kernel))
private theorem g19661 : Mixed 19662 19681 := from_sparse (skip_interval (n:=19) (w:=0x801602018103202338200602068108e02048400e02) (by decide +kernel))
private theorem s19681x0_1 : Sum (candidate 19681) 1 192 556 := checked (by decide +kernel)
private theorem s19681x1_2 : Sum (candidate 19681) 193 103 18 := checked (by decide +kernel)
private theorem s19681x0_2 : Sum (candidate 19681) 1 295 574 := join (a:=1) (n:=192) (m:=103) (z:=556) (w:=18) s19681x0_1 s19681x1_2
private theorem p19681x0_1 : Sum (page 19681) 0 32 46810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19681x1_2 : Sum (page 19681) 32 32 (-37740) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19681x2_3 : Sum (page 19681) 64 32 (-48182) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19681x1_3 : Sum (page 19681) 32 64 (-85922) := join (a:=32) (n:=32) (m:=32) (z:=(-37740)) (w:=(-48182)) p19681x1_2 p19681x2_3
private theorem p19681x0_3 : Sum (page 19681) 0 96 (-39112) := join (a:=0) (n:=32) (m:=64) (z:=46810) (w:=(-85922)) p19681x0_1 p19681x1_3
private theorem p19681x3_4 : Sum (page 19681) 96 32 34162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19681x4_5 : Sum (page 19681) 128 32 5017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19681x5_6 : Sum (page 19681) 160 8 23255 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19681x4_6 : Sum (page 19681) 128 40 28272 := join (a:=128) (n:=32) (m:=8) (z:=5017) (w:=23255) p19681x4_5 p19681x5_6
private theorem p19681x3_6 : Sum (page 19681) 96 72 62434 := join (a:=96) (n:=32) (m:=40) (z:=34162) (w:=28272) p19681x3_4 p19681x4_6
private theorem p19681x0_6 : Sum (page 19681) 0 168 23322 := join (a:=0) (n:=96) (m:=72) (z:=(-39112)) (w:=62434) p19681x0_3 p19681x3_6
private theorem r19681 : Mixed 19681 19682 := rect_one (certify (K:=295) (blocks:=168) (s:=574) (t:=23322) (by decide +kernel) s19681x0_2 p19681x0_6 (by decide +kernel))
private theorem g19681 : Mixed 19682 19683 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s19683x0_1 : Sum (candidate 19683) 1 192 624 := checked (by decide +kernel)
private theorem s19683x1_2 : Sum (candidate 19683) 193 103 (-13) := checked (by decide +kernel)
private theorem s19683x0_2 : Sum (candidate 19683) 1 295 611 := join (a:=1) (n:=192) (m:=103) (z:=624) (w:=(-13)) s19683x0_1 s19683x1_2
private theorem p19683x0_1 : Sum (page 19683) 0 32 46761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19683x1_2 : Sum (page 19683) 32 32 (-37703) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19683x2_3 : Sum (page 19683) 64 32 (-48190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19683x1_3 : Sum (page 19683) 32 64 (-85893) := join (a:=32) (n:=32) (m:=32) (z:=(-37703)) (w:=(-48190)) p19683x1_2 p19683x2_3
private theorem p19683x0_3 : Sum (page 19683) 0 96 (-39132) := join (a:=0) (n:=32) (m:=64) (z:=46761) (w:=(-85893)) p19683x0_1 p19683x1_3
private theorem p19683x3_4 : Sum (page 19683) 96 32 34175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19683x4_5 : Sum (page 19683) 128 32 4996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19683x5_6 : Sum (page 19683) 160 8 23246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19683x4_6 : Sum (page 19683) 128 40 28242 := join (a:=128) (n:=32) (m:=8) (z:=4996) (w:=23246) p19683x4_5 p19683x5_6
private theorem p19683x3_6 : Sum (page 19683) 96 72 62417 := join (a:=96) (n:=32) (m:=40) (z:=34175) (w:=28242) p19683x3_4 p19683x4_6
private theorem p19683x0_6 : Sum (page 19683) 0 168 23285 := join (a:=0) (n:=96) (m:=72) (z:=(-39132)) (w:=62417) p19683x0_3 p19683x3_6
private theorem r19683 : Mixed 19683 19684 := rect_one (certify (K:=295) (blocks:=168) (s:=611) (t:=23285) (by decide +kernel) s19683x0_2 p19683x0_6 (by decide +kernel))
private theorem g19683 : Mixed 19684 19687 := from_sparse (skip_interval (n:=3) (w:=0x80a04) (by decide +kernel))
private theorem s19687x0_1 : Sum (candidate 19687) 1 192 635 := checked (by decide +kernel)
private theorem s19687x1_2 : Sum (candidate 19687) 193 103 (-149) := checked (by decide +kernel)
private theorem s19687x0_2 : Sum (candidate 19687) 1 295 486 := join (a:=1) (n:=192) (m:=103) (z:=635) (w:=(-149)) s19687x0_1 s19687x1_2
private theorem p19687x0_1 : Sum (page 19687) 0 32 46718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19687x1_2 : Sum (page 19687) 32 32 (-37594) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19687x2_3 : Sum (page 19687) 64 32 (-48125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19687x1_3 : Sum (page 19687) 32 64 (-85719) := join (a:=32) (n:=32) (m:=32) (z:=(-37594)) (w:=(-48125)) p19687x1_2 p19687x2_3
private theorem p19687x0_3 : Sum (page 19687) 0 96 (-39001) := join (a:=0) (n:=32) (m:=64) (z:=46718) (w:=(-85719)) p19687x0_1 p19687x1_3
private theorem p19687x3_4 : Sum (page 19687) 96 32 34146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19687x4_5 : Sum (page 19687) 128 32 5015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19687x5_6 : Sum (page 19687) 160 8 23250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19687x4_6 : Sum (page 19687) 128 40 28265 := join (a:=128) (n:=32) (m:=8) (z:=5015) (w:=23250) p19687x4_5 p19687x5_6
private theorem p19687x3_6 : Sum (page 19687) 96 72 62411 := join (a:=96) (n:=32) (m:=40) (z:=34146) (w:=28265) p19687x3_4 p19687x4_6
private theorem p19687x0_6 : Sum (page 19687) 0 168 23410 := join (a:=0) (n:=96) (m:=72) (z:=(-39001)) (w:=62411) p19687x0_3 p19687x3_6
private theorem r19687 : Mixed 19687 19688 := rect_one (certify (K:=295) (blocks:=168) (s:=486) (t:=23410) (by decide +kernel) s19687x0_2 p19687x0_6 (by decide +kernel))
private theorem g19687 : Mixed 19688 19697 := from_sparse (skip_interval (n:=9) (w:=0x10018085e04038080608) (by decide +kernel))
private theorem s19697x0_1 : Sum (candidate 19697) 1 192 522 := checked (by decide +kernel)
private theorem s19697x1_2 : Sum (candidate 19697) 193 104 123 := checked (by decide +kernel)
private theorem s19697x0_2 : Sum (candidate 19697) 1 296 645 := join (a:=1) (n:=192) (m:=104) (z:=522) (w:=123) s19697x0_1 s19697x1_2
private theorem p19697x0_1 : Sum (page 19697) 0 32 46787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19697x1_2 : Sum (page 19697) 32 32 (-37731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19697x2_3 : Sum (page 19697) 64 32 (-48144) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19697x1_3 : Sum (page 19697) 32 64 (-85875) := join (a:=32) (n:=32) (m:=32) (z:=(-37731)) (w:=(-48144)) p19697x1_2 p19697x2_3
private theorem p19697x0_3 : Sum (page 19697) 0 96 (-39088) := join (a:=0) (n:=32) (m:=64) (z:=46787) (w:=(-85875)) p19697x0_1 p19697x1_3
private theorem p19697x3_4 : Sum (page 19697) 96 32 34070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19697x4_5 : Sum (page 19697) 128 32 5104 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19697x5_6 : Sum (page 19697) 160 7 29166 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19697x4_6 : Sum (page 19697) 128 39 34270 := join (a:=128) (n:=32) (m:=7) (z:=5104) (w:=29166) p19697x4_5 p19697x5_6
private theorem p19697x3_6 : Sum (page 19697) 96 71 68340 := join (a:=96) (n:=32) (m:=39) (z:=34070) (w:=34270) p19697x3_4 p19697x4_6
private theorem p19697x0_6 : Sum (page 19697) 0 167 29252 := join (a:=0) (n:=96) (m:=71) (z:=(-39088)) (w:=68340) p19697x0_3 p19697x3_6
private theorem r19697 : Mixed 19697 19698 := rect_one (certify (K:=296) (blocks:=167) (s:=645) (t:=29252) (by decide +kernel) s19697x0_2 p19697x0_6 (by decide +kernel))
private theorem g19697 : Mixed 19698 19699 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s19699x0_1 : Sum (candidate 19699) 1 192 576 := checked (by decide +kernel)
private theorem s19699x1_2 : Sum (candidate 19699) 193 104 61 := checked (by decide +kernel)
private theorem s19699x0_2 : Sum (candidate 19699) 1 296 637 := join (a:=1) (n:=192) (m:=104) (z:=576) (w:=61) s19699x0_1 s19699x1_2
private theorem p19699x0_1 : Sum (page 19699) 0 32 46743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19699x1_2 : Sum (page 19699) 32 32 (-37655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19699x2_3 : Sum (page 19699) 64 32 (-48114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19699x1_3 : Sum (page 19699) 32 64 (-85769) := join (a:=32) (n:=32) (m:=32) (z:=(-37655)) (w:=(-48114)) p19699x1_2 p19699x2_3
private theorem p19699x0_3 : Sum (page 19699) 0 96 (-39026) := join (a:=0) (n:=32) (m:=64) (z:=46743) (w:=(-85769)) p19699x0_1 p19699x1_3
private theorem p19699x3_4 : Sum (page 19699) 96 32 34072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19699x4_5 : Sum (page 19699) 128 32 5056 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19699x5_6 : Sum (page 19699) 160 7 29158 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19699x4_6 : Sum (page 19699) 128 39 34214 := join (a:=128) (n:=32) (m:=7) (z:=5056) (w:=29158) p19699x4_5 p19699x5_6
private theorem p19699x3_6 : Sum (page 19699) 96 71 68286 := join (a:=96) (n:=32) (m:=39) (z:=34072) (w:=34214) p19699x3_4 p19699x4_6
private theorem p19699x0_6 : Sum (page 19699) 0 167 29260 := join (a:=0) (n:=96) (m:=71) (z:=(-39026)) (w:=68286) p19699x0_3 p19699x3_6
private theorem r19699 : Mixed 19699 19700 := rect_one (certify (K:=296) (blocks:=167) (s:=637) (t:=29260) (by decide +kernel) s19699x0_2 p19699x0_6 (by decide +kernel))
private theorem g19699 : Mixed 19700 19709 := from_sparse (skip_interval (n:=9) (w:=0x4018080a08088081204) (by decide +kernel))
private theorem s19709x0_1 : Sum (candidate 19709) 1 192 618 := checked (by decide +kernel)
private theorem s19709x1_2 : Sum (candidate 19709) 193 104 6 := checked (by decide +kernel)
private theorem s19709x0_2 : Sum (candidate 19709) 1 296 624 := join (a:=1) (n:=192) (m:=104) (z:=618) (w:=6) s19709x0_1 s19709x1_2
private theorem p19709x0_1 : Sum (page 19709) 0 32 46730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19709x1_2 : Sum (page 19709) 32 32 (-37663) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19709x2_3 : Sum (page 19709) 64 32 (-48129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19709x1_3 : Sum (page 19709) 32 64 (-85792) := join (a:=32) (n:=32) (m:=32) (z:=(-37663)) (w:=(-48129)) p19709x1_2 p19709x2_3
private theorem p19709x0_3 : Sum (page 19709) 0 96 (-39062) := join (a:=0) (n:=32) (m:=64) (z:=46730) (w:=(-85792)) p19709x0_1 p19709x1_3
private theorem p19709x3_4 : Sum (page 19709) 96 32 34120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19709x4_5 : Sum (page 19709) 128 32 5051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19709x5_6 : Sum (page 19709) 160 7 29164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19709x4_6 : Sum (page 19709) 128 39 34215 := join (a:=128) (n:=32) (m:=7) (z:=5051) (w:=29164) p19709x4_5 p19709x5_6
private theorem p19709x3_6 : Sum (page 19709) 96 71 68335 := join (a:=96) (n:=32) (m:=39) (z:=34120) (w:=34215) p19709x3_4 p19709x4_6
private theorem p19709x0_6 : Sum (page 19709) 0 167 29273 := join (a:=0) (n:=96) (m:=71) (z:=(-39062)) (w:=68335) p19709x0_3 p19709x3_6
private theorem r19709 : Mixed 19709 19710 := rect_one (certify (K:=296) (blocks:=167) (s:=624) (t:=29273) (by decide +kernel) s19709x0_2 p19709x0_6 (by decide +kernel))
private theorem g19709 : Mixed 19710 19717 := from_sparse (skip_interval (n:=7) (w:=0x100a02019342e02) (by decide +kernel))
private theorem s19717x0_1 : Sum (candidate 19717) 1 192 522 := checked (by decide +kernel)
private theorem s19717x1_2 : Sum (candidate 19717) 193 104 100 := checked (by decide +kernel)
private theorem s19717x0_2 : Sum (candidate 19717) 1 296 622 := join (a:=1) (n:=192) (m:=104) (z:=522) (w:=100) s19717x0_1 s19717x1_2
private theorem p19717x0_1 : Sum (page 19717) 0 32 46697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19717x1_2 : Sum (page 19717) 32 32 (-37691) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19717x2_3 : Sum (page 19717) 64 32 (-48072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19717x1_3 : Sum (page 19717) 32 64 (-85763) := join (a:=32) (n:=32) (m:=32) (z:=(-37691)) (w:=(-48072)) p19717x1_2 p19717x2_3
private theorem p19717x0_3 : Sum (page 19717) 0 96 (-39066) := join (a:=0) (n:=32) (m:=64) (z:=46697) (w:=(-85763)) p19717x0_1 p19717x1_3
private theorem p19717x3_4 : Sum (page 19717) 96 32 34072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19717x4_5 : Sum (page 19717) 128 32 5094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19717x5_6 : Sum (page 19717) 160 7 29175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19717x4_6 : Sum (page 19717) 128 39 34269 := join (a:=128) (n:=32) (m:=7) (z:=5094) (w:=29175) p19717x4_5 p19717x5_6
private theorem p19717x3_6 : Sum (page 19717) 96 71 68341 := join (a:=96) (n:=32) (m:=39) (z:=34072) (w:=34269) p19717x3_4 p19717x4_6
private theorem p19717x0_6 : Sum (page 19717) 0 167 29275 := join (a:=0) (n:=96) (m:=71) (z:=(-39066)) (w:=68341) p19717x0_3 p19717x3_6
private theorem r19717 : Mixed 19717 19718 := rect_one (certify (K:=296) (blocks:=167) (s:=622) (t:=29275) (by decide +kernel) s19717x0_2 p19717x0_6 (by decide +kernel))
private theorem g19717 : Mixed 19718 19727 := from_sparse (skip_interval (n:=9) (w:=0x201810f202068201202) (by decide +kernel))
private theorem s19727x0_1 : Sum (candidate 19727) 1 192 430 := checked (by decide +kernel)
private theorem s19727x1_2 : Sum (candidate 19727) 193 104 142 := checked (by decide +kernel)
private theorem s19727x0_2 : Sum (candidate 19727) 1 296 572 := join (a:=1) (n:=192) (m:=104) (z:=430) (w:=142) s19727x0_1 s19727x1_2
private theorem p19727x0_1 : Sum (page 19727) 0 32 46697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19727x1_2 : Sum (page 19727) 32 32 (-37627) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19727x2_3 : Sum (page 19727) 64 32 (-48074) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19727x1_3 : Sum (page 19727) 32 64 (-85701) := join (a:=32) (n:=32) (m:=32) (z:=(-37627)) (w:=(-48074)) p19727x1_2 p19727x2_3
private theorem p19727x0_3 : Sum (page 19727) 0 96 (-39004) := join (a:=0) (n:=32) (m:=64) (z:=46697) (w:=(-85701)) p19727x0_1 p19727x1_3
private theorem p19727x3_4 : Sum (page 19727) 96 32 34119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19727x4_5 : Sum (page 19727) 128 32 5065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19727x5_6 : Sum (page 19727) 160 7 29145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19727x4_6 : Sum (page 19727) 128 39 34210 := join (a:=128) (n:=32) (m:=7) (z:=5065) (w:=29145) p19727x4_5 p19727x5_6
private theorem p19727x3_6 : Sum (page 19727) 96 71 68329 := join (a:=96) (n:=32) (m:=39) (z:=34119) (w:=34210) p19727x3_4 p19727x4_6
private theorem p19727x0_6 : Sum (page 19727) 0 167 29325 := join (a:=0) (n:=96) (m:=71) (z:=(-39004)) (w:=68329) p19727x0_3 p19727x3_6
private theorem r19727 : Mixed 19727 19728 := rect_one (certify (K:=296) (blocks:=167) (s:=572) (t:=29325) (by decide +kernel) s19727x0_2 p19727x0_6 (by decide +kernel))
private theorem g19727 : Mixed 19728 19739 := from_sparse (skip_interval (n:=11) (w:=0x83608028080e0401808da10) (by decide +kernel))
private theorem s19739x0_1 : Sum (candidate 19739) 1 192 544 := checked (by decide +kernel)
private theorem s19739x1_2 : Sum (candidate 19739) 193 104 233 := checked (by decide +kernel)
private theorem s19739x0_2 : Sum (candidate 19739) 1 296 777 := join (a:=1) (n:=192) (m:=104) (z:=544) (w:=233) s19739x0_1 s19739x1_2
private theorem p19739x0_1 : Sum (page 19739) 0 32 46616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19739x1_2 : Sum (page 19739) 32 32 (-37566) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19739x2_3 : Sum (page 19739) 64 32 (-48030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19739x1_3 : Sum (page 19739) 32 64 (-85596) := join (a:=32) (n:=32) (m:=32) (z:=(-37566)) (w:=(-48030)) p19739x1_2 p19739x2_3
private theorem p19739x0_3 : Sum (page 19739) 0 96 (-38980) := join (a:=0) (n:=32) (m:=64) (z:=46616) (w:=(-85596)) p19739x0_1 p19739x1_3
private theorem p19739x3_4 : Sum (page 19739) 96 32 33996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19739x4_5 : Sum (page 19739) 128 32 5028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19739x5_6 : Sum (page 19739) 160 7 29076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19739x4_6 : Sum (page 19739) 128 39 34104 := join (a:=128) (n:=32) (m:=7) (z:=5028) (w:=29076) p19739x4_5 p19739x5_6
private theorem p19739x3_6 : Sum (page 19739) 96 71 68100 := join (a:=96) (n:=32) (m:=39) (z:=33996) (w:=34104) p19739x3_4 p19739x4_6
private theorem p19739x0_6 : Sum (page 19739) 0 167 29120 := join (a:=0) (n:=96) (m:=71) (z:=(-38980)) (w:=68100) p19739x0_3 p19739x3_6
private theorem r19739 : Mixed 19739 19740 := rect_one (certify (K:=296) (blocks:=167) (s:=777) (t:=29120) (by decide +kernel) s19739x0_2 p19739x0_6 (by decide +kernel))
private theorem g19739 : Mixed 19740 19751 := from_sparse (skip_interval (n:=11) (w:=0x80604188080a20018082604) (by decide +kernel))
private theorem s19751x0_1 : Sum (candidate 19751) 1 192 441 := checked (by decide +kernel)
private theorem s19751x1_2 : Sum (candidate 19751) 193 104 239 := checked (by decide +kernel)
private theorem s19751x0_2 : Sum (candidate 19751) 1 296 680 := join (a:=1) (n:=192) (m:=104) (z:=441) (w:=239) s19751x0_1 s19751x1_2
private theorem p19751x0_1 : Sum (page 19751) 0 32 46619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19751x1_2 : Sum (page 19751) 32 32 (-37634) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19751x2_3 : Sum (page 19751) 64 32 (-47961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19751x1_3 : Sum (page 19751) 32 64 (-85595) := join (a:=32) (n:=32) (m:=32) (z:=(-37634)) (w:=(-47961)) p19751x1_2 p19751x2_3
private theorem p19751x0_3 : Sum (page 19751) 0 96 (-38976) := join (a:=0) (n:=32) (m:=64) (z:=46619) (w:=(-85595)) p19751x0_1 p19751x1_3
private theorem p19751x3_4 : Sum (page 19751) 96 32 34094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19751x4_5 : Sum (page 19751) 128 32 5045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19751x5_6 : Sum (page 19751) 160 7 29054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19751x4_6 : Sum (page 19751) 128 39 34099 := join (a:=128) (n:=32) (m:=7) (z:=5045) (w:=29054) p19751x4_5 p19751x5_6
private theorem p19751x3_6 : Sum (page 19751) 96 71 68193 := join (a:=96) (n:=32) (m:=39) (z:=34094) (w:=34099) p19751x3_4 p19751x4_6
private theorem p19751x0_6 : Sum (page 19751) 0 167 29217 := join (a:=0) (n:=96) (m:=71) (z:=(-38976)) (w:=68193) p19751x0_3 p19751x3_6
private theorem r19751 : Mixed 19751 19752 := rect_one (certify (K:=296) (blocks:=167) (s:=680) (t:=29217) (by decide +kernel) s19751x0_2 p19751x0_6 (by decide +kernel))
private theorem g19751 : Mixed 19752 19753 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s19753x0_1 : Sum (candidate 19753) 1 192 430 := checked (by decide +kernel)
private theorem s19753x1_2 : Sum (candidate 19753) 193 104 232 := checked (by decide +kernel)
private theorem s19753x0_2 : Sum (candidate 19753) 1 296 662 := join (a:=1) (n:=192) (m:=104) (z:=430) (w:=232) s19753x0_1 s19753x1_2
private theorem p19753x0_1 : Sum (page 19753) 0 32 46663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19753x1_2 : Sum (page 19753) 32 32 (-37603) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19753x2_3 : Sum (page 19753) 64 32 (-47968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19753x1_3 : Sum (page 19753) 32 64 (-85571) := join (a:=32) (n:=32) (m:=32) (z:=(-37603)) (w:=(-47968)) p19753x1_2 p19753x2_3
private theorem p19753x0_3 : Sum (page 19753) 0 96 (-38908) := join (a:=0) (n:=32) (m:=64) (z:=46663) (w:=(-85571)) p19753x0_1 p19753x1_3
private theorem p19753x3_4 : Sum (page 19753) 96 32 34020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19753x4_5 : Sum (page 19753) 128 32 5062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19753x5_6 : Sum (page 19753) 160 7 29061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19753x4_6 : Sum (page 19753) 128 39 34123 := join (a:=128) (n:=32) (m:=7) (z:=5062) (w:=29061) p19753x4_5 p19753x5_6
private theorem p19753x3_6 : Sum (page 19753) 96 71 68143 := join (a:=96) (n:=32) (m:=39) (z:=34020) (w:=34123) p19753x3_4 p19753x4_6
private theorem p19753x0_6 : Sum (page 19753) 0 167 29235 := join (a:=0) (n:=96) (m:=71) (z:=(-38908)) (w:=68143) p19753x0_3 p19753x3_6
private theorem r19753 : Mixed 19753 19754 := rect_one (certify (K:=296) (blocks:=167) (s:=662) (t:=29235) (by decide +kernel) s19753x0_2 p19753x0_6 (by decide +kernel))
private theorem g19753 : Mixed 19754 19759 := from_sparse (skip_interval (n:=5) (w:=0x20b8101202) (by decide +kernel))
private theorem s19759x0_1 : Sum (candidate 19759) 1 192 572 := checked (by decide +kernel)
private theorem s19759x1_2 : Sum (candidate 19759) 193 103 (-2) := checked (by decide +kernel)
private theorem s19759x0_2 : Sum (candidate 19759) 1 295 570 := join (a:=1) (n:=192) (m:=103) (z:=572) (w:=(-2)) s19759x0_1 s19759x1_2
private theorem p19759x0_1 : Sum (page 19759) 0 32 46590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19759x1_2 : Sum (page 19759) 32 32 (-37540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19759x2_3 : Sum (page 19759) 64 32 (-47949) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19759x1_3 : Sum (page 19759) 32 64 (-85489) := join (a:=32) (n:=32) (m:=32) (z:=(-37540)) (w:=(-47949)) p19759x1_2 p19759x2_3
private theorem p19759x0_3 : Sum (page 19759) 0 96 (-38899) := join (a:=0) (n:=32) (m:=64) (z:=46590) (w:=(-85489)) p19759x0_1 p19759x1_3
private theorem p19759x3_4 : Sum (page 19759) 96 32 33997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19759x4_5 : Sum (page 19759) 128 32 5048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19759x5_6 : Sum (page 19759) 160 7 29080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19759x4_6 : Sum (page 19759) 128 39 34128 := join (a:=128) (n:=32) (m:=7) (z:=5048) (w:=29080) p19759x4_5 p19759x5_6
private theorem p19759x3_6 : Sum (page 19759) 96 71 68125 := join (a:=96) (n:=32) (m:=39) (z:=33997) (w:=34128) p19759x3_4 p19759x4_6
private theorem p19759x0_6 : Sum (page 19759) 0 167 29226 := join (a:=0) (n:=96) (m:=71) (z:=(-38899)) (w:=68125) p19759x0_3 p19759x3_6
private theorem r19759 : Mixed 19759 19760 := rect_one (certify (K:=295) (blocks:=167) (s:=570) (t:=29226) (by decide +kernel) s19759x0_2 p19759x0_6 (by decide +kernel))
private theorem g19759 : Mixed 19760 19763 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s19763x0_1 : Sum (candidate 19763) 1 192 581 := checked (by decide +kernel)
private theorem s19763x1_2 : Sum (candidate 19763) 193 103 31 := checked (by decide +kernel)
private theorem s19763x0_2 : Sum (candidate 19763) 1 295 612 := join (a:=1) (n:=192) (m:=103) (z:=581) (w:=31) s19763x0_1 s19763x1_2
private theorem p19763x0_1 : Sum (page 19763) 0 32 46634 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19763x1_2 : Sum (page 19763) 32 32 (-37591) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19763x2_3 : Sum (page 19763) 64 32 (-47942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19763x1_3 : Sum (page 19763) 32 64 (-85533) := join (a:=32) (n:=32) (m:=32) (z:=(-37591)) (w:=(-47942)) p19763x1_2 p19763x2_3
private theorem p19763x0_3 : Sum (page 19763) 0 96 (-38899) := join (a:=0) (n:=32) (m:=64) (z:=46634) (w:=(-85533)) p19763x0_1 p19763x1_3
private theorem p19763x3_4 : Sum (page 19763) 96 32 34009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19763x4_5 : Sum (page 19763) 128 32 5017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19763x5_6 : Sum (page 19763) 160 7 29057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19763x4_6 : Sum (page 19763) 128 39 34074 := join (a:=128) (n:=32) (m:=7) (z:=5017) (w:=29057) p19763x4_5 p19763x5_6
private theorem p19763x3_6 : Sum (page 19763) 96 71 68083 := join (a:=96) (n:=32) (m:=39) (z:=34009) (w:=34074) p19763x3_4 p19763x4_6
private theorem p19763x0_6 : Sum (page 19763) 0 167 29184 := join (a:=0) (n:=96) (m:=71) (z:=(-38899)) (w:=68083) p19763x0_3 p19763x3_6
private theorem r19763 : Mixed 19763 19764 := rect_one (certify (K:=295) (blocks:=167) (s:=612) (t:=29184) (by decide +kernel) s19763x0_2 p19763x0_6 (by decide +kernel))
private theorem g19763 : Mixed 19764 19777 := from_sparse (skip_interval (n:=13) (w:=0x400c8081204088086a08018080a04) (by decide +kernel))
private theorem h0_1 : Mixed 19373 19374 := r19373
private theorem h1_2 : Mixed 19374 19379 := g19373
private theorem h2_3 : Mixed 19379 19380 := r19379
private theorem h1_3 : Mixed 19374 19380 := mixed_join (b:=19379) h1_2 h2_3
private theorem h0_3 : Mixed 19373 19380 := mixed_join (b:=19374) h0_1 h1_3
private theorem h3_4 : Mixed 19380 19381 := g19379
private theorem h4_5 : Mixed 19381 19382 := r19381
private theorem h5_6 : Mixed 19382 19387 := g19381
private theorem h4_6 : Mixed 19381 19387 := mixed_join (b:=19382) h4_5 h5_6
private theorem h3_6 : Mixed 19380 19387 := mixed_join (b:=19381) h3_4 h4_6
private theorem h0_6 : Mixed 19373 19387 := mixed_join (b:=19380) h0_3 h3_6
private theorem h6_7 : Mixed 19387 19388 := r19387
private theorem h7_8 : Mixed 19388 19391 := g19387
private theorem h8_9 : Mixed 19391 19392 := r19391
private theorem h7_9 : Mixed 19388 19392 := mixed_join (b:=19391) h7_8 h8_9
private theorem h6_9 : Mixed 19387 19392 := mixed_join (b:=19388) h6_7 h7_9
private theorem h9_10 : Mixed 19392 19403 := g19391
private theorem h10_11 : Mixed 19403 19404 := r19403
private theorem h11_12 : Mixed 19404 19417 := g19403
private theorem h10_12 : Mixed 19403 19417 := mixed_join (b:=19404) h10_11 h11_12
private theorem h9_12 : Mixed 19392 19417 := mixed_join (b:=19403) h9_10 h10_12
private theorem h6_12 : Mixed 19387 19417 := mixed_join (b:=19392) h6_9 h9_12
private theorem h0_12 : Mixed 19373 19417 := mixed_join (b:=19387) h0_6 h6_12
private theorem h12_13 : Mixed 19417 19418 := r19417
private theorem h13_14 : Mixed 19418 19421 := g19417
private theorem h14_15 : Mixed 19421 19422 := r19421
private theorem h13_15 : Mixed 19418 19422 := mixed_join (b:=19421) h13_14 h14_15
private theorem h12_15 : Mixed 19417 19422 := mixed_join (b:=19418) h12_13 h13_15
private theorem h15_16 : Mixed 19422 19423 := g19421
private theorem h16_17 : Mixed 19423 19424 := r19423
private theorem h17_18 : Mixed 19424 19427 := g19423
private theorem h16_18 : Mixed 19423 19427 := mixed_join (b:=19424) h16_17 h17_18
private theorem h15_18 : Mixed 19422 19427 := mixed_join (b:=19423) h15_16 h16_18
private theorem h12_18 : Mixed 19417 19427 := mixed_join (b:=19422) h12_15 h15_18
private theorem h18_19 : Mixed 19427 19428 := r19427
private theorem h19_20 : Mixed 19428 19429 := g19427
private theorem h20_21 : Mixed 19429 19430 := r19429
private theorem h19_21 : Mixed 19428 19430 := mixed_join (b:=19429) h19_20 h20_21
private theorem h18_21 : Mixed 19427 19430 := mixed_join (b:=19428) h18_19 h19_21
private theorem h21_22 : Mixed 19430 19433 := g19429
private theorem h22_23 : Mixed 19433 19434 := r19433
private theorem h23_24 : Mixed 19434 19441 := g19433
private theorem h22_24 : Mixed 19433 19441 := mixed_join (b:=19434) h22_23 h23_24
private theorem h21_24 : Mixed 19430 19441 := mixed_join (b:=19433) h21_22 h22_24
private theorem h18_24 : Mixed 19427 19441 := mixed_join (b:=19430) h18_21 h21_24
private theorem h12_24 : Mixed 19417 19441 := mixed_join (b:=19427) h12_18 h18_24
private theorem h0_24 : Mixed 19373 19441 := mixed_join (b:=19417) h0_12 h12_24
private theorem h24_25 : Mixed 19441 19442 := r19441
private theorem h25_26 : Mixed 19442 19447 := g19441
private theorem h26_27 : Mixed 19447 19448 := r19447
private theorem h25_27 : Mixed 19442 19448 := mixed_join (b:=19447) h25_26 h26_27
private theorem h24_27 : Mixed 19441 19448 := mixed_join (b:=19442) h24_25 h25_27
private theorem h27_28 : Mixed 19448 19457 := g19447
private theorem h28_29 : Mixed 19457 19458 := r19457
private theorem h29_30 : Mixed 19458 19463 := g19457
private theorem h28_30 : Mixed 19457 19463 := mixed_join (b:=19458) h28_29 h29_30
private theorem h27_30 : Mixed 19448 19463 := mixed_join (b:=19457) h27_28 h28_30
private theorem h24_30 : Mixed 19441 19463 := mixed_join (b:=19448) h24_27 h27_30
private theorem h30_31 : Mixed 19463 19464 := r19463
private theorem h31_32 : Mixed 19464 19469 := g19463
private theorem h32_33 : Mixed 19469 19470 := r19469
private theorem h31_33 : Mixed 19464 19470 := mixed_join (b:=19469) h31_32 h32_33
private theorem h30_33 : Mixed 19463 19470 := mixed_join (b:=19464) h30_31 h31_33
private theorem h33_34 : Mixed 19470 19471 := g19469
private theorem h34_35 : Mixed 19471 19472 := r19471
private theorem h35_36 : Mixed 19472 19477 := g19471
private theorem h34_36 : Mixed 19471 19477 := mixed_join (b:=19472) h34_35 h35_36
private theorem h33_36 : Mixed 19470 19477 := mixed_join (b:=19471) h33_34 h34_36
private theorem h30_36 : Mixed 19463 19477 := mixed_join (b:=19470) h30_33 h33_36
private theorem h24_36 : Mixed 19441 19477 := mixed_join (b:=19463) h24_30 h30_36
private theorem h36_37 : Mixed 19477 19478 := r19477
private theorem h37_38 : Mixed 19478 19483 := g19477
private theorem h38_39 : Mixed 19483 19484 := r19483
private theorem h37_39 : Mixed 19478 19484 := mixed_join (b:=19483) h37_38 h38_39
private theorem h36_39 : Mixed 19477 19484 := mixed_join (b:=19478) h36_37 h37_39
private theorem h39_40 : Mixed 19484 19489 := g19483
private theorem h40_41 : Mixed 19489 19490 := r19489
private theorem h41_42 : Mixed 19490 19501 := g19489
private theorem h40_42 : Mixed 19489 19501 := mixed_join (b:=19490) h40_41 h41_42
private theorem h39_42 : Mixed 19484 19501 := mixed_join (b:=19489) h39_40 h40_42
private theorem h36_42 : Mixed 19477 19501 := mixed_join (b:=19484) h36_39 h39_42
private theorem h42_43 : Mixed 19501 19502 := r19501
private theorem h43_44 : Mixed 19502 19507 := g19501
private theorem h44_45 : Mixed 19507 19508 := r19507
private theorem h43_45 : Mixed 19502 19508 := mixed_join (b:=19507) h43_44 h44_45
private theorem h42_45 : Mixed 19501 19508 := mixed_join (b:=19502) h42_43 h43_45
private theorem h45_46 : Mixed 19508 19531 := g19507
private theorem h46_47 : Mixed 19531 19532 := r19531
private theorem h47_48 : Mixed 19532 19541 := g19531
private theorem h46_48 : Mixed 19531 19541 := mixed_join (b:=19532) h46_47 h47_48
private theorem h45_48 : Mixed 19508 19541 := mixed_join (b:=19531) h45_46 h46_48
private theorem h42_48 : Mixed 19501 19541 := mixed_join (b:=19508) h42_45 h45_48
private theorem h36_48 : Mixed 19477 19541 := mixed_join (b:=19501) h36_42 h42_48
private theorem h24_48 : Mixed 19441 19541 := mixed_join (b:=19477) h24_36 h36_48
private theorem h0_48 : Mixed 19373 19541 := mixed_join (b:=19441) h0_24 h24_48
private theorem h48_49 : Mixed 19541 19542 := r19541
private theorem h49_50 : Mixed 19542 19543 := g19541
private theorem h50_51 : Mixed 19543 19544 := r19543
private theorem h49_51 : Mixed 19542 19544 := mixed_join (b:=19543) h49_50 h50_51
private theorem h48_51 : Mixed 19541 19544 := mixed_join (b:=19542) h48_49 h49_51
private theorem h51_52 : Mixed 19544 19553 := g19543
private theorem h52_53 : Mixed 19553 19554 := r19553
private theorem h53_54 : Mixed 19554 19559 := g19553
private theorem h52_54 : Mixed 19553 19559 := mixed_join (b:=19554) h52_53 h53_54
private theorem h51_54 : Mixed 19544 19559 := mixed_join (b:=19553) h51_52 h52_54
private theorem h48_54 : Mixed 19541 19559 := mixed_join (b:=19544) h48_51 h51_54
private theorem h54_55 : Mixed 19559 19560 := r19559
private theorem h55_56 : Mixed 19560 19571 := g19559
private theorem h56_57 : Mixed 19571 19572 := r19571
private theorem h55_57 : Mixed 19560 19572 := mixed_join (b:=19571) h55_56 h56_57
private theorem h54_57 : Mixed 19559 19572 := mixed_join (b:=19560) h54_55 h55_57
private theorem h57_58 : Mixed 19572 19577 := g19571
private theorem h58_59 : Mixed 19577 19578 := r19577
private theorem h59_60 : Mixed 19578 19583 := g19577
private theorem h58_60 : Mixed 19577 19583 := mixed_join (b:=19578) h58_59 h59_60
private theorem h57_60 : Mixed 19572 19583 := mixed_join (b:=19577) h57_58 h58_60
private theorem h54_60 : Mixed 19559 19583 := mixed_join (b:=19572) h54_57 h57_60
private theorem h48_60 : Mixed 19541 19583 := mixed_join (b:=19559) h48_54 h54_60
private theorem h60_61 : Mixed 19583 19584 := r19583
private theorem h61_62 : Mixed 19584 19597 := g19583
private theorem h62_63 : Mixed 19597 19598 := r19597
private theorem h61_63 : Mixed 19584 19598 := mixed_join (b:=19597) h61_62 h62_63
private theorem h60_63 : Mixed 19583 19598 := mixed_join (b:=19584) h60_61 h61_63
private theorem h63_64 : Mixed 19598 19603 := g19597
private theorem h64_65 : Mixed 19603 19604 := r19603
private theorem h65_66 : Mixed 19604 19609 := g19603
private theorem h64_66 : Mixed 19603 19609 := mixed_join (b:=19604) h64_65 h65_66
private theorem h63_66 : Mixed 19598 19609 := mixed_join (b:=19603) h63_64 h64_66
private theorem h60_66 : Mixed 19583 19609 := mixed_join (b:=19598) h60_63 h63_66
private theorem h66_67 : Mixed 19609 19610 := r19609
private theorem h67_68 : Mixed 19610 19661 := g19609
private theorem h68_69 : Mixed 19661 19662 := r19661
private theorem h67_69 : Mixed 19610 19662 := mixed_join (b:=19661) h67_68 h68_69
private theorem h66_69 : Mixed 19609 19662 := mixed_join (b:=19610) h66_67 h67_69
private theorem h69_70 : Mixed 19662 19681 := g19661
private theorem h70_71 : Mixed 19681 19682 := r19681
private theorem h71_72 : Mixed 19682 19683 := g19681
private theorem h70_72 : Mixed 19681 19683 := mixed_join (b:=19682) h70_71 h71_72
private theorem h69_72 : Mixed 19662 19683 := mixed_join (b:=19681) h69_70 h70_72
private theorem h66_72 : Mixed 19609 19683 := mixed_join (b:=19662) h66_69 h69_72
private theorem h60_72 : Mixed 19583 19683 := mixed_join (b:=19609) h60_66 h66_72
private theorem h48_72 : Mixed 19541 19683 := mixed_join (b:=19583) h48_60 h60_72
private theorem h72_73 : Mixed 19683 19684 := r19683
private theorem h73_74 : Mixed 19684 19687 := g19683
private theorem h74_75 : Mixed 19687 19688 := r19687
private theorem h73_75 : Mixed 19684 19688 := mixed_join (b:=19687) h73_74 h74_75
private theorem h72_75 : Mixed 19683 19688 := mixed_join (b:=19684) h72_73 h73_75
private theorem h75_76 : Mixed 19688 19697 := g19687
private theorem h76_77 : Mixed 19697 19698 := r19697
private theorem h77_78 : Mixed 19698 19699 := g19697
private theorem h76_78 : Mixed 19697 19699 := mixed_join (b:=19698) h76_77 h77_78
private theorem h75_78 : Mixed 19688 19699 := mixed_join (b:=19697) h75_76 h76_78
private theorem h72_78 : Mixed 19683 19699 := mixed_join (b:=19688) h72_75 h75_78
private theorem h78_79 : Mixed 19699 19700 := r19699
private theorem h79_80 : Mixed 19700 19709 := g19699
private theorem h80_81 : Mixed 19709 19710 := r19709
private theorem h79_81 : Mixed 19700 19710 := mixed_join (b:=19709) h79_80 h80_81
private theorem h78_81 : Mixed 19699 19710 := mixed_join (b:=19700) h78_79 h79_81
private theorem h81_82 : Mixed 19710 19717 := g19709
private theorem h82_83 : Mixed 19717 19718 := r19717
private theorem h83_84 : Mixed 19718 19727 := g19717
private theorem h82_84 : Mixed 19717 19727 := mixed_join (b:=19718) h82_83 h83_84
private theorem h81_84 : Mixed 19710 19727 := mixed_join (b:=19717) h81_82 h82_84
private theorem h78_84 : Mixed 19699 19727 := mixed_join (b:=19710) h78_81 h81_84
private theorem h72_84 : Mixed 19683 19727 := mixed_join (b:=19699) h72_78 h78_84
private theorem h84_85 : Mixed 19727 19728 := r19727
private theorem h85_86 : Mixed 19728 19739 := g19727
private theorem h86_87 : Mixed 19739 19740 := r19739
private theorem h85_87 : Mixed 19728 19740 := mixed_join (b:=19739) h85_86 h86_87
private theorem h84_87 : Mixed 19727 19740 := mixed_join (b:=19728) h84_85 h85_87
private theorem h87_88 : Mixed 19740 19751 := g19739
private theorem h88_89 : Mixed 19751 19752 := r19751
private theorem h89_90 : Mixed 19752 19753 := g19751
private theorem h88_90 : Mixed 19751 19753 := mixed_join (b:=19752) h88_89 h89_90
private theorem h87_90 : Mixed 19740 19753 := mixed_join (b:=19751) h87_88 h88_90
private theorem h84_90 : Mixed 19727 19753 := mixed_join (b:=19740) h84_87 h87_90
private theorem h90_91 : Mixed 19753 19754 := r19753
private theorem h91_92 : Mixed 19754 19759 := g19753
private theorem h92_93 : Mixed 19759 19760 := r19759
private theorem h91_93 : Mixed 19754 19760 := mixed_join (b:=19759) h91_92 h92_93
private theorem h90_93 : Mixed 19753 19760 := mixed_join (b:=19754) h90_91 h91_93
private theorem h93_94 : Mixed 19760 19763 := g19759
private theorem h94_95 : Mixed 19763 19764 := r19763
private theorem h95_96 : Mixed 19764 19777 := g19763
private theorem h94_96 : Mixed 19763 19777 := mixed_join (b:=19764) h94_95 h95_96
private theorem h93_96 : Mixed 19760 19777 := mixed_join (b:=19763) h93_94 h94_96
private theorem h90_96 : Mixed 19753 19777 := mixed_join (b:=19760) h90_93 h93_96
private theorem h84_96 : Mixed 19727 19777 := mixed_join (b:=19753) h84_90 h90_96
private theorem h72_96 : Mixed 19683 19777 := mixed_join (b:=19727) h72_84 h84_96
private theorem h48_96 : Mixed 19541 19777 := mixed_join (b:=19683) h48_72 h72_96
private theorem h0_96 : Mixed 19373 19777 := mixed_join (b:=19541) h0_48 h48_96
public theorem rows : Mixed 19373 19777 := h0_96
end ButheNumeric.Rect.RectGroup047
