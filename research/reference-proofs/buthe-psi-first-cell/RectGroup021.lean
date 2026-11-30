module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup021
private theorem s7573x0_1 : Sum (candidate 7573) 1 192 319 := checked (by decide +kernel)
private theorem s7573x1_2 : Sum (candidate 7573) 193 192 (-3191) := checked (by decide +kernel)
private theorem s7573x2_3 : Sum (candidate 7573) 385 93 4758 := checked (by decide +kernel)
private theorem s7573x1_3 : Sum (candidate 7573) 193 285 1567 := join (a:=193) (n:=192) (m:=93) (z:=(-3191)) (w:=4758) s7573x1_2 s7573x2_3
private theorem s7573x0_3 : Sum (candidate 7573) 1 477 1886 := join (a:=1) (n:=192) (m:=285) (z:=319) (w:=1567) s7573x0_1 s7573x1_3
private theorem p7573x0_1 : Sum (page 7573) 0 32 121619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7573x1_2 : Sum (page 7573) 32 32 (-98135) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7573x0_2 : Sum (page 7573) 0 64 23484 := join (a:=0) (n:=32) (m:=32) (z:=121619) (w:=(-98135)) p7573x0_1 p7573x1_2
private theorem p7573x2_3 : Sum (page 7573) 64 32 (-125263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7573x3_4 : Sum (page 7573) 96 32 88886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7573x2_4 : Sum (page 7573) 64 64 (-36377) := join (a:=64) (n:=32) (m:=32) (z:=(-125263)) (w:=88886) p7573x2_3 p7573x3_4
private theorem p7573x0_4 : Sum (page 7573) 0 128 (-12893) := join (a:=0) (n:=64) (m:=64) (z:=23484) (w:=(-36377)) p7573x0_2 p7573x2_4
private theorem p7573x4_5 : Sum (page 7573) 128 32 13181 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7573x5_6 : Sum (page 7573) 160 32 4373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7573x4_6 : Sum (page 7573) 128 64 17554 := join (a:=128) (n:=32) (m:=32) (z:=13181) (w:=4373) p7573x4_5 p7573x5_6
private theorem p7573x6_7 : Sum (page 7573) 192 32 (-57882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7573x7_8 : Sum (page 7573) 224 32 63778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7573x8_9 : Sum (page 7573) 256 14 (-22936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7573x7_9 : Sum (page 7573) 224 46 40842 := join (a:=224) (n:=32) (m:=14) (z:=63778) (w:=(-22936)) p7573x7_8 p7573x8_9
private theorem p7573x6_9 : Sum (page 7573) 192 78 (-17040) := join (a:=192) (n:=32) (m:=46) (z:=(-57882)) (w:=40842) p7573x6_7 p7573x7_9
private theorem p7573x4_9 : Sum (page 7573) 128 142 514 := join (a:=128) (n:=64) (m:=78) (z:=17554) (w:=(-17040)) p7573x4_6 p7573x6_9
private theorem p7573x0_9 : Sum (page 7573) 0 270 (-12379) := join (a:=0) (n:=128) (m:=142) (z:=(-12893)) (w:=514) p7573x0_4 p7573x4_9
private theorem r7573 : Mixed 7573 7574 := rect_one (certify (K:=477) (blocks:=270) (s:=1886) (t:=(-12379)) (by decide +kernel) s7573x0_3 p7573x0_9 (by decide +kernel))
private theorem g7573 : Mixed 7574 7577 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s7577x0_1 : Sum (candidate 7577) 1 192 294 := checked (by decide +kernel)
private theorem s7577x1_2 : Sum (candidate 7577) 193 192 (-3183) := checked (by decide +kernel)
private theorem s7577x2_3 : Sum (candidate 7577) 385 93 4573 := checked (by decide +kernel)
private theorem s7577x1_3 : Sum (candidate 7577) 193 285 1390 := join (a:=193) (n:=192) (m:=93) (z:=(-3183)) (w:=4573) s7577x1_2 s7577x2_3
private theorem s7577x0_3 : Sum (candidate 7577) 1 477 1684 := join (a:=1) (n:=192) (m:=285) (z:=294) (w:=1390) s7577x0_1 s7577x1_3
private theorem p7577x0_1 : Sum (page 7577) 0 32 121639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7577x1_2 : Sum (page 7577) 32 32 (-98010) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7577x0_2 : Sum (page 7577) 0 64 23629 := join (a:=0) (n:=32) (m:=32) (z:=121639) (w:=(-98010)) p7577x0_1 p7577x1_2
private theorem p7577x2_3 : Sum (page 7577) 64 32 (-125170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7577x3_4 : Sum (page 7577) 96 32 88739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7577x2_4 : Sum (page 7577) 64 64 (-36431) := join (a:=64) (n:=32) (m:=32) (z:=(-125170)) (w:=88739) p7577x2_3 p7577x3_4
private theorem p7577x0_4 : Sum (page 7577) 0 128 (-12802) := join (a:=0) (n:=64) (m:=64) (z:=23629) (w:=(-36431)) p7577x0_2 p7577x2_4
private theorem p7577x4_5 : Sum (page 7577) 128 32 13201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7577x5_6 : Sum (page 7577) 160 32 4285 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7577x4_6 : Sum (page 7577) 128 64 17486 := join (a:=128) (n:=32) (m:=32) (z:=13201) (w:=4285) p7577x4_5 p7577x5_6
private theorem p7577x6_7 : Sum (page 7577) 192 32 (-57772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7577x7_8 : Sum (page 7577) 224 32 63811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7577x8_9 : Sum (page 7577) 256 14 (-22900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7577x7_9 : Sum (page 7577) 224 46 40911 := join (a:=224) (n:=32) (m:=14) (z:=63811) (w:=(-22900)) p7577x7_8 p7577x8_9
private theorem p7577x6_9 : Sum (page 7577) 192 78 (-16861) := join (a:=192) (n:=32) (m:=46) (z:=(-57772)) (w:=40911) p7577x6_7 p7577x7_9
private theorem p7577x4_9 : Sum (page 7577) 128 142 625 := join (a:=128) (n:=64) (m:=78) (z:=17486) (w:=(-16861)) p7577x4_6 p7577x6_9
private theorem p7577x0_9 : Sum (page 7577) 0 270 (-12177) := join (a:=0) (n:=128) (m:=142) (z:=(-12802)) (w:=625) p7577x0_4 p7577x4_9
private theorem r7577 : Mixed 7577 7578 := rect_one (certify (K:=477) (blocks:=270) (s:=1684) (t:=(-12177)) (by decide +kernel) s7577x0_3 p7577x0_9 (by decide +kernel))
private theorem g7577 : Mixed 7578 7583 := from_sparse (skip_interval (n:=5) (w:=0x2018101602) (by decide +kernel))
private theorem s7583x0_1 : Sum (candidate 7583) 1 192 247 := checked (by decide +kernel)
private theorem s7583x1_2 : Sum (candidate 7583) 193 192 (-3148) := checked (by decide +kernel)
private theorem s7583x2_3 : Sum (candidate 7583) 385 92 4749 := checked (by decide +kernel)
private theorem s7583x1_3 : Sum (candidate 7583) 193 284 1601 := join (a:=193) (n:=192) (m:=92) (z:=(-3148)) (w:=4749) s7583x1_2 s7583x2_3
private theorem s7583x0_3 : Sum (candidate 7583) 1 476 1848 := join (a:=1) (n:=192) (m:=284) (z:=247) (w:=1601) s7583x0_1 s7583x1_3
private theorem p7583x0_1 : Sum (page 7583) 0 32 121439 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7583x1_2 : Sum (page 7583) 32 32 (-97897) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7583x0_2 : Sum (page 7583) 0 64 23542 := join (a:=0) (n:=32) (m:=32) (z:=121439) (w:=(-97897)) p7583x0_1 p7583x1_2
private theorem p7583x2_3 : Sum (page 7583) 64 32 (-125072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7583x3_4 : Sum (page 7583) 96 32 88676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7583x2_4 : Sum (page 7583) 64 64 (-36396) := join (a:=64) (n:=32) (m:=32) (z:=(-125072)) (w:=88676) p7583x2_3 p7583x3_4
private theorem p7583x0_4 : Sum (page 7583) 0 128 (-12854) := join (a:=0) (n:=64) (m:=64) (z:=23542) (w:=(-36396)) p7583x0_2 p7583x2_4
private theorem p7583x4_5 : Sum (page 7583) 128 32 13199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7583x5_6 : Sum (page 7583) 160 32 4323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7583x4_6 : Sum (page 7583) 128 64 17522 := join (a:=128) (n:=32) (m:=32) (z:=13199) (w:=4323) p7583x4_5 p7583x5_6
private theorem p7583x6_7 : Sum (page 7583) 192 32 (-57785) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7583x7_8 : Sum (page 7583) 224 32 63749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7583x8_9 : Sum (page 7583) 256 14 (-22951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7583x7_9 : Sum (page 7583) 224 46 40798 := join (a:=224) (n:=32) (m:=14) (z:=63749) (w:=(-22951)) p7583x7_8 p7583x8_9
private theorem p7583x6_9 : Sum (page 7583) 192 78 (-16987) := join (a:=192) (n:=32) (m:=46) (z:=(-57785)) (w:=40798) p7583x6_7 p7583x7_9
private theorem p7583x4_9 : Sum (page 7583) 128 142 535 := join (a:=128) (n:=64) (m:=78) (z:=17522) (w:=(-16987)) p7583x4_6 p7583x6_9
private theorem p7583x0_9 : Sum (page 7583) 0 270 (-12319) := join (a:=0) (n:=128) (m:=142) (z:=(-12854)) (w:=535) p7583x0_4 p7583x4_9
private theorem r7583 : Mixed 7583 7584 := rect_one (certify (K:=476) (blocks:=270) (s:=1848) (t:=(-12319)) (by decide +kernel) s7583x0_3 p7583x0_9 (by decide +kernel))
private theorem g7583 : Mixed 7584 7589 := from_sparse (skip_interval (n:=5) (w:=0x40d8080a20) (by decide +kernel))
private theorem s7589x0_1 : Sum (candidate 7589) 1 192 179 := checked (by decide +kernel)
private theorem s7589x1_2 : Sum (candidate 7589) 193 192 (-3258) := checked (by decide +kernel)
private theorem s7589x2_3 : Sum (candidate 7589) 385 92 4839 := checked (by decide +kernel)
private theorem s7589x1_3 : Sum (candidate 7589) 193 284 1581 := join (a:=193) (n:=192) (m:=92) (z:=(-3258)) (w:=4839) s7589x1_2 s7589x2_3
private theorem s7589x0_3 : Sum (candidate 7589) 1 476 1760 := join (a:=1) (n:=192) (m:=284) (z:=179) (w:=1581) s7589x0_1 s7589x1_3
private theorem p7589x0_1 : Sum (page 7589) 0 32 121424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7589x1_2 : Sum (page 7589) 32 32 (-97844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7589x0_2 : Sum (page 7589) 0 64 23580 := join (a:=0) (n:=32) (m:=32) (z:=121424) (w:=(-97844)) p7589x0_1 p7589x1_2
private theorem p7589x2_3 : Sum (page 7589) 64 32 (-125047) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7589x3_4 : Sum (page 7589) 96 32 88664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7589x2_4 : Sum (page 7589) 64 64 (-36383) := join (a:=64) (n:=32) (m:=32) (z:=(-125047)) (w:=88664) p7589x2_3 p7589x3_4
private theorem p7589x0_4 : Sum (page 7589) 0 128 (-12803) := join (a:=0) (n:=64) (m:=64) (z:=23580) (w:=(-36383)) p7589x0_2 p7589x2_4
private theorem p7589x4_5 : Sum (page 7589) 128 32 13170 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7589x5_6 : Sum (page 7589) 160 32 4290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7589x4_6 : Sum (page 7589) 128 64 17460 := join (a:=128) (n:=32) (m:=32) (z:=13170) (w:=4290) p7589x4_5 p7589x5_6
private theorem p7589x6_7 : Sum (page 7589) 192 32 (-57727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7589x7_8 : Sum (page 7589) 224 32 63700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7589x8_9 : Sum (page 7589) 256 14 (-22861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7589x7_9 : Sum (page 7589) 224 46 40839 := join (a:=224) (n:=32) (m:=14) (z:=63700) (w:=(-22861)) p7589x7_8 p7589x8_9
private theorem p7589x6_9 : Sum (page 7589) 192 78 (-16888) := join (a:=192) (n:=32) (m:=46) (z:=(-57727)) (w:=40839) p7589x6_7 p7589x7_9
private theorem p7589x4_9 : Sum (page 7589) 128 142 572 := join (a:=128) (n:=64) (m:=78) (z:=17460) (w:=(-16888)) p7589x4_6 p7589x6_9
private theorem p7589x0_9 : Sum (page 7589) 0 270 (-12231) := join (a:=0) (n:=128) (m:=142) (z:=(-12803)) (w:=572) p7589x0_4 p7589x4_9
private theorem r7589 : Mixed 7589 7590 := rect_one (certify (K:=476) (blocks:=270) (s:=1760) (t:=(-12231)) (by decide +kernel) s7589x0_3 p7589x0_9 (by decide +kernel))
private theorem g7589 : Mixed 7590 7591 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s7591x0_1 : Sum (candidate 7591) 1 192 64 := checked (by decide +kernel)
private theorem s7591x1_2 : Sum (candidate 7591) 193 192 (-3209) := checked (by decide +kernel)
private theorem s7591x2_3 : Sum (candidate 7591) 385 94 4924 := checked (by decide +kernel)
private theorem s7591x1_3 : Sum (candidate 7591) 193 286 1715 := join (a:=193) (n:=192) (m:=94) (z:=(-3209)) (w:=4924) s7591x1_2 s7591x2_3
private theorem s7591x0_3 : Sum (candidate 7591) 1 478 1779 := join (a:=1) (n:=192) (m:=286) (z:=64) (w:=1715) s7591x0_1 s7591x1_3
private theorem p7591x0_1 : Sum (page 7591) 0 32 121356 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7591x1_2 : Sum (page 7591) 32 32 (-97840) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7591x0_2 : Sum (page 7591) 0 64 23516 := join (a:=0) (n:=32) (m:=32) (z:=121356) (w:=(-97840)) p7591x0_1 p7591x1_2
private theorem p7591x2_3 : Sum (page 7591) 64 32 (-124874) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7591x3_4 : Sum (page 7591) 96 32 88595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7591x2_4 : Sum (page 7591) 64 64 (-36279) := join (a:=64) (n:=32) (m:=32) (z:=(-124874)) (w:=88595) p7591x2_3 p7591x3_4
private theorem p7591x0_4 : Sum (page 7591) 0 128 (-12763) := join (a:=0) (n:=64) (m:=64) (z:=23516) (w:=(-36279)) p7591x0_2 p7591x2_4
private theorem p7591x4_5 : Sum (page 7591) 128 32 13128 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7591x5_6 : Sum (page 7591) 160 32 4265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7591x4_6 : Sum (page 7591) 128 64 17393 := join (a:=128) (n:=32) (m:=32) (z:=13128) (w:=4265) p7591x4_5 p7591x5_6
private theorem p7591x6_7 : Sum (page 7591) 192 32 (-57677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7591x7_8 : Sum (page 7591) 224 32 63668 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7591x8_9 : Sum (page 7591) 256 13 (-10487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7591x7_9 : Sum (page 7591) 224 45 53181 := join (a:=224) (n:=32) (m:=13) (z:=63668) (w:=(-10487)) p7591x7_8 p7591x8_9
private theorem p7591x6_9 : Sum (page 7591) 192 77 (-4496) := join (a:=192) (n:=32) (m:=45) (z:=(-57677)) (w:=53181) p7591x6_7 p7591x7_9
private theorem p7591x4_9 : Sum (page 7591) 128 141 12897 := join (a:=128) (n:=64) (m:=77) (z:=17393) (w:=(-4496)) p7591x4_6 p7591x6_9
private theorem p7591x0_9 : Sum (page 7591) 0 269 134 := join (a:=0) (n:=128) (m:=141) (z:=(-12763)) (w:=12897) p7591x0_4 p7591x4_9
private theorem r7591 : Mixed 7591 7592 := rect_one (certify (K:=478) (blocks:=269) (s:=1779) (t:=134) (by decide +kernel) s7591x0_3 p7591x0_9 (by decide +kernel))
private theorem g7591 : Mixed 7592 7603 := from_sparse (skip_interval (n:=11) (w:=0x81610018088e04028080608) (by decide +kernel))
private theorem s7603x0_1 : Sum (candidate 7603) 1 192 421 := checked (by decide +kernel)
private theorem s7603x1_2 : Sum (candidate 7603) 193 192 (-3639) := checked (by decide +kernel)
private theorem s7603x2_3 : Sum (candidate 7603) 385 93 4895 := checked (by decide +kernel)
private theorem s7603x1_3 : Sum (candidate 7603) 193 285 1256 := join (a:=193) (n:=192) (m:=93) (z:=(-3639)) (w:=4895) s7603x1_2 s7603x2_3
private theorem s7603x0_3 : Sum (candidate 7603) 1 477 1677 := join (a:=1) (n:=192) (m:=285) (z:=421) (w:=1256) s7603x0_1 s7603x1_3
private theorem p7603x0_1 : Sum (page 7603) 0 32 121159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7603x1_2 : Sum (page 7603) 32 32 (-97652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7603x0_2 : Sum (page 7603) 0 64 23507 := join (a:=0) (n:=32) (m:=32) (z:=121159) (w:=(-97652)) p7603x0_1 p7603x1_2
private theorem p7603x2_3 : Sum (page 7603) 64 32 (-124696) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7603x3_4 : Sum (page 7603) 96 32 88468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7603x2_4 : Sum (page 7603) 64 64 (-36228) := join (a:=64) (n:=32) (m:=32) (z:=(-124696)) (w:=88468) p7603x2_3 p7603x3_4
private theorem p7603x0_4 : Sum (page 7603) 0 128 (-12721) := join (a:=0) (n:=64) (m:=64) (z:=23507) (w:=(-36228)) p7603x0_2 p7603x2_4
private theorem p7603x4_5 : Sum (page 7603) 128 32 13178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7603x5_6 : Sum (page 7603) 160 32 4298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7603x4_6 : Sum (page 7603) 128 64 17476 := join (a:=128) (n:=32) (m:=32) (z:=13178) (w:=4298) p7603x4_5 p7603x5_6
private theorem p7603x6_7 : Sum (page 7603) 192 32 (-57620) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7603x7_8 : Sum (page 7603) 224 32 63554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7603x8_9 : Sum (page 7603) 256 13 (-10457) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7603x7_9 : Sum (page 7603) 224 45 53097 := join (a:=224) (n:=32) (m:=13) (z:=63554) (w:=(-10457)) p7603x7_8 p7603x8_9
private theorem p7603x6_9 : Sum (page 7603) 192 77 (-4523) := join (a:=192) (n:=32) (m:=45) (z:=(-57620)) (w:=53097) p7603x6_7 p7603x7_9
private theorem p7603x4_9 : Sum (page 7603) 128 141 12953 := join (a:=128) (n:=64) (m:=77) (z:=17476) (w:=(-4523)) p7603x4_6 p7603x6_9
private theorem p7603x0_9 : Sum (page 7603) 0 269 232 := join (a:=0) (n:=128) (m:=141) (z:=(-12721)) (w:=12953) p7603x0_4 p7603x4_9
private theorem r7603 : Mixed 7603 7604 := rect_one (certify (K:=477) (blocks:=269) (s:=1677) (t:=232) (by decide +kernel) s7603x0_3 p7603x0_9 (by decide +kernel))
private theorem g7603 : Mixed 7604 7607 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s7607x0_1 : Sum (candidate 7607) 1 192 299 := checked (by decide +kernel)
private theorem s7607x1_2 : Sum (candidate 7607) 193 192 (-3531) := checked (by decide +kernel)
private theorem s7607x2_3 : Sum (candidate 7607) 385 93 5081 := checked (by decide +kernel)
private theorem s7607x1_3 : Sum (candidate 7607) 193 285 1550 := join (a:=193) (n:=192) (m:=93) (z:=(-3531)) (w:=5081) s7607x1_2 s7607x2_3
private theorem s7607x0_3 : Sum (candidate 7607) 1 477 1849 := join (a:=1) (n:=192) (m:=285) (z:=299) (w:=1550) s7607x0_1 s7607x1_3
private theorem p7607x0_1 : Sum (page 7607) 0 32 121013 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7607x1_2 : Sum (page 7607) 32 32 (-97544) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7607x0_2 : Sum (page 7607) 0 64 23469 := join (a:=0) (n:=32) (m:=32) (z:=121013) (w:=(-97544)) p7607x0_1 p7607x1_2
private theorem p7607x2_3 : Sum (page 7607) 64 32 (-124610) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7607x3_4 : Sum (page 7607) 96 32 88371 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7607x2_4 : Sum (page 7607) 64 64 (-36239) := join (a:=64) (n:=32) (m:=32) (z:=(-124610)) (w:=88371) p7607x2_3 p7607x3_4
private theorem p7607x0_4 : Sum (page 7607) 0 128 (-12770) := join (a:=0) (n:=64) (m:=64) (z:=23469) (w:=(-36239)) p7607x0_2 p7607x2_4
private theorem p7607x4_5 : Sum (page 7607) 128 32 13090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7607x5_6 : Sum (page 7607) 160 32 4243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7607x4_6 : Sum (page 7607) 128 64 17333 := join (a:=128) (n:=32) (m:=32) (z:=13090) (w:=4243) p7607x4_5 p7607x5_6
private theorem p7607x6_7 : Sum (page 7607) 192 32 (-57604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7607x7_8 : Sum (page 7607) 224 32 63554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7607x8_9 : Sum (page 7607) 256 13 (-10453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7607x7_9 : Sum (page 7607) 224 45 53101 := join (a:=224) (n:=32) (m:=13) (z:=63554) (w:=(-10453)) p7607x7_8 p7607x8_9
private theorem p7607x6_9 : Sum (page 7607) 192 77 (-4503) := join (a:=192) (n:=32) (m:=45) (z:=(-57604)) (w:=53101) p7607x6_7 p7607x7_9
private theorem p7607x4_9 : Sum (page 7607) 128 141 12830 := join (a:=128) (n:=64) (m:=77) (z:=17333) (w:=(-4503)) p7607x4_6 p7607x6_9
private theorem p7607x0_9 : Sum (page 7607) 0 269 60 := join (a:=0) (n:=128) (m:=141) (z:=(-12770)) (w:=12830) p7607x0_4 p7607x4_9
private theorem r7607 : Mixed 7607 7608 := rect_one (certify (K:=477) (blocks:=269) (s:=1849) (t:=60) (by decide +kernel) s7607x0_3 p7607x0_9 (by decide +kernel))
private theorem g7607 : Mixed 7608 7621 := from_sparse (skip_interval (n:=13) (w:=0x4098080640028082e04018080e08) (by decide +kernel))
private theorem s7621x0_1 : Sum (candidate 7621) 1 192 584 := checked (by decide +kernel)
private theorem s7621x1_2 : Sum (candidate 7621) 193 192 (-3886) := checked (by decide +kernel)
private theorem s7621x2_3 : Sum (candidate 7621) 385 92 5067 := checked (by decide +kernel)
private theorem s7621x1_3 : Sum (candidate 7621) 193 284 1181 := join (a:=193) (n:=192) (m:=92) (z:=(-3886)) (w:=5067) s7621x1_2 s7621x2_3
private theorem s7621x0_3 : Sum (candidate 7621) 1 476 1765 := join (a:=1) (n:=192) (m:=284) (z:=584) (w:=1181) s7621x0_1 s7621x1_3
private theorem p7621x0_1 : Sum (page 7621) 0 32 120868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7621x1_2 : Sum (page 7621) 32 32 (-97474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7621x0_2 : Sum (page 7621) 0 64 23394 := join (a:=0) (n:=32) (m:=32) (z:=120868) (w:=(-97474)) p7621x0_1 p7621x1_2
private theorem p7621x2_3 : Sum (page 7621) 64 32 (-124459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7621x3_4 : Sum (page 7621) 96 32 88236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7621x2_4 : Sum (page 7621) 64 64 (-36223) := join (a:=64) (n:=32) (m:=32) (z:=(-124459)) (w:=88236) p7621x2_3 p7621x3_4
private theorem p7621x0_4 : Sum (page 7621) 0 128 (-12829) := join (a:=0) (n:=64) (m:=64) (z:=23394) (w:=(-36223)) p7621x0_2 p7621x2_4
private theorem p7621x4_5 : Sum (page 7621) 128 32 13145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7621x5_6 : Sum (page 7621) 160 32 4306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7621x4_6 : Sum (page 7621) 128 64 17451 := join (a:=128) (n:=32) (m:=32) (z:=13145) (w:=4306) p7621x4_5 p7621x5_6
private theorem p7621x6_7 : Sum (page 7621) 192 32 (-57472) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7621x7_8 : Sum (page 7621) 224 32 63432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7621x8_9 : Sum (page 7621) 256 13 (-10442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7621x7_9 : Sum (page 7621) 224 45 52990 := join (a:=224) (n:=32) (m:=13) (z:=63432) (w:=(-10442)) p7621x7_8 p7621x8_9
private theorem p7621x6_9 : Sum (page 7621) 192 77 (-4482) := join (a:=192) (n:=32) (m:=45) (z:=(-57472)) (w:=52990) p7621x6_7 p7621x7_9
private theorem p7621x4_9 : Sum (page 7621) 128 141 12969 := join (a:=128) (n:=64) (m:=77) (z:=17451) (w:=(-4482)) p7621x4_6 p7621x6_9
private theorem p7621x0_9 : Sum (page 7621) 0 269 140 := join (a:=0) (n:=128) (m:=141) (z:=(-12829)) (w:=12969) p7621x0_4 p7621x4_9
private theorem r7621 : Mixed 7621 7622 := rect_one (certify (K:=476) (blocks:=269) (s:=1765) (t:=140) (by decide +kernel) s7621x0_3 p7621x0_9 (by decide +kernel))
private theorem g7621 : Mixed 7622 7639 := from_sparse (skip_interval (n:=17) (w:=0x2038100602088401a02018103a021e8201202) (by decide +kernel))
private theorem s7639x0_1 : Sum (candidate 7639) 1 192 634 := checked (by decide +kernel)
private theorem s7639x1_2 : Sum (candidate 7639) 193 192 (-4186) := checked (by decide +kernel)
private theorem s7639x2_3 : Sum (candidate 7639) 385 91 5179 := checked (by decide +kernel)
private theorem s7639x1_3 : Sum (candidate 7639) 193 283 993 := join (a:=193) (n:=192) (m:=91) (z:=(-4186)) (w:=5179) s7639x1_2 s7639x2_3
private theorem s7639x0_3 : Sum (candidate 7639) 1 475 1627 := join (a:=1) (n:=192) (m:=283) (z:=634) (w:=993) s7639x0_1 s7639x1_3
private theorem p7639x0_1 : Sum (page 7639) 0 32 120586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7639x1_2 : Sum (page 7639) 32 32 (-97198) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7639x0_2 : Sum (page 7639) 0 64 23388 := join (a:=0) (n:=32) (m:=32) (z:=120586) (w:=(-97198)) p7639x0_1 p7639x1_2
private theorem p7639x2_3 : Sum (page 7639) 64 32 (-124092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7639x3_4 : Sum (page 7639) 96 32 88048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7639x2_4 : Sum (page 7639) 64 64 (-36044) := join (a:=64) (n:=32) (m:=32) (z:=(-124092)) (w:=88048) p7639x2_3 p7639x3_4
private theorem p7639x0_4 : Sum (page 7639) 0 128 (-12656) := join (a:=0) (n:=64) (m:=64) (z:=23388) (w:=(-36044)) p7639x0_2 p7639x2_4
private theorem p7639x4_5 : Sum (page 7639) 128 32 13084 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7639x5_6 : Sum (page 7639) 160 32 4262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7639x4_6 : Sum (page 7639) 128 64 17346 := join (a:=128) (n:=32) (m:=32) (z:=13084) (w:=4262) p7639x4_5 p7639x5_6
private theorem p7639x6_7 : Sum (page 7639) 192 32 (-57279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7639x7_8 : Sum (page 7639) 224 32 63252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7639x8_9 : Sum (page 7639) 256 13 (-10389) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7639x7_9 : Sum (page 7639) 224 45 52863 := join (a:=224) (n:=32) (m:=13) (z:=63252) (w:=(-10389)) p7639x7_8 p7639x8_9
private theorem p7639x6_9 : Sum (page 7639) 192 77 (-4416) := join (a:=192) (n:=32) (m:=45) (z:=(-57279)) (w:=52863) p7639x6_7 p7639x7_9
private theorem p7639x4_9 : Sum (page 7639) 128 141 12930 := join (a:=128) (n:=64) (m:=77) (z:=17346) (w:=(-4416)) p7639x4_6 p7639x6_9
private theorem p7639x0_9 : Sum (page 7639) 0 269 274 := join (a:=0) (n:=128) (m:=141) (z:=(-12656)) (w:=12930) p7639x0_4 p7639x4_9
private theorem r7639 : Mixed 7639 7640 := rect_one (certify (K:=475) (blocks:=269) (s:=1627) (t:=274) (by decide +kernel) s7639x0_3 p7639x0_9 (by decide +kernel))
private theorem g7639 : Mixed 7640 7643 := from_sparse (skip_interval (n:=3) (w:=0x83608) (by decide +kernel))
private theorem s7643x0_1 : Sum (candidate 7643) 1 192 765 := checked (by decide +kernel)
private theorem s7643x1_2 : Sum (candidate 7643) 193 192 (-4242) := checked (by decide +kernel)
private theorem s7643x2_3 : Sum (candidate 7643) 385 90 5206 := checked (by decide +kernel)
private theorem s7643x1_3 : Sum (candidate 7643) 193 282 964 := join (a:=193) (n:=192) (m:=90) (z:=(-4242)) (w:=5206) s7643x1_2 s7643x2_3
private theorem s7643x0_3 : Sum (candidate 7643) 1 474 1729 := join (a:=1) (n:=192) (m:=282) (z:=765) (w:=964) s7643x0_1 s7643x1_3
private theorem p7643x0_1 : Sum (page 7643) 0 32 120541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7643x1_2 : Sum (page 7643) 32 32 (-97179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7643x0_2 : Sum (page 7643) 0 64 23362 := join (a:=0) (n:=32) (m:=32) (z:=120541) (w:=(-97179)) p7643x0_1 p7643x1_2
private theorem p7643x2_3 : Sum (page 7643) 64 32 (-124005) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7643x3_4 : Sum (page 7643) 96 32 87928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7643x2_4 : Sum (page 7643) 64 64 (-36077) := join (a:=64) (n:=32) (m:=32) (z:=(-124005)) (w:=87928) p7643x2_3 p7643x3_4
private theorem p7643x0_4 : Sum (page 7643) 0 128 (-12715) := join (a:=0) (n:=64) (m:=64) (z:=23362) (w:=(-36077)) p7643x0_2 p7643x2_4
private theorem p7643x4_5 : Sum (page 7643) 128 32 13077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7643x5_6 : Sum (page 7643) 160 32 4257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7643x4_6 : Sum (page 7643) 128 64 17334 := join (a:=128) (n:=32) (m:=32) (z:=13077) (w:=4257) p7643x4_5 p7643x5_6
private theorem p7643x6_7 : Sum (page 7643) 192 32 (-57271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7643x7_8 : Sum (page 7643) 224 32 63268 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7643x8_9 : Sum (page 7643) 256 13 (-10448) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7643x7_9 : Sum (page 7643) 224 45 52820 := join (a:=224) (n:=32) (m:=13) (z:=63268) (w:=(-10448)) p7643x7_8 p7643x8_9
private theorem p7643x6_9 : Sum (page 7643) 192 77 (-4451) := join (a:=192) (n:=32) (m:=45) (z:=(-57271)) (w:=52820) p7643x6_7 p7643x7_9
private theorem p7643x4_9 : Sum (page 7643) 128 141 12883 := join (a:=128) (n:=64) (m:=77) (z:=17334) (w:=(-4451)) p7643x4_6 p7643x6_9
private theorem p7643x0_9 : Sum (page 7643) 0 269 168 := join (a:=0) (n:=128) (m:=141) (z:=(-12715)) (w:=12883) p7643x0_4 p7643x4_9
private theorem r7643 : Mixed 7643 7644 := rect_one (certify (K:=474) (blocks:=269) (s:=1729) (t:=168) (by decide +kernel) s7643x0_3 p7643x0_9 (by decide +kernel))
private theorem g7643 : Mixed 7644 7649 := from_sparse (skip_interval (n:=5) (w:=0x20018080a04) (by decide +kernel))
private theorem s7649x0_1 : Sum (candidate 7649) 1 192 433 := checked (by decide +kernel)
private theorem s7649x1_2 : Sum (candidate 7649) 193 192 (-3987) := checked (by decide +kernel)
private theorem s7649x2_3 : Sum (candidate 7649) 385 92 5322 := checked (by decide +kernel)
private theorem s7649x1_3 : Sum (candidate 7649) 193 284 1335 := join (a:=193) (n:=192) (m:=92) (z:=(-3987)) (w:=5322) s7649x1_2 s7649x2_3
private theorem s7649x0_3 : Sum (candidate 7649) 1 476 1768 := join (a:=1) (n:=192) (m:=284) (z:=433) (w:=1335) s7649x0_1 s7649x1_3
private theorem p7649x0_1 : Sum (page 7649) 0 32 120500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7649x1_2 : Sum (page 7649) 32 32 (-97022) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7649x0_2 : Sum (page 7649) 0 64 23478 := join (a:=0) (n:=32) (m:=32) (z:=120500) (w:=(-97022)) p7649x0_1 p7649x1_2
private theorem p7649x2_3 : Sum (page 7649) 64 32 (-123952) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7649x3_4 : Sum (page 7649) 96 32 87856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7649x2_4 : Sum (page 7649) 64 64 (-36096) := join (a:=64) (n:=32) (m:=32) (z:=(-123952)) (w:=87856) p7649x2_3 p7649x3_4
private theorem p7649x0_4 : Sum (page 7649) 0 128 (-12618) := join (a:=0) (n:=64) (m:=64) (z:=23478) (w:=(-36096)) p7649x0_2 p7649x2_4
private theorem p7649x4_5 : Sum (page 7649) 128 32 13018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7649x5_6 : Sum (page 7649) 160 32 4204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7649x4_6 : Sum (page 7649) 128 64 17222 := join (a:=128) (n:=32) (m:=32) (z:=13018) (w:=4204) p7649x4_5 p7649x5_6
private theorem p7649x6_7 : Sum (page 7649) 192 32 (-57250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7649x7_8 : Sum (page 7649) 224 32 63194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7649x8_9 : Sum (page 7649) 256 12 (-8031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7649x7_9 : Sum (page 7649) 224 44 55163 := join (a:=224) (n:=32) (m:=12) (z:=63194) (w:=(-8031)) p7649x7_8 p7649x8_9
private theorem p7649x6_9 : Sum (page 7649) 192 76 (-2087) := join (a:=192) (n:=32) (m:=44) (z:=(-57250)) (w:=55163) p7649x6_7 p7649x7_9
private theorem p7649x4_9 : Sum (page 7649) 128 140 15135 := join (a:=128) (n:=64) (m:=76) (z:=17222) (w:=(-2087)) p7649x4_6 p7649x6_9
private theorem p7649x0_9 : Sum (page 7649) 0 268 2517 := join (a:=0) (n:=128) (m:=140) (z:=(-12618)) (w:=15135) p7649x0_4 p7649x4_9
private theorem r7649 : Mixed 7649 7650 := rect_one (certify (K:=476) (blocks:=268) (s:=1768) (t:=2517) (by decide +kernel) s7649x0_3 p7649x0_9 (by decide +kernel))
private theorem g7649 : Mixed 7650 7669 := from_sparse (skip_interval (n:=19) (w:=0x101602018409e02178101202068200a02018100e02) (by decide +kernel))
private theorem s7669x0_1 : Sum (candidate 7669) 1 192 821 := checked (by decide +kernel)
private theorem s7669x1_2 : Sum (candidate 7669) 193 192 (-4431) := checked (by decide +kernel)
private theorem s7669x2_3 : Sum (candidate 7669) 385 91 5478 := checked (by decide +kernel)
private theorem s7669x1_3 : Sum (candidate 7669) 193 283 1047 := join (a:=193) (n:=192) (m:=91) (z:=(-4431)) (w:=5478) s7669x1_2 s7669x2_3
private theorem s7669x0_3 : Sum (candidate 7669) 1 475 1868 := join (a:=1) (n:=192) (m:=283) (z:=821) (w:=1047) s7669x0_1 s7669x1_3
private theorem p7669x0_1 : Sum (page 7669) 0 32 120097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7669x1_2 : Sum (page 7669) 32 32 (-96760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7669x0_2 : Sum (page 7669) 0 64 23337 := join (a:=0) (n:=32) (m:=32) (z:=120097) (w:=(-96760)) p7669x0_1 p7669x1_2
private theorem p7669x2_3 : Sum (page 7669) 64 32 (-123658) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7669x3_4 : Sum (page 7669) 96 32 87653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7669x2_4 : Sum (page 7669) 64 64 (-36005) := join (a:=64) (n:=32) (m:=32) (z:=(-123658)) (w:=87653) p7669x2_3 p7669x3_4
private theorem p7669x0_4 : Sum (page 7669) 0 128 (-12668) := join (a:=0) (n:=64) (m:=64) (z:=23337) (w:=(-36005)) p7669x0_2 p7669x2_4
private theorem p7669x4_5 : Sum (page 7669) 128 32 12991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7669x5_6 : Sum (page 7669) 160 32 4215 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7669x4_6 : Sum (page 7669) 128 64 17206 := join (a:=128) (n:=32) (m:=32) (z:=12991) (w:=4215) p7669x4_5 p7669x5_6
private theorem p7669x6_7 : Sum (page 7669) 192 32 (-57098) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7669x7_8 : Sum (page 7669) 224 32 62997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7669x8_9 : Sum (page 7669) 256 12 (-8029) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7669x7_9 : Sum (page 7669) 224 44 54968 := join (a:=224) (n:=32) (m:=12) (z:=62997) (w:=(-8029)) p7669x7_8 p7669x8_9
private theorem p7669x6_9 : Sum (page 7669) 192 76 (-2130) := join (a:=192) (n:=32) (m:=44) (z:=(-57098)) (w:=54968) p7669x6_7 p7669x7_9
private theorem p7669x4_9 : Sum (page 7669) 128 140 15076 := join (a:=128) (n:=64) (m:=76) (z:=17206) (w:=(-2130)) p7669x4_6 p7669x6_9
private theorem p7669x0_9 : Sum (page 7669) 0 268 2408 := join (a:=0) (n:=128) (m:=140) (z:=(-12668)) (w:=15076) p7669x0_4 p7669x4_9
private theorem r7669 : Mixed 7669 7670 := rect_one (certify (K:=475) (blocks:=268) (s:=1868) (t:=2408) (by decide +kernel) s7669x0_3 p7669x0_9 (by decide +kernel))
private theorem g7669 : Mixed 7670 7673 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s7673x0_1 : Sum (candidate 7673) 1 192 788 := checked (by decide +kernel)
private theorem s7673x1_2 : Sum (candidate 7673) 193 192 (-4554) := checked (by decide +kernel)
private theorem s7673x2_3 : Sum (candidate 7673) 385 90 5485 := checked (by decide +kernel)
private theorem s7673x1_3 : Sum (candidate 7673) 193 282 931 := join (a:=193) (n:=192) (m:=90) (z:=(-4554)) (w:=5485) s7673x1_2 s7673x2_3
private theorem s7673x0_3 : Sum (candidate 7673) 1 474 1719 := join (a:=1) (n:=192) (m:=282) (z:=788) (w:=931) s7673x0_1 s7673x1_3
private theorem p7673x0_1 : Sum (page 7673) 0 32 120000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7673x1_2 : Sum (page 7673) 32 32 (-96730) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7673x0_2 : Sum (page 7673) 0 64 23270 := join (a:=0) (n:=32) (m:=32) (z:=120000) (w:=(-96730)) p7673x0_1 p7673x1_2
private theorem p7673x2_3 : Sum (page 7673) 64 32 (-123498) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7673x3_4 : Sum (page 7673) 96 32 87667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7673x2_4 : Sum (page 7673) 64 64 (-35831) := join (a:=64) (n:=32) (m:=32) (z:=(-123498)) (w:=87667) p7673x2_3 p7673x3_4
private theorem p7673x0_4 : Sum (page 7673) 0 128 (-12561) := join (a:=0) (n:=64) (m:=64) (z:=23270) (w:=(-35831)) p7673x0_2 p7673x2_4
private theorem p7673x4_5 : Sum (page 7673) 128 32 12974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7673x5_6 : Sum (page 7673) 160 32 4243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7673x4_6 : Sum (page 7673) 128 64 17217 := join (a:=128) (n:=32) (m:=32) (z:=12974) (w:=4243) p7673x4_5 p7673x5_6
private theorem p7673x6_7 : Sum (page 7673) 192 32 (-57042) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7673x7_8 : Sum (page 7673) 224 32 62965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7673x8_9 : Sum (page 7673) 256 12 (-8031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7673x7_9 : Sum (page 7673) 224 44 54934 := join (a:=224) (n:=32) (m:=12) (z:=62965) (w:=(-8031)) p7673x7_8 p7673x8_9
private theorem p7673x6_9 : Sum (page 7673) 192 76 (-2108) := join (a:=192) (n:=32) (m:=44) (z:=(-57042)) (w:=54934) p7673x6_7 p7673x7_9
private theorem p7673x4_9 : Sum (page 7673) 128 140 15109 := join (a:=128) (n:=64) (m:=76) (z:=17217) (w:=(-2108)) p7673x4_6 p7673x6_9
private theorem p7673x0_9 : Sum (page 7673) 0 268 2548 := join (a:=0) (n:=128) (m:=140) (z:=(-12561)) (w:=15109) p7673x0_4 p7673x4_9
private theorem r7673 : Mixed 7673 7674 := rect_one (certify (K:=474) (blocks:=268) (s:=1719) (t:=2548) (by decide +kernel) s7673x0_3 p7673x0_9 (by decide +kernel))
private theorem g7673 : Mixed 7674 7681 := from_sparse (skip_interval (n:=7) (w:=0x3c0e02048103202) (by decide +kernel))
private theorem s7681x0_1 : Sum (candidate 7681) 1 192 792 := checked (by decide +kernel)
private theorem s7681x1_2 : Sum (candidate 7681) 193 192 (-4620) := checked (by decide +kernel)
private theorem s7681x2_3 : Sum (candidate 7681) 385 90 5621 := checked (by decide +kernel)
private theorem s7681x1_3 : Sum (candidate 7681) 193 282 1001 := join (a:=193) (n:=192) (m:=90) (z:=(-4620)) (w:=5621) s7681x1_2 s7681x2_3
private theorem s7681x0_3 : Sum (candidate 7681) 1 474 1793 := join (a:=1) (n:=192) (m:=282) (z:=792) (w:=1001) s7681x0_1 s7681x1_3
private theorem p7681x0_1 : Sum (page 7681) 0 32 119929 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7681x1_2 : Sum (page 7681) 32 32 (-96699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7681x0_2 : Sum (page 7681) 0 64 23230 := join (a:=0) (n:=32) (m:=32) (z:=119929) (w:=(-96699)) p7681x0_1 p7681x1_2
private theorem p7681x2_3 : Sum (page 7681) 64 32 (-123500) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7681x3_4 : Sum (page 7681) 96 32 87639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7681x2_4 : Sum (page 7681) 64 64 (-35861) := join (a:=64) (n:=32) (m:=32) (z:=(-123500)) (w:=87639) p7681x2_3 p7681x3_4
private theorem p7681x0_4 : Sum (page 7681) 0 128 (-12631) := join (a:=0) (n:=64) (m:=64) (z:=23230) (w:=(-35861)) p7681x0_2 p7681x2_4
private theorem p7681x4_5 : Sum (page 7681) 128 32 12979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7681x5_6 : Sum (page 7681) 160 32 4227 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7681x4_6 : Sum (page 7681) 128 64 17206 := join (a:=128) (n:=32) (m:=32) (z:=12979) (w:=4227) p7681x4_5 p7681x5_6
private theorem p7681x6_7 : Sum (page 7681) 192 32 (-57066) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7681x7_8 : Sum (page 7681) 224 32 62965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7681x8_9 : Sum (page 7681) 256 12 (-8000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7681x7_9 : Sum (page 7681) 224 44 54965 := join (a:=224) (n:=32) (m:=12) (z:=62965) (w:=(-8000)) p7681x7_8 p7681x8_9
private theorem p7681x6_9 : Sum (page 7681) 192 76 (-2101) := join (a:=192) (n:=32) (m:=44) (z:=(-57066)) (w:=54965) p7681x6_7 p7681x7_9
private theorem p7681x4_9 : Sum (page 7681) 128 140 15105 := join (a:=128) (n:=64) (m:=76) (z:=17206) (w:=(-2101)) p7681x4_6 p7681x6_9
private theorem p7681x0_9 : Sum (page 7681) 0 268 2474 := join (a:=0) (n:=128) (m:=140) (z:=(-12631)) (w:=15105) p7681x0_4 p7681x4_9
private theorem r7681 : Mixed 7681 7682 := rect_one (certify (K:=474) (blocks:=268) (s:=1793) (t:=2474) (by decide +kernel) s7681x0_3 p7681x0_9 (by decide +kernel))
private theorem g7681 : Mixed 7682 7687 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s7687x0_1 : Sum (candidate 7687) 1 192 539 := checked (by decide +kernel)
private theorem s7687x1_2 : Sum (candidate 7687) 193 192 (-4571) := checked (by decide +kernel)
private theorem s7687x2_3 : Sum (candidate 7687) 385 90 5739 := checked (by decide +kernel)
private theorem s7687x1_3 : Sum (candidate 7687) 193 282 1168 := join (a:=193) (n:=192) (m:=90) (z:=(-4571)) (w:=5739) s7687x1_2 s7687x2_3
private theorem s7687x0_3 : Sum (candidate 7687) 1 474 1707 := join (a:=1) (n:=192) (m:=282) (z:=539) (w:=1168) s7687x0_1 s7687x1_3
private theorem p7687x0_1 : Sum (page 7687) 0 32 119798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7687x1_2 : Sum (page 7687) 32 32 (-96545) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7687x0_2 : Sum (page 7687) 0 64 23253 := join (a:=0) (n:=32) (m:=32) (z:=119798) (w:=(-96545)) p7687x0_1 p7687x1_2
private theorem p7687x2_3 : Sum (page 7687) 64 32 (-123402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7687x3_4 : Sum (page 7687) 96 32 87584 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7687x2_4 : Sum (page 7687) 64 64 (-35818) := join (a:=64) (n:=32) (m:=32) (z:=(-123402)) (w:=87584) p7687x2_3 p7687x3_4
private theorem p7687x0_4 : Sum (page 7687) 0 128 (-12565) := join (a:=0) (n:=64) (m:=64) (z:=23253) (w:=(-35818)) p7687x0_2 p7687x2_4
private theorem p7687x4_5 : Sum (page 7687) 128 32 12963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7687x5_6 : Sum (page 7687) 160 32 4254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7687x4_6 : Sum (page 7687) 128 64 17217 := join (a:=128) (n:=32) (m:=32) (z:=12963) (w:=4254) p7687x4_5 p7687x5_6
private theorem p7687x6_7 : Sum (page 7687) 192 32 (-56974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7687x7_8 : Sum (page 7687) 224 32 62856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7687x8_9 : Sum (page 7687) 256 12 (-7974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7687x7_9 : Sum (page 7687) 224 44 54882 := join (a:=224) (n:=32) (m:=12) (z:=62856) (w:=(-7974)) p7687x7_8 p7687x8_9
private theorem p7687x6_9 : Sum (page 7687) 192 76 (-2092) := join (a:=192) (n:=32) (m:=44) (z:=(-56974)) (w:=54882) p7687x6_7 p7687x7_9
private theorem p7687x4_9 : Sum (page 7687) 128 140 15125 := join (a:=128) (n:=64) (m:=76) (z:=17217) (w:=(-2092)) p7687x4_6 p7687x6_9
private theorem p7687x0_9 : Sum (page 7687) 0 268 2560 := join (a:=0) (n:=128) (m:=140) (z:=(-12565)) (w:=15125) p7687x0_4 p7687x4_9
private theorem r7687 : Mixed 7687 7688 := rect_one (certify (K:=474) (blocks:=268) (s:=1707) (t:=2560) (by decide +kernel) s7687x0_3 p7687x0_9 (by decide +kernel))
private theorem g7687 : Mixed 7688 7691 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s7691x0_1 : Sum (candidate 7691) 1 192 842 := checked (by decide +kernel)
private theorem s7691x1_2 : Sum (candidate 7691) 193 192 (-4580) := checked (by decide +kernel)
private theorem s7691x2_3 : Sum (candidate 7691) 385 89 5609 := checked (by decide +kernel)
private theorem s7691x1_3 : Sum (candidate 7691) 193 281 1029 := join (a:=193) (n:=192) (m:=89) (z:=(-4580)) (w:=5609) s7691x1_2 s7691x2_3
private theorem s7691x0_3 : Sum (candidate 7691) 1 473 1871 := join (a:=1) (n:=192) (m:=281) (z:=842) (w:=1029) s7691x0_1 s7691x1_3
private theorem p7691x0_1 : Sum (page 7691) 0 32 119742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7691x1_2 : Sum (page 7691) 32 32 (-96510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7691x0_2 : Sum (page 7691) 0 64 23232 := join (a:=0) (n:=32) (m:=32) (z:=119742) (w:=(-96510)) p7691x0_1 p7691x1_2
private theorem p7691x2_3 : Sum (page 7691) 64 32 (-123348) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7691x3_4 : Sum (page 7691) 96 32 87384 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7691x2_4 : Sum (page 7691) 64 64 (-35964) := join (a:=64) (n:=32) (m:=32) (z:=(-123348)) (w:=87384) p7691x2_3 p7691x3_4
private theorem p7691x0_4 : Sum (page 7691) 0 128 (-12732) := join (a:=0) (n:=64) (m:=64) (z:=23232) (w:=(-35964)) p7691x0_2 p7691x2_4
private theorem p7691x4_5 : Sum (page 7691) 128 32 13021 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7691x5_6 : Sum (page 7691) 160 32 4221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7691x4_6 : Sum (page 7691) 128 64 17242 := join (a:=128) (n:=32) (m:=32) (z:=13021) (w:=4221) p7691x4_5 p7691x5_6
private theorem p7691x6_7 : Sum (page 7691) 192 32 (-56907) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7691x7_8 : Sum (page 7691) 224 32 62821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7691x8_9 : Sum (page 7691) 256 12 (-8037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7691x7_9 : Sum (page 7691) 224 44 54784 := join (a:=224) (n:=32) (m:=12) (z:=62821) (w:=(-8037)) p7691x7_8 p7691x8_9
private theorem p7691x6_9 : Sum (page 7691) 192 76 (-2123) := join (a:=192) (n:=32) (m:=44) (z:=(-56907)) (w:=54784) p7691x6_7 p7691x7_9
private theorem p7691x4_9 : Sum (page 7691) 128 140 15119 := join (a:=128) (n:=64) (m:=76) (z:=17242) (w:=(-2123)) p7691x4_6 p7691x6_9
private theorem p7691x0_9 : Sum (page 7691) 0 268 2387 := join (a:=0) (n:=128) (m:=140) (z:=(-12732)) (w:=15119) p7691x0_4 p7691x4_9
private theorem r7691 : Mixed 7691 7692 := rect_one (certify (K:=473) (blocks:=268) (s:=1871) (t:=2387) (by decide +kernel) s7691x0_3 p7691x0_9 (by decide +kernel))
private theorem g7691 : Mixed 7692 7699 := from_sparse (skip_interval (n:=7) (w:=0x85610288086204) (by decide +kernel))
private theorem s7699x0_1 : Sum (candidate 7699) 1 192 927 := checked (by decide +kernel)
private theorem s7699x1_2 : Sum (candidate 7699) 193 192 (-5049) := checked (by decide +kernel)
private theorem s7699x2_3 : Sum (candidate 7699) 385 89 5722 := checked (by decide +kernel)
private theorem s7699x1_3 : Sum (candidate 7699) 193 281 673 := join (a:=193) (n:=192) (m:=89) (z:=(-5049)) (w:=5722) s7699x1_2 s7699x2_3
private theorem s7699x0_3 : Sum (candidate 7699) 1 473 1600 := join (a:=1) (n:=192) (m:=281) (z:=927) (w:=673) s7699x0_1 s7699x1_3
private theorem p7699x0_1 : Sum (page 7699) 0 32 119653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7699x1_2 : Sum (page 7699) 32 32 (-96439) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7699x0_2 : Sum (page 7699) 0 64 23214 := join (a:=0) (n:=32) (m:=32) (z:=119653) (w:=(-96439)) p7699x0_1 p7699x1_2
private theorem p7699x2_3 : Sum (page 7699) 64 32 (-123136) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7699x3_4 : Sum (page 7699) 96 32 87427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7699x2_4 : Sum (page 7699) 64 64 (-35709) := join (a:=64) (n:=32) (m:=32) (z:=(-123136)) (w:=87427) p7699x2_3 p7699x3_4
private theorem p7699x0_4 : Sum (page 7699) 0 128 (-12495) := join (a:=0) (n:=64) (m:=64) (z:=23214) (w:=(-35709)) p7699x0_2 p7699x2_4
private theorem p7699x4_5 : Sum (page 7699) 128 32 13011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7699x5_6 : Sum (page 7699) 160 32 4216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7699x4_6 : Sum (page 7699) 128 64 17227 := join (a:=128) (n:=32) (m:=32) (z:=13011) (w:=4216) p7699x4_5 p7699x5_6
private theorem p7699x6_7 : Sum (page 7699) 192 32 (-56848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7699x7_8 : Sum (page 7699) 224 32 62739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7699x8_9 : Sum (page 7699) 256 12 (-7965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7699x7_9 : Sum (page 7699) 224 44 54774 := join (a:=224) (n:=32) (m:=12) (z:=62739) (w:=(-7965)) p7699x7_8 p7699x8_9
private theorem p7699x6_9 : Sum (page 7699) 192 76 (-2074) := join (a:=192) (n:=32) (m:=44) (z:=(-56848)) (w:=54774) p7699x6_7 p7699x7_9
private theorem p7699x4_9 : Sum (page 7699) 128 140 15153 := join (a:=128) (n:=64) (m:=76) (z:=17227) (w:=(-2074)) p7699x4_6 p7699x6_9
private theorem p7699x0_9 : Sum (page 7699) 0 268 2658 := join (a:=0) (n:=128) (m:=140) (z:=(-12495)) (w:=15153) p7699x0_4 p7699x4_9
private theorem r7699 : Mixed 7699 7700 := rect_one (certify (K:=473) (blocks:=268) (s:=1600) (t:=2658) (by decide +kernel) s7699x0_3 p7699x0_9 (by decide +kernel))
private theorem g7699 : Mixed 7700 7703 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s7703x0_1 : Sum (candidate 7703) 1 192 852 := checked (by decide +kernel)
private theorem s7703x1_2 : Sum (candidate 7703) 193 192 (-4956) := checked (by decide +kernel)
private theorem s7703x2_3 : Sum (candidate 7703) 385 89 5841 := checked (by decide +kernel)
private theorem s7703x1_3 : Sum (candidate 7703) 193 281 885 := join (a:=193) (n:=192) (m:=89) (z:=(-4956)) (w:=5841) s7703x1_2 s7703x2_3
private theorem s7703x0_3 : Sum (candidate 7703) 1 473 1737 := join (a:=1) (n:=192) (m:=281) (z:=852) (w:=885) s7703x0_1 s7703x1_3
private theorem p7703x0_1 : Sum (page 7703) 0 32 119603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7703x1_2 : Sum (page 7703) 32 32 (-96313) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7703x0_2 : Sum (page 7703) 0 64 23290 := join (a:=0) (n:=32) (m:=32) (z:=119603) (w:=(-96313)) p7703x0_1 p7703x1_2
private theorem p7703x2_3 : Sum (page 7703) 64 32 (-123104) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7703x3_4 : Sum (page 7703) 96 32 87255 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7703x2_4 : Sum (page 7703) 64 64 (-35849) := join (a:=64) (n:=32) (m:=32) (z:=(-123104)) (w:=87255) p7703x2_3 p7703x3_4
private theorem p7703x0_4 : Sum (page 7703) 0 128 (-12559) := join (a:=0) (n:=64) (m:=64) (z:=23290) (w:=(-35849)) p7703x0_2 p7703x2_4
private theorem p7703x4_5 : Sum (page 7703) 128 32 12917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7703x5_6 : Sum (page 7703) 160 32 4138 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7703x4_6 : Sum (page 7703) 128 64 17055 := join (a:=128) (n:=32) (m:=32) (z:=12917) (w:=4138) p7703x4_5 p7703x5_6
private theorem p7703x6_7 : Sum (page 7703) 192 32 (-56797) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7703x7_8 : Sum (page 7703) 224 32 62763 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7703x8_9 : Sum (page 7703) 256 12 (-7941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7703x7_9 : Sum (page 7703) 224 44 54822 := join (a:=224) (n:=32) (m:=12) (z:=62763) (w:=(-7941)) p7703x7_8 p7703x8_9
private theorem p7703x6_9 : Sum (page 7703) 192 76 (-1975) := join (a:=192) (n:=32) (m:=44) (z:=(-56797)) (w:=54822) p7703x6_7 p7703x7_9
private theorem p7703x4_9 : Sum (page 7703) 128 140 15080 := join (a:=128) (n:=64) (m:=76) (z:=17055) (w:=(-1975)) p7703x4_6 p7703x6_9
private theorem p7703x0_9 : Sum (page 7703) 0 268 2521 := join (a:=0) (n:=128) (m:=140) (z:=(-12559)) (w:=15080) p7703x0_4 p7703x4_9
private theorem r7703 : Mixed 7703 7704 := rect_one (certify (K:=473) (blocks:=268) (s:=1737) (t:=2521) (by decide +kernel) s7703x0_3 p7703x0_9 (by decide +kernel))
private theorem g7703 : Mixed 7704 7717 := from_sparse (skip_interval (n:=13) (w:=0x4028081220058081a04018080a08) (by decide +kernel))
private theorem s7717x0_1 : Sum (candidate 7717) 1 192 989 := checked (by decide +kernel)
private theorem s7717x1_2 : Sum (candidate 7717) 193 192 (-5200) := checked (by decide +kernel)
private theorem s7717x2_3 : Sum (candidate 7717) 385 89 5911 := checked (by decide +kernel)
private theorem s7717x1_3 : Sum (candidate 7717) 193 281 711 := join (a:=193) (n:=192) (m:=89) (z:=(-5200)) (w:=5911) s7717x1_2 s7717x2_3
private theorem s7717x0_3 : Sum (candidate 7717) 1 473 1700 := join (a:=1) (n:=192) (m:=281) (z:=989) (w:=711) s7717x0_1 s7717x1_3
private theorem p7717x0_1 : Sum (page 7717) 0 32 119332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7717x1_2 : Sum (page 7717) 32 32 (-96160) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7717x0_2 : Sum (page 7717) 0 64 23172 := join (a:=0) (n:=32) (m:=32) (z:=119332) (w:=(-96160)) p7717x0_1 p7717x1_2
private theorem p7717x2_3 : Sum (page 7717) 64 32 (-122818) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7717x3_4 : Sum (page 7717) 96 32 87126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7717x2_4 : Sum (page 7717) 64 64 (-35692) := join (a:=64) (n:=32) (m:=32) (z:=(-122818)) (w:=87126) p7717x2_3 p7717x3_4
private theorem p7717x0_4 : Sum (page 7717) 0 128 (-12520) := join (a:=0) (n:=64) (m:=64) (z:=23172) (w:=(-35692)) p7717x0_2 p7717x2_4
private theorem p7717x4_5 : Sum (page 7717) 128 32 12912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7717x5_6 : Sum (page 7717) 160 32 4233 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7717x4_6 : Sum (page 7717) 128 64 17145 := join (a:=128) (n:=32) (m:=32) (z:=12912) (w:=4233) p7717x4_5 p7717x5_6
private theorem p7717x6_7 : Sum (page 7717) 192 32 (-56759) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7717x7_8 : Sum (page 7717) 224 32 62631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7717x8_9 : Sum (page 7717) 256 11 (-28278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7717x7_9 : Sum (page 7717) 224 43 34353 := join (a:=224) (n:=32) (m:=11) (z:=62631) (w:=(-28278)) p7717x7_8 p7717x8_9
private theorem p7717x6_9 : Sum (page 7717) 192 75 (-22406) := join (a:=192) (n:=32) (m:=43) (z:=(-56759)) (w:=34353) p7717x6_7 p7717x7_9
private theorem p7717x4_9 : Sum (page 7717) 128 139 (-5261) := join (a:=128) (n:=64) (m:=75) (z:=17145) (w:=(-22406)) p7717x4_6 p7717x6_9
private theorem p7717x0_9 : Sum (page 7717) 0 267 (-17781) := join (a:=0) (n:=128) (m:=139) (z:=(-12520)) (w:=(-5261)) p7717x0_4 p7717x4_9
private theorem r7717 : Mixed 7717 7718 := rect_one (certify (K:=473) (blocks:=267) (s:=1700) (t:=(-17781)) (by decide +kernel) s7717x0_3 p7717x0_9 (by decide +kernel))
private theorem g7717 : Mixed 7718 7723 := from_sparse (skip_interval (n:=5) (w:=0x2038200602) (by decide +kernel))
private theorem s7723x0_1 : Sum (candidate 7723) 1 192 1013 := checked (by decide +kernel)
private theorem s7723x1_2 : Sum (candidate 7723) 193 192 (-5265) := checked (by decide +kernel)
private theorem s7723x2_3 : Sum (candidate 7723) 385 89 5975 := checked (by decide +kernel)
private theorem s7723x1_3 : Sum (candidate 7723) 193 281 710 := join (a:=193) (n:=192) (m:=89) (z:=(-5265)) (w:=5975) s7723x1_2 s7723x2_3
private theorem s7723x0_3 : Sum (candidate 7723) 1 473 1723 := join (a:=1) (n:=192) (m:=281) (z:=1013) (w:=710) s7723x0_1 s7723x1_3
private theorem p7723x0_1 : Sum (page 7723) 0 32 119272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7723x1_2 : Sum (page 7723) 32 32 (-96039) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7723x0_2 : Sum (page 7723) 0 64 23233 := join (a:=0) (n:=32) (m:=32) (z:=119272) (w:=(-96039)) p7723x0_1 p7723x1_2
private theorem p7723x2_3 : Sum (page 7723) 64 32 (-122757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7723x3_4 : Sum (page 7723) 96 32 87151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7723x2_4 : Sum (page 7723) 64 64 (-35606) := join (a:=64) (n:=32) (m:=32) (z:=(-122757)) (w:=87151) p7723x2_3 p7723x3_4
private theorem p7723x0_4 : Sum (page 7723) 0 128 (-12373) := join (a:=0) (n:=64) (m:=64) (z:=23233) (w:=(-35606)) p7723x0_2 p7723x2_4
private theorem p7723x4_5 : Sum (page 7723) 128 32 12890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7723x5_6 : Sum (page 7723) 160 32 4103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7723x4_6 : Sum (page 7723) 128 64 16993 := join (a:=128) (n:=32) (m:=32) (z:=12890) (w:=4103) p7723x4_5 p7723x5_6
private theorem p7723x6_7 : Sum (page 7723) 192 32 (-56705) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7723x7_8 : Sum (page 7723) 224 32 62557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7723x8_9 : Sum (page 7723) 256 11 (-28276) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7723x7_9 : Sum (page 7723) 224 43 34281 := join (a:=224) (n:=32) (m:=11) (z:=62557) (w:=(-28276)) p7723x7_8 p7723x8_9
private theorem p7723x6_9 : Sum (page 7723) 192 75 (-22424) := join (a:=192) (n:=32) (m:=43) (z:=(-56705)) (w:=34281) p7723x6_7 p7723x7_9
private theorem p7723x4_9 : Sum (page 7723) 128 139 (-5431) := join (a:=128) (n:=64) (m:=75) (z:=16993) (w:=(-22424)) p7723x4_6 p7723x6_9
private theorem p7723x0_9 : Sum (page 7723) 0 267 (-17804) := join (a:=0) (n:=128) (m:=139) (z:=(-12373)) (w:=(-5431)) p7723x0_4 p7723x4_9
private theorem r7723 : Mixed 7723 7724 := rect_one (certify (K:=473) (blocks:=267) (s:=1723) (t:=(-17804)) (by decide +kernel) s7723x0_3 p7723x0_9 (by decide +kernel))
private theorem g7723 : Mixed 7724 7727 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s7727x0_1 : Sum (candidate 7727) 1 192 1096 := checked (by decide +kernel)
private theorem s7727x1_2 : Sum (candidate 7727) 193 192 (-5284) := checked (by decide +kernel)
private theorem s7727x2_3 : Sum (candidate 7727) 385 89 5825 := checked (by decide +kernel)
private theorem s7727x1_3 : Sum (candidate 7727) 193 281 541 := join (a:=193) (n:=192) (m:=89) (z:=(-5284)) (w:=5825) s7727x1_2 s7727x2_3
private theorem s7727x0_3 : Sum (candidate 7727) 1 473 1637 := join (a:=1) (n:=192) (m:=281) (z:=1096) (w:=541) s7727x0_1 s7727x1_3
private theorem p7727x0_1 : Sum (page 7727) 0 32 119161 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7727x1_2 : Sum (page 7727) 32 32 (-96038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7727x0_2 : Sum (page 7727) 0 64 23123 := join (a:=0) (n:=32) (m:=32) (z:=119161) (w:=(-96038)) p7727x0_1 p7727x1_2
private theorem p7727x2_3 : Sum (page 7727) 64 32 (-122662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7727x3_4 : Sum (page 7727) 96 32 86995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7727x2_4 : Sum (page 7727) 64 64 (-35667) := join (a:=64) (n:=32) (m:=32) (z:=(-122662)) (w:=86995) p7727x2_3 p7727x3_4
private theorem p7727x0_4 : Sum (page 7727) 0 128 (-12544) := join (a:=0) (n:=64) (m:=64) (z:=23123) (w:=(-35667)) p7727x0_2 p7727x2_4
private theorem p7727x4_5 : Sum (page 7727) 128 32 12902 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7727x5_6 : Sum (page 7727) 160 32 4217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7727x4_6 : Sum (page 7727) 128 64 17119 := join (a:=128) (n:=32) (m:=32) (z:=12902) (w:=4217) p7727x4_5 p7727x5_6
private theorem p7727x6_7 : Sum (page 7727) 192 32 (-56601) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7727x7_8 : Sum (page 7727) 224 32 62573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7727x8_9 : Sum (page 7727) 256 11 (-28265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7727x7_9 : Sum (page 7727) 224 43 34308 := join (a:=224) (n:=32) (m:=11) (z:=62573) (w:=(-28265)) p7727x7_8 p7727x8_9
private theorem p7727x6_9 : Sum (page 7727) 192 75 (-22293) := join (a:=192) (n:=32) (m:=43) (z:=(-56601)) (w:=34308) p7727x6_7 p7727x7_9
private theorem p7727x4_9 : Sum (page 7727) 128 139 (-5174) := join (a:=128) (n:=64) (m:=75) (z:=17119) (w:=(-22293)) p7727x4_6 p7727x6_9
private theorem p7727x0_9 : Sum (page 7727) 0 267 (-17718) := join (a:=0) (n:=128) (m:=139) (z:=(-12544)) (w:=(-5174)) p7727x0_4 p7727x4_9
private theorem r7727 : Mixed 7727 7728 := rect_one (certify (K:=473) (blocks:=267) (s:=1637) (t:=(-17718)) (by decide +kernel) s7727x0_3 p7727x0_9 (by decide +kernel))
private theorem g7727 : Mixed 7728 7741 := from_sparse (skip_interval (n:=13) (w:=0x4238080608028081604048087610) (by decide +kernel))
private theorem s7741x0_1 : Sum (candidate 7741) 1 192 998 := checked (by decide +kernel)
private theorem s7741x1_2 : Sum (candidate 7741) 193 192 (-5422) := checked (by decide +kernel)
private theorem s7741x2_3 : Sum (candidate 7741) 385 88 6115 := checked (by decide +kernel)
private theorem s7741x1_3 : Sum (candidate 7741) 193 280 693 := join (a:=193) (n:=192) (m:=88) (z:=(-5422)) (w:=6115) s7741x1_2 s7741x2_3
private theorem s7741x0_3 : Sum (candidate 7741) 1 472 1691 := join (a:=1) (n:=192) (m:=280) (z:=998) (w:=693) s7741x0_1 s7741x1_3
private theorem p7741x0_1 : Sum (page 7741) 0 32 118995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7741x1_2 : Sum (page 7741) 32 32 (-95874) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7741x0_2 : Sum (page 7741) 0 64 23121 := join (a:=0) (n:=32) (m:=32) (z:=118995) (w:=(-95874)) p7741x0_1 p7741x1_2
private theorem p7741x2_3 : Sum (page 7741) 64 32 (-122510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7741x3_4 : Sum (page 7741) 96 32 86833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7741x2_4 : Sum (page 7741) 64 64 (-35677) := join (a:=64) (n:=32) (m:=32) (z:=(-122510)) (w:=86833) p7741x2_3 p7741x3_4
private theorem p7741x0_4 : Sum (page 7741) 0 128 (-12556) := join (a:=0) (n:=64) (m:=64) (z:=23121) (w:=(-35677)) p7741x0_2 p7741x2_4
private theorem p7741x4_5 : Sum (page 7741) 128 32 12940 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7741x5_6 : Sum (page 7741) 160 32 4172 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7741x4_6 : Sum (page 7741) 128 64 17112 := join (a:=128) (n:=32) (m:=32) (z:=12940) (w:=4172) p7741x4_5 p7741x5_6
private theorem p7741x6_7 : Sum (page 7741) 192 32 (-56590) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7741x7_8 : Sum (page 7741) 224 32 62493 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7741x8_9 : Sum (page 7741) 256 11 (-28197) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7741x7_9 : Sum (page 7741) 224 43 34296 := join (a:=224) (n:=32) (m:=11) (z:=62493) (w:=(-28197)) p7741x7_8 p7741x8_9
private theorem p7741x6_9 : Sum (page 7741) 192 75 (-22294) := join (a:=192) (n:=32) (m:=43) (z:=(-56590)) (w:=34296) p7741x6_7 p7741x7_9
private theorem p7741x4_9 : Sum (page 7741) 128 139 (-5182) := join (a:=128) (n:=64) (m:=75) (z:=17112) (w:=(-22294)) p7741x4_6 p7741x6_9
private theorem p7741x0_9 : Sum (page 7741) 0 267 (-17738) := join (a:=0) (n:=128) (m:=139) (z:=(-12556)) (w:=(-5182)) p7741x0_4 p7741x4_9
private theorem r7741 : Mixed 7741 7742 := rect_one (certify (K:=472) (blocks:=267) (s:=1691) (t:=(-17738)) (by decide +kernel) s7741x0_3 p7741x0_9 (by decide +kernel))
private theorem g7741 : Mixed 7742 7753 := from_sparse (skip_interval (n:=11) (w:=0x202e020d8107a02029000602) (by decide +kernel))
private theorem s7753x0_1 : Sum (candidate 7753) 1 192 1162 := checked (by decide +kernel)
private theorem s7753x1_2 : Sum (candidate 7753) 193 192 (-5752) := checked (by decide +kernel)
private theorem s7753x2_3 : Sum (candidate 7753) 385 87 6321 := checked (by decide +kernel)
private theorem s7753x1_3 : Sum (candidate 7753) 193 279 569 := join (a:=193) (n:=192) (m:=87) (z:=(-5752)) (w:=6321) s7753x1_2 s7753x2_3
private theorem s7753x0_3 : Sum (candidate 7753) 1 471 1731 := join (a:=1) (n:=192) (m:=279) (z:=1162) (w:=569) s7753x0_1 s7753x1_3
private theorem p7753x0_1 : Sum (page 7753) 0 32 118781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7753x1_2 : Sum (page 7753) 32 32 (-95694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7753x0_2 : Sum (page 7753) 0 64 23087 := join (a:=0) (n:=32) (m:=32) (z:=118781) (w:=(-95694)) p7753x0_1 p7753x1_2
private theorem p7753x2_3 : Sum (page 7753) 64 32 (-122273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7753x3_4 : Sum (page 7753) 96 32 86770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7753x2_4 : Sum (page 7753) 64 64 (-35503) := join (a:=64) (n:=32) (m:=32) (z:=(-122273)) (w:=86770) p7753x2_3 p7753x3_4
private theorem p7753x0_4 : Sum (page 7753) 0 128 (-12416) := join (a:=0) (n:=64) (m:=64) (z:=23087) (w:=(-35503)) p7753x0_2 p7753x2_4
private theorem p7753x4_5 : Sum (page 7753) 128 32 12848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7753x5_6 : Sum (page 7753) 160 32 4145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7753x4_6 : Sum (page 7753) 128 64 16993 := join (a:=128) (n:=32) (m:=32) (z:=12848) (w:=4145) p7753x4_5 p7753x5_6
private theorem p7753x6_7 : Sum (page 7753) 192 32 (-56470) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7753x7_8 : Sum (page 7753) 224 32 62333 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7753x8_9 : Sum (page 7753) 256 11 (-28184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7753x7_9 : Sum (page 7753) 224 43 34149 := join (a:=224) (n:=32) (m:=11) (z:=62333) (w:=(-28184)) p7753x7_8 p7753x8_9
private theorem p7753x6_9 : Sum (page 7753) 192 75 (-22321) := join (a:=192) (n:=32) (m:=43) (z:=(-56470)) (w:=34149) p7753x6_7 p7753x7_9
private theorem p7753x4_9 : Sum (page 7753) 128 139 (-5328) := join (a:=128) (n:=64) (m:=75) (z:=16993) (w:=(-22321)) p7753x4_6 p7753x6_9
private theorem p7753x0_9 : Sum (page 7753) 0 267 (-17744) := join (a:=0) (n:=128) (m:=139) (z:=(-12416)) (w:=(-5328)) p7753x0_4 p7753x4_9
private theorem r7753 : Mixed 7753 7754 := rect_one (certify (K:=471) (blocks:=267) (s:=1731) (t:=(-17744)) (by decide +kernel) s7753x0_3 p7753x0_9 (by decide +kernel))
private theorem g7753 : Mixed 7754 7757 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s7757x0_1 : Sum (candidate 7757) 1 192 1245 := checked (by decide +kernel)
private theorem s7757x1_2 : Sum (candidate 7757) 193 192 (-5671) := checked (by decide +kernel)
private theorem s7757x2_3 : Sum (candidate 7757) 385 87 6156 := checked (by decide +kernel)
private theorem s7757x1_3 : Sum (candidate 7757) 193 279 485 := join (a:=193) (n:=192) (m:=87) (z:=(-5671)) (w:=6156) s7757x1_2 s7757x2_3
private theorem s7757x0_3 : Sum (candidate 7757) 1 471 1730 := join (a:=1) (n:=192) (m:=279) (z:=1245) (w:=485) s7757x0_1 s7757x1_3
private theorem p7757x0_1 : Sum (page 7757) 0 32 118726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7757x1_2 : Sum (page 7757) 32 32 (-95651) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7757x0_2 : Sum (page 7757) 0 64 23075 := join (a:=0) (n:=32) (m:=32) (z:=118726) (w:=(-95651)) p7757x0_1 p7757x1_2
private theorem p7757x2_3 : Sum (page 7757) 64 32 (-122263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7757x3_4 : Sum (page 7757) 96 32 86699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7757x2_4 : Sum (page 7757) 64 64 (-35564) := join (a:=64) (n:=32) (m:=32) (z:=(-122263)) (w:=86699) p7757x2_3 p7757x3_4
private theorem p7757x0_4 : Sum (page 7757) 0 128 (-12489) := join (a:=0) (n:=64) (m:=64) (z:=23075) (w:=(-35564)) p7757x0_2 p7757x2_4
private theorem p7757x4_5 : Sum (page 7757) 128 32 12873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7757x5_6 : Sum (page 7757) 160 32 4237 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7757x4_6 : Sum (page 7757) 128 64 17110 := join (a:=128) (n:=32) (m:=32) (z:=12873) (w:=4237) p7757x4_5 p7757x5_6
private theorem p7757x6_7 : Sum (page 7757) 192 32 (-56518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7757x7_8 : Sum (page 7757) 224 32 62287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7757x8_9 : Sum (page 7757) 256 11 (-28133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7757x7_9 : Sum (page 7757) 224 43 34154 := join (a:=224) (n:=32) (m:=11) (z:=62287) (w:=(-28133)) p7757x7_8 p7757x8_9
private theorem p7757x6_9 : Sum (page 7757) 192 75 (-22364) := join (a:=192) (n:=32) (m:=43) (z:=(-56518)) (w:=34154) p7757x6_7 p7757x7_9
private theorem p7757x4_9 : Sum (page 7757) 128 139 (-5254) := join (a:=128) (n:=64) (m:=75) (z:=17110) (w:=(-22364)) p7757x4_6 p7757x6_9
private theorem p7757x0_9 : Sum (page 7757) 0 267 (-17743) := join (a:=0) (n:=128) (m:=139) (z:=(-12489)) (w:=(-5254)) p7757x0_4 p7757x4_9
private theorem r7757 : Mixed 7757 7758 := rect_one (certify (K:=471) (blocks:=267) (s:=1730) (t:=(-17743)) (by decide +kernel) s7757x0_3 p7757x0_9 (by decide +kernel))
private theorem g7757 : Mixed 7758 7759 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s7759x0_1 : Sum (candidate 7759) 1 192 1091 := checked (by decide +kernel)
private theorem s7759x1_2 : Sum (candidate 7759) 193 192 (-5635) := checked (by decide +kernel)
private theorem s7759x2_3 : Sum (candidate 7759) 385 87 6123 := checked (by decide +kernel)
private theorem s7759x1_3 : Sum (candidate 7759) 193 279 488 := join (a:=193) (n:=192) (m:=87) (z:=(-5635)) (w:=6123) s7759x1_2 s7759x2_3
private theorem s7759x0_3 : Sum (candidate 7759) 1 471 1579 := join (a:=1) (n:=192) (m:=279) (z:=1091) (w:=488) s7759x0_1 s7759x1_3
private theorem p7759x0_1 : Sum (page 7759) 0 32 118727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7759x1_2 : Sum (page 7759) 32 32 (-95705) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7759x0_2 : Sum (page 7759) 0 64 23022 := join (a:=0) (n:=32) (m:=32) (z:=118727) (w:=(-95705)) p7759x0_1 p7759x1_2
private theorem p7759x2_3 : Sum (page 7759) 64 32 (-122190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7759x3_4 : Sum (page 7759) 96 32 86769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7759x2_4 : Sum (page 7759) 64 64 (-35421) := join (a:=64) (n:=32) (m:=32) (z:=(-122190)) (w:=86769) p7759x2_3 p7759x3_4
private theorem p7759x0_4 : Sum (page 7759) 0 128 (-12399) := join (a:=0) (n:=64) (m:=64) (z:=23022) (w:=(-35421)) p7759x0_2 p7759x2_4
private theorem p7759x4_5 : Sum (page 7759) 128 32 12943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7759x5_6 : Sum (page 7759) 160 32 4196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7759x4_6 : Sum (page 7759) 128 64 17139 := join (a:=128) (n:=32) (m:=32) (z:=12943) (w:=4196) p7759x4_5 p7759x5_6
private theorem p7759x6_7 : Sum (page 7759) 192 32 (-56464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7759x7_8 : Sum (page 7759) 224 32 62283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7759x8_9 : Sum (page 7759) 256 11 (-28151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7759x7_9 : Sum (page 7759) 224 43 34132 := join (a:=224) (n:=32) (m:=11) (z:=62283) (w:=(-28151)) p7759x7_8 p7759x8_9
private theorem p7759x6_9 : Sum (page 7759) 192 75 (-22332) := join (a:=192) (n:=32) (m:=43) (z:=(-56464)) (w:=34132) p7759x6_7 p7759x7_9
private theorem p7759x4_9 : Sum (page 7759) 128 139 (-5193) := join (a:=128) (n:=64) (m:=75) (z:=17139) (w:=(-22332)) p7759x4_6 p7759x6_9
private theorem p7759x0_9 : Sum (page 7759) 0 267 (-17592) := join (a:=0) (n:=128) (m:=139) (z:=(-12399)) (w:=(-5193)) p7759x0_4 p7759x4_9
private theorem r7759 : Mixed 7759 7760 := rect_one (certify (K:=471) (blocks:=267) (s:=1579) (t:=(-17592)) (by decide +kernel) s7759x0_3 p7759x0_9 (by decide +kernel))
private theorem g7759 : Mixed 7760 7789 := from_sparse (skip_interval (n:=29) (w:=0x4068081208158083e04018080e200c8080604098082208048080a04038080610) (by decide +kernel))
private theorem s7789x0_1 : Sum (candidate 7789) 1 192 1266 := checked (by decide +kernel)
private theorem s7789x1_2 : Sum (candidate 7789) 193 192 (-6062) := checked (by decide +kernel)
private theorem s7789x2_3 : Sum (candidate 7789) 385 87 6350 := checked (by decide +kernel)
private theorem s7789x1_3 : Sum (candidate 7789) 193 279 288 := join (a:=193) (n:=192) (m:=87) (z:=(-6062)) (w:=6350) s7789x1_2 s7789x2_3
private theorem s7789x0_3 : Sum (candidate 7789) 1 471 1554 := join (a:=1) (n:=192) (m:=279) (z:=1266) (w:=288) s7789x0_1 s7789x1_3
private theorem p7789x0_1 : Sum (page 7789) 0 32 118271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7789x1_2 : Sum (page 7789) 32 32 (-95265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7789x0_2 : Sum (page 7789) 0 64 23006 := join (a:=0) (n:=32) (m:=32) (z:=118271) (w:=(-95265)) p7789x0_1 p7789x1_2
private theorem p7789x2_3 : Sum (page 7789) 64 32 (-121709) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7789x3_4 : Sum (page 7789) 96 32 86290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7789x2_4 : Sum (page 7789) 64 64 (-35419) := join (a:=64) (n:=32) (m:=32) (z:=(-121709)) (w:=86290) p7789x2_3 p7789x3_4
private theorem p7789x0_4 : Sum (page 7789) 0 128 (-12413) := join (a:=0) (n:=64) (m:=64) (z:=23006) (w:=(-35419)) p7789x0_2 p7789x2_4
private theorem p7789x4_5 : Sum (page 7789) 128 32 12758 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7789x5_6 : Sum (page 7789) 160 32 4251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7789x4_6 : Sum (page 7789) 128 64 17009 := join (a:=128) (n:=32) (m:=32) (z:=12758) (w:=4251) p7789x4_5 p7789x5_6
private theorem p7789x6_7 : Sum (page 7789) 192 32 (-56214) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7789x7_8 : Sum (page 7789) 224 32 62061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7789x8_9 : Sum (page 7789) 256 10 (-36959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7789x7_9 : Sum (page 7789) 224 42 25102 := join (a:=224) (n:=32) (m:=10) (z:=62061) (w:=(-36959)) p7789x7_8 p7789x8_9
private theorem p7789x6_9 : Sum (page 7789) 192 74 (-31112) := join (a:=192) (n:=32) (m:=42) (z:=(-56214)) (w:=25102) p7789x6_7 p7789x7_9
private theorem p7789x4_9 : Sum (page 7789) 128 138 (-14103) := join (a:=128) (n:=64) (m:=74) (z:=17009) (w:=(-31112)) p7789x4_6 p7789x6_9
private theorem p7789x0_9 : Sum (page 7789) 0 266 (-26516) := join (a:=0) (n:=128) (m:=138) (z:=(-12413)) (w:=(-14103)) p7789x0_4 p7789x4_9
private theorem r7789 : Mixed 7789 7790 := rect_one (certify (K:=471) (blocks:=266) (s:=1554) (t:=(-26516)) (by decide +kernel) s7789x0_3 p7789x0_9 (by decide +kernel))
private theorem g7789 : Mixed 7790 7793 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s7793x0_1 : Sum (candidate 7793) 1 192 1300 := checked (by decide +kernel)
private theorem s7793x1_2 : Sum (candidate 7793) 193 192 (-5811) := checked (by decide +kernel)
private theorem s7793x2_3 : Sum (candidate 7793) 385 87 6266 := checked (by decide +kernel)
private theorem s7793x1_3 : Sum (candidate 7793) 193 279 455 := join (a:=193) (n:=192) (m:=87) (z:=(-5811)) (w:=6266) s7793x1_2 s7793x2_3
private theorem s7793x0_3 : Sum (candidate 7793) 1 471 1755 := join (a:=1) (n:=192) (m:=279) (z:=1300) (w:=455) s7793x0_1 s7793x1_3
private theorem p7793x0_1 : Sum (page 7793) 0 32 118190 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7793x1_2 : Sum (page 7793) 32 32 (-95168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7793x0_2 : Sum (page 7793) 0 64 23022 := join (a:=0) (n:=32) (m:=32) (z:=118190) (w:=(-95168)) p7793x0_1 p7793x1_2
private theorem p7793x2_3 : Sum (page 7793) 64 32 (-121697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7793x3_4 : Sum (page 7793) 96 32 86262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7793x2_4 : Sum (page 7793) 64 64 (-35435) := join (a:=64) (n:=32) (m:=32) (z:=(-121697)) (w:=86262) p7793x2_3 p7793x3_4
private theorem p7793x0_4 : Sum (page 7793) 0 128 (-12413) := join (a:=0) (n:=64) (m:=64) (z:=23022) (w:=(-35435)) p7793x0_2 p7793x2_4
private theorem p7793x4_5 : Sum (page 7793) 128 32 12794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7793x5_6 : Sum (page 7793) 160 32 4052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7793x4_6 : Sum (page 7793) 128 64 16846 := join (a:=128) (n:=32) (m:=32) (z:=12794) (w:=4052) p7793x4_5 p7793x5_6
private theorem p7793x6_7 : Sum (page 7793) 192 32 (-56212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7793x7_8 : Sum (page 7793) 224 32 62030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7793x8_9 : Sum (page 7793) 256 10 (-36968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7793x7_9 : Sum (page 7793) 224 42 25062 := join (a:=224) (n:=32) (m:=10) (z:=62030) (w:=(-36968)) p7793x7_8 p7793x8_9
private theorem p7793x6_9 : Sum (page 7793) 192 74 (-31150) := join (a:=192) (n:=32) (m:=42) (z:=(-56212)) (w:=25062) p7793x6_7 p7793x7_9
private theorem p7793x4_9 : Sum (page 7793) 128 138 (-14304) := join (a:=128) (n:=64) (m:=74) (z:=16846) (w:=(-31150)) p7793x4_6 p7793x6_9
private theorem p7793x0_9 : Sum (page 7793) 0 266 (-26717) := join (a:=0) (n:=128) (m:=138) (z:=(-12413)) (w:=(-14304)) p7793x0_4 p7793x4_9
private theorem r7793 : Mixed 7793 7794 := rect_one (certify (K:=471) (blocks:=266) (s:=1755) (t:=(-26717)) (by decide +kernel) s7793x0_3 p7793x0_9 (by decide +kernel))
private theorem g7793 : Mixed 7794 7817 := from_sparse (skip_interval (n:=23) (w:=0x200602068109202018f44a020281036020e8201602018100a02) (by decide +kernel))
private theorem s7817x0_1 : Sum (candidate 7817) 1 192 1607 := checked (by decide +kernel)
private theorem s7817x1_2 : Sum (candidate 7817) 193 192 (-6163) := checked (by decide +kernel)
private theorem s7817x2_3 : Sum (candidate 7817) 385 85 6409 := checked (by decide +kernel)
private theorem s7817x1_3 : Sum (candidate 7817) 193 277 246 := join (a:=193) (n:=192) (m:=85) (z:=(-6163)) (w:=6409) s7817x1_2 s7817x2_3
private theorem s7817x0_3 : Sum (candidate 7817) 1 469 1853 := join (a:=1) (n:=192) (m:=277) (z:=1607) (w:=246) s7817x0_1 s7817x1_3
private theorem p7817x0_1 : Sum (page 7817) 0 32 117813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7817x1_2 : Sum (page 7817) 32 32 (-94834) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7817x0_2 : Sum (page 7817) 0 64 22979 := join (a:=0) (n:=32) (m:=32) (z:=117813) (w:=(-94834)) p7817x0_1 p7817x1_2
private theorem p7817x2_3 : Sum (page 7817) 64 32 (-121320) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7817x3_4 : Sum (page 7817) 96 32 85920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7817x2_4 : Sum (page 7817) 64 64 (-35400) := join (a:=64) (n:=32) (m:=32) (z:=(-121320)) (w:=85920) p7817x2_3 p7817x3_4
private theorem p7817x0_4 : Sum (page 7817) 0 128 (-12421) := join (a:=0) (n:=64) (m:=64) (z:=22979) (w:=(-35400)) p7817x0_2 p7817x2_4
private theorem p7817x4_5 : Sum (page 7817) 128 32 12767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7817x5_6 : Sum (page 7817) 160 32 4028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7817x4_6 : Sum (page 7817) 128 64 16795 := join (a:=128) (n:=32) (m:=32) (z:=12767) (w:=4028) p7817x4_5 p7817x5_6
private theorem p7817x6_7 : Sum (page 7817) 192 32 (-56063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7817x7_8 : Sum (page 7817) 224 32 61810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7817x8_9 : Sum (page 7817) 256 10 (-36830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7817x7_9 : Sum (page 7817) 224 42 24980 := join (a:=224) (n:=32) (m:=10) (z:=61810) (w:=(-36830)) p7817x7_8 p7817x8_9
private theorem p7817x6_9 : Sum (page 7817) 192 74 (-31083) := join (a:=192) (n:=32) (m:=42) (z:=(-56063)) (w:=24980) p7817x6_7 p7817x7_9
private theorem p7817x4_9 : Sum (page 7817) 128 138 (-14288) := join (a:=128) (n:=64) (m:=74) (z:=16795) (w:=(-31083)) p7817x4_6 p7817x6_9
private theorem p7817x0_9 : Sum (page 7817) 0 266 (-26709) := join (a:=0) (n:=128) (m:=138) (z:=(-12421)) (w:=(-14288)) p7817x0_4 p7817x4_9
private theorem r7817 : Mixed 7817 7818 := rect_one (certify (K:=469) (blocks:=266) (s:=1853) (t:=(-26709)) (by decide +kernel) s7817x0_3 p7817x0_9 (by decide +kernel))
private theorem g7817 : Mixed 7818 7823 := from_sparse (skip_interval (n:=5) (w:=0x2048100e02) (by decide +kernel))
private theorem s7823x0_1 : Sum (candidate 7823) 1 192 1400 := checked (by decide +kernel)
private theorem s7823x1_2 : Sum (candidate 7823) 193 192 (-6206) := checked (by decide +kernel)
private theorem s7823x2_3 : Sum (candidate 7823) 385 87 6385 := checked (by decide +kernel)
private theorem s7823x1_3 : Sum (candidate 7823) 193 279 179 := join (a:=193) (n:=192) (m:=87) (z:=(-6206)) (w:=6385) s7823x1_2 s7823x2_3
private theorem s7823x0_3 : Sum (candidate 7823) 1 471 1579 := join (a:=1) (n:=192) (m:=279) (z:=1400) (w:=179) s7823x0_1 s7823x1_3
private theorem p7823x0_1 : Sum (page 7823) 0 32 117759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7823x1_2 : Sum (page 7823) 32 32 (-94912) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7823x0_2 : Sum (page 7823) 0 64 22847 := join (a:=0) (n:=32) (m:=32) (z:=117759) (w:=(-94912)) p7823x0_1 p7823x1_2
private theorem p7823x2_3 : Sum (page 7823) 64 32 (-121202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7823x3_4 : Sum (page 7823) 96 32 85917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7823x2_4 : Sum (page 7823) 64 64 (-35285) := join (a:=64) (n:=32) (m:=32) (z:=(-121202)) (w:=85917) p7823x2_3 p7823x3_4
private theorem p7823x0_4 : Sum (page 7823) 0 128 (-12438) := join (a:=0) (n:=64) (m:=64) (z:=22847) (w:=(-35285)) p7823x0_2 p7823x2_4
private theorem p7823x4_5 : Sum (page 7823) 128 32 12724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7823x5_6 : Sum (page 7823) 160 32 4223 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7823x4_6 : Sum (page 7823) 128 64 16947 := join (a:=128) (n:=32) (m:=32) (z:=12724) (w:=4223) p7823x4_5 p7823x5_6
private theorem p7823x6_7 : Sum (page 7823) 192 32 (-55986) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7823x7_8 : Sum (page 7823) 224 32 61759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7823x8_9 : Sum (page 7823) 256 9 (-38236) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7823x7_9 : Sum (page 7823) 224 41 23523 := join (a:=224) (n:=32) (m:=9) (z:=61759) (w:=(-38236)) p7823x7_8 p7823x8_9
private theorem p7823x6_9 : Sum (page 7823) 192 73 (-32463) := join (a:=192) (n:=32) (m:=41) (z:=(-55986)) (w:=23523) p7823x6_7 p7823x7_9
private theorem p7823x4_9 : Sum (page 7823) 128 137 (-15516) := join (a:=128) (n:=64) (m:=73) (z:=16947) (w:=(-32463)) p7823x4_6 p7823x6_9
private theorem p7823x0_9 : Sum (page 7823) 0 265 (-27954) := join (a:=0) (n:=128) (m:=137) (z:=(-12438)) (w:=(-15516)) p7823x0_4 p7823x4_9
private theorem r7823 : Mixed 7823 7824 := rect_one (certify (K:=471) (blocks:=265) (s:=1579) (t:=(-27954)) (by decide +kernel) s7823x0_3 p7823x0_9 (by decide +kernel))
private theorem g7823 : Mixed 7824 7829 := from_sparse (skip_interval (n:=5) (w:=0x4018083210) (by decide +kernel))
private theorem s7829x0_1 : Sum (candidate 7829) 1 192 1339 := checked (by decide +kernel)
private theorem s7829x1_2 : Sum (candidate 7829) 193 192 (-6296) := checked (by decide +kernel)
private theorem s7829x2_3 : Sum (candidate 7829) 385 86 6416 := checked (by decide +kernel)
private theorem s7829x1_3 : Sum (candidate 7829) 193 278 120 := join (a:=193) (n:=192) (m:=86) (z:=(-6296)) (w:=6416) s7829x1_2 s7829x2_3
private theorem s7829x0_3 : Sum (candidate 7829) 1 470 1459 := join (a:=1) (n:=192) (m:=278) (z:=1339) (w:=120) s7829x0_1 s7829x1_3
private theorem p7829x0_1 : Sum (page 7829) 0 32 117657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7829x1_2 : Sum (page 7829) 32 32 (-94799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7829x0_2 : Sum (page 7829) 0 64 22858 := join (a:=0) (n:=32) (m:=32) (z:=117657) (w:=(-94799)) p7829x0_1 p7829x1_2
private theorem p7829x2_3 : Sum (page 7829) 64 32 (-121111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7829x3_4 : Sum (page 7829) 96 32 85909 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7829x2_4 : Sum (page 7829) 64 64 (-35202) := join (a:=64) (n:=32) (m:=32) (z:=(-121111)) (w:=85909) p7829x2_3 p7829x3_4
private theorem p7829x0_4 : Sum (page 7829) 0 128 (-12344) := join (a:=0) (n:=64) (m:=64) (z:=22858) (w:=(-35202)) p7829x0_2 p7829x2_4
private theorem p7829x4_5 : Sum (page 7829) 128 32 12737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7829x5_6 : Sum (page 7829) 160 32 4173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7829x4_6 : Sum (page 7829) 128 64 16910 := join (a:=128) (n:=32) (m:=32) (z:=12737) (w:=4173) p7829x4_5 p7829x5_6
private theorem p7829x6_7 : Sum (page 7829) 192 32 (-55957) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7829x7_8 : Sum (page 7829) 224 32 61797 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7829x8_9 : Sum (page 7829) 256 9 (-38184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7829x7_9 : Sum (page 7829) 224 41 23613 := join (a:=224) (n:=32) (m:=9) (z:=61797) (w:=(-38184)) p7829x7_8 p7829x8_9
private theorem p7829x6_9 : Sum (page 7829) 192 73 (-32344) := join (a:=192) (n:=32) (m:=41) (z:=(-55957)) (w:=23613) p7829x6_7 p7829x7_9
private theorem p7829x4_9 : Sum (page 7829) 128 137 (-15434) := join (a:=128) (n:=64) (m:=73) (z:=16910) (w:=(-32344)) p7829x4_6 p7829x6_9
private theorem p7829x0_9 : Sum (page 7829) 0 265 (-27778) := join (a:=0) (n:=128) (m:=137) (z:=(-12344)) (w:=(-15434)) p7829x0_4 p7829x4_9
private theorem r7829 : Mixed 7829 7830 := rect_one (certify (K:=470) (blocks:=265) (s:=1459) (t:=(-27778)) (by decide +kernel) s7829x0_3 p7829x0_9 (by decide +kernel))
private theorem g7829 : Mixed 7830 7841 := from_sparse (skip_interval (n:=11) (w:=0x801202088100a02018205202) (by decide +kernel))
private theorem s7841x0_1 : Sum (candidate 7841) 1 192 1478 := checked (by decide +kernel)
private theorem s7841x1_2 : Sum (candidate 7841) 193 192 (-6355) := checked (by decide +kernel)
private theorem s7841x2_3 : Sum (candidate 7841) 385 85 6457 := checked (by decide +kernel)
private theorem s7841x1_3 : Sum (candidate 7841) 193 277 102 := join (a:=193) (n:=192) (m:=85) (z:=(-6355)) (w:=6457) s7841x1_2 s7841x2_3
private theorem s7841x0_3 : Sum (candidate 7841) 1 469 1580 := join (a:=1) (n:=192) (m:=277) (z:=1478) (w:=102) s7841x0_1 s7841x1_3
private theorem p7841x0_1 : Sum (page 7841) 0 32 117445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7841x1_2 : Sum (page 7841) 32 32 (-94604) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7841x0_2 : Sum (page 7841) 0 64 22841 := join (a:=0) (n:=32) (m:=32) (z:=117445) (w:=(-94604)) p7841x0_1 p7841x1_2
private theorem p7841x2_3 : Sum (page 7841) 64 32 (-120948) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7841x3_4 : Sum (page 7841) 96 32 85743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7841x2_4 : Sum (page 7841) 64 64 (-35205) := join (a:=64) (n:=32) (m:=32) (z:=(-120948)) (w:=85743) p7841x2_3 p7841x3_4
private theorem p7841x0_4 : Sum (page 7841) 0 128 (-12364) := join (a:=0) (n:=64) (m:=64) (z:=22841) (w:=(-35205)) p7841x0_2 p7841x2_4
private theorem p7841x4_5 : Sum (page 7841) 128 32 12757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7841x5_6 : Sum (page 7841) 160 32 4160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7841x4_6 : Sum (page 7841) 128 64 16917 := join (a:=128) (n:=32) (m:=32) (z:=12757) (w:=4160) p7841x4_5 p7841x5_6
private theorem p7841x6_7 : Sum (page 7841) 192 32 (-55827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7841x7_8 : Sum (page 7841) 224 32 61588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7841x8_9 : Sum (page 7841) 256 9 (-38157) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7841x7_9 : Sum (page 7841) 224 41 23431 := join (a:=224) (n:=32) (m:=9) (z:=61588) (w:=(-38157)) p7841x7_8 p7841x8_9
private theorem p7841x6_9 : Sum (page 7841) 192 73 (-32396) := join (a:=192) (n:=32) (m:=41) (z:=(-55827)) (w:=23431) p7841x6_7 p7841x7_9
private theorem p7841x4_9 : Sum (page 7841) 128 137 (-15479) := join (a:=128) (n:=64) (m:=73) (z:=16917) (w:=(-32396)) p7841x4_6 p7841x6_9
private theorem p7841x0_9 : Sum (page 7841) 0 265 (-27843) := join (a:=0) (n:=128) (m:=137) (z:=(-12364)) (w:=(-15479)) p7841x0_4 p7841x4_9
private theorem r7841 : Mixed 7841 7842 := rect_one (certify (K:=469) (blocks:=265) (s:=1580) (t:=(-27843)) (by decide +kernel) s7841x0_3 p7841x0_9 (by decide +kernel))
private theorem g7841 : Mixed 7842 7853 := from_sparse (skip_interval (n:=11) (w:=0x100602178200e02018101602) (by decide +kernel))
private theorem s7853x0_1 : Sum (candidate 7853) 1 192 1818 := checked (by decide +kernel)
private theorem s7853x1_2 : Sum (candidate 7853) 193 192 (-6866) := checked (by decide +kernel)
private theorem s7853x2_3 : Sum (candidate 7853) 385 85 6521 := checked (by decide +kernel)
private theorem s7853x1_3 : Sum (candidate 7853) 193 277 (-345) := join (a:=193) (n:=192) (m:=85) (z:=(-6866)) (w:=6521) s7853x1_2 s7853x2_3
private theorem s7853x0_3 : Sum (candidate 7853) 1 469 1473 := join (a:=1) (n:=192) (m:=277) (z:=1818) (w:=(-345)) s7853x0_1 s7853x1_3
private theorem p7853x0_1 : Sum (page 7853) 0 32 117325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7853x1_2 : Sum (page 7853) 32 32 (-94561) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7853x0_2 : Sum (page 7853) 0 64 22764 := join (a:=0) (n:=32) (m:=32) (z:=117325) (w:=(-94561)) p7853x0_1 p7853x1_2
private theorem p7853x2_3 : Sum (page 7853) 64 32 (-120749) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7853x3_4 : Sum (page 7853) 96 32 85608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7853x2_4 : Sum (page 7853) 64 64 (-35141) := join (a:=64) (n:=32) (m:=32) (z:=(-120749)) (w:=85608) p7853x2_3 p7853x3_4
private theorem p7853x0_4 : Sum (page 7853) 0 128 (-12377) := join (a:=0) (n:=64) (m:=64) (z:=22764) (w:=(-35141)) p7853x0_2 p7853x2_4
private theorem p7853x4_5 : Sum (page 7853) 128 32 12741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7853x5_6 : Sum (page 7853) 160 32 4141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7853x4_6 : Sum (page 7853) 128 64 16882 := join (a:=128) (n:=32) (m:=32) (z:=12741) (w:=4141) p7853x4_5 p7853x5_6
private theorem p7853x6_7 : Sum (page 7853) 192 32 (-55726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7853x7_8 : Sum (page 7853) 224 32 61587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7853x8_9 : Sum (page 7853) 256 9 (-38102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7853x7_9 : Sum (page 7853) 224 41 23485 := join (a:=224) (n:=32) (m:=9) (z:=61587) (w:=(-38102)) p7853x7_8 p7853x8_9
private theorem p7853x6_9 : Sum (page 7853) 192 73 (-32241) := join (a:=192) (n:=32) (m:=41) (z:=(-55726)) (w:=23485) p7853x6_7 p7853x7_9
private theorem p7853x4_9 : Sum (page 7853) 128 137 (-15359) := join (a:=128) (n:=64) (m:=73) (z:=16882) (w:=(-32241)) p7853x4_6 p7853x6_9
private theorem p7853x0_9 : Sum (page 7853) 0 265 (-27736) := join (a:=0) (n:=128) (m:=137) (z:=(-12377)) (w:=(-15359)) p7853x0_4 p7853x4_9
private theorem r7853 : Mixed 7853 7854 := rect_one (certify (K:=469) (blocks:=265) (s:=1473) (t:=(-27736)) (by decide +kernel) s7853x0_3 p7853x0_9 (by decide +kernel))
private theorem g7853 : Mixed 7854 7867 := from_sparse (skip_interval (n:=13) (w:=0x2028200602038103a02288400a02) (by decide +kernel))
private theorem s7867x0_1 : Sum (candidate 7867) 1 192 1420 := checked (by decide +kernel)
private theorem s7867x1_2 : Sum (candidate 7867) 193 192 (-6645) := checked (by decide +kernel)
private theorem s7867x2_3 : Sum (candidate 7867) 385 84 6602 := checked (by decide +kernel)
private theorem s7867x1_3 : Sum (candidate 7867) 193 276 (-43) := join (a:=193) (n:=192) (m:=84) (z:=(-6645)) (w:=6602) s7867x1_2 s7867x2_3
private theorem s7867x0_3 : Sum (candidate 7867) 1 468 1377 := join (a:=1) (n:=192) (m:=276) (z:=1420) (w:=(-43)) s7867x0_1 s7867x1_3
private theorem p7867x0_1 : Sum (page 7867) 0 32 117084 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7867x1_2 : Sum (page 7867) 32 32 (-94390) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7867x0_2 : Sum (page 7867) 0 64 22694 := join (a:=0) (n:=32) (m:=32) (z:=117084) (w:=(-94390)) p7867x0_1 p7867x1_2
private theorem p7867x2_3 : Sum (page 7867) 64 32 (-120535) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7867x3_4 : Sum (page 7867) 96 32 85550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7867x2_4 : Sum (page 7867) 64 64 (-34985) := join (a:=64) (n:=32) (m:=32) (z:=(-120535)) (w:=85550) p7867x2_3 p7867x3_4
private theorem p7867x0_4 : Sum (page 7867) 0 128 (-12291) := join (a:=0) (n:=64) (m:=64) (z:=22694) (w:=(-34985)) p7867x0_2 p7867x2_4
private theorem p7867x4_5 : Sum (page 7867) 128 32 12735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7867x5_6 : Sum (page 7867) 160 32 4178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7867x4_6 : Sum (page 7867) 128 64 16913 := join (a:=128) (n:=32) (m:=32) (z:=12735) (w:=4178) p7867x4_5 p7867x5_6
private theorem p7867x6_7 : Sum (page 7867) 192 32 (-55616) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7867x7_8 : Sum (page 7867) 224 32 61424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7867x8_9 : Sum (page 7867) 256 9 (-38014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7867x7_9 : Sum (page 7867) 224 41 23410 := join (a:=224) (n:=32) (m:=9) (z:=61424) (w:=(-38014)) p7867x7_8 p7867x8_9
private theorem p7867x6_9 : Sum (page 7867) 192 73 (-32206) := join (a:=192) (n:=32) (m:=41) (z:=(-55616)) (w:=23410) p7867x6_7 p7867x7_9
private theorem p7867x4_9 : Sum (page 7867) 128 137 (-15293) := join (a:=128) (n:=64) (m:=73) (z:=16913) (w:=(-32206)) p7867x4_6 p7867x6_9
private theorem p7867x0_9 : Sum (page 7867) 0 265 (-27584) := join (a:=0) (n:=128) (m:=137) (z:=(-12291)) (w:=(-15293)) p7867x0_4 p7867x4_9
private theorem r7867 : Mixed 7867 7868 := rect_one (certify (K:=468) (blocks:=265) (s:=1377) (t:=(-27584)) (by decide +kernel) s7867x0_3 p7867x0_9 (by decide +kernel))
private theorem g7867 : Mixed 7868 7873 := from_sparse (skip_interval (n:=5) (w:=0x40088080604) (by decide +kernel))
private theorem s7873x0_1 : Sum (candidate 7873) 1 192 1586 := checked (by decide +kernel)
private theorem s7873x1_2 : Sum (candidate 7873) 193 192 (-6709) := checked (by decide +kernel)
private theorem s7873x2_3 : Sum (candidate 7873) 385 84 6656 := checked (by decide +kernel)
private theorem s7873x1_3 : Sum (candidate 7873) 193 276 (-53) := join (a:=193) (n:=192) (m:=84) (z:=(-6709)) (w:=6656) s7873x1_2 s7873x2_3
private theorem s7873x0_3 : Sum (candidate 7873) 1 468 1533 := join (a:=1) (n:=192) (m:=276) (z:=1586) (w:=(-53)) s7873x0_1 s7873x1_3
private theorem p7873x0_1 : Sum (page 7873) 0 32 117007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7873x1_2 : Sum (page 7873) 32 32 (-94241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7873x0_2 : Sum (page 7873) 0 64 22766 := join (a:=0) (n:=32) (m:=32) (z:=117007) (w:=(-94241)) p7873x0_1 p7873x1_2
private theorem p7873x2_3 : Sum (page 7873) 64 32 (-120435) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7873x3_4 : Sum (page 7873) 96 32 85443 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7873x2_4 : Sum (page 7873) 64 64 (-34992) := join (a:=64) (n:=32) (m:=32) (z:=(-120435)) (w:=85443) p7873x2_3 p7873x3_4
private theorem p7873x0_4 : Sum (page 7873) 0 128 (-12226) := join (a:=0) (n:=64) (m:=64) (z:=22766) (w:=(-34992)) p7873x0_2 p7873x2_4
private theorem p7873x4_5 : Sum (page 7873) 128 32 12703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7873x5_6 : Sum (page 7873) 160 32 4054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7873x4_6 : Sum (page 7873) 128 64 16757 := join (a:=128) (n:=32) (m:=32) (z:=12703) (w:=4054) p7873x4_5 p7873x5_6
private theorem p7873x6_7 : Sum (page 7873) 192 32 (-55617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7873x7_8 : Sum (page 7873) 224 32 61357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7873x8_9 : Sum (page 7873) 256 9 (-38011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7873x7_9 : Sum (page 7873) 224 41 23346 := join (a:=224) (n:=32) (m:=9) (z:=61357) (w:=(-38011)) p7873x7_8 p7873x8_9
private theorem p7873x6_9 : Sum (page 7873) 192 73 (-32271) := join (a:=192) (n:=32) (m:=41) (z:=(-55617)) (w:=23346) p7873x6_7 p7873x7_9
private theorem p7873x4_9 : Sum (page 7873) 128 137 (-15514) := join (a:=128) (n:=64) (m:=73) (z:=16757) (w:=(-32271)) p7873x4_6 p7873x6_9
private theorem p7873x0_9 : Sum (page 7873) 0 265 (-27740) := join (a:=0) (n:=128) (m:=137) (z:=(-12226)) (w:=(-15514)) p7873x0_4 p7873x4_9
private theorem r7873 : Mixed 7873 7874 := rect_one (certify (K:=468) (blocks:=265) (s:=1533) (t:=(-27740)) (by decide +kernel) s7873x0_3 p7873x0_9 (by decide +kernel))
private theorem g7873 : Mixed 7874 7877 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s7877x0_1 : Sum (candidate 7877) 1 192 1896 := checked (by decide +kernel)
private theorem s7877x1_2 : Sum (candidate 7877) 193 192 (-7005) := checked (by decide +kernel)
private theorem s7877x2_3 : Sum (candidate 7877) 385 83 6646 := checked (by decide +kernel)
private theorem s7877x1_3 : Sum (candidate 7877) 193 275 (-359) := join (a:=193) (n:=192) (m:=83) (z:=(-7005)) (w:=6646) s7877x1_2 s7877x2_3
private theorem s7877x0_3 : Sum (candidate 7877) 1 467 1537 := join (a:=1) (n:=192) (m:=275) (z:=1896) (w:=(-359)) s7877x0_1 s7877x1_3
private theorem p7877x0_1 : Sum (page 7877) 0 32 116921 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7877x1_2 : Sum (page 7877) 32 32 (-94199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7877x0_2 : Sum (page 7877) 0 64 22722 := join (a:=0) (n:=32) (m:=32) (z:=116921) (w:=(-94199)) p7877x0_1 p7877x1_2
private theorem p7877x2_3 : Sum (page 7877) 64 32 (-120356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7877x3_4 : Sum (page 7877) 96 32 85332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7877x2_4 : Sum (page 7877) 64 64 (-35024) := join (a:=64) (n:=32) (m:=32) (z:=(-120356)) (w:=85332) p7877x2_3 p7877x3_4
private theorem p7877x0_4 : Sum (page 7877) 0 128 (-12302) := join (a:=0) (n:=64) (m:=64) (z:=22722) (w:=(-35024)) p7877x0_2 p7877x2_4
private theorem p7877x4_5 : Sum (page 7877) 128 32 12669 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7877x5_6 : Sum (page 7877) 160 32 4097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7877x4_6 : Sum (page 7877) 128 64 16766 := join (a:=128) (n:=32) (m:=32) (z:=12669) (w:=4097) p7877x4_5 p7877x5_6
private theorem p7877x6_7 : Sum (page 7877) 192 32 (-55576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7877x7_8 : Sum (page 7877) 224 32 61388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7877x8_9 : Sum (page 7877) 256 9 (-37964) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7877x7_9 : Sum (page 7877) 224 41 23424 := join (a:=224) (n:=32) (m:=9) (z:=61388) (w:=(-37964)) p7877x7_8 p7877x8_9
private theorem p7877x6_9 : Sum (page 7877) 192 73 (-32152) := join (a:=192) (n:=32) (m:=41) (z:=(-55576)) (w:=23424) p7877x6_7 p7877x7_9
private theorem p7877x4_9 : Sum (page 7877) 128 137 (-15386) := join (a:=128) (n:=64) (m:=73) (z:=16766) (w:=(-32152)) p7877x4_6 p7877x6_9
private theorem p7877x0_9 : Sum (page 7877) 0 265 (-27688) := join (a:=0) (n:=128) (m:=137) (z:=(-12302)) (w:=(-15386)) p7877x0_4 p7877x4_9
private theorem r7877 : Mixed 7877 7878 := rect_one (certify (K:=467) (blocks:=265) (s:=1537) (t:=(-27688)) (by decide +kernel) s7877x0_3 p7877x0_9 (by decide +kernel))
private theorem g7877 : Mixed 7878 7879 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s7879x0_1 : Sum (candidate 7879) 1 192 1944 := checked (by decide +kernel)
private theorem s7879x1_2 : Sum (candidate 7879) 193 192 (-7030) := checked (by decide +kernel)
private theorem s7879x2_3 : Sum (candidate 7879) 385 83 6635 := checked (by decide +kernel)
private theorem s7879x1_3 : Sum (candidate 7879) 193 275 (-395) := join (a:=193) (n:=192) (m:=83) (z:=(-7030)) (w:=6635) s7879x1_2 s7879x2_3
private theorem s7879x0_3 : Sum (candidate 7879) 1 467 1549 := join (a:=1) (n:=192) (m:=275) (z:=1944) (w:=(-395)) s7879x0_1 s7879x1_3
private theorem p7879x0_1 : Sum (page 7879) 0 32 116933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7879x1_2 : Sum (page 7879) 32 32 (-94221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7879x0_2 : Sum (page 7879) 0 64 22712 := join (a:=0) (n:=32) (m:=32) (z:=116933) (w:=(-94221)) p7879x0_1 p7879x1_2
private theorem p7879x2_3 : Sum (page 7879) 64 32 (-120414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7879x3_4 : Sum (page 7879) 96 32 85315 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7879x2_4 : Sum (page 7879) 64 64 (-35099) := join (a:=64) (n:=32) (m:=32) (z:=(-120414)) (w:=85315) p7879x2_3 p7879x3_4
private theorem p7879x0_4 : Sum (page 7879) 0 128 (-12387) := join (a:=0) (n:=64) (m:=64) (z:=22712) (w:=(-35099)) p7879x0_2 p7879x2_4
private theorem p7879x4_5 : Sum (page 7879) 128 32 12598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7879x5_6 : Sum (page 7879) 160 32 4235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7879x4_6 : Sum (page 7879) 128 64 16833 := join (a:=128) (n:=32) (m:=32) (z:=12598) (w:=4235) p7879x4_5 p7879x5_6
private theorem p7879x6_7 : Sum (page 7879) 192 32 (-55595) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7879x7_8 : Sum (page 7879) 224 32 61386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7879x8_9 : Sum (page 7879) 256 9 (-37937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7879x7_9 : Sum (page 7879) 224 41 23449 := join (a:=224) (n:=32) (m:=9) (z:=61386) (w:=(-37937)) p7879x7_8 p7879x8_9
private theorem p7879x6_9 : Sum (page 7879) 192 73 (-32146) := join (a:=192) (n:=32) (m:=41) (z:=(-55595)) (w:=23449) p7879x6_7 p7879x7_9
private theorem p7879x4_9 : Sum (page 7879) 128 137 (-15313) := join (a:=128) (n:=64) (m:=73) (z:=16833) (w:=(-32146)) p7879x4_6 p7879x6_9
private theorem p7879x0_9 : Sum (page 7879) 0 265 (-27700) := join (a:=0) (n:=128) (m:=137) (z:=(-12387)) (w:=(-15313)) p7879x0_4 p7879x4_9
private theorem r7879 : Mixed 7879 7880 := rect_one (certify (K:=467) (blocks:=265) (s:=1549) (t:=(-27700)) (by decide +kernel) s7879x0_3 p7879x0_9 (by decide +kernel))
private theorem g7879 : Mixed 7880 7883 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s7883x0_1 : Sum (candidate 7883) 1 192 1895 := checked (by decide +kernel)
private theorem s7883x1_2 : Sum (candidate 7883) 193 192 (-6913) := checked (by decide +kernel)
private theorem s7883x2_3 : Sum (candidate 7883) 385 85 6481 := checked (by decide +kernel)
private theorem s7883x1_3 : Sum (candidate 7883) 193 277 (-432) := join (a:=193) (n:=192) (m:=85) (z:=(-6913)) (w:=6481) s7883x1_2 s7883x2_3
private theorem s7883x0_3 : Sum (candidate 7883) 1 469 1463 := join (a:=1) (n:=192) (m:=277) (z:=1895) (w:=(-432)) s7883x0_1 s7883x1_3
private theorem p7883x0_1 : Sum (page 7883) 0 32 116841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7883x1_2 : Sum (page 7883) 32 32 (-94134) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7883x0_2 : Sum (page 7883) 0 64 22707 := join (a:=0) (n:=32) (m:=32) (z:=116841) (w:=(-94134)) p7883x0_1 p7883x1_2
private theorem p7883x2_3 : Sum (page 7883) 64 32 (-120274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7883x3_4 : Sum (page 7883) 96 32 85328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7883x2_4 : Sum (page 7883) 64 64 (-34946) := join (a:=64) (n:=32) (m:=32) (z:=(-120274)) (w:=85328) p7883x2_3 p7883x3_4
private theorem p7883x0_4 : Sum (page 7883) 0 128 (-12239) := join (a:=0) (n:=64) (m:=64) (z:=22707) (w:=(-34946)) p7883x0_2 p7883x2_4
private theorem p7883x4_5 : Sum (page 7883) 128 32 12667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7883x5_6 : Sum (page 7883) 160 32 4057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7883x4_6 : Sum (page 7883) 128 64 16724 := join (a:=128) (n:=32) (m:=32) (z:=12667) (w:=4057) p7883x4_5 p7883x5_6
private theorem p7883x6_7 : Sum (page 7883) 192 32 (-55557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7883x7_8 : Sum (page 7883) 224 32 61288 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7883x8_9 : Sum (page 7883) 256 8 (-36066) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7883x7_9 : Sum (page 7883) 224 40 25222 := join (a:=224) (n:=32) (m:=8) (z:=61288) (w:=(-36066)) p7883x7_8 p7883x8_9
private theorem p7883x6_9 : Sum (page 7883) 192 72 (-30335) := join (a:=192) (n:=32) (m:=40) (z:=(-55557)) (w:=25222) p7883x6_7 p7883x7_9
private theorem p7883x4_9 : Sum (page 7883) 128 136 (-13611) := join (a:=128) (n:=64) (m:=72) (z:=16724) (w:=(-30335)) p7883x4_6 p7883x6_9
private theorem p7883x0_9 : Sum (page 7883) 0 264 (-25850) := join (a:=0) (n:=128) (m:=136) (z:=(-12239)) (w:=(-13611)) p7883x0_4 p7883x4_9
private theorem r7883 : Mixed 7883 7884 := rect_one (certify (K:=469) (blocks:=264) (s:=1463) (t:=(-25850)) (by decide +kernel) s7883x0_3 p7883x0_9 (by decide +kernel))
private theorem g7883 : Mixed 7884 7901 := from_sparse (skip_interval (n:=17) (w:=0x4018086a08028081204068082e10018080a04) (by decide +kernel))
private theorem s7901x0_1 : Sum (candidate 7901) 1 192 1762 := checked (by decide +kernel)
private theorem s7901x1_2 : Sum (candidate 7901) 193 192 (-6983) := checked (by decide +kernel)
private theorem s7901x2_3 : Sum (candidate 7901) 385 84 6618 := checked (by decide +kernel)
private theorem s7901x1_3 : Sum (candidate 7901) 193 276 (-365) := join (a:=193) (n:=192) (m:=84) (z:=(-6983)) (w:=6618) s7901x1_2 s7901x2_3
private theorem s7901x0_3 : Sum (candidate 7901) 1 468 1397 := join (a:=1) (n:=192) (m:=276) (z:=1762) (w:=(-365)) s7901x0_1 s7901x1_3
private theorem p7901x0_1 : Sum (page 7901) 0 32 116577 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7901x1_2 : Sum (page 7901) 32 32 (-93955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7901x0_2 : Sum (page 7901) 0 64 22622 := join (a:=0) (n:=32) (m:=32) (z:=116577) (w:=(-93955)) p7901x0_1 p7901x1_2
private theorem p7901x2_3 : Sum (page 7901) 64 32 (-120068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7901x3_4 : Sum (page 7901) 96 32 85134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7901x2_4 : Sum (page 7901) 64 64 (-34934) := join (a:=64) (n:=32) (m:=32) (z:=(-120068)) (w:=85134) p7901x2_3 p7901x3_4
private theorem p7901x0_4 : Sum (page 7901) 0 128 (-12312) := join (a:=0) (n:=64) (m:=64) (z:=22622) (w:=(-34934)) p7901x0_2 p7901x2_4
private theorem p7901x4_5 : Sum (page 7901) 128 32 12636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7901x5_6 : Sum (page 7901) 160 32 4188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7901x4_6 : Sum (page 7901) 128 64 16824 := join (a:=128) (n:=32) (m:=32) (z:=12636) (w:=4188) p7901x4_5 p7901x5_6
private theorem p7901x6_7 : Sum (page 7901) 192 32 (-55460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7901x7_8 : Sum (page 7901) 224 32 61201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7901x8_9 : Sum (page 7901) 256 8 (-35985) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7901x7_9 : Sum (page 7901) 224 40 25216 := join (a:=224) (n:=32) (m:=8) (z:=61201) (w:=(-35985)) p7901x7_8 p7901x8_9
private theorem p7901x6_9 : Sum (page 7901) 192 72 (-30244) := join (a:=192) (n:=32) (m:=40) (z:=(-55460)) (w:=25216) p7901x6_7 p7901x7_9
private theorem p7901x4_9 : Sum (page 7901) 128 136 (-13420) := join (a:=128) (n:=64) (m:=72) (z:=16824) (w:=(-30244)) p7901x4_6 p7901x6_9
private theorem p7901x0_9 : Sum (page 7901) 0 264 (-25732) := join (a:=0) (n:=128) (m:=136) (z:=(-12312)) (w:=(-13420)) p7901x0_4 p7901x4_9
private theorem r7901 : Mixed 7901 7902 := rect_one (certify (K:=468) (blocks:=264) (s:=1397) (t:=(-25732)) (by decide +kernel) s7901x0_3 p7901x0_9 (by decide +kernel))
private theorem g7901 : Mixed 7902 7907 := from_sparse (skip_interval (n:=5) (w:=0x2018800e02) (by decide +kernel))
private theorem s7907x0_1 : Sum (candidate 7907) 1 192 1652 := checked (by decide +kernel)
private theorem s7907x1_2 : Sum (candidate 7907) 193 192 (-6950) := checked (by decide +kernel)
private theorem s7907x2_3 : Sum (candidate 7907) 385 83 6688 := checked (by decide +kernel)
private theorem s7907x1_3 : Sum (candidate 7907) 193 275 (-262) := join (a:=193) (n:=192) (m:=83) (z:=(-6950)) (w:=6688) s7907x1_2 s7907x2_3
private theorem s7907x0_3 : Sum (candidate 7907) 1 467 1390 := join (a:=1) (n:=192) (m:=275) (z:=1652) (w:=(-262)) s7907x0_1 s7907x1_3
private theorem p7907x0_1 : Sum (page 7907) 0 32 116482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7907x1_2 : Sum (page 7907) 32 32 (-93904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7907x0_2 : Sum (page 7907) 0 64 22578 := join (a:=0) (n:=32) (m:=32) (z:=116482) (w:=(-93904)) p7907x0_1 p7907x1_2
private theorem p7907x2_3 : Sum (page 7907) 64 32 (-119933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7907x3_4 : Sum (page 7907) 96 32 85091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7907x2_4 : Sum (page 7907) 64 64 (-34842) := join (a:=64) (n:=32) (m:=32) (z:=(-119933)) (w:=85091) p7907x2_3 p7907x3_4
private theorem p7907x0_4 : Sum (page 7907) 0 128 (-12264) := join (a:=0) (n:=64) (m:=64) (z:=22578) (w:=(-34842)) p7907x0_2 p7907x2_4
private theorem p7907x4_5 : Sum (page 7907) 128 32 12613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7907x5_6 : Sum (page 7907) 160 32 4123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7907x4_6 : Sum (page 7907) 128 64 16736 := join (a:=128) (n:=32) (m:=32) (z:=12613) (w:=4123) p7907x4_5 p7907x5_6
private theorem p7907x6_7 : Sum (page 7907) 192 32 (-55356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7907x7_8 : Sum (page 7907) 224 32 61166 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7907x8_9 : Sum (page 7907) 256 8 (-35955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7907x7_9 : Sum (page 7907) 224 40 25211 := join (a:=224) (n:=32) (m:=8) (z:=61166) (w:=(-35955)) p7907x7_8 p7907x8_9
private theorem p7907x6_9 : Sum (page 7907) 192 72 (-30145) := join (a:=192) (n:=32) (m:=40) (z:=(-55356)) (w:=25211) p7907x6_7 p7907x7_9
private theorem p7907x4_9 : Sum (page 7907) 128 136 (-13409) := join (a:=128) (n:=64) (m:=72) (z:=16736) (w:=(-30145)) p7907x4_6 p7907x6_9
private theorem p7907x0_9 : Sum (page 7907) 0 264 (-25673) := join (a:=0) (n:=128) (m:=136) (z:=(-12264)) (w:=(-13409)) p7907x0_4 p7907x4_9
private theorem r7907 : Mixed 7907 7908 := rect_one (certify (K:=467) (blocks:=264) (s:=1390) (t:=(-25673)) (by decide +kernel) s7907x0_3 p7907x0_9 (by decide +kernel))
private theorem g7907 : Mixed 7908 7919 := from_sparse (skip_interval (n:=11) (w:=0x806040280852080d8081604) (by decide +kernel))
private theorem s7919x0_1 : Sum (candidate 7919) 1 192 1847 := checked (by decide +kernel)
private theorem s7919x1_2 : Sum (candidate 7919) 193 192 (-7070) := checked (by decide +kernel)
private theorem s7919x2_3 : Sum (candidate 7919) 385 83 6625 := checked (by decide +kernel)
private theorem s7919x1_3 : Sum (candidate 7919) 193 275 (-445) := join (a:=193) (n:=192) (m:=83) (z:=(-7070)) (w:=6625) s7919x1_2 s7919x2_3
private theorem s7919x0_3 : Sum (candidate 7919) 1 467 1402 := join (a:=1) (n:=192) (m:=275) (z:=1847) (w:=(-445)) s7919x0_1 s7919x1_3
private theorem p7919x0_1 : Sum (page 7919) 0 32 116346 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7919x1_2 : Sum (page 7919) 32 32 (-93742) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7919x0_2 : Sum (page 7919) 0 64 22604 := join (a:=0) (n:=32) (m:=32) (z:=116346) (w:=(-93742)) p7919x0_1 p7919x1_2
private theorem p7919x2_3 : Sum (page 7919) 64 32 (-119705) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7919x3_4 : Sum (page 7919) 96 32 84915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7919x2_4 : Sum (page 7919) 64 64 (-34790) := join (a:=64) (n:=32) (m:=32) (z:=(-119705)) (w:=84915) p7919x2_3 p7919x3_4
private theorem p7919x0_4 : Sum (page 7919) 0 128 (-12186) := join (a:=0) (n:=64) (m:=64) (z:=22604) (w:=(-34790)) p7919x0_2 p7919x2_4
private theorem p7919x4_5 : Sum (page 7919) 128 32 12601 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7919x5_6 : Sum (page 7919) 160 32 4062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7919x4_6 : Sum (page 7919) 128 64 16663 := join (a:=128) (n:=32) (m:=32) (z:=12601) (w:=4062) p7919x4_5 p7919x5_6
private theorem p7919x6_7 : Sum (page 7919) 192 32 (-55224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7919x7_8 : Sum (page 7919) 224 32 60968 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7919x8_9 : Sum (page 7919) 256 8 (-35906) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7919x7_9 : Sum (page 7919) 224 40 25062 := join (a:=224) (n:=32) (m:=8) (z:=60968) (w:=(-35906)) p7919x7_8 p7919x8_9
private theorem p7919x6_9 : Sum (page 7919) 192 72 (-30162) := join (a:=192) (n:=32) (m:=40) (z:=(-55224)) (w:=25062) p7919x6_7 p7919x7_9
private theorem p7919x4_9 : Sum (page 7919) 128 136 (-13499) := join (a:=128) (n:=64) (m:=72) (z:=16663) (w:=(-30162)) p7919x4_6 p7919x6_9
private theorem p7919x0_9 : Sum (page 7919) 0 264 (-25685) := join (a:=0) (n:=128) (m:=136) (z:=(-12186)) (w:=(-13499)) p7919x0_4 p7919x4_9
private theorem r7919 : Mixed 7919 7920 := rect_one (certify (K:=467) (blocks:=264) (s:=1402) (t:=(-25685)) (by decide +kernel) s7919x0_3 p7919x0_9 (by decide +kernel))
private theorem g7919 : Mixed 7920 7921 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s7921x0_1 : Sum (candidate 7921) 1 192 1855 := checked (by decide +kernel)
private theorem s7921x1_2 : Sum (candidate 7921) 193 192 (-7166) := checked (by decide +kernel)
private theorem s7921x2_3 : Sum (candidate 7921) 385 82 6685 := checked (by decide +kernel)
private theorem s7921x1_3 : Sum (candidate 7921) 193 274 (-481) := join (a:=193) (n:=192) (m:=82) (z:=(-7166)) (w:=6685) s7921x1_2 s7921x2_3
private theorem s7921x0_3 : Sum (candidate 7921) 1 466 1374 := join (a:=1) (n:=192) (m:=274) (z:=1855) (w:=(-481)) s7921x0_1 s7921x1_3
private theorem p7921x0_1 : Sum (page 7921) 0 32 116310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7921x1_2 : Sum (page 7921) 32 32 (-93734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7921x0_2 : Sum (page 7921) 0 64 22576 := join (a:=0) (n:=32) (m:=32) (z:=116310) (w:=(-93734)) p7921x0_1 p7921x1_2
private theorem p7921x2_3 : Sum (page 7921) 64 32 (-119654) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7921x3_4 : Sum (page 7921) 96 32 84934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7921x2_4 : Sum (page 7921) 64 64 (-34720) := join (a:=64) (n:=32) (m:=32) (z:=(-119654)) (w:=84934) p7921x2_3 p7921x3_4
private theorem p7921x0_4 : Sum (page 7921) 0 128 (-12144) := join (a:=0) (n:=64) (m:=64) (z:=22576) (w:=(-34720)) p7921x0_2 p7921x2_4
private theorem p7921x4_5 : Sum (page 7921) 128 32 12552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7921x5_6 : Sum (page 7921) 160 32 4054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7921x4_6 : Sum (page 7921) 128 64 16606 := join (a:=128) (n:=32) (m:=32) (z:=12552) (w:=4054) p7921x4_5 p7921x5_6
private theorem p7921x6_7 : Sum (page 7921) 192 32 (-55263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7921x7_8 : Sum (page 7921) 224 32 61038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7921x8_9 : Sum (page 7921) 256 8 (-35842) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7921x7_9 : Sum (page 7921) 224 40 25196 := join (a:=224) (n:=32) (m:=8) (z:=61038) (w:=(-35842)) p7921x7_8 p7921x8_9
private theorem p7921x6_9 : Sum (page 7921) 192 72 (-30067) := join (a:=192) (n:=32) (m:=40) (z:=(-55263)) (w:=25196) p7921x6_7 p7921x7_9
private theorem p7921x4_9 : Sum (page 7921) 128 136 (-13461) := join (a:=128) (n:=64) (m:=72) (z:=16606) (w:=(-30067)) p7921x4_6 p7921x6_9
private theorem p7921x0_9 : Sum (page 7921) 0 264 (-25605) := join (a:=0) (n:=128) (m:=136) (z:=(-12144)) (w:=(-13461)) p7921x0_4 p7921x4_9
private theorem r7921 : Mixed 7921 7922 := rect_one (certify (K:=466) (blocks:=264) (s:=1374) (t:=(-25605)) (by decide +kernel) s7921x0_3 p7921x0_9 (by decide +kernel))
private theorem g7921 : Mixed 7922 7927 := from_sparse (skip_interval (n:=5) (w:=0x20c8100602) (by decide +kernel))
private theorem s7927x0_1 : Sum (candidate 7927) 1 192 2005 := checked (by decide +kernel)
private theorem s7927x1_2 : Sum (candidate 7927) 193 192 (-7271) := checked (by decide +kernel)
private theorem s7927x2_3 : Sum (candidate 7927) 385 82 6769 := checked (by decide +kernel)
private theorem s7927x1_3 : Sum (candidate 7927) 193 274 (-502) := join (a:=193) (n:=192) (m:=82) (z:=(-7271)) (w:=6769) s7927x1_2 s7927x2_3
private theorem s7927x0_3 : Sum (candidate 7927) 1 466 1503 := join (a:=1) (n:=192) (m:=274) (z:=2005) (w:=(-502)) s7927x0_1 s7927x1_3
private theorem p7927x0_1 : Sum (page 7927) 0 32 116221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7927x1_2 : Sum (page 7927) 32 32 (-93753) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7927x0_2 : Sum (page 7927) 0 64 22468 := join (a:=0) (n:=32) (m:=32) (z:=116221) (w:=(-93753)) p7927x0_1 p7927x1_2
private theorem p7927x2_3 : Sum (page 7927) 64 32 (-119591) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7927x3_4 : Sum (page 7927) 96 32 84900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7927x2_4 : Sum (page 7927) 64 64 (-34691) := join (a:=64) (n:=32) (m:=32) (z:=(-119591)) (w:=84900) p7927x2_3 p7927x3_4
private theorem p7927x0_4 : Sum (page 7927) 0 128 (-12223) := join (a:=0) (n:=64) (m:=64) (z:=22468) (w:=(-34691)) p7927x0_2 p7927x2_4
private theorem p7927x4_5 : Sum (page 7927) 128 32 12595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7927x5_6 : Sum (page 7927) 160 32 4066 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7927x4_6 : Sum (page 7927) 128 64 16661 := join (a:=128) (n:=32) (m:=32) (z:=12595) (w:=4066) p7927x4_5 p7927x5_6
private theorem p7927x6_7 : Sum (page 7927) 192 32 (-55262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7927x7_8 : Sum (page 7927) 224 32 60966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7927x8_9 : Sum (page 7927) 256 8 (-35876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7927x7_9 : Sum (page 7927) 224 40 25090 := join (a:=224) (n:=32) (m:=8) (z:=60966) (w:=(-35876)) p7927x7_8 p7927x8_9
private theorem p7927x6_9 : Sum (page 7927) 192 72 (-30172) := join (a:=192) (n:=32) (m:=40) (z:=(-55262)) (w:=25090) p7927x6_7 p7927x7_9
private theorem p7927x4_9 : Sum (page 7927) 128 136 (-13511) := join (a:=128) (n:=64) (m:=72) (z:=16661) (w:=(-30172)) p7927x4_6 p7927x6_9
private theorem p7927x0_9 : Sum (page 7927) 0 264 (-25734) := join (a:=0) (n:=128) (m:=136) (z:=(-12223)) (w:=(-13511)) p7927x0_4 p7927x4_9
private theorem r7927 : Mixed 7927 7928 := rect_one (certify (K:=466) (blocks:=264) (s:=1503) (t:=(-25734)) (by decide +kernel) s7927x0_3 p7927x0_9 (by decide +kernel))
private theorem g7927 : Mixed 7928 7933 := from_sparse (skip_interval (n:=5) (w:=0x4038081208) (by decide +kernel))
private theorem s7933x0_1 : Sum (candidate 7933) 1 192 1831 := checked (by decide +kernel)
private theorem s7933x1_2 : Sum (candidate 7933) 193 192 (-7185) := checked (by decide +kernel)
private theorem s7933x2_3 : Sum (candidate 7933) 385 82 6664 := checked (by decide +kernel)
private theorem s7933x1_3 : Sum (candidate 7933) 193 274 (-521) := join (a:=193) (n:=192) (m:=82) (z:=(-7185)) (w:=6664) s7933x1_2 s7933x2_3
private theorem s7933x0_3 : Sum (candidate 7933) 1 466 1310 := join (a:=1) (n:=192) (m:=274) (z:=1831) (w:=(-521)) s7933x0_1 s7933x1_3
private theorem p7933x0_1 : Sum (page 7933) 0 32 116123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7933x1_2 : Sum (page 7933) 32 32 (-93581) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7933x0_2 : Sum (page 7933) 0 64 22542 := join (a:=0) (n:=32) (m:=32) (z:=116123) (w:=(-93581)) p7933x0_1 p7933x1_2
private theorem p7933x2_3 : Sum (page 7933) 64 32 (-119460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7933x3_4 : Sum (page 7933) 96 32 84793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7933x2_4 : Sum (page 7933) 64 64 (-34667) := join (a:=64) (n:=32) (m:=32) (z:=(-119460)) (w:=84793) p7933x2_3 p7933x3_4
private theorem p7933x0_4 : Sum (page 7933) 0 128 (-12125) := join (a:=0) (n:=64) (m:=64) (z:=22542) (w:=(-34667)) p7933x0_2 p7933x2_4
private theorem p7933x4_5 : Sum (page 7933) 128 32 12601 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7933x5_6 : Sum (page 7933) 160 32 4069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7933x4_6 : Sum (page 7933) 128 64 16670 := join (a:=128) (n:=32) (m:=32) (z:=12601) (w:=4069) p7933x4_5 p7933x5_6
private theorem p7933x6_7 : Sum (page 7933) 192 32 (-55159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7933x7_8 : Sum (page 7933) 224 32 60905 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7933x8_9 : Sum (page 7933) 256 8 (-35832) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7933x7_9 : Sum (page 7933) 224 40 25073 := join (a:=224) (n:=32) (m:=8) (z:=60905) (w:=(-35832)) p7933x7_8 p7933x8_9
private theorem p7933x6_9 : Sum (page 7933) 192 72 (-30086) := join (a:=192) (n:=32) (m:=40) (z:=(-55159)) (w:=25073) p7933x6_7 p7933x7_9
private theorem p7933x4_9 : Sum (page 7933) 128 136 (-13416) := join (a:=128) (n:=64) (m:=72) (z:=16670) (w:=(-30086)) p7933x4_6 p7933x6_9
private theorem p7933x0_9 : Sum (page 7933) 0 264 (-25541) := join (a:=0) (n:=128) (m:=136) (z:=(-12125)) (w:=(-13416)) p7933x0_4 p7933x4_9
private theorem r7933 : Mixed 7933 7934 := rect_one (certify (K:=466) (blocks:=264) (s:=1310) (t:=(-25541)) (by decide +kernel) s7933x0_3 p7933x0_9 (by decide +kernel))
private theorem g7933 : Mixed 7934 7937 := from_sparse (skip_interval (n:=3) (w:=0x7c0602) (by decide +kernel))
private theorem s7937x0_1 : Sum (candidate 7937) 1 192 1862 := checked (by decide +kernel)
private theorem s7937x1_2 : Sum (candidate 7937) 193 192 (-7162) := checked (by decide +kernel)
private theorem s7937x2_3 : Sum (candidate 7937) 385 82 6728 := checked (by decide +kernel)
private theorem s7937x1_3 : Sum (candidate 7937) 193 274 (-434) := join (a:=193) (n:=192) (m:=82) (z:=(-7162)) (w:=6728) s7937x1_2 s7937x2_3
private theorem s7937x0_3 : Sum (candidate 7937) 1 466 1428 := join (a:=1) (n:=192) (m:=274) (z:=1862) (w:=(-434)) s7937x0_1 s7937x1_3
private theorem p7937x0_1 : Sum (page 7937) 0 32 116101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7937x1_2 : Sum (page 7937) 32 32 (-93504) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7937x0_2 : Sum (page 7937) 0 64 22597 := join (a:=0) (n:=32) (m:=32) (z:=116101) (w:=(-93504)) p7937x0_1 p7937x1_2
private theorem p7937x2_3 : Sum (page 7937) 64 32 (-119451) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7937x3_4 : Sum (page 7937) 96 32 84688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7937x2_4 : Sum (page 7937) 64 64 (-34763) := join (a:=64) (n:=32) (m:=32) (z:=(-119451)) (w:=84688) p7937x2_3 p7937x3_4
private theorem p7937x0_4 : Sum (page 7937) 0 128 (-12166) := join (a:=0) (n:=64) (m:=64) (z:=22597) (w:=(-34763)) p7937x0_2 p7937x2_4
private theorem p7937x4_5 : Sum (page 7937) 128 32 12542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7937x5_6 : Sum (page 7937) 160 32 4004 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7937x4_6 : Sum (page 7937) 128 64 16546 := join (a:=128) (n:=32) (m:=32) (z:=12542) (w:=4004) p7937x4_5 p7937x5_6
private theorem p7937x6_7 : Sum (page 7937) 192 32 (-55158) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7937x7_8 : Sum (page 7937) 224 32 60915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7937x8_9 : Sum (page 7937) 256 8 (-35796) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7937x7_9 : Sum (page 7937) 224 40 25119 := join (a:=224) (n:=32) (m:=8) (z:=60915) (w:=(-35796)) p7937x7_8 p7937x8_9
private theorem p7937x6_9 : Sum (page 7937) 192 72 (-30039) := join (a:=192) (n:=32) (m:=40) (z:=(-55158)) (w:=25119) p7937x6_7 p7937x7_9
private theorem p7937x4_9 : Sum (page 7937) 128 136 (-13493) := join (a:=128) (n:=64) (m:=72) (z:=16546) (w:=(-30039)) p7937x4_6 p7937x6_9
private theorem p7937x0_9 : Sum (page 7937) 0 264 (-25659) := join (a:=0) (n:=128) (m:=136) (z:=(-12166)) (w:=(-13493)) p7937x0_4 p7937x4_9
private theorem r7937 : Mixed 7937 7938 := rect_one (certify (K:=466) (blocks:=264) (s:=1428) (t:=(-25659)) (by decide +kernel) s7937x0_3 p7937x0_9 (by decide +kernel))
private theorem g7937 : Mixed 7938 7949 := from_sparse (skip_interval (n:=11) (w:=0x101202028205e02018102202) (by decide +kernel))
private theorem s7949x0_1 : Sum (candidate 7949) 1 192 1925 := checked (by decide +kernel)
private theorem s7949x1_2 : Sum (candidate 7949) 193 192 (-7230) := checked (by decide +kernel)
private theorem s7949x2_3 : Sum (candidate 7949) 385 83 6609 := checked (by decide +kernel)
private theorem s7949x1_3 : Sum (candidate 7949) 193 275 (-621) := join (a:=193) (n:=192) (m:=83) (z:=(-7230)) (w:=6609) s7949x1_2 s7949x2_3
private theorem s7949x0_3 : Sum (candidate 7949) 1 467 1304 := join (a:=1) (n:=192) (m:=275) (z:=1925) (w:=(-621)) s7949x0_1 s7949x1_3
private theorem p7949x0_1 : Sum (page 7949) 0 32 115858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7949x1_2 : Sum (page 7949) 32 32 (-93391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7949x0_2 : Sum (page 7949) 0 64 22467 := join (a:=0) (n:=32) (m:=32) (z:=115858) (w:=(-93391)) p7949x0_1 p7949x1_2
private theorem p7949x2_3 : Sum (page 7949) 64 32 (-119292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7949x3_4 : Sum (page 7949) 96 32 84613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7949x2_4 : Sum (page 7949) 64 64 (-34679) := join (a:=64) (n:=32) (m:=32) (z:=(-119292)) (w:=84613) p7949x2_3 p7949x3_4
private theorem p7949x0_4 : Sum (page 7949) 0 128 (-12212) := join (a:=0) (n:=64) (m:=64) (z:=22467) (w:=(-34679)) p7949x0_2 p7949x2_4
private theorem p7949x4_5 : Sum (page 7949) 128 32 12598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7949x5_6 : Sum (page 7949) 160 32 4078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7949x4_6 : Sum (page 7949) 128 64 16676 := join (a:=128) (n:=32) (m:=32) (z:=12598) (w:=4078) p7949x4_5 p7949x5_6
private theorem p7949x6_7 : Sum (page 7949) 192 32 (-55024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7949x7_8 : Sum (page 7949) 224 32 60733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7949x8_9 : Sum (page 7949) 256 7 (-31090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7949x7_9 : Sum (page 7949) 224 39 29643 := join (a:=224) (n:=32) (m:=7) (z:=60733) (w:=(-31090)) p7949x7_8 p7949x8_9
private theorem p7949x6_9 : Sum (page 7949) 192 71 (-25381) := join (a:=192) (n:=32) (m:=39) (z:=(-55024)) (w:=29643) p7949x6_7 p7949x7_9
private theorem p7949x4_9 : Sum (page 7949) 128 135 (-8705) := join (a:=128) (n:=64) (m:=71) (z:=16676) (w:=(-25381)) p7949x4_6 p7949x6_9
private theorem p7949x0_9 : Sum (page 7949) 0 263 (-20917) := join (a:=0) (n:=128) (m:=135) (z:=(-12212)) (w:=(-8705)) p7949x0_4 p7949x4_9
private theorem r7949 : Mixed 7949 7950 := rect_one (certify (K:=467) (blocks:=263) (s:=1304) (t:=(-20917)) (by decide +kernel) s7949x0_3 p7949x0_9 (by decide +kernel))
private theorem g7949 : Mixed 7950 7951 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s7951x0_1 : Sum (candidate 7951) 1 192 1873 := checked (by decide +kernel)
private theorem s7951x1_2 : Sum (candidate 7951) 193 192 (-7182) := checked (by decide +kernel)
private theorem s7951x2_3 : Sum (candidate 7951) 385 83 6640 := checked (by decide +kernel)
private theorem s7951x1_3 : Sum (candidate 7951) 193 275 (-542) := join (a:=193) (n:=192) (m:=83) (z:=(-7182)) (w:=6640) s7951x1_2 s7951x2_3
private theorem s7951x0_3 : Sum (candidate 7951) 1 467 1331 := join (a:=1) (n:=192) (m:=275) (z:=1873) (w:=(-542)) s7951x0_1 s7951x1_3
private theorem p7951x0_1 : Sum (page 7951) 0 32 115884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7951x1_2 : Sum (page 7951) 32 32 (-93362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7951x0_2 : Sum (page 7951) 0 64 22522 := join (a:=0) (n:=32) (m:=32) (z:=115884) (w:=(-93362)) p7951x0_1 p7951x1_2
private theorem p7951x2_3 : Sum (page 7951) 64 32 (-119289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7951x3_4 : Sum (page 7951) 96 32 84580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7951x2_4 : Sum (page 7951) 64 64 (-34709) := join (a:=64) (n:=32) (m:=32) (z:=(-119289)) (w:=84580) p7951x2_3 p7951x3_4
private theorem p7951x0_4 : Sum (page 7951) 0 128 (-12187) := join (a:=0) (n:=64) (m:=64) (z:=22522) (w:=(-34709)) p7951x0_2 p7951x2_4
private theorem p7951x4_5 : Sum (page 7951) 128 32 12566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7951x5_6 : Sum (page 7951) 160 32 4063 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7951x4_6 : Sum (page 7951) 128 64 16629 := join (a:=128) (n:=32) (m:=32) (z:=12566) (w:=4063) p7951x4_5 p7951x5_6
private theorem p7951x6_7 : Sum (page 7951) 192 32 (-55087) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7951x7_8 : Sum (page 7951) 224 32 60794 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7951x8_9 : Sum (page 7951) 256 7 (-31093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7951x7_9 : Sum (page 7951) 224 39 29701 := join (a:=224) (n:=32) (m:=7) (z:=60794) (w:=(-31093)) p7951x7_8 p7951x8_9
private theorem p7951x6_9 : Sum (page 7951) 192 71 (-25386) := join (a:=192) (n:=32) (m:=39) (z:=(-55087)) (w:=29701) p7951x6_7 p7951x7_9
private theorem p7951x4_9 : Sum (page 7951) 128 135 (-8757) := join (a:=128) (n:=64) (m:=71) (z:=16629) (w:=(-25386)) p7951x4_6 p7951x6_9
private theorem p7951x0_9 : Sum (page 7951) 0 263 (-20944) := join (a:=0) (n:=128) (m:=135) (z:=(-12187)) (w:=(-8757)) p7951x0_4 p7951x4_9
private theorem r7951 : Mixed 7951 7952 := rect_one (certify (K:=467) (blocks:=263) (s:=1331) (t:=(-20944)) (by decide +kernel) s7951x0_3 p7951x0_9 (by decide +kernel))
private theorem g7951 : Mixed 7952 7963 := from_sparse (skip_interval (n:=11) (w:=0x82608018089204028080610) (by decide +kernel))
private theorem s7963x0_1 : Sum (candidate 7963) 1 192 2222 := checked (by decide +kernel)
private theorem s7963x1_2 : Sum (candidate 7963) 193 192 (-7585) := checked (by decide +kernel)
private theorem s7963x2_3 : Sum (candidate 7963) 385 82 6687 := checked (by decide +kernel)
private theorem s7963x1_3 : Sum (candidate 7963) 193 274 (-898) := join (a:=193) (n:=192) (m:=82) (z:=(-7585)) (w:=6687) s7963x1_2 s7963x2_3
private theorem s7963x0_3 : Sum (candidate 7963) 1 466 1324 := join (a:=1) (n:=192) (m:=274) (z:=2222) (w:=(-898)) s7963x0_1 s7963x1_3
private theorem p7963x0_1 : Sum (page 7963) 0 32 115754 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7963x1_2 : Sum (page 7963) 32 32 (-93270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7963x0_2 : Sum (page 7963) 0 64 22484 := join (a:=0) (n:=32) (m:=32) (z:=115754) (w:=(-93270)) p7963x0_1 p7963x1_2
private theorem p7963x2_3 : Sum (page 7963) 64 32 (-119057) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7963x3_4 : Sum (page 7963) 96 32 84420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7963x2_4 : Sum (page 7963) 64 64 (-34637) := join (a:=64) (n:=32) (m:=32) (z:=(-119057)) (w:=84420) p7963x2_3 p7963x3_4
private theorem p7963x0_4 : Sum (page 7963) 0 128 (-12153) := join (a:=0) (n:=64) (m:=64) (z:=22484) (w:=(-34637)) p7963x0_2 p7963x2_4
private theorem p7963x4_5 : Sum (page 7963) 128 32 12514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7963x5_6 : Sum (page 7963) 160 32 4072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7963x4_6 : Sum (page 7963) 128 64 16586 := join (a:=128) (n:=32) (m:=32) (z:=12514) (w:=4072) p7963x4_5 p7963x5_6
private theorem p7963x6_7 : Sum (page 7963) 192 32 (-54960) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7963x7_8 : Sum (page 7963) 224 32 60658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7963x8_9 : Sum (page 7963) 256 7 (-31026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7963x7_9 : Sum (page 7963) 224 39 29632 := join (a:=224) (n:=32) (m:=7) (z:=60658) (w:=(-31026)) p7963x7_8 p7963x8_9
private theorem p7963x6_9 : Sum (page 7963) 192 71 (-25328) := join (a:=192) (n:=32) (m:=39) (z:=(-54960)) (w:=29632) p7963x6_7 p7963x7_9
private theorem p7963x4_9 : Sum (page 7963) 128 135 (-8742) := join (a:=128) (n:=64) (m:=71) (z:=16586) (w:=(-25328)) p7963x4_6 p7963x6_9
private theorem p7963x0_9 : Sum (page 7963) 0 263 (-20895) := join (a:=0) (n:=128) (m:=135) (z:=(-12153)) (w:=(-8742)) p7963x0_4 p7963x4_9
private theorem r7963 : Mixed 7963 7964 := rect_one (certify (K:=466) (blocks:=263) (s:=1324) (t:=(-20895)) (by decide +kernel) s7963x0_3 p7963x0_9 (by decide +kernel))
private theorem g7963 : Mixed 7964 7993 := from_sparse (skip_interval (n:=29) (w:=0x81e8080604188080a10048082e042780806080c8080e04018081a200f8083604) (by decide +kernel))
private theorem s7993x0_1 : Sum (candidate 7993) 1 192 2129 := checked (by decide +kernel)
private theorem s7993x1_2 : Sum (candidate 7993) 193 192 (-7687) := checked (by decide +kernel)
private theorem s7993x2_3 : Sum (candidate 7993) 385 80 6760 := checked (by decide +kernel)
private theorem s7993x1_3 : Sum (candidate 7993) 193 272 (-927) := join (a:=193) (n:=192) (m:=80) (z:=(-7687)) (w:=6760) s7993x1_2 s7993x2_3
private theorem s7993x0_3 : Sum (candidate 7993) 1 464 1202 := join (a:=1) (n:=192) (m:=272) (z:=2129) (w:=(-927)) s7993x0_1 s7993x1_3
private theorem p7993x0_1 : Sum (page 7993) 0 32 115262 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7993x1_2 : Sum (page 7993) 32 32 (-92993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7993x0_2 : Sum (page 7993) 0 64 22269 := join (a:=0) (n:=32) (m:=32) (z:=115262) (w:=(-92993)) p7993x0_1 p7993x1_2
private theorem p7993x2_3 : Sum (page 7993) 64 32 (-118589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7993x3_4 : Sum (page 7993) 96 32 84172 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7993x2_4 : Sum (page 7993) 64 64 (-34417) := join (a:=64) (n:=32) (m:=32) (z:=(-118589)) (w:=84172) p7993x2_3 p7993x3_4
private theorem p7993x0_4 : Sum (page 7993) 0 128 (-12148) := join (a:=0) (n:=64) (m:=64) (z:=22269) (w:=(-34417)) p7993x0_2 p7993x2_4
private theorem p7993x4_5 : Sum (page 7993) 128 32 12587 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7993x5_6 : Sum (page 7993) 160 32 4095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7993x4_6 : Sum (page 7993) 128 64 16682 := join (a:=128) (n:=32) (m:=32) (z:=12587) (w:=4095) p7993x4_5 p7993x5_6
private theorem p7993x6_7 : Sum (page 7993) 192 32 (-54746) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7993x7_8 : Sum (page 7993) 224 32 60470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7993x8_9 : Sum (page 7993) 256 7 (-30947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7993x7_9 : Sum (page 7993) 224 39 29523 := join (a:=224) (n:=32) (m:=7) (z:=60470) (w:=(-30947)) p7993x7_8 p7993x8_9
private theorem p7993x6_9 : Sum (page 7993) 192 71 (-25223) := join (a:=192) (n:=32) (m:=39) (z:=(-54746)) (w:=29523) p7993x6_7 p7993x7_9
private theorem p7993x4_9 : Sum (page 7993) 128 135 (-8541) := join (a:=128) (n:=64) (m:=71) (z:=16682) (w:=(-25223)) p7993x4_6 p7993x6_9
private theorem p7993x0_9 : Sum (page 7993) 0 263 (-20689) := join (a:=0) (n:=128) (m:=135) (z:=(-12148)) (w:=(-8541)) p7993x0_4 p7993x4_9
private theorem r7993 : Mixed 7993 7994 := rect_one (certify (K:=464) (blocks:=263) (s:=1202) (t:=(-20689)) (by decide +kernel) s7993x0_3 p7993x0_9 (by decide +kernel))
private theorem g7993 : Mixed 7994 8009 := from_sparse (skip_interval (n:=15) (w:=0x200602028106a02049002602058100602) (by decide +kernel))
private theorem h0_1 : Mixed 7573 7574 := r7573
private theorem h1_2 : Mixed 7574 7577 := g7573
private theorem h2_3 : Mixed 7577 7578 := r7577
private theorem h1_3 : Mixed 7574 7578 := mixed_join (b:=7577) h1_2 h2_3
private theorem h0_3 : Mixed 7573 7578 := mixed_join (b:=7574) h0_1 h1_3
private theorem h3_4 : Mixed 7578 7583 := g7577
private theorem h4_5 : Mixed 7583 7584 := r7583
private theorem h5_6 : Mixed 7584 7589 := g7583
private theorem h4_6 : Mixed 7583 7589 := mixed_join (b:=7584) h4_5 h5_6
private theorem h3_6 : Mixed 7578 7589 := mixed_join (b:=7583) h3_4 h4_6
private theorem h0_6 : Mixed 7573 7589 := mixed_join (b:=7578) h0_3 h3_6
private theorem h6_7 : Mixed 7589 7590 := r7589
private theorem h7_8 : Mixed 7590 7591 := g7589
private theorem h8_9 : Mixed 7591 7592 := r7591
private theorem h7_9 : Mixed 7590 7592 := mixed_join (b:=7591) h7_8 h8_9
private theorem h6_9 : Mixed 7589 7592 := mixed_join (b:=7590) h6_7 h7_9
private theorem h9_10 : Mixed 7592 7603 := g7591
private theorem h10_11 : Mixed 7603 7604 := r7603
private theorem h11_12 : Mixed 7604 7607 := g7603
private theorem h10_12 : Mixed 7603 7607 := mixed_join (b:=7604) h10_11 h11_12
private theorem h9_12 : Mixed 7592 7607 := mixed_join (b:=7603) h9_10 h10_12
private theorem h6_12 : Mixed 7589 7607 := mixed_join (b:=7592) h6_9 h9_12
private theorem h0_12 : Mixed 7573 7607 := mixed_join (b:=7589) h0_6 h6_12
private theorem h12_13 : Mixed 7607 7608 := r7607
private theorem h13_14 : Mixed 7608 7621 := g7607
private theorem h14_15 : Mixed 7621 7622 := r7621
private theorem h13_15 : Mixed 7608 7622 := mixed_join (b:=7621) h13_14 h14_15
private theorem h12_15 : Mixed 7607 7622 := mixed_join (b:=7608) h12_13 h13_15
private theorem h15_16 : Mixed 7622 7639 := g7621
private theorem h16_17 : Mixed 7639 7640 := r7639
private theorem h17_18 : Mixed 7640 7643 := g7639
private theorem h16_18 : Mixed 7639 7643 := mixed_join (b:=7640) h16_17 h17_18
private theorem h15_18 : Mixed 7622 7643 := mixed_join (b:=7639) h15_16 h16_18
private theorem h12_18 : Mixed 7607 7643 := mixed_join (b:=7622) h12_15 h15_18
private theorem h18_19 : Mixed 7643 7644 := r7643
private theorem h19_20 : Mixed 7644 7649 := g7643
private theorem h20_21 : Mixed 7649 7650 := r7649
private theorem h19_21 : Mixed 7644 7650 := mixed_join (b:=7649) h19_20 h20_21
private theorem h18_21 : Mixed 7643 7650 := mixed_join (b:=7644) h18_19 h19_21
private theorem h21_22 : Mixed 7650 7669 := g7649
private theorem h22_23 : Mixed 7669 7670 := r7669
private theorem h23_24 : Mixed 7670 7673 := g7669
private theorem h22_24 : Mixed 7669 7673 := mixed_join (b:=7670) h22_23 h23_24
private theorem h21_24 : Mixed 7650 7673 := mixed_join (b:=7669) h21_22 h22_24
private theorem h18_24 : Mixed 7643 7673 := mixed_join (b:=7650) h18_21 h21_24
private theorem h12_24 : Mixed 7607 7673 := mixed_join (b:=7643) h12_18 h18_24
private theorem h0_24 : Mixed 7573 7673 := mixed_join (b:=7607) h0_12 h12_24
private theorem h24_25 : Mixed 7673 7674 := r7673
private theorem h25_26 : Mixed 7674 7681 := g7673
private theorem h26_27 : Mixed 7681 7682 := r7681
private theorem h25_27 : Mixed 7674 7682 := mixed_join (b:=7681) h25_26 h26_27
private theorem h24_27 : Mixed 7673 7682 := mixed_join (b:=7674) h24_25 h25_27
private theorem h27_28 : Mixed 7682 7687 := g7681
private theorem h28_29 : Mixed 7687 7688 := r7687
private theorem h29_30 : Mixed 7688 7691 := g7687
private theorem h28_30 : Mixed 7687 7691 := mixed_join (b:=7688) h28_29 h29_30
private theorem h27_30 : Mixed 7682 7691 := mixed_join (b:=7687) h27_28 h28_30
private theorem h24_30 : Mixed 7673 7691 := mixed_join (b:=7682) h24_27 h27_30
private theorem h30_31 : Mixed 7691 7692 := r7691
private theorem h31_32 : Mixed 7692 7699 := g7691
private theorem h32_33 : Mixed 7699 7700 := r7699
private theorem h31_33 : Mixed 7692 7700 := mixed_join (b:=7699) h31_32 h32_33
private theorem h30_33 : Mixed 7691 7700 := mixed_join (b:=7692) h30_31 h31_33
private theorem h33_34 : Mixed 7700 7703 := g7699
private theorem h34_35 : Mixed 7703 7704 := r7703
private theorem h35_36 : Mixed 7704 7717 := g7703
private theorem h34_36 : Mixed 7703 7717 := mixed_join (b:=7704) h34_35 h35_36
private theorem h33_36 : Mixed 7700 7717 := mixed_join (b:=7703) h33_34 h34_36
private theorem h30_36 : Mixed 7691 7717 := mixed_join (b:=7700) h30_33 h33_36
private theorem h24_36 : Mixed 7673 7717 := mixed_join (b:=7691) h24_30 h30_36
private theorem h36_37 : Mixed 7717 7718 := r7717
private theorem h37_38 : Mixed 7718 7723 := g7717
private theorem h38_39 : Mixed 7723 7724 := r7723
private theorem h37_39 : Mixed 7718 7724 := mixed_join (b:=7723) h37_38 h38_39
private theorem h36_39 : Mixed 7717 7724 := mixed_join (b:=7718) h36_37 h37_39
private theorem h39_40 : Mixed 7724 7727 := g7723
private theorem h40_41 : Mixed 7727 7728 := r7727
private theorem h41_42 : Mixed 7728 7741 := g7727
private theorem h40_42 : Mixed 7727 7741 := mixed_join (b:=7728) h40_41 h41_42
private theorem h39_42 : Mixed 7724 7741 := mixed_join (b:=7727) h39_40 h40_42
private theorem h36_42 : Mixed 7717 7741 := mixed_join (b:=7724) h36_39 h39_42
private theorem h42_43 : Mixed 7741 7742 := r7741
private theorem h43_44 : Mixed 7742 7753 := g7741
private theorem h44_45 : Mixed 7753 7754 := r7753
private theorem h43_45 : Mixed 7742 7754 := mixed_join (b:=7753) h43_44 h44_45
private theorem h42_45 : Mixed 7741 7754 := mixed_join (b:=7742) h42_43 h43_45
private theorem h45_46 : Mixed 7754 7757 := g7753
private theorem h46_47 : Mixed 7757 7758 := r7757
private theorem h47_48 : Mixed 7758 7759 := g7757
private theorem h46_48 : Mixed 7757 7759 := mixed_join (b:=7758) h46_47 h47_48
private theorem h45_48 : Mixed 7754 7759 := mixed_join (b:=7757) h45_46 h46_48
private theorem h42_48 : Mixed 7741 7759 := mixed_join (b:=7754) h42_45 h45_48
private theorem h36_48 : Mixed 7717 7759 := mixed_join (b:=7741) h36_42 h42_48
private theorem h24_48 : Mixed 7673 7759 := mixed_join (b:=7717) h24_36 h36_48
private theorem h0_48 : Mixed 7573 7759 := mixed_join (b:=7673) h0_24 h24_48
private theorem h48_49 : Mixed 7759 7760 := r7759
private theorem h49_50 : Mixed 7760 7789 := g7759
private theorem h50_51 : Mixed 7789 7790 := r7789
private theorem h49_51 : Mixed 7760 7790 := mixed_join (b:=7789) h49_50 h50_51
private theorem h48_51 : Mixed 7759 7790 := mixed_join (b:=7760) h48_49 h49_51
private theorem h51_52 : Mixed 7790 7793 := g7789
private theorem h52_53 : Mixed 7793 7794 := r7793
private theorem h53_54 : Mixed 7794 7817 := g7793
private theorem h52_54 : Mixed 7793 7817 := mixed_join (b:=7794) h52_53 h53_54
private theorem h51_54 : Mixed 7790 7817 := mixed_join (b:=7793) h51_52 h52_54
private theorem h48_54 : Mixed 7759 7817 := mixed_join (b:=7790) h48_51 h51_54
private theorem h54_55 : Mixed 7817 7818 := r7817
private theorem h55_56 : Mixed 7818 7823 := g7817
private theorem h56_57 : Mixed 7823 7824 := r7823
private theorem h55_57 : Mixed 7818 7824 := mixed_join (b:=7823) h55_56 h56_57
private theorem h54_57 : Mixed 7817 7824 := mixed_join (b:=7818) h54_55 h55_57
private theorem h57_58 : Mixed 7824 7829 := g7823
private theorem h58_59 : Mixed 7829 7830 := r7829
private theorem h59_60 : Mixed 7830 7841 := g7829
private theorem h58_60 : Mixed 7829 7841 := mixed_join (b:=7830) h58_59 h59_60
private theorem h57_60 : Mixed 7824 7841 := mixed_join (b:=7829) h57_58 h58_60
private theorem h54_60 : Mixed 7817 7841 := mixed_join (b:=7824) h54_57 h57_60
private theorem h48_60 : Mixed 7759 7841 := mixed_join (b:=7817) h48_54 h54_60
private theorem h60_61 : Mixed 7841 7842 := r7841
private theorem h61_62 : Mixed 7842 7853 := g7841
private theorem h62_63 : Mixed 7853 7854 := r7853
private theorem h61_63 : Mixed 7842 7854 := mixed_join (b:=7853) h61_62 h62_63
private theorem h60_63 : Mixed 7841 7854 := mixed_join (b:=7842) h60_61 h61_63
private theorem h63_64 : Mixed 7854 7867 := g7853
private theorem h64_65 : Mixed 7867 7868 := r7867
private theorem h65_66 : Mixed 7868 7873 := g7867
private theorem h64_66 : Mixed 7867 7873 := mixed_join (b:=7868) h64_65 h65_66
private theorem h63_66 : Mixed 7854 7873 := mixed_join (b:=7867) h63_64 h64_66
private theorem h60_66 : Mixed 7841 7873 := mixed_join (b:=7854) h60_63 h63_66
private theorem h66_67 : Mixed 7873 7874 := r7873
private theorem h67_68 : Mixed 7874 7877 := g7873
private theorem h68_69 : Mixed 7877 7878 := r7877
private theorem h67_69 : Mixed 7874 7878 := mixed_join (b:=7877) h67_68 h68_69
private theorem h66_69 : Mixed 7873 7878 := mixed_join (b:=7874) h66_67 h67_69
private theorem h69_70 : Mixed 7878 7879 := g7877
private theorem h70_71 : Mixed 7879 7880 := r7879
private theorem h71_72 : Mixed 7880 7883 := g7879
private theorem h70_72 : Mixed 7879 7883 := mixed_join (b:=7880) h70_71 h71_72
private theorem h69_72 : Mixed 7878 7883 := mixed_join (b:=7879) h69_70 h70_72
private theorem h66_72 : Mixed 7873 7883 := mixed_join (b:=7878) h66_69 h69_72
private theorem h60_72 : Mixed 7841 7883 := mixed_join (b:=7873) h60_66 h66_72
private theorem h48_72 : Mixed 7759 7883 := mixed_join (b:=7841) h48_60 h60_72
private theorem h72_73 : Mixed 7883 7884 := r7883
private theorem h73_74 : Mixed 7884 7901 := g7883
private theorem h74_75 : Mixed 7901 7902 := r7901
private theorem h73_75 : Mixed 7884 7902 := mixed_join (b:=7901) h73_74 h74_75
private theorem h72_75 : Mixed 7883 7902 := mixed_join (b:=7884) h72_73 h73_75
private theorem h75_76 : Mixed 7902 7907 := g7901
private theorem h76_77 : Mixed 7907 7908 := r7907
private theorem h77_78 : Mixed 7908 7919 := g7907
private theorem h76_78 : Mixed 7907 7919 := mixed_join (b:=7908) h76_77 h77_78
private theorem h75_78 : Mixed 7902 7919 := mixed_join (b:=7907) h75_76 h76_78
private theorem h72_78 : Mixed 7883 7919 := mixed_join (b:=7902) h72_75 h75_78
private theorem h78_79 : Mixed 7919 7920 := r7919
private theorem h79_80 : Mixed 7920 7921 := g7919
private theorem h80_81 : Mixed 7921 7922 := r7921
private theorem h79_81 : Mixed 7920 7922 := mixed_join (b:=7921) h79_80 h80_81
private theorem h78_81 : Mixed 7919 7922 := mixed_join (b:=7920) h78_79 h79_81
private theorem h81_82 : Mixed 7922 7927 := g7921
private theorem h82_83 : Mixed 7927 7928 := r7927
private theorem h83_84 : Mixed 7928 7933 := g7927
private theorem h82_84 : Mixed 7927 7933 := mixed_join (b:=7928) h82_83 h83_84
private theorem h81_84 : Mixed 7922 7933 := mixed_join (b:=7927) h81_82 h82_84
private theorem h78_84 : Mixed 7919 7933 := mixed_join (b:=7922) h78_81 h81_84
private theorem h72_84 : Mixed 7883 7933 := mixed_join (b:=7919) h72_78 h78_84
private theorem h84_85 : Mixed 7933 7934 := r7933
private theorem h85_86 : Mixed 7934 7937 := g7933
private theorem h86_87 : Mixed 7937 7938 := r7937
private theorem h85_87 : Mixed 7934 7938 := mixed_join (b:=7937) h85_86 h86_87
private theorem h84_87 : Mixed 7933 7938 := mixed_join (b:=7934) h84_85 h85_87
private theorem h87_88 : Mixed 7938 7949 := g7937
private theorem h88_89 : Mixed 7949 7950 := r7949
private theorem h89_90 : Mixed 7950 7951 := g7949
private theorem h88_90 : Mixed 7949 7951 := mixed_join (b:=7950) h88_89 h89_90
private theorem h87_90 : Mixed 7938 7951 := mixed_join (b:=7949) h87_88 h88_90
private theorem h84_90 : Mixed 7933 7951 := mixed_join (b:=7938) h84_87 h87_90
private theorem h90_91 : Mixed 7951 7952 := r7951
private theorem h91_92 : Mixed 7952 7963 := g7951
private theorem h92_93 : Mixed 7963 7964 := r7963
private theorem h91_93 : Mixed 7952 7964 := mixed_join (b:=7963) h91_92 h92_93
private theorem h90_93 : Mixed 7951 7964 := mixed_join (b:=7952) h90_91 h91_93
private theorem h93_94 : Mixed 7964 7993 := g7963
private theorem h94_95 : Mixed 7993 7994 := r7993
private theorem h95_96 : Mixed 7994 8009 := g7993
private theorem h94_96 : Mixed 7993 8009 := mixed_join (b:=7994) h94_95 h95_96
private theorem h93_96 : Mixed 7964 8009 := mixed_join (b:=7993) h93_94 h94_96
private theorem h90_96 : Mixed 7951 8009 := mixed_join (b:=7964) h90_93 h93_96
private theorem h84_96 : Mixed 7933 8009 := mixed_join (b:=7951) h84_90 h90_96
private theorem h72_96 : Mixed 7883 8009 := mixed_join (b:=7933) h72_84 h84_96
private theorem h48_96 : Mixed 7759 8009 := mixed_join (b:=7883) h48_72 h72_96
private theorem h0_96 : Mixed 7573 8009 := mixed_join (b:=7759) h0_48 h48_96
public theorem rows : Mixed 7573 8009 := h0_96
end ButheNumeric.Rect.RectGroup021
