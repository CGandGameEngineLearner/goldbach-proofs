module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup104
private theorem s47629x0_1 : Sum (candidate 47629) 1 189 455 := checked (by decide +kernel)
private theorem p47629x0_1 : Sum (page 47629) 0 32 19343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47629x1_2 : Sum (page 47629) 32 32 (-15580) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47629x0_2 : Sum (page 47629) 0 64 3763 := join (a:=0) (n:=32) (m:=32) (z:=19343) (w:=(-15580)) p47629x0_1 p47629x1_2
private theorem p47629x2_3 : Sum (page 47629) 64 32 (-19887) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47629x3_4 : Sum (page 47629) 96 12 16426 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47629x2_4 : Sum (page 47629) 64 44 (-3461) := join (a:=64) (n:=32) (m:=12) (z:=(-19887)) (w:=16426) p47629x2_3 p47629x3_4
private theorem p47629x0_4 : Sum (page 47629) 0 108 302 := join (a:=0) (n:=64) (m:=44) (z:=3763) (w:=(-3461)) p47629x0_2 p47629x2_4
private theorem r47629 : Mixed 47629 47630 := rect_one (certify (K:=189) (blocks:=108) (s:=455) (t:=302) (by decide +kernel) s47629x0_1 p47629x0_4 (by decide +kernel))
private theorem g47629 : Mixed 47630 47639 := from_sparse (skip_interval (n:=9) (w:=0x2048100a02098400602) (by decide +kernel))
private theorem s47639x0_1 : Sum (candidate 47639) 1 189 519 := checked (by decide +kernel)
private theorem p47639x0_1 : Sum (page 47639) 0 32 19284 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47639x1_2 : Sum (page 47639) 32 32 (-15543) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47639x0_2 : Sum (page 47639) 0 64 3741 := join (a:=0) (n:=32) (m:=32) (z:=19284) (w:=(-15543)) p47639x0_1 p47639x1_2
private theorem p47639x2_3 : Sum (page 47639) 64 32 (-19916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47639x3_4 : Sum (page 47639) 96 12 16413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47639x2_4 : Sum (page 47639) 64 44 (-3503) := join (a:=64) (n:=32) (m:=12) (z:=(-19916)) (w:=16413) p47639x2_3 p47639x3_4
private theorem p47639x0_4 : Sum (page 47639) 0 108 238 := join (a:=0) (n:=64) (m:=44) (z:=3741) (w:=(-3503)) p47639x0_2 p47639x2_4
private theorem r47639 : Mixed 47639 47640 := rect_one (certify (K:=189) (blocks:=108) (s:=519) (t:=238) (by decide +kernel) s47639x0_1 p47639x0_4 (by decide +kernel))
private theorem g47639 : Mixed 47640 47653 := from_sparse (skip_interval (n:=13) (w:=0x40880806200e8080a04018081608) (by decide +kernel))
private theorem s47653x0_1 : Sum (candidate 47653) 1 189 465 := checked (by decide +kernel)
private theorem p47653x0_1 : Sum (page 47653) 0 32 19337 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47653x1_2 : Sum (page 47653) 32 32 (-15602) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47653x0_2 : Sum (page 47653) 0 64 3735 := join (a:=0) (n:=32) (m:=32) (z:=19337) (w:=(-15602)) p47653x0_1 p47653x1_2
private theorem p47653x2_3 : Sum (page 47653) 64 32 (-19853) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47653x3_4 : Sum (page 47653) 96 12 16410 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47653x2_4 : Sum (page 47653) 64 44 (-3443) := join (a:=64) (n:=32) (m:=12) (z:=(-19853)) (w:=16410) p47653x2_3 p47653x3_4
private theorem p47653x0_4 : Sum (page 47653) 0 108 292 := join (a:=0) (n:=64) (m:=44) (z:=3735) (w:=(-3443)) p47653x0_2 p47653x2_4
private theorem r47653 : Mixed 47653 47654 := rect_one (certify (K:=189) (blocks:=108) (s:=465) (t:=292) (by decide +kernel) s47653x0_1 p47653x0_4 (by decide +kernel))
private theorem g47653 : Mixed 47654 47657 := from_sparse (skip_interval (n:=3) (w:=0x203602) (by decide +kernel))
private theorem s47657x0_1 : Sum (candidate 47657) 1 189 409 := checked (by decide +kernel)
private theorem p47657x0_1 : Sum (page 47657) 0 32 19339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47657x1_2 : Sum (page 47657) 32 32 (-15571) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47657x0_2 : Sum (page 47657) 0 64 3768 := join (a:=0) (n:=32) (m:=32) (z:=19339) (w:=(-15571)) p47657x0_1 p47657x1_2
private theorem p47657x2_3 : Sum (page 47657) 64 32 (-19811) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47657x3_4 : Sum (page 47657) 96 12 16391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47657x2_4 : Sum (page 47657) 64 44 (-3420) := join (a:=64) (n:=32) (m:=12) (z:=(-19811)) (w:=16391) p47657x2_3 p47657x3_4
private theorem p47657x0_4 : Sum (page 47657) 0 108 348 := join (a:=0) (n:=64) (m:=44) (z:=3768) (w:=(-3420)) p47657x0_2 p47657x2_4
private theorem r47657 : Mixed 47657 47658 := rect_one (certify (K:=189) (blocks:=108) (s:=409) (t:=348) (by decide +kernel) s47657x0_1 p47657x0_4 (by decide +kernel))
private theorem g47657 : Mixed 47658 47659 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s47659x0_1 : Sum (candidate 47659) 1 189 412 := checked (by decide +kernel)
private theorem p47659x0_1 : Sum (page 47659) 0 32 19345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47659x1_2 : Sum (page 47659) 32 32 (-15585) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47659x0_2 : Sum (page 47659) 0 64 3760 := join (a:=0) (n:=32) (m:=32) (z:=19345) (w:=(-15585)) p47659x0_1 p47659x1_2
private theorem p47659x2_3 : Sum (page 47659) 64 32 (-19806) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47659x3_4 : Sum (page 47659) 96 12 16391 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47659x2_4 : Sum (page 47659) 64 44 (-3415) := join (a:=64) (n:=32) (m:=12) (z:=(-19806)) (w:=16391) p47659x2_3 p47659x3_4
private theorem p47659x0_4 : Sum (page 47659) 0 108 345 := join (a:=0) (n:=64) (m:=44) (z:=3760) (w:=(-3415)) p47659x0_2 p47659x2_4
private theorem r47659 : Mixed 47659 47660 := rect_one (certify (K:=189) (blocks:=108) (s:=412) (t:=345) (by decide +kernel) s47659x0_1 p47659x0_4 (by decide +kernel))
private theorem g47659 : Mixed 47660 47681 := from_sparse (skip_interval (n:=21) (w:=0x400180916040c8081208068089204018080a10038080604) (by decide +kernel))
private theorem s47681x0_1 : Sum (candidate 47681) 1 189 547 := checked (by decide +kernel)
private theorem p47681x0_1 : Sum (page 47681) 0 32 19251 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47681x1_2 : Sum (page 47681) 32 32 (-15600) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47681x0_2 : Sum (page 47681) 0 64 3651 := join (a:=0) (n:=32) (m:=32) (z:=19251) (w:=(-15600)) p47681x0_1 p47681x1_2
private theorem p47681x2_3 : Sum (page 47681) 64 32 (-19823) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47681x3_4 : Sum (page 47681) 96 12 16382 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47681x2_4 : Sum (page 47681) 64 44 (-3441) := join (a:=64) (n:=32) (m:=12) (z:=(-19823)) (w:=16382) p47681x2_3 p47681x3_4
private theorem p47681x0_4 : Sum (page 47681) 0 108 210 := join (a:=0) (n:=64) (m:=44) (z:=3651) (w:=(-3441)) p47681x0_2 p47681x2_4
private theorem r47681 : Mixed 47681 47682 := rect_one (certify (K:=189) (blocks:=108) (s:=547) (t:=210) (by decide +kernel) s47681x0_1 p47681x0_4 (by decide +kernel))
private theorem g47681 : Mixed 47682 47699 := from_sparse (skip_interval (n:=17) (w:=0x2018400a02128101202338205602018105202) (by decide +kernel))
private theorem s47699x0_1 : Sum (candidate 47699) 1 189 477 := checked (by decide +kernel)
private theorem p47699x0_1 : Sum (page 47699) 0 32 19312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47699x1_2 : Sum (page 47699) 32 32 (-15590) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47699x0_2 : Sum (page 47699) 0 64 3722 := join (a:=0) (n:=32) (m:=32) (z:=19312) (w:=(-15590)) p47699x0_1 p47699x1_2
private theorem p47699x2_3 : Sum (page 47699) 64 32 (-19813) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47699x3_4 : Sum (page 47699) 96 12 16371 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47699x2_4 : Sum (page 47699) 64 44 (-3442) := join (a:=64) (n:=32) (m:=12) (z:=(-19813)) (w:=16371) p47699x2_3 p47699x3_4
private theorem p47699x0_4 : Sum (page 47699) 0 108 280 := join (a:=0) (n:=64) (m:=44) (z:=3722) (w:=(-3442)) p47699x0_2 p47699x2_4
private theorem r47699 : Mixed 47699 47700 := rect_one (certify (K:=189) (blocks:=108) (s:=477) (t:=280) (by decide +kernel) s47699x0_1 p47699x0_4 (by decide +kernel))
private theorem g47699 : Mixed 47700 47701 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s47701x0_1 : Sum (candidate 47701) 1 189 457 := checked (by decide +kernel)
private theorem p47701x0_1 : Sum (page 47701) 0 32 19328 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47701x1_2 : Sum (page 47701) 32 32 (-15583) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47701x0_2 : Sum (page 47701) 0 64 3745 := join (a:=0) (n:=32) (m:=32) (z:=19328) (w:=(-15583)) p47701x0_1 p47701x1_2
private theorem p47701x2_3 : Sum (page 47701) 64 32 (-19815) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47701x3_4 : Sum (page 47701) 96 12 16370 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47701x2_4 : Sum (page 47701) 64 44 (-3445) := join (a:=64) (n:=32) (m:=12) (z:=(-19815)) (w:=16370) p47701x2_3 p47701x3_4
private theorem p47701x0_4 : Sum (page 47701) 0 108 300 := join (a:=0) (n:=64) (m:=44) (z:=3745) (w:=(-3445)) p47701x0_2 p47701x2_4
private theorem r47701 : Mixed 47701 47702 := rect_one (certify (K:=189) (blocks:=108) (s:=457) (t:=300) (by decide +kernel) s47701x0_1 p47701x0_4 (by decide +kernel))
private theorem g47701 : Mixed 47702 47711 := from_sparse (skip_interval (n:=9) (w:=0x2288101602028200602) (by decide +kernel))
private theorem s47711x0_1 : Sum (candidate 47711) 1 189 376 := checked (by decide +kernel)
private theorem p47711x0_1 : Sum (page 47711) 0 32 19341 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47711x1_2 : Sum (page 47711) 32 32 (-15533) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47711x0_2 : Sum (page 47711) 0 64 3808 := join (a:=0) (n:=32) (m:=32) (z:=19341) (w:=(-15533)) p47711x0_1 p47711x1_2
private theorem p47711x2_3 : Sum (page 47711) 64 32 (-19783) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47711x3_4 : Sum (page 47711) 96 12 16356 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47711x2_4 : Sum (page 47711) 64 44 (-3427) := join (a:=64) (n:=32) (m:=12) (z:=(-19783)) (w:=16356) p47711x2_3 p47711x3_4
private theorem p47711x0_4 : Sum (page 47711) 0 108 381 := join (a:=0) (n:=64) (m:=44) (z:=3808) (w:=(-3427)) p47711x0_2 p47711x2_4
private theorem r47711 : Mixed 47711 47712 := rect_one (certify (K:=189) (blocks:=108) (s:=376) (t:=381) (by decide +kernel) s47711x0_1 p47711x0_4 (by decide +kernel))
private theorem g47711 : Mixed 47712 47713 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s47713x0_1 : Sum (candidate 47713) 1 189 399 := checked (by decide +kernel)
private theorem p47713x0_1 : Sum (page 47713) 0 32 19318 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47713x1_2 : Sum (page 47713) 32 32 (-15537) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47713x0_2 : Sum (page 47713) 0 64 3781 := join (a:=0) (n:=32) (m:=32) (z:=19318) (w:=(-15537)) p47713x0_1 p47713x1_2
private theorem p47713x2_3 : Sum (page 47713) 64 32 (-19785) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47713x3_4 : Sum (page 47713) 96 12 16362 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47713x2_4 : Sum (page 47713) 64 44 (-3423) := join (a:=64) (n:=32) (m:=12) (z:=(-19785)) (w:=16362) p47713x2_3 p47713x3_4
private theorem p47713x0_4 : Sum (page 47713) 0 108 358 := join (a:=0) (n:=64) (m:=44) (z:=3781) (w:=(-3423)) p47713x0_2 p47713x2_4
private theorem r47713 : Mixed 47713 47714 := rect_one (certify (K:=189) (blocks:=108) (s:=399) (t:=358) (by decide +kernel) s47713x0_1 p47713x0_4 (by decide +kernel))
private theorem g47713 : Mixed 47714 47717 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s47717x0_1 : Sum (candidate 47717) 1 189 395 := checked (by decide +kernel)
private theorem p47717x0_1 : Sum (page 47717) 0 32 19286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47717x1_2 : Sum (page 47717) 32 32 (-15502) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47717x0_2 : Sum (page 47717) 0 64 3784 := join (a:=0) (n:=32) (m:=32) (z:=19286) (w:=(-15502)) p47717x0_1 p47717x1_2
private theorem p47717x2_3 : Sum (page 47717) 64 32 (-19785) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47717x3_4 : Sum (page 47717) 96 12 16363 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47717x2_4 : Sum (page 47717) 64 44 (-3422) := join (a:=64) (n:=32) (m:=12) (z:=(-19785)) (w:=16363) p47717x2_3 p47717x3_4
private theorem p47717x0_4 : Sum (page 47717) 0 108 362 := join (a:=0) (n:=64) (m:=44) (z:=3784) (w:=(-3422)) p47717x0_2 p47717x2_4
private theorem r47717 : Mixed 47717 47718 := rect_one (certify (K:=189) (blocks:=108) (s:=395) (t:=362) (by decide +kernel) s47717x0_1 p47717x0_4 (by decide +kernel))
private theorem g47717 : Mixed 47718 47737 := from_sparse (skip_interval (n:=19) (w:=0x200a020181076020584012020c8101a02018200e02) (by decide +kernel))
private theorem s47737x0_1 : Sum (candidate 47737) 1 189 528 := checked (by decide +kernel)
private theorem p47737x0_1 : Sum (page 47737) 0 32 19242 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47737x1_2 : Sum (page 47737) 32 32 (-15500) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47737x0_2 : Sum (page 47737) 0 64 3742 := join (a:=0) (n:=32) (m:=32) (z:=19242) (w:=(-15500)) p47737x0_1 p47737x1_2
private theorem p47737x2_3 : Sum (page 47737) 64 32 (-19819) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47737x3_4 : Sum (page 47737) 96 12 16306 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47737x2_4 : Sum (page 47737) 64 44 (-3513) := join (a:=64) (n:=32) (m:=12) (z:=(-19819)) (w:=16306) p47737x2_3 p47737x3_4
private theorem p47737x0_4 : Sum (page 47737) 0 108 229 := join (a:=0) (n:=64) (m:=44) (z:=3742) (w:=(-3513)) p47737x0_2 p47737x2_4
private theorem r47737 : Mixed 47737 47738 := rect_one (certify (K:=189) (blocks:=108) (s:=528) (t:=229) (by decide +kernel) s47737x0_1 p47737x0_4 (by decide +kernel))
private theorem g47737 : Mixed 47738 47741 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s47741x0_1 : Sum (candidate 47741) 1 189 550 := checked (by decide +kernel)
private theorem p47741x0_1 : Sum (page 47741) 0 32 19237 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47741x1_2 : Sum (page 47741) 32 32 (-15498) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47741x0_2 : Sum (page 47741) 0 64 3739 := join (a:=0) (n:=32) (m:=32) (z:=19237) (w:=(-15498)) p47741x0_1 p47741x1_2
private theorem p47741x2_3 : Sum (page 47741) 64 32 (-19839) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47741x3_4 : Sum (page 47741) 96 12 16307 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47741x2_4 : Sum (page 47741) 64 44 (-3532) := join (a:=64) (n:=32) (m:=12) (z:=(-19839)) (w:=16307) p47741x2_3 p47741x3_4
private theorem p47741x0_4 : Sum (page 47741) 0 108 207 := join (a:=0) (n:=64) (m:=44) (z:=3739) (w:=(-3532)) p47741x0_2 p47741x2_4
private theorem r47741 : Mixed 47741 47742 := rect_one (certify (K:=189) (blocks:=108) (s:=550) (t:=207) (by decide +kernel) s47741x0_1 p47741x0_4 (by decide +kernel))
private theorem g47741 : Mixed 47742 47743 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s47743x0_1 : Sum (candidate 47743) 1 189 547 := checked (by decide +kernel)
private theorem p47743x0_1 : Sum (page 47743) 0 32 19249 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47743x1_2 : Sum (page 47743) 32 32 (-15490) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47743x0_2 : Sum (page 47743) 0 64 3759 := join (a:=0) (n:=32) (m:=32) (z:=19249) (w:=(-15490)) p47743x0_1 p47743x1_2
private theorem p47743x2_3 : Sum (page 47743) 64 32 (-19840) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47743x3_4 : Sum (page 47743) 96 12 16291 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47743x2_4 : Sum (page 47743) 64 44 (-3549) := join (a:=64) (n:=32) (m:=12) (z:=(-19840)) (w:=16291) p47743x2_3 p47743x3_4
private theorem p47743x0_4 : Sum (page 47743) 0 108 210 := join (a:=0) (n:=64) (m:=44) (z:=3759) (w:=(-3549)) p47743x0_2 p47743x2_4
private theorem r47743 : Mixed 47743 47744 := rect_one (certify (K:=189) (blocks:=108) (s:=547) (t:=210) (by decide +kernel) s47743x0_1 p47743x0_4 (by decide +kernel))
private theorem g47743 : Mixed 47744 47777 := from_sparse (skip_interval (n:=33) (w:=0x200180816040b8080608128080a040d8080e10518080604028082208018081a04038081280) (by decide +kernel))
private theorem s47777x0_1 : Sum (candidate 47777) 1 189 524 := checked (by decide +kernel)
private theorem p47777x0_1 : Sum (page 47777) 0 32 19247 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47777x1_2 : Sum (page 47777) 32 32 (-15517) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47777x0_2 : Sum (page 47777) 0 64 3730 := join (a:=0) (n:=32) (m:=32) (z:=19247) (w:=(-15517)) p47777x0_1 p47777x1_2
private theorem p47777x2_3 : Sum (page 47777) 64 32 (-19805) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47777x3_4 : Sum (page 47777) 96 12 16308 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47777x2_4 : Sum (page 47777) 64 44 (-3497) := join (a:=64) (n:=32) (m:=12) (z:=(-19805)) (w:=16308) p47777x2_3 p47777x3_4
private theorem p47777x0_4 : Sum (page 47777) 0 108 233 := join (a:=0) (n:=64) (m:=44) (z:=3730) (w:=(-3497)) p47777x0_2 p47777x2_4
private theorem r47777 : Mixed 47777 47778 := rect_one (certify (K:=189) (blocks:=108) (s:=524) (t:=233) (by decide +kernel) s47777x0_1 p47777x0_4 (by decide +kernel))
private theorem g47777 : Mixed 47778 47779 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s47779x0_1 : Sum (candidate 47779) 1 189 507 := checked (by decide +kernel)
private theorem p47779x0_1 : Sum (page 47779) 0 32 19297 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47779x1_2 : Sum (page 47779) 32 32 (-15529) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47779x0_2 : Sum (page 47779) 0 64 3768 := join (a:=0) (n:=32) (m:=32) (z:=19297) (w:=(-15529)) p47779x0_1 p47779x1_2
private theorem p47779x2_3 : Sum (page 47779) 64 32 (-19822) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47779x3_4 : Sum (page 47779) 96 12 16304 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47779x2_4 : Sum (page 47779) 64 44 (-3518) := join (a:=64) (n:=32) (m:=12) (z:=(-19822)) (w:=16304) p47779x2_3 p47779x3_4
private theorem p47779x0_4 : Sum (page 47779) 0 108 250 := join (a:=0) (n:=64) (m:=44) (z:=3768) (w:=(-3518)) p47779x0_2 p47779x2_4
private theorem r47779 : Mixed 47779 47780 := rect_one (certify (K:=189) (blocks:=108) (s:=507) (t:=250) (by decide +kernel) s47779x0_1 p47779x0_4 (by decide +kernel))
private theorem g47779 : Mixed 47780 47791 := from_sparse (skip_interval (n:=11) (w:=0x80e04018080a08238081204) (by decide +kernel))
private theorem s47791x0_1 : Sum (candidate 47791) 1 189 565 := checked (by decide +kernel)
private theorem p47791x0_1 : Sum (page 47791) 0 32 19229 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47791x1_2 : Sum (page 47791) 32 32 (-15544) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47791x0_2 : Sum (page 47791) 0 64 3685 := join (a:=0) (n:=32) (m:=32) (z:=19229) (w:=(-15544)) p47791x0_1 p47791x1_2
private theorem p47791x2_3 : Sum (page 47791) 64 32 (-19806) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47791x3_4 : Sum (page 47791) 96 12 16313 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47791x2_4 : Sum (page 47791) 64 44 (-3493) := join (a:=64) (n:=32) (m:=12) (z:=(-19806)) (w:=16313) p47791x2_3 p47791x3_4
private theorem p47791x0_4 : Sum (page 47791) 0 108 192 := join (a:=0) (n:=64) (m:=44) (z:=3685) (w:=(-3493)) p47791x0_2 p47791x2_4
private theorem r47791 : Mixed 47791 47792 := rect_one (certify (K:=189) (blocks:=108) (s:=565) (t:=192) (by decide +kernel) s47791x0_1 p47791x0_4 (by decide +kernel))
private theorem g47791 : Mixed 47792 47797 := from_sparse (skip_interval (n:=5) (w:=0x4028080610) (by decide +kernel))
private theorem s47797x0_1 : Sum (candidate 47797) 1 189 552 := checked (by decide +kernel)
private theorem p47797x0_1 : Sum (page 47797) 0 32 19262 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47797x1_2 : Sum (page 47797) 32 32 (-15548) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47797x0_2 : Sum (page 47797) 0 64 3714 := join (a:=0) (n:=32) (m:=32) (z:=19262) (w:=(-15548)) p47797x0_1 p47797x1_2
private theorem p47797x2_3 : Sum (page 47797) 64 32 (-19827) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47797x3_4 : Sum (page 47797) 96 12 16318 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47797x2_4 : Sum (page 47797) 64 44 (-3509) := join (a:=64) (n:=32) (m:=12) (z:=(-19827)) (w:=16318) p47797x2_3 p47797x3_4
private theorem p47797x0_4 : Sum (page 47797) 0 108 205 := join (a:=0) (n:=64) (m:=44) (z:=3714) (w:=(-3509)) p47797x0_2 p47797x2_4
private theorem r47797 : Mixed 47797 47798 := rect_one (certify (K:=189) (blocks:=108) (s:=552) (t:=205) (by decide +kernel) s47797x0_1 p47797x0_4 (by decide +kernel))
private theorem g47797 : Mixed 47798 47807 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02068201202) (by decide +kernel))
private theorem s47807x0_1 : Sum (candidate 47807) 1 189 549 := checked (by decide +kernel)
private theorem p47807x0_1 : Sum (page 47807) 0 32 19261 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47807x1_2 : Sum (page 47807) 32 32 (-15555) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47807x0_2 : Sum (page 47807) 0 64 3706 := join (a:=0) (n:=32) (m:=32) (z:=19261) (w:=(-15555)) p47807x0_1 p47807x1_2
private theorem p47807x2_3 : Sum (page 47807) 64 32 (-19824) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47807x3_4 : Sum (page 47807) 96 12 16326 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47807x2_4 : Sum (page 47807) 64 44 (-3498) := join (a:=64) (n:=32) (m:=12) (z:=(-19824)) (w:=16326) p47807x2_3 p47807x3_4
private theorem p47807x0_4 : Sum (page 47807) 0 108 208 := join (a:=0) (n:=64) (m:=44) (z:=3706) (w:=(-3498)) p47807x0_2 p47807x2_4
private theorem r47807 : Mixed 47807 47808 := rect_one (certify (K:=189) (blocks:=108) (s:=549) (t:=208) (by decide +kernel) s47807x0_1 p47807x0_4 (by decide +kernel))
private theorem g47807 : Mixed 47808 47809 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s47809x0_1 : Sum (candidate 47809) 1 189 538 := checked (by decide +kernel)
private theorem p47809x0_1 : Sum (page 47809) 0 32 19247 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47809x1_2 : Sum (page 47809) 32 32 (-15511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47809x0_2 : Sum (page 47809) 0 64 3736 := join (a:=0) (n:=32) (m:=32) (z:=19247) (w:=(-15511)) p47809x0_1 p47809x1_2
private theorem p47809x2_3 : Sum (page 47809) 64 32 (-19835) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47809x3_4 : Sum (page 47809) 96 12 16318 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47809x2_4 : Sum (page 47809) 64 44 (-3517) := join (a:=64) (n:=32) (m:=12) (z:=(-19835)) (w:=16318) p47809x2_3 p47809x3_4
private theorem p47809x0_4 : Sum (page 47809) 0 108 219 := join (a:=0) (n:=64) (m:=44) (z:=3736) (w:=(-3517)) p47809x0_2 p47809x2_4
private theorem r47809 : Mixed 47809 47810 := rect_one (certify (K:=189) (blocks:=108) (s:=538) (t:=219) (by decide +kernel) s47809x0_1 p47809x0_4 (by decide +kernel))
private theorem g47809 : Mixed 47810 47819 := from_sparse (skip_interval (n:=9) (w:=0x20d8200a02448100602) (by decide +kernel))
private theorem s47819x0_1 : Sum (candidate 47819) 1 189 588 := checked (by decide +kernel)
private theorem p47819x0_1 : Sum (page 47819) 0 32 19247 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47819x1_2 : Sum (page 47819) 32 32 (-15525) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47819x0_2 : Sum (page 47819) 0 64 3722 := join (a:=0) (n:=32) (m:=32) (z:=19247) (w:=(-15525)) p47819x0_1 p47819x1_2
private theorem p47819x2_3 : Sum (page 47819) 64 32 (-19864) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47819x3_4 : Sum (page 47819) 96 12 16311 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47819x2_4 : Sum (page 47819) 64 44 (-3553) := join (a:=64) (n:=32) (m:=12) (z:=(-19864)) (w:=16311) p47819x2_3 p47819x3_4
private theorem p47819x0_4 : Sum (page 47819) 0 108 169 := join (a:=0) (n:=64) (m:=44) (z:=3722) (w:=(-3553)) p47819x0_2 p47819x2_4
private theorem r47819 : Mixed 47819 47820 := rect_one (certify (K:=189) (blocks:=108) (s:=588) (t:=169) (by decide +kernel) s47819x0_1 p47819x0_4 (by decide +kernel))
private theorem g47819 : Mixed 47820 47837 := from_sparse (skip_interval (n:=17) (w:=0x4048083e08038080604548083210018082204) (by decide +kernel))
private theorem s47837x0_1 : Sum (candidate 47837) 1 189 543 := checked (by decide +kernel)
private theorem p47837x0_1 : Sum (page 47837) 0 32 19244 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47837x1_2 : Sum (page 47837) 32 32 (-15521) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47837x0_2 : Sum (page 47837) 0 64 3723 := join (a:=0) (n:=32) (m:=32) (z:=19244) (w:=(-15521)) p47837x0_1 p47837x1_2
private theorem p47837x2_3 : Sum (page 47837) 64 32 (-19824) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47837x3_4 : Sum (page 47837) 96 12 16315 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47837x2_4 : Sum (page 47837) 64 44 (-3509) := join (a:=64) (n:=32) (m:=12) (z:=(-19824)) (w:=16315) p47837x2_3 p47837x3_4
private theorem p47837x0_4 : Sum (page 47837) 0 108 214 := join (a:=0) (n:=64) (m:=44) (z:=3723) (w:=(-3509)) p47837x0_2 p47837x2_4
private theorem r47837 : Mixed 47837 47838 := rect_one (certify (K:=189) (blocks:=108) (s:=543) (t:=214) (by decide +kernel) s47837x0_1 p47837x0_4 (by decide +kernel))
private theorem g47837 : Mixed 47838 47843 := from_sparse (skip_interval (n:=5) (w:=0x2018801602) (by decide +kernel))
private theorem s47843x0_1 : Sum (candidate 47843) 1 188 496 := checked (by decide +kernel)
private theorem p47843x0_1 : Sum (page 47843) 0 32 19289 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47843x1_2 : Sum (page 47843) 32 32 (-15547) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47843x0_2 : Sum (page 47843) 0 64 3742 := join (a:=0) (n:=32) (m:=32) (z:=19289) (w:=(-15547)) p47843x0_1 p47843x1_2
private theorem p47843x2_3 : Sum (page 47843) 64 32 (-19819) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47843x3_4 : Sum (page 47843) 96 12 16334 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47843x2_4 : Sum (page 47843) 64 44 (-3485) := join (a:=64) (n:=32) (m:=12) (z:=(-19819)) (w:=16334) p47843x2_3 p47843x3_4
private theorem p47843x0_4 : Sum (page 47843) 0 108 257 := join (a:=0) (n:=64) (m:=44) (z:=3742) (w:=(-3485)) p47843x0_2 p47843x2_4
private theorem r47843 : Mixed 47843 47844 := rect_one (certify (K:=188) (blocks:=108) (s:=496) (t:=257) (by decide +kernel) s47843x0_1 p47843x0_4 (by decide +kernel))
private theorem g47843 : Mixed 47844 47857 := from_sparse (skip_interval (n:=13) (w:=0x10028081204368087608018080a04) (by decide +kernel))
private theorem s47857x0_1 : Sum (candidate 47857) 1 188 413 := checked (by decide +kernel)
private theorem p47857x0_1 : Sum (page 47857) 0 32 19255 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47857x1_2 : Sum (page 47857) 32 32 (-15475) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47857x0_2 : Sum (page 47857) 0 64 3780 := join (a:=0) (n:=32) (m:=32) (z:=19255) (w:=(-15475)) p47857x0_1 p47857x1_2
private theorem p47857x2_3 : Sum (page 47857) 64 32 (-19783) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47857x3_4 : Sum (page 47857) 96 12 16343 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47857x2_4 : Sum (page 47857) 64 44 (-3440) := join (a:=64) (n:=32) (m:=12) (z:=(-19783)) (w:=16343) p47857x2_3 p47857x3_4
private theorem p47857x0_4 : Sum (page 47857) 0 108 340 := join (a:=0) (n:=64) (m:=44) (z:=3780) (w:=(-3440)) p47857x0_2 p47857x2_4
private theorem r47857 : Mixed 47857 47858 := rect_one (certify (K:=188) (blocks:=108) (s:=413) (t:=340) (by decide +kernel) s47857x0_1 p47857x0_4 (by decide +kernel))
private theorem g47857 : Mixed 47858 47869 := from_sparse (skip_interval (n:=11) (w:=0x112e02018202e02058100602) (by decide +kernel))
private theorem s47869x0_1 : Sum (candidate 47869) 1 188 349 := checked (by decide +kernel)
private theorem p47869x0_1 : Sum (page 47869) 0 32 19223 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47869x1_2 : Sum (page 47869) 32 32 (-15417) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47869x0_2 : Sum (page 47869) 0 64 3806 := join (a:=0) (n:=32) (m:=32) (z:=19223) (w:=(-15417)) p47869x0_1 p47869x1_2
private theorem p47869x2_3 : Sum (page 47869) 64 32 (-19747) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47869x3_4 : Sum (page 47869) 96 12 16345 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47869x2_4 : Sum (page 47869) 64 44 (-3402) := join (a:=64) (n:=32) (m:=12) (z:=(-19747)) (w:=16345) p47869x2_3 p47869x3_4
private theorem p47869x0_4 : Sum (page 47869) 0 108 404 := join (a:=0) (n:=64) (m:=44) (z:=3806) (w:=(-3402)) p47869x0_2 p47869x2_4
private theorem r47869 : Mixed 47869 47870 := rect_one (certify (K:=188) (blocks:=108) (s:=349) (t:=404) (by decide +kernel) s47869x0_1 p47869x0_4 (by decide +kernel))
private theorem g47869 : Mixed 47870 47881 := from_sparse (skip_interval (n:=11) (w:=0x201a0201810fa0218aed8a02) (by decide +kernel))
private theorem s47881x0_1 : Sum (candidate 47881) 1 188 427 := checked (by decide +kernel)
private theorem p47881x0_1 : Sum (page 47881) 0 32 19237 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47881x1_2 : Sum (page 47881) 32 32 (-15465) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47881x0_2 : Sum (page 47881) 0 64 3772 := join (a:=0) (n:=32) (m:=32) (z:=19237) (w:=(-15465)) p47881x0_1 p47881x1_2
private theorem p47881x2_3 : Sum (page 47881) 64 32 (-19758) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47881x3_4 : Sum (page 47881) 96 12 16312 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47881x2_4 : Sum (page 47881) 64 44 (-3446) := join (a:=64) (n:=32) (m:=12) (z:=(-19758)) (w:=16312) p47881x2_3 p47881x3_4
private theorem p47881x0_4 : Sum (page 47881) 0 108 326 := join (a:=0) (n:=64) (m:=44) (z:=3772) (w:=(-3446)) p47881x0_2 p47881x2_4
private theorem r47881 : Mixed 47881 47882 := rect_one (certify (K:=188) (blocks:=108) (s:=427) (t:=326) (by decide +kernel) s47881x0_1 p47881x0_4 (by decide +kernel))
private theorem g47881 : Mixed 47882 47903 := from_sparse (skip_interval (n:=21) (w:=0x201810260269820060217810a602048400e02028100602) (by decide +kernel))
private theorem s47903x0_1 : Sum (candidate 47903) 1 188 446 := checked (by decide +kernel)
private theorem p47903x0_1 : Sum (page 47903) 0 32 19205 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47903x1_2 : Sum (page 47903) 32 32 (-15539) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47903x0_2 : Sum (page 47903) 0 64 3666 := join (a:=0) (n:=32) (m:=32) (z:=19205) (w:=(-15539)) p47903x0_1 p47903x1_2
private theorem p47903x2_3 : Sum (page 47903) 64 32 (-19663) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47903x3_4 : Sum (page 47903) 96 12 16304 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47903x2_4 : Sum (page 47903) 64 44 (-3359) := join (a:=64) (n:=32) (m:=12) (z:=(-19663)) (w:=16304) p47903x2_3 p47903x3_4
private theorem p47903x0_4 : Sum (page 47903) 0 108 307 := join (a:=0) (n:=64) (m:=44) (z:=3666) (w:=(-3359)) p47903x0_2 p47903x2_4
private theorem r47903 : Mixed 47903 47904 := rect_one (certify (K:=188) (blocks:=108) (s:=446) (t:=307) (by decide +kernel) s47903x0_1 p47903x0_4 (by decide +kernel))
private theorem g47903 : Mixed 47904 47911 := from_sparse (skip_interval (n:=7) (w:=0x82e04048080a20) (by decide +kernel))
private theorem s47911x0_1 : Sum (candidate 47911) 1 188 434 := checked (by decide +kernel)
private theorem p47911x0_1 : Sum (page 47911) 0 32 19245 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47911x1_2 : Sum (page 47911) 32 32 (-15554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47911x0_2 : Sum (page 47911) 0 64 3691 := join (a:=0) (n:=32) (m:=32) (z:=19245) (w:=(-15554)) p47911x0_1 p47911x1_2
private theorem p47911x2_3 : Sum (page 47911) 64 32 (-19699) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47911x3_4 : Sum (page 47911) 96 12 16327 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47911x2_4 : Sum (page 47911) 64 44 (-3372) := join (a:=64) (n:=32) (m:=12) (z:=(-19699)) (w:=16327) p47911x2_3 p47911x3_4
private theorem p47911x0_4 : Sum (page 47911) 0 108 319 := join (a:=0) (n:=64) (m:=44) (z:=3691) (w:=(-3372)) p47911x0_2 p47911x2_4
private theorem r47911 : Mixed 47911 47912 := rect_one (certify (K:=188) (blocks:=108) (s:=434) (t:=319) (by decide +kernel) s47911x0_1 p47911x0_4 (by decide +kernel))
private theorem g47911 : Mixed 47912 47917 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s47917x0_1 : Sum (candidate 47917) 1 188 471 := checked (by decide +kernel)
private theorem p47917x0_1 : Sum (page 47917) 0 32 19236 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47917x1_2 : Sum (page 47917) 32 32 (-15574) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47917x0_2 : Sum (page 47917) 0 64 3662 := join (a:=0) (n:=32) (m:=32) (z:=19236) (w:=(-15574)) p47917x0_1 p47917x1_2
private theorem p47917x2_3 : Sum (page 47917) 64 32 (-19700) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47917x3_4 : Sum (page 47917) 96 12 16320 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47917x2_4 : Sum (page 47917) 64 44 (-3380) := join (a:=64) (n:=32) (m:=12) (z:=(-19700)) (w:=16320) p47917x2_3 p47917x3_4
private theorem p47917x0_4 : Sum (page 47917) 0 108 282 := join (a:=0) (n:=64) (m:=44) (z:=3662) (w:=(-3380)) p47917x0_2 p47917x2_4
private theorem r47917 : Mixed 47917 47918 := rect_one (certify (K:=188) (blocks:=108) (s:=471) (t:=282) (by decide +kernel) s47917x0_1 p47917x0_4 (by decide +kernel))
private theorem g47917 : Mixed 47918 47933 := from_sparse (skip_interval (n:=15) (w:=0x1006020382016020d8102202568400602) (by decide +kernel))
private theorem s47933x0_1 : Sum (candidate 47933) 1 188 445 := checked (by decide +kernel)
private theorem p47933x0_1 : Sum (page 47933) 0 32 19203 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47933x1_2 : Sum (page 47933) 32 32 (-15448) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47933x0_2 : Sum (page 47933) 0 64 3755 := join (a:=0) (n:=32) (m:=32) (z:=19203) (w:=(-15448)) p47933x0_1 p47933x1_2
private theorem p47933x2_3 : Sum (page 47933) 64 32 (-19733) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47933x3_4 : Sum (page 47933) 96 12 16286 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47933x2_4 : Sum (page 47933) 64 44 (-3447) := join (a:=64) (n:=32) (m:=12) (z:=(-19733)) (w:=16286) p47933x2_3 p47933x3_4
private theorem p47933x0_4 : Sum (page 47933) 0 108 308 := join (a:=0) (n:=64) (m:=44) (z:=3755) (w:=(-3447)) p47933x0_2 p47933x2_4
private theorem r47933 : Mixed 47933 47934 := rect_one (certify (K:=188) (blocks:=108) (s:=445) (t:=308) (by decide +kernel) s47933x0_1 p47933x0_4 (by decide +kernel))
private theorem g47933 : Mixed 47934 47939 := from_sparse (skip_interval (n:=5) (w:=0x2019000a02) (by decide +kernel))
private theorem s47939x0_1 : Sum (candidate 47939) 1 188 486 := checked (by decide +kernel)
private theorem p47939x0_1 : Sum (page 47939) 0 32 19173 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47939x1_2 : Sum (page 47939) 32 32 (-15458) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47939x0_2 : Sum (page 47939) 0 64 3715 := join (a:=0) (n:=32) (m:=32) (z:=19173) (w:=(-15458)) p47939x0_1 p47939x1_2
private theorem p47939x2_3 : Sum (page 47939) 64 32 (-19728) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47939x3_4 : Sum (page 47939) 96 12 16280 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47939x2_4 : Sum (page 47939) 64 44 (-3448) := join (a:=64) (n:=32) (m:=12) (z:=(-19728)) (w:=16280) p47939x2_3 p47939x3_4
private theorem p47939x0_4 : Sum (page 47939) 0 108 267 := join (a:=0) (n:=64) (m:=44) (z:=3715) (w:=(-3448)) p47939x0_2 p47939x2_4
private theorem r47939 : Mixed 47939 47940 := rect_one (certify (K:=188) (blocks:=108) (s:=486) (t:=267) (by decide +kernel) s47939x0_1 p47939x0_4 (by decide +kernel))
private theorem g47939 : Mixed 47940 47947 := from_sparse (skip_interval (n:=7) (w:=0x80a08048097e04) (by decide +kernel))
private theorem s47947x0_1 : Sum (candidate 47947) 1 188 553 := checked (by decide +kernel)
private theorem p47947x0_1 : Sum (page 47947) 0 32 19155 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47947x1_2 : Sum (page 47947) 32 32 (-15429) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47947x0_2 : Sum (page 47947) 0 64 3726 := join (a:=0) (n:=32) (m:=32) (z:=19155) (w:=(-15429)) p47947x0_1 p47947x1_2
private theorem p47947x2_3 : Sum (page 47947) 64 32 (-19794) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47947x3_4 : Sum (page 47947) 96 12 16268 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47947x2_4 : Sum (page 47947) 64 44 (-3526) := join (a:=64) (n:=32) (m:=12) (z:=(-19794)) (w:=16268) p47947x2_3 p47947x3_4
private theorem p47947x0_4 : Sum (page 47947) 0 108 200 := join (a:=0) (n:=64) (m:=44) (z:=3726) (w:=(-3526)) p47947x0_2 p47947x2_4
private theorem r47947 : Mixed 47947 47948 := rect_one (certify (K:=188) (blocks:=108) (s:=553) (t:=200) (by decide +kernel) s47947x0_1 p47947x0_4 (by decide +kernel))
private theorem g47947 : Mixed 47948 47951 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s47951x0_1 : Sum (candidate 47951) 1 188 502 := checked (by decide +kernel)
private theorem p47951x0_1 : Sum (page 47951) 0 32 19168 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47951x1_2 : Sum (page 47951) 32 32 (-15414) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47951x0_2 : Sum (page 47951) 0 64 3754 := join (a:=0) (n:=32) (m:=32) (z:=19168) (w:=(-15414)) p47951x0_1 p47951x1_2
private theorem p47951x2_3 : Sum (page 47951) 64 32 (-19786) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47951x3_4 : Sum (page 47951) 96 12 16283 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47951x2_4 : Sum (page 47951) 64 44 (-3503) := join (a:=64) (n:=32) (m:=12) (z:=(-19786)) (w:=16283) p47951x2_3 p47951x3_4
private theorem p47951x0_4 : Sum (page 47951) 0 108 251 := join (a:=0) (n:=64) (m:=44) (z:=3754) (w:=(-3503)) p47951x0_2 p47951x2_4
private theorem r47951 : Mixed 47951 47952 := rect_one (certify (K:=188) (blocks:=108) (s:=502) (t:=251) (by decide +kernel) s47951x0_1 p47951x0_4 (by decide +kernel))
private theorem g47951 : Mixed 47952 47963 := from_sparse (skip_interval (n:=11) (w:=0x81208638080e04018089e10) (by decide +kernel))
private theorem s47963x0_1 : Sum (candidate 47963) 1 188 528 := checked (by decide +kernel)
private theorem p47963x0_1 : Sum (page 47963) 0 32 19222 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47963x1_2 : Sum (page 47963) 32 32 (-15487) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47963x0_2 : Sum (page 47963) 0 64 3735 := join (a:=0) (n:=32) (m:=32) (z:=19222) (w:=(-15487)) p47963x0_1 p47963x1_2
private theorem p47963x2_3 : Sum (page 47963) 64 32 (-19755) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47963x3_4 : Sum (page 47963) 96 12 16245 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47963x2_4 : Sum (page 47963) 64 44 (-3510) := join (a:=64) (n:=32) (m:=12) (z:=(-19755)) (w:=16245) p47963x2_3 p47963x3_4
private theorem p47963x0_4 : Sum (page 47963) 0 108 225 := join (a:=0) (n:=64) (m:=44) (z:=3735) (w:=(-3510)) p47963x0_2 p47963x2_4
private theorem r47963 : Mixed 47963 47964 := rect_one (certify (K:=188) (blocks:=108) (s:=528) (t:=225) (by decide +kernel) s47963x0_1 p47963x0_4 (by decide +kernel))
private theorem g47963 : Mixed 47964 47969 := from_sparse (skip_interval (n:=5) (w:=0x20018080a04) (by decide +kernel))
private theorem s47969x0_1 : Sum (candidate 47969) 1 190 528 := checked (by decide +kernel)
private theorem p47969x0_1 : Sum (page 47969) 0 32 19243 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47969x1_2 : Sum (page 47969) 32 32 (-15480) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47969x0_2 : Sum (page 47969) 0 64 3763 := join (a:=0) (n:=32) (m:=32) (z:=19243) (w:=(-15480)) p47969x0_1 p47969x1_2
private theorem p47969x2_3 : Sum (page 47969) 64 32 (-19766) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47969x3_4 : Sum (page 47969) 96 11 13956 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47969x2_4 : Sum (page 47969) 64 43 (-5810) := join (a:=64) (n:=32) (m:=11) (z:=(-19766)) (w:=13956) p47969x2_3 p47969x3_4
private theorem p47969x0_4 : Sum (page 47969) 0 107 (-2047) := join (a:=0) (n:=64) (m:=43) (z:=3763) (w:=(-5810)) p47969x0_2 p47969x2_4
private theorem r47969 : Mixed 47969 47970 := rect_one (certify (K:=190) (blocks:=107) (s:=528) (t:=(-2047)) (by decide +kernel) s47969x0_1 p47969x0_4 (by decide +kernel))
private theorem g47969 : Mixed 47970 47977 := from_sparse (skip_interval (n:=7) (w:=0x203202018106202) (by decide +kernel))
private theorem s47977x0_1 : Sum (candidate 47977) 1 190 525 := checked (by decide +kernel)
private theorem p47977x0_1 : Sum (page 47977) 0 32 19170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47977x1_2 : Sum (page 47977) 32 32 (-15446) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47977x0_2 : Sum (page 47977) 0 64 3724 := join (a:=0) (n:=32) (m:=32) (z:=19170) (w:=(-15446)) p47977x0_1 p47977x1_2
private theorem p47977x2_3 : Sum (page 47977) 64 32 (-19724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47977x3_4 : Sum (page 47977) 96 11 13956 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47977x2_4 : Sum (page 47977) 64 43 (-5768) := join (a:=64) (n:=32) (m:=11) (z:=(-19724)) (w:=13956) p47977x2_3 p47977x3_4
private theorem p47977x0_4 : Sum (page 47977) 0 107 (-2044) := join (a:=0) (n:=64) (m:=43) (z:=3724) (w:=(-5768)) p47977x0_2 p47977x2_4
private theorem r47977 : Mixed 47977 47978 := rect_one (certify (K:=190) (blocks:=107) (s:=525) (t:=(-2044)) (by decide +kernel) s47977x0_1 p47977x0_4 (by decide +kernel))
private theorem g47977 : Mixed 47978 47981 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s47981x0_1 : Sum (candidate 47981) 1 190 549 := checked (by decide +kernel)
private theorem p47981x0_1 : Sum (page 47981) 0 32 19176 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47981x1_2 : Sum (page 47981) 32 32 (-15480) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47981x0_2 : Sum (page 47981) 0 64 3696 := join (a:=0) (n:=32) (m:=32) (z:=19176) (w:=(-15480)) p47981x0_1 p47981x1_2
private theorem p47981x2_3 : Sum (page 47981) 64 32 (-19700) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47981x3_4 : Sum (page 47981) 96 11 13936 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p47981x2_4 : Sum (page 47981) 64 43 (-5764) := join (a:=64) (n:=32) (m:=11) (z:=(-19700)) (w:=13936) p47981x2_3 p47981x3_4
private theorem p47981x0_4 : Sum (page 47981) 0 107 (-2068) := join (a:=0) (n:=64) (m:=43) (z:=3696) (w:=(-5764)) p47981x0_2 p47981x2_4
private theorem r47981 : Mixed 47981 47982 := rect_one (certify (K:=190) (blocks:=107) (s:=549) (t:=(-2068)) (by decide +kernel) s47981x0_1 p47981x0_4 (by decide +kernel))
private theorem g47981 : Mixed 47982 48017 := from_sparse (skip_interval (n:=35) (w:=0x401202038105202018207a020281006020ba000e02048100a02058200602128105e02018401a02) (by decide +kernel))
private theorem s48017x0_1 : Sum (candidate 48017) 1 190 520 := checked (by decide +kernel)
private theorem p48017x0_1 : Sum (page 48017) 0 32 19184 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48017x1_2 : Sum (page 48017) 32 32 (-15470) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48017x0_2 : Sum (page 48017) 0 64 3714 := join (a:=0) (n:=32) (m:=32) (z:=19184) (w:=(-15470)) p48017x0_1 p48017x1_2
private theorem p48017x2_3 : Sum (page 48017) 64 32 (-19727) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48017x3_4 : Sum (page 48017) 96 11 13974 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48017x2_4 : Sum (page 48017) 64 43 (-5753) := join (a:=64) (n:=32) (m:=11) (z:=(-19727)) (w:=13974) p48017x2_3 p48017x3_4
private theorem p48017x0_4 : Sum (page 48017) 0 107 (-2039) := join (a:=0) (n:=64) (m:=43) (z:=3714) (w:=(-5753)) p48017x0_2 p48017x2_4
private theorem r48017 : Mixed 48017 48018 := rect_one (certify (K:=190) (blocks:=107) (s:=520) (t:=(-2039)) (by decide +kernel) s48017x0_1 p48017x0_4 (by decide +kernel))
private theorem g48017 : Mixed 48018 48023 := from_sparse (skip_interval (n:=5) (w:=0x2018103e02) (by decide +kernel))
private theorem s48023x0_1 : Sum (candidate 48023) 1 190 530 := checked (by decide +kernel)
private theorem p48023x0_1 : Sum (page 48023) 0 32 19177 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48023x1_2 : Sum (page 48023) 32 32 (-15501) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48023x0_2 : Sum (page 48023) 0 64 3676 := join (a:=0) (n:=32) (m:=32) (z:=19177) (w:=(-15501)) p48023x0_1 p48023x1_2
private theorem p48023x2_3 : Sum (page 48023) 64 32 (-19712) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48023x3_4 : Sum (page 48023) 96 11 13987 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48023x2_4 : Sum (page 48023) 64 43 (-5725) := join (a:=64) (n:=32) (m:=11) (z:=(-19712)) (w:=13987) p48023x2_3 p48023x3_4
private theorem p48023x0_4 : Sum (page 48023) 0 107 (-2049) := join (a:=0) (n:=64) (m:=43) (z:=3676) (w:=(-5725)) p48023x0_2 p48023x2_4
private theorem r48023 : Mixed 48023 48024 := rect_one (certify (K:=190) (blocks:=107) (s:=530) (t:=(-2049)) (by decide +kernel) s48023x0_1 p48023x0_4 (by decide +kernel))
private theorem g48023 : Mixed 48024 48029 := from_sparse (skip_interval (n:=5) (w:=0x4018083208) (by decide +kernel))
private theorem s48029x0_1 : Sum (candidate 48029) 1 190 551 := checked (by decide +kernel)
private theorem p48029x0_1 : Sum (page 48029) 0 32 19169 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48029x1_2 : Sum (page 48029) 32 32 (-15515) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48029x0_2 : Sum (page 48029) 0 64 3654 := join (a:=0) (n:=32) (m:=32) (z:=19169) (w:=(-15515)) p48029x0_1 p48029x1_2
private theorem p48029x2_3 : Sum (page 48029) 64 32 (-19696) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48029x3_4 : Sum (page 48029) 96 11 13972 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48029x2_4 : Sum (page 48029) 64 43 (-5724) := join (a:=64) (n:=32) (m:=11) (z:=(-19696)) (w:=13972) p48029x2_3 p48029x3_4
private theorem p48029x0_4 : Sum (page 48029) 0 107 (-2070) := join (a:=0) (n:=64) (m:=43) (z:=3654) (w:=(-5724)) p48029x0_2 p48029x2_4
private theorem r48029 : Mixed 48029 48030 := rect_one (certify (K:=190) (blocks:=107) (s:=551) (t:=(-2070)) (by decide +kernel) s48029x0_1 p48029x0_4 (by decide +kernel))
private theorem g48029 : Mixed 48030 48049 := from_sparse (skip_interval (n:=19) (w:=0x402e0201810d6020382006023c8100a02288805602) (by decide +kernel))
private theorem s48049x0_1 : Sum (candidate 48049) 1 189 443 := checked (by decide +kernel)
private theorem p48049x0_1 : Sum (page 48049) 0 32 19179 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48049x1_2 : Sum (page 48049) 32 32 (-15466) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48049x0_2 : Sum (page 48049) 0 64 3713 := join (a:=0) (n:=32) (m:=32) (z:=19179) (w:=(-15466)) p48049x0_1 p48049x1_2
private theorem p48049x2_3 : Sum (page 48049) 64 32 (-19672) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48049x3_4 : Sum (page 48049) 96 11 14005 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48049x2_4 : Sum (page 48049) 64 43 (-5667) := join (a:=64) (n:=32) (m:=11) (z:=(-19672)) (w:=14005) p48049x2_3 p48049x3_4
private theorem p48049x0_4 : Sum (page 48049) 0 107 (-1954) := join (a:=0) (n:=64) (m:=43) (z:=3713) (w:=(-5667)) p48049x0_2 p48049x2_4
private theorem r48049 : Mixed 48049 48050 := rect_one (certify (K:=189) (blocks:=107) (s:=443) (t:=(-1954)) (by decide +kernel) s48049x0_1 p48049x0_4 (by decide +kernel))
private theorem g48049 : Mixed 48050 48073 := from_sparse (skip_interval (n:=23) (w:=0x206a02048108e02029000602068101602018200a020e8101202) (by decide +kernel))
private theorem s48073x0_1 : Sum (candidate 48073) 1 189 458 := checked (by decide +kernel)
private theorem p48073x0_1 : Sum (page 48073) 0 32 19159 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48073x1_2 : Sum (page 48073) 32 32 (-15435) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48073x0_2 : Sum (page 48073) 0 64 3724 := join (a:=0) (n:=32) (m:=32) (z:=19159) (w:=(-15435)) p48073x0_1 p48073x1_2
private theorem p48073x2_3 : Sum (page 48073) 64 32 (-19665) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48073x3_4 : Sum (page 48073) 96 11 13972 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48073x2_4 : Sum (page 48073) 64 43 (-5693) := join (a:=64) (n:=32) (m:=11) (z:=(-19665)) (w:=13972) p48073x2_3 p48073x3_4
private theorem p48073x0_4 : Sum (page 48073) 0 107 (-1969) := join (a:=0) (n:=64) (m:=43) (z:=3724) (w:=(-5693)) p48073x0_2 p48073x2_4
private theorem r48073 : Mixed 48073 48074 := rect_one (certify (K:=189) (blocks:=107) (s:=458) (t:=(-1969)) (by decide +kernel) s48073x0_1 p48073x0_4 (by decide +kernel))
private theorem g48073 : Mixed 48074 48079 := from_sparse (skip_interval (n:=5) (w:=0x2418100602) (by decide +kernel))
private theorem s48079x0_1 : Sum (candidate 48079) 1 189 437 := checked (by decide +kernel)
private theorem p48079x0_1 : Sum (page 48079) 0 32 19121 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48079x1_2 : Sum (page 48079) 32 32 (-15370) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48079x0_2 : Sum (page 48079) 0 64 3751 := join (a:=0) (n:=32) (m:=32) (z:=19121) (w:=(-15370)) p48079x0_1 p48079x1_2
private theorem p48079x2_3 : Sum (page 48079) 64 32 (-19680) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48079x3_4 : Sum (page 48079) 96 11 13981 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48079x2_4 : Sum (page 48079) 64 43 (-5699) := join (a:=64) (n:=32) (m:=11) (z:=(-19680)) (w:=13981) p48079x2_3 p48079x3_4
private theorem p48079x0_4 : Sum (page 48079) 0 107 (-1948) := join (a:=0) (n:=64) (m:=43) (z:=3751) (w:=(-5699)) p48079x0_2 p48079x2_4
private theorem r48079 : Mixed 48079 48080 := rect_one (certify (K:=189) (blocks:=107) (s:=437) (t:=(-1948)) (by decide +kernel) s48079x0_1 p48079x0_4 (by decide +kernel))
private theorem g48079 : Mixed 48080 48091 := from_sparse (skip_interval (n:=11) (w:=0x826080d8080a04038080610) (by decide +kernel))
private theorem s48091x0_1 : Sum (candidate 48091) 1 189 470 := checked (by decide +kernel)
private theorem p48091x0_1 : Sum (page 48091) 0 32 19203 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48091x1_2 : Sum (page 48091) 32 32 (-15480) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48091x0_2 : Sum (page 48091) 0 64 3723 := join (a:=0) (n:=32) (m:=32) (z:=19203) (w:=(-15480)) p48091x0_1 p48091x1_2
private theorem p48091x2_3 : Sum (page 48091) 64 32 (-19698) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48091x3_4 : Sum (page 48091) 96 11 13994 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48091x2_4 : Sum (page 48091) 64 43 (-5704) := join (a:=64) (n:=32) (m:=11) (z:=(-19698)) (w:=13994) p48091x2_3 p48091x3_4
private theorem p48091x0_4 : Sum (page 48091) 0 107 (-1981) := join (a:=0) (n:=64) (m:=43) (z:=3723) (w:=(-5704)) p48091x0_2 p48091x2_4
private theorem r48091 : Mixed 48091 48092 := rect_one (certify (K:=189) (blocks:=107) (s:=470) (t:=(-1981)) (by decide +kernel) s48091x0_1 p48091x0_4 (by decide +kernel))
private theorem g48091 : Mixed 48092 48109 := from_sparse (skip_interval (n:=17) (w:=0x424808120805808ce04018080e20028080604) (by decide +kernel))
private theorem s48109x0_1 : Sum (candidate 48109) 1 189 531 := checked (by decide +kernel)
private theorem p48109x0_1 : Sum (page 48109) 0 32 19094 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48109x1_2 : Sum (page 48109) 32 32 (-15465) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48109x0_2 : Sum (page 48109) 0 64 3629 := join (a:=0) (n:=32) (m:=32) (z:=19094) (w:=(-15465)) p48109x0_1 p48109x1_2
private theorem p48109x2_3 : Sum (page 48109) 64 32 (-19668) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48109x3_4 : Sum (page 48109) 96 11 13997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48109x2_4 : Sum (page 48109) 64 43 (-5671) := join (a:=64) (n:=32) (m:=11) (z:=(-19668)) (w:=13997) p48109x2_3 p48109x3_4
private theorem p48109x0_4 : Sum (page 48109) 0 107 (-2042) := join (a:=0) (n:=64) (m:=43) (z:=3629) (w:=(-5671)) p48109x0_2 p48109x2_4
private theorem r48109 : Mixed 48109 48110 := rect_one (certify (K:=189) (blocks:=107) (s:=531) (t:=(-2042)) (by decide +kernel) s48109x0_1 p48109x0_4 (by decide +kernel))
private theorem g48109 : Mixed 48110 48119 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02068400602) (by decide +kernel))
private theorem s48119x0_1 : Sum (candidate 48119) 1 189 473 := checked (by decide +kernel)
private theorem p48119x0_1 : Sum (page 48119) 0 32 19106 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48119x1_2 : Sum (page 48119) 32 32 (-15418) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48119x0_2 : Sum (page 48119) 0 64 3688 := join (a:=0) (n:=32) (m:=32) (z:=19106) (w:=(-15418)) p48119x0_1 p48119x1_2
private theorem p48119x2_3 : Sum (page 48119) 64 32 (-19636) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48119x3_4 : Sum (page 48119) 96 11 13964 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48119x2_4 : Sum (page 48119) 64 43 (-5672) := join (a:=64) (n:=32) (m:=11) (z:=(-19636)) (w:=13964) p48119x2_3 p48119x3_4
private theorem p48119x0_4 : Sum (page 48119) 0 107 (-1984) := join (a:=0) (n:=64) (m:=43) (z:=3688) (w:=(-5672)) p48119x0_2 p48119x2_4
private theorem r48119 : Mixed 48119 48120 := rect_one (certify (K:=189) (blocks:=107) (s:=473) (t:=(-1984)) (by decide +kernel) s48119x0_1 p48119x0_4 (by decide +kernel))
private theorem g48119 : Mixed 48120 48121 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s48121x0_1 : Sum (candidate 48121) 1 189 476 := checked (by decide +kernel)
private theorem p48121x0_1 : Sum (page 48121) 0 32 19096 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48121x1_2 : Sum (page 48121) 32 32 (-15414) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48121x0_2 : Sum (page 48121) 0 64 3682 := join (a:=0) (n:=32) (m:=32) (z:=19096) (w:=(-15414)) p48121x0_1 p48121x1_2
private theorem p48121x2_3 : Sum (page 48121) 64 32 (-19633) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48121x3_4 : Sum (page 48121) 96 11 13964 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48121x2_4 : Sum (page 48121) 64 43 (-5669) := join (a:=64) (n:=32) (m:=11) (z:=(-19633)) (w:=13964) p48121x2_3 p48121x3_4
private theorem p48121x0_4 : Sum (page 48121) 0 107 (-1987) := join (a:=0) (n:=64) (m:=43) (z:=3682) (w:=(-5669)) p48121x0_2 p48121x2_4
private theorem r48121 : Mixed 48121 48122 := rect_one (certify (K:=189) (blocks:=107) (s:=476) (t:=(-1987)) (by decide +kernel) s48121x0_1 p48121x0_4 (by decide +kernel))
private theorem g48121 : Mixed 48122 48131 := from_sparse (skip_interval (n:=9) (w:=0x2018bc2202268101202) (by decide +kernel))
private theorem s48131x0_1 : Sum (candidate 48131) 1 189 487 := checked (by decide +kernel)
private theorem p48131x0_1 : Sum (page 48131) 0 32 19123 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48131x1_2 : Sum (page 48131) 32 32 (-15443) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48131x0_2 : Sum (page 48131) 0 64 3680 := join (a:=0) (n:=32) (m:=32) (z:=19123) (w:=(-15443)) p48131x0_1 p48131x1_2
private theorem p48131x2_3 : Sum (page 48131) 64 32 (-19658) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48131x3_4 : Sum (page 48131) 96 11 13980 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p48131x2_4 : Sum (page 48131) 64 43 (-5678) := join (a:=64) (n:=32) (m:=11) (z:=(-19658)) (w:=13980) p48131x2_3 p48131x3_4
private theorem p48131x0_4 : Sum (page 48131) 0 107 (-1998) := join (a:=0) (n:=64) (m:=43) (z:=3680) (w:=(-5678)) p48131x0_2 p48131x2_4
private theorem r48131 : Mixed 48131 48132 := rect_one (certify (K:=189) (blocks:=107) (s:=487) (t:=(-1998)) (by decide +kernel) s48131x0_1 p48131x0_4 (by decide +kernel))
private theorem g48131 : Mixed 48132 48157 := from_sparse (skip_interval (n:=25) (w:=0x402808060859808b204018080a100f8083604038084a0801808fe04) (by decide +kernel))
private theorem h0_1 : Mixed 47629 47630 := r47629
private theorem h1_2 : Mixed 47630 47639 := g47629
private theorem h2_3 : Mixed 47639 47640 := r47639
private theorem h1_3 : Mixed 47630 47640 := mixed_join (b:=47639) h1_2 h2_3
private theorem h0_3 : Mixed 47629 47640 := mixed_join (b:=47630) h0_1 h1_3
private theorem h3_4 : Mixed 47640 47653 := g47639
private theorem h4_5 : Mixed 47653 47654 := r47653
private theorem h5_6 : Mixed 47654 47657 := g47653
private theorem h4_6 : Mixed 47653 47657 := mixed_join (b:=47654) h4_5 h5_6
private theorem h3_6 : Mixed 47640 47657 := mixed_join (b:=47653) h3_4 h4_6
private theorem h0_6 : Mixed 47629 47657 := mixed_join (b:=47640) h0_3 h3_6
private theorem h6_7 : Mixed 47657 47658 := r47657
private theorem h7_8 : Mixed 47658 47659 := g47657
private theorem h8_9 : Mixed 47659 47660 := r47659
private theorem h7_9 : Mixed 47658 47660 := mixed_join (b:=47659) h7_8 h8_9
private theorem h6_9 : Mixed 47657 47660 := mixed_join (b:=47658) h6_7 h7_9
private theorem h9_10 : Mixed 47660 47681 := g47659
private theorem h10_11 : Mixed 47681 47682 := r47681
private theorem h11_12 : Mixed 47682 47699 := g47681
private theorem h10_12 : Mixed 47681 47699 := mixed_join (b:=47682) h10_11 h11_12
private theorem h9_12 : Mixed 47660 47699 := mixed_join (b:=47681) h9_10 h10_12
private theorem h6_12 : Mixed 47657 47699 := mixed_join (b:=47660) h6_9 h9_12
private theorem h0_12 : Mixed 47629 47699 := mixed_join (b:=47657) h0_6 h6_12
private theorem h12_13 : Mixed 47699 47700 := r47699
private theorem h13_14 : Mixed 47700 47701 := g47699
private theorem h14_15 : Mixed 47701 47702 := r47701
private theorem h13_15 : Mixed 47700 47702 := mixed_join (b:=47701) h13_14 h14_15
private theorem h12_15 : Mixed 47699 47702 := mixed_join (b:=47700) h12_13 h13_15
private theorem h15_16 : Mixed 47702 47711 := g47701
private theorem h16_17 : Mixed 47711 47712 := r47711
private theorem h17_18 : Mixed 47712 47713 := g47711
private theorem h16_18 : Mixed 47711 47713 := mixed_join (b:=47712) h16_17 h17_18
private theorem h15_18 : Mixed 47702 47713 := mixed_join (b:=47711) h15_16 h16_18
private theorem h12_18 : Mixed 47699 47713 := mixed_join (b:=47702) h12_15 h15_18
private theorem h18_19 : Mixed 47713 47714 := r47713
private theorem h19_20 : Mixed 47714 47717 := g47713
private theorem h20_21 : Mixed 47717 47718 := r47717
private theorem h19_21 : Mixed 47714 47718 := mixed_join (b:=47717) h19_20 h20_21
private theorem h18_21 : Mixed 47713 47718 := mixed_join (b:=47714) h18_19 h19_21
private theorem h21_22 : Mixed 47718 47737 := g47717
private theorem h22_23 : Mixed 47737 47738 := r47737
private theorem h23_24 : Mixed 47738 47741 := g47737
private theorem h22_24 : Mixed 47737 47741 := mixed_join (b:=47738) h22_23 h23_24
private theorem h21_24 : Mixed 47718 47741 := mixed_join (b:=47737) h21_22 h22_24
private theorem h18_24 : Mixed 47713 47741 := mixed_join (b:=47718) h18_21 h21_24
private theorem h12_24 : Mixed 47699 47741 := mixed_join (b:=47713) h12_18 h18_24
private theorem h0_24 : Mixed 47629 47741 := mixed_join (b:=47699) h0_12 h12_24
private theorem h24_25 : Mixed 47741 47742 := r47741
private theorem h25_26 : Mixed 47742 47743 := g47741
private theorem h26_27 : Mixed 47743 47744 := r47743
private theorem h25_27 : Mixed 47742 47744 := mixed_join (b:=47743) h25_26 h26_27
private theorem h24_27 : Mixed 47741 47744 := mixed_join (b:=47742) h24_25 h25_27
private theorem h27_28 : Mixed 47744 47777 := g47743
private theorem h28_29 : Mixed 47777 47778 := r47777
private theorem h29_30 : Mixed 47778 47779 := g47777
private theorem h28_30 : Mixed 47777 47779 := mixed_join (b:=47778) h28_29 h29_30
private theorem h27_30 : Mixed 47744 47779 := mixed_join (b:=47777) h27_28 h28_30
private theorem h24_30 : Mixed 47741 47779 := mixed_join (b:=47744) h24_27 h27_30
private theorem h30_31 : Mixed 47779 47780 := r47779
private theorem h31_32 : Mixed 47780 47791 := g47779
private theorem h32_33 : Mixed 47791 47792 := r47791
private theorem h31_33 : Mixed 47780 47792 := mixed_join (b:=47791) h31_32 h32_33
private theorem h30_33 : Mixed 47779 47792 := mixed_join (b:=47780) h30_31 h31_33
private theorem h33_34 : Mixed 47792 47797 := g47791
private theorem h34_35 : Mixed 47797 47798 := r47797
private theorem h35_36 : Mixed 47798 47807 := g47797
private theorem h34_36 : Mixed 47797 47807 := mixed_join (b:=47798) h34_35 h35_36
private theorem h33_36 : Mixed 47792 47807 := mixed_join (b:=47797) h33_34 h34_36
private theorem h30_36 : Mixed 47779 47807 := mixed_join (b:=47792) h30_33 h33_36
private theorem h24_36 : Mixed 47741 47807 := mixed_join (b:=47779) h24_30 h30_36
private theorem h36_37 : Mixed 47807 47808 := r47807
private theorem h37_38 : Mixed 47808 47809 := g47807
private theorem h38_39 : Mixed 47809 47810 := r47809
private theorem h37_39 : Mixed 47808 47810 := mixed_join (b:=47809) h37_38 h38_39
private theorem h36_39 : Mixed 47807 47810 := mixed_join (b:=47808) h36_37 h37_39
private theorem h39_40 : Mixed 47810 47819 := g47809
private theorem h40_41 : Mixed 47819 47820 := r47819
private theorem h41_42 : Mixed 47820 47837 := g47819
private theorem h40_42 : Mixed 47819 47837 := mixed_join (b:=47820) h40_41 h41_42
private theorem h39_42 : Mixed 47810 47837 := mixed_join (b:=47819) h39_40 h40_42
private theorem h36_42 : Mixed 47807 47837 := mixed_join (b:=47810) h36_39 h39_42
private theorem h42_43 : Mixed 47837 47838 := r47837
private theorem h43_44 : Mixed 47838 47843 := g47837
private theorem h44_45 : Mixed 47843 47844 := r47843
private theorem h43_45 : Mixed 47838 47844 := mixed_join (b:=47843) h43_44 h44_45
private theorem h42_45 : Mixed 47837 47844 := mixed_join (b:=47838) h42_43 h43_45
private theorem h45_46 : Mixed 47844 47857 := g47843
private theorem h46_47 : Mixed 47857 47858 := r47857
private theorem h47_48 : Mixed 47858 47869 := g47857
private theorem h46_48 : Mixed 47857 47869 := mixed_join (b:=47858) h46_47 h47_48
private theorem h45_48 : Mixed 47844 47869 := mixed_join (b:=47857) h45_46 h46_48
private theorem h42_48 : Mixed 47837 47869 := mixed_join (b:=47844) h42_45 h45_48
private theorem h36_48 : Mixed 47807 47869 := mixed_join (b:=47837) h36_42 h42_48
private theorem h24_48 : Mixed 47741 47869 := mixed_join (b:=47807) h24_36 h36_48
private theorem h0_48 : Mixed 47629 47869 := mixed_join (b:=47741) h0_24 h24_48
private theorem h48_49 : Mixed 47869 47870 := r47869
private theorem h49_50 : Mixed 47870 47881 := g47869
private theorem h50_51 : Mixed 47881 47882 := r47881
private theorem h49_51 : Mixed 47870 47882 := mixed_join (b:=47881) h49_50 h50_51
private theorem h48_51 : Mixed 47869 47882 := mixed_join (b:=47870) h48_49 h49_51
private theorem h51_52 : Mixed 47882 47903 := g47881
private theorem h52_53 : Mixed 47903 47904 := r47903
private theorem h53_54 : Mixed 47904 47911 := g47903
private theorem h52_54 : Mixed 47903 47911 := mixed_join (b:=47904) h52_53 h53_54
private theorem h51_54 : Mixed 47882 47911 := mixed_join (b:=47903) h51_52 h52_54
private theorem h48_54 : Mixed 47869 47911 := mixed_join (b:=47882) h48_51 h51_54
private theorem h54_55 : Mixed 47911 47912 := r47911
private theorem h55_56 : Mixed 47912 47917 := g47911
private theorem h56_57 : Mixed 47917 47918 := r47917
private theorem h55_57 : Mixed 47912 47918 := mixed_join (b:=47917) h55_56 h56_57
private theorem h54_57 : Mixed 47911 47918 := mixed_join (b:=47912) h54_55 h55_57
private theorem h57_58 : Mixed 47918 47933 := g47917
private theorem h58_59 : Mixed 47933 47934 := r47933
private theorem h59_60 : Mixed 47934 47939 := g47933
private theorem h58_60 : Mixed 47933 47939 := mixed_join (b:=47934) h58_59 h59_60
private theorem h57_60 : Mixed 47918 47939 := mixed_join (b:=47933) h57_58 h58_60
private theorem h54_60 : Mixed 47911 47939 := mixed_join (b:=47918) h54_57 h57_60
private theorem h48_60 : Mixed 47869 47939 := mixed_join (b:=47911) h48_54 h54_60
private theorem h60_61 : Mixed 47939 47940 := r47939
private theorem h61_62 : Mixed 47940 47947 := g47939
private theorem h62_63 : Mixed 47947 47948 := r47947
private theorem h61_63 : Mixed 47940 47948 := mixed_join (b:=47947) h61_62 h62_63
private theorem h60_63 : Mixed 47939 47948 := mixed_join (b:=47940) h60_61 h61_63
private theorem h63_64 : Mixed 47948 47951 := g47947
private theorem h64_65 : Mixed 47951 47952 := r47951
private theorem h65_66 : Mixed 47952 47963 := g47951
private theorem h64_66 : Mixed 47951 47963 := mixed_join (b:=47952) h64_65 h65_66
private theorem h63_66 : Mixed 47948 47963 := mixed_join (b:=47951) h63_64 h64_66
private theorem h60_66 : Mixed 47939 47963 := mixed_join (b:=47948) h60_63 h63_66
private theorem h66_67 : Mixed 47963 47964 := r47963
private theorem h67_68 : Mixed 47964 47969 := g47963
private theorem h68_69 : Mixed 47969 47970 := r47969
private theorem h67_69 : Mixed 47964 47970 := mixed_join (b:=47969) h67_68 h68_69
private theorem h66_69 : Mixed 47963 47970 := mixed_join (b:=47964) h66_67 h67_69
private theorem h69_70 : Mixed 47970 47977 := g47969
private theorem h70_71 : Mixed 47977 47978 := r47977
private theorem h71_72 : Mixed 47978 47981 := g47977
private theorem h70_72 : Mixed 47977 47981 := mixed_join (b:=47978) h70_71 h71_72
private theorem h69_72 : Mixed 47970 47981 := mixed_join (b:=47977) h69_70 h70_72
private theorem h66_72 : Mixed 47963 47981 := mixed_join (b:=47970) h66_69 h69_72
private theorem h60_72 : Mixed 47939 47981 := mixed_join (b:=47963) h60_66 h66_72
private theorem h48_72 : Mixed 47869 47981 := mixed_join (b:=47939) h48_60 h60_72
private theorem h72_73 : Mixed 47981 47982 := r47981
private theorem h73_74 : Mixed 47982 48017 := g47981
private theorem h74_75 : Mixed 48017 48018 := r48017
private theorem h73_75 : Mixed 47982 48018 := mixed_join (b:=48017) h73_74 h74_75
private theorem h72_75 : Mixed 47981 48018 := mixed_join (b:=47982) h72_73 h73_75
private theorem h75_76 : Mixed 48018 48023 := g48017
private theorem h76_77 : Mixed 48023 48024 := r48023
private theorem h77_78 : Mixed 48024 48029 := g48023
private theorem h76_78 : Mixed 48023 48029 := mixed_join (b:=48024) h76_77 h77_78
private theorem h75_78 : Mixed 48018 48029 := mixed_join (b:=48023) h75_76 h76_78
private theorem h72_78 : Mixed 47981 48029 := mixed_join (b:=48018) h72_75 h75_78
private theorem h78_79 : Mixed 48029 48030 := r48029
private theorem h79_80 : Mixed 48030 48049 := g48029
private theorem h80_81 : Mixed 48049 48050 := r48049
private theorem h79_81 : Mixed 48030 48050 := mixed_join (b:=48049) h79_80 h80_81
private theorem h78_81 : Mixed 48029 48050 := mixed_join (b:=48030) h78_79 h79_81
private theorem h81_82 : Mixed 48050 48073 := g48049
private theorem h82_83 : Mixed 48073 48074 := r48073
private theorem h83_84 : Mixed 48074 48079 := g48073
private theorem h82_84 : Mixed 48073 48079 := mixed_join (b:=48074) h82_83 h83_84
private theorem h81_84 : Mixed 48050 48079 := mixed_join (b:=48073) h81_82 h82_84
private theorem h78_84 : Mixed 48029 48079 := mixed_join (b:=48050) h78_81 h81_84
private theorem h72_84 : Mixed 47981 48079 := mixed_join (b:=48029) h72_78 h78_84
private theorem h84_85 : Mixed 48079 48080 := r48079
private theorem h85_86 : Mixed 48080 48091 := g48079
private theorem h86_87 : Mixed 48091 48092 := r48091
private theorem h85_87 : Mixed 48080 48092 := mixed_join (b:=48091) h85_86 h86_87
private theorem h84_87 : Mixed 48079 48092 := mixed_join (b:=48080) h84_85 h85_87
private theorem h87_88 : Mixed 48092 48109 := g48091
private theorem h88_89 : Mixed 48109 48110 := r48109
private theorem h89_90 : Mixed 48110 48119 := g48109
private theorem h88_90 : Mixed 48109 48119 := mixed_join (b:=48110) h88_89 h89_90
private theorem h87_90 : Mixed 48092 48119 := mixed_join (b:=48109) h87_88 h88_90
private theorem h84_90 : Mixed 48079 48119 := mixed_join (b:=48092) h84_87 h87_90
private theorem h90_91 : Mixed 48119 48120 := r48119
private theorem h91_92 : Mixed 48120 48121 := g48119
private theorem h92_93 : Mixed 48121 48122 := r48121
private theorem h91_93 : Mixed 48120 48122 := mixed_join (b:=48121) h91_92 h92_93
private theorem h90_93 : Mixed 48119 48122 := mixed_join (b:=48120) h90_91 h91_93
private theorem h93_94 : Mixed 48122 48131 := g48121
private theorem h94_95 : Mixed 48131 48132 := r48131
private theorem h95_96 : Mixed 48132 48157 := g48131
private theorem h94_96 : Mixed 48131 48157 := mixed_join (b:=48132) h94_95 h95_96
private theorem h93_96 : Mixed 48122 48157 := mixed_join (b:=48131) h93_94 h94_96
private theorem h90_96 : Mixed 48119 48157 := mixed_join (b:=48122) h90_93 h93_96
private theorem h84_96 : Mixed 48079 48157 := mixed_join (b:=48119) h84_90 h90_96
private theorem h72_96 : Mixed 47981 48157 := mixed_join (b:=48079) h72_84 h84_96
private theorem h48_96 : Mixed 47869 48157 := mixed_join (b:=47981) h48_72 h72_96
private theorem h0_96 : Mixed 47629 48157 := mixed_join (b:=47869) h0_48 h48_96
public theorem rows : Mixed 47629 48157 := h0_96
end ButheNumeric.Rect.RectGroup104
