module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup041
private theorem s16453x0_1 : Sum (candidate 16453) 1 192 (-2433) := checked (by decide +kernel)
private theorem s16453x1_2 : Sum (candidate 16453) 193 132 1190 := checked (by decide +kernel)
private theorem s16453x0_2 : Sum (candidate 16453) 1 324 (-1243) := join (a:=1) (n:=192) (m:=132) (z:=(-2433)) (w:=1190) s16453x0_1 s16453x1_2
private theorem p16453x0_1 : Sum (page 16453) 0 32 55985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16453x1_2 : Sum (page 16453) 32 32 (-45121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16453x2_3 : Sum (page 16453) 64 32 (-57642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16453x1_3 : Sum (page 16453) 32 64 (-102763) := join (a:=32) (n:=32) (m:=32) (z:=(-45121)) (w:=(-57642)) p16453x1_2 p16453x2_3
private theorem p16453x0_3 : Sum (page 16453) 0 96 (-46778) := join (a:=0) (n:=32) (m:=64) (z:=55985) (w:=(-102763)) p16453x0_1 p16453x1_3
private theorem p16453x3_4 : Sum (page 16453) 96 32 40821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16453x4_5 : Sum (page 16453) 128 32 6039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16453x5_6 : Sum (page 16453) 160 23 8614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16453x4_6 : Sum (page 16453) 128 55 14653 := join (a:=128) (n:=32) (m:=23) (z:=6039) (w:=8614) p16453x4_5 p16453x5_6
private theorem p16453x3_6 : Sum (page 16453) 96 87 55474 := join (a:=96) (n:=32) (m:=55) (z:=40821) (w:=14653) p16453x3_4 p16453x4_6
private theorem p16453x0_6 : Sum (page 16453) 0 183 8696 := join (a:=0) (n:=96) (m:=87) (z:=(-46778)) (w:=55474) p16453x0_3 p16453x3_6
private theorem r16453 : Mixed 16453 16454 := rect_one (certify (K:=324) (blocks:=183) (s:=(-1243)) (t:=8696) (by decide +kernel) s16453x0_2 p16453x0_6 (by decide +kernel))
private theorem g16453 : Mixed 16454 16477 := from_sparse (skip_interval (n:=23) (w:=0x103202018200e0215810060202840ca0204810da02038200602) (by decide +kernel))
private theorem s16477x0_1 : Sum (candidate 16477) 1 192 (-2399) := checked (by decide +kernel)
private theorem s16477x1_2 : Sum (candidate 16477) 193 131 972 := checked (by decide +kernel)
private theorem s16477x0_2 : Sum (candidate 16477) 1 323 (-1427) := join (a:=1) (n:=192) (m:=131) (z:=(-2399)) (w:=972) s16477x0_1 s16477x1_2
private theorem p16477x0_1 : Sum (page 16477) 0 32 55906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16477x1_2 : Sum (page 16477) 32 32 (-45062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16477x2_3 : Sum (page 16477) 64 32 (-57494) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16477x1_3 : Sum (page 16477) 32 64 (-102556) := join (a:=32) (n:=32) (m:=32) (z:=(-45062)) (w:=(-57494)) p16477x1_2 p16477x2_3
private theorem p16477x0_3 : Sum (page 16477) 0 96 (-46650) := join (a:=0) (n:=32) (m:=64) (z:=55906) (w:=(-102556)) p16477x0_1 p16477x1_3
private theorem p16477x3_4 : Sum (page 16477) 96 32 40846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16477x4_5 : Sum (page 16477) 128 32 6076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16477x5_6 : Sum (page 16477) 160 23 8585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16477x4_6 : Sum (page 16477) 128 55 14661 := join (a:=128) (n:=32) (m:=23) (z:=6076) (w:=8585) p16477x4_5 p16477x5_6
private theorem p16477x3_6 : Sum (page 16477) 96 87 55507 := join (a:=96) (n:=32) (m:=55) (z:=40846) (w:=14661) p16477x3_4 p16477x4_6
private theorem p16477x0_6 : Sum (page 16477) 0 183 8857 := join (a:=0) (n:=96) (m:=87) (z:=(-46650)) (w:=55507) p16477x0_3 p16477x3_6
private theorem r16477 : Mixed 16477 16478 := rect_one (certify (K:=323) (blocks:=183) (s:=(-1427)) (t:=8857) (by decide +kernel) s16477x0_2 p16477x0_6 (by decide +kernel))
private theorem g16477 : Mixed 16478 16481 := from_sparse (skip_interval (n:=3) (w:=0x801202) (by decide +kernel))
private theorem s16481x0_1 : Sum (candidate 16481) 1 192 (-2414) := checked (by decide +kernel)
private theorem s16481x1_2 : Sum (candidate 16481) 193 131 1015 := checked (by decide +kernel)
private theorem s16481x0_2 : Sum (candidate 16481) 1 323 (-1399) := join (a:=1) (n:=192) (m:=131) (z:=(-2414)) (w:=1015) s16481x0_1 s16481x1_2
private theorem p16481x0_1 : Sum (page 16481) 0 32 55874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16481x1_2 : Sum (page 16481) 32 32 (-45071) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16481x2_3 : Sum (page 16481) 64 32 (-57537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16481x1_3 : Sum (page 16481) 32 64 (-102608) := join (a:=32) (n:=32) (m:=32) (z:=(-45071)) (w:=(-57537)) p16481x1_2 p16481x2_3
private theorem p16481x0_3 : Sum (page 16481) 0 96 (-46734) := join (a:=0) (n:=32) (m:=64) (z:=55874) (w:=(-102608)) p16481x0_1 p16481x1_3
private theorem p16481x3_4 : Sum (page 16481) 96 32 40805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16481x4_5 : Sum (page 16481) 128 32 6149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16481x5_6 : Sum (page 16481) 160 23 8609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16481x4_6 : Sum (page 16481) 128 55 14758 := join (a:=128) (n:=32) (m:=23) (z:=6149) (w:=8609) p16481x4_5 p16481x5_6
private theorem p16481x3_6 : Sum (page 16481) 96 87 55563 := join (a:=96) (n:=32) (m:=55) (z:=40805) (w:=14758) p16481x3_4 p16481x4_6
private theorem p16481x0_6 : Sum (page 16481) 0 183 8829 := join (a:=0) (n:=96) (m:=87) (z:=(-46734)) (w:=55563) p16481x0_3 p16481x3_6
private theorem r16481 : Mixed 16481 16482 := rect_one (certify (K:=323) (blocks:=183) (s:=(-1399)) (t:=8829) (by decide +kernel) s16481x0_2 p16481x0_6 (by decide +kernel))
private theorem g16481 : Mixed 16482 16487 := from_sparse (skip_interval (n:=5) (w:=0x2018106a02) (by decide +kernel))
private theorem s16487x0_1 : Sum (candidate 16487) 1 192 (-2395) := checked (by decide +kernel)
private theorem s16487x1_2 : Sum (candidate 16487) 193 131 1106 := checked (by decide +kernel)
private theorem s16487x0_2 : Sum (candidate 16487) 1 323 (-1289) := join (a:=1) (n:=192) (m:=131) (z:=(-2395)) (w:=1106) s16487x0_1 s16487x1_2
private theorem p16487x0_1 : Sum (page 16487) 0 32 55864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16487x1_2 : Sum (page 16487) 32 32 (-45024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16487x2_3 : Sum (page 16487) 64 32 (-57516) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16487x1_3 : Sum (page 16487) 32 64 (-102540) := join (a:=32) (n:=32) (m:=32) (z:=(-45024)) (w:=(-57516)) p16487x1_2 p16487x2_3
private theorem p16487x0_3 : Sum (page 16487) 0 96 (-46676) := join (a:=0) (n:=32) (m:=64) (z:=55864) (w:=(-102540)) p16487x0_1 p16487x1_3
private theorem p16487x3_4 : Sum (page 16487) 96 32 40786 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16487x4_5 : Sum (page 16487) 128 32 6053 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16487x5_6 : Sum (page 16487) 160 23 8556 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16487x4_6 : Sum (page 16487) 128 55 14609 := join (a:=128) (n:=32) (m:=23) (z:=6053) (w:=8556) p16487x4_5 p16487x5_6
private theorem p16487x3_6 : Sum (page 16487) 96 87 55395 := join (a:=96) (n:=32) (m:=55) (z:=40786) (w:=14609) p16487x3_4 p16487x4_6
private theorem p16487x0_6 : Sum (page 16487) 0 183 8719 := join (a:=0) (n:=96) (m:=87) (z:=(-46676)) (w:=55395) p16487x0_3 p16487x3_6
private theorem r16487 : Mixed 16487 16488 := rect_one (certify (K:=323) (blocks:=183) (s:=(-1289)) (t:=8719) (by decide +kernel) s16487x0_2 p16487x0_6 (by decide +kernel))
private theorem g16487 : Mixed 16488 16493 := from_sparse (skip_interval (n:=5) (w:=0x4018081608) (by decide +kernel))
private theorem s16493x0_1 : Sum (candidate 16493) 1 192 (-2416) := checked (by decide +kernel)
private theorem s16493x1_2 : Sum (candidate 16493) 193 131 1069 := checked (by decide +kernel)
private theorem s16493x0_2 : Sum (candidate 16493) 1 323 (-1347) := join (a:=1) (n:=192) (m:=131) (z:=(-2416)) (w:=1069) s16493x0_1 s16493x1_2
private theorem p16493x0_1 : Sum (page 16493) 0 32 55868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16493x1_2 : Sum (page 16493) 32 32 (-45063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16493x2_3 : Sum (page 16493) 64 32 (-57374) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16493x1_3 : Sum (page 16493) 32 64 (-102437) := join (a:=32) (n:=32) (m:=32) (z:=(-45063)) (w:=(-57374)) p16493x1_2 p16493x2_3
private theorem p16493x0_3 : Sum (page 16493) 0 96 (-46569) := join (a:=0) (n:=32) (m:=64) (z:=55868) (w:=(-102437)) p16493x0_1 p16493x1_3
private theorem p16493x3_4 : Sum (page 16493) 96 32 40766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16493x4_5 : Sum (page 16493) 128 32 5999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16493x5_6 : Sum (page 16493) 160 23 8581 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16493x4_6 : Sum (page 16493) 128 55 14580 := join (a:=128) (n:=32) (m:=23) (z:=5999) (w:=8581) p16493x4_5 p16493x5_6
private theorem p16493x3_6 : Sum (page 16493) 96 87 55346 := join (a:=96) (n:=32) (m:=55) (z:=40766) (w:=14580) p16493x3_4 p16493x4_6
private theorem p16493x0_6 : Sum (page 16493) 0 183 8777 := join (a:=0) (n:=96) (m:=87) (z:=(-46569)) (w:=55346) p16493x0_3 p16493x3_6
private theorem r16493 : Mixed 16493 16494 := rect_one (certify (K:=323) (blocks:=183) (s:=(-1347)) (t:=8777) (by decide +kernel) s16493x0_2 p16493x0_6 (by decide +kernel))
private theorem g16493 : Mixed 16494 16519 := from_sparse (skip_interval (n:=25) (w:=0x229810120218a0016020181022020282006020e8100e020d8400a02) (by decide +kernel))
private theorem s16519x0_1 : Sum (candidate 16519) 1 192 (-2178) := checked (by decide +kernel)
private theorem s16519x1_2 : Sum (candidate 16519) 193 131 860 := checked (by decide +kernel)
private theorem s16519x0_2 : Sum (candidate 16519) 1 323 (-1318) := join (a:=1) (n:=192) (m:=131) (z:=(-2178)) (w:=860) s16519x0_1 s16519x1_2
private theorem p16519x0_1 : Sum (page 16519) 0 32 55727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16519x1_2 : Sum (page 16519) 32 32 (-44893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16519x2_3 : Sum (page 16519) 64 32 (-57388) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16519x1_3 : Sum (page 16519) 32 64 (-102281) := join (a:=32) (n:=32) (m:=32) (z:=(-44893)) (w:=(-57388)) p16519x1_2 p16519x2_3
private theorem p16519x0_3 : Sum (page 16519) 0 96 (-46554) := join (a:=0) (n:=32) (m:=64) (z:=55727) (w:=(-102281)) p16519x0_1 p16519x1_3
private theorem p16519x3_4 : Sum (page 16519) 96 32 40696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16519x4_5 : Sum (page 16519) 128 32 6094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16519x5_6 : Sum (page 16519) 160 23 8512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16519x4_6 : Sum (page 16519) 128 55 14606 := join (a:=128) (n:=32) (m:=23) (z:=6094) (w:=8512) p16519x4_5 p16519x5_6
private theorem p16519x3_6 : Sum (page 16519) 96 87 55302 := join (a:=96) (n:=32) (m:=55) (z:=40696) (w:=14606) p16519x3_4 p16519x4_6
private theorem p16519x0_6 : Sum (page 16519) 0 183 8748 := join (a:=0) (n:=96) (m:=87) (z:=(-46554)) (w:=55302) p16519x0_3 p16519x3_6
private theorem r16519 : Mixed 16519 16520 := rect_one (certify (K:=323) (blocks:=183) (s:=(-1318)) (t:=8748) (by decide +kernel) s16519x0_2 p16519x0_6 (by decide +kernel))
private theorem g16519 : Mixed 16520 16529 := from_sparse (skip_interval (n:=9) (w:=0x10018083204068080608) (by decide +kernel))
private theorem s16529x0_1 : Sum (candidate 16529) 1 192 (-2416) := checked (by decide +kernel)
private theorem s16529x1_2 : Sum (candidate 16529) 193 130 1045 := checked (by decide +kernel)
private theorem s16529x0_2 : Sum (candidate 16529) 1 322 (-1371) := join (a:=1) (n:=192) (m:=130) (z:=(-2416)) (w:=1045) s16529x0_1 s16529x1_2
private theorem p16529x0_1 : Sum (page 16529) 0 32 55702 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16529x1_2 : Sum (page 16529) 32 32 (-44951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16529x2_3 : Sum (page 16529) 64 32 (-57284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16529x1_3 : Sum (page 16529) 32 64 (-102235) := join (a:=32) (n:=32) (m:=32) (z:=(-44951)) (w:=(-57284)) p16529x1_2 p16529x2_3
private theorem p16529x0_3 : Sum (page 16529) 0 96 (-46533) := join (a:=0) (n:=32) (m:=64) (z:=55702) (w:=(-102235)) p16529x0_1 p16529x1_3
private theorem p16529x3_4 : Sum (page 16529) 96 32 40739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16529x4_5 : Sum (page 16529) 128 32 6018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16529x5_6 : Sum (page 16529) 160 23 8554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16529x4_6 : Sum (page 16529) 128 55 14572 := join (a:=128) (n:=32) (m:=23) (z:=6018) (w:=8554) p16529x4_5 p16529x5_6
private theorem p16529x3_6 : Sum (page 16529) 96 87 55311 := join (a:=96) (n:=32) (m:=55) (z:=40739) (w:=14572) p16529x3_4 p16529x4_6
private theorem p16529x0_6 : Sum (page 16529) 0 183 8778 := join (a:=0) (n:=96) (m:=87) (z:=(-46533)) (w:=55311) p16529x0_3 p16529x3_6
private theorem r16529 : Mixed 16529 16530 := rect_one (certify (K:=322) (blocks:=183) (s:=(-1371)) (t:=8778) (by decide +kernel) s16529x0_2 p16529x0_6 (by decide +kernel))
private theorem g16529 : Mixed 16530 16547 := from_sparse (skip_interval (n:=17) (w:=0x2018808e020381006020b8200a02048107a02) (by decide +kernel))
private theorem s16547x0_1 : Sum (candidate 16547) 1 192 (-2420) := checked (by decide +kernel)
private theorem s16547x1_2 : Sum (candidate 16547) 193 130 1126 := checked (by decide +kernel)
private theorem s16547x0_2 : Sum (candidate 16547) 1 322 (-1294) := join (a:=1) (n:=192) (m:=130) (z:=(-2420)) (w:=1126) s16547x0_1 s16547x1_2
private theorem p16547x0_1 : Sum (page 16547) 0 32 55679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16547x1_2 : Sum (page 16547) 32 32 (-44885) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16547x2_3 : Sum (page 16547) 64 32 (-57277) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16547x1_3 : Sum (page 16547) 32 64 (-102162) := join (a:=32) (n:=32) (m:=32) (z:=(-44885)) (w:=(-57277)) p16547x1_2 p16547x2_3
private theorem p16547x0_3 : Sum (page 16547) 0 96 (-46483) := join (a:=0) (n:=32) (m:=64) (z:=55679) (w:=(-102162)) p16547x0_1 p16547x1_3
private theorem p16547x3_4 : Sum (page 16547) 96 32 40588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16547x4_5 : Sum (page 16547) 128 32 6004 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16547x5_6 : Sum (page 16547) 160 23 8592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16547x4_6 : Sum (page 16547) 128 55 14596 := join (a:=128) (n:=32) (m:=23) (z:=6004) (w:=8592) p16547x4_5 p16547x5_6
private theorem p16547x3_6 : Sum (page 16547) 96 87 55184 := join (a:=96) (n:=32) (m:=55) (z:=40588) (w:=14596) p16547x3_4 p16547x4_6
private theorem p16547x0_6 : Sum (page 16547) 0 183 8701 := join (a:=0) (n:=96) (m:=87) (z:=(-46483)) (w:=55184) p16547x0_3 p16547x3_6
private theorem r16547 : Mixed 16547 16548 := rect_one (certify (K:=322) (blocks:=183) (s:=(-1294)) (t:=8701) (by decide +kernel) s16547x0_2 p16547x0_6 (by decide +kernel))
private theorem g16547 : Mixed 16548 16553 := from_sparse (skip_interval (n:=5) (w:=0x80d8081a04) (by decide +kernel))
private theorem s16553x0_1 : Sum (candidate 16553) 1 192 (-2292) := checked (by decide +kernel)
private theorem s16553x1_2 : Sum (candidate 16553) 193 130 941 := checked (by decide +kernel)
private theorem s16553x0_2 : Sum (candidate 16553) 1 322 (-1351) := join (a:=1) (n:=192) (m:=130) (z:=(-2292)) (w:=941) s16553x0_1 s16553x1_2
private theorem p16553x0_1 : Sum (page 16553) 0 32 55670 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16553x1_2 : Sum (page 16553) 32 32 (-44829) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16553x2_3 : Sum (page 16553) 64 32 (-57231) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16553x1_3 : Sum (page 16553) 32 64 (-102060) := join (a:=32) (n:=32) (m:=32) (z:=(-44829)) (w:=(-57231)) p16553x1_2 p16553x2_3
private theorem p16553x0_3 : Sum (page 16553) 0 96 (-46390) := join (a:=0) (n:=32) (m:=64) (z:=55670) (w:=(-102060)) p16553x0_1 p16553x1_3
private theorem p16553x3_4 : Sum (page 16553) 96 32 40603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16553x4_5 : Sum (page 16553) 128 32 6012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16553x5_6 : Sum (page 16553) 160 23 8533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16553x4_6 : Sum (page 16553) 128 55 14545 := join (a:=128) (n:=32) (m:=23) (z:=6012) (w:=8533) p16553x4_5 p16553x5_6
private theorem p16553x3_6 : Sum (page 16553) 96 87 55148 := join (a:=96) (n:=32) (m:=55) (z:=40603) (w:=14545) p16553x3_4 p16553x4_6
private theorem p16553x0_6 : Sum (page 16553) 0 183 8758 := join (a:=0) (n:=96) (m:=87) (z:=(-46390)) (w:=55148) p16553x0_3 p16553x3_6
private theorem r16553 : Mixed 16553 16554 := rect_one (certify (K:=322) (blocks:=183) (s:=(-1351)) (t:=8758) (by decide +kernel) s16553x0_2 p16553x0_6 (by decide +kernel))
private theorem g16553 : Mixed 16554 16561 := from_sparse (skip_interval (n:=7) (w:=0x403a02018100a02) (by decide +kernel))
private theorem s16561x0_1 : Sum (candidate 16561) 1 192 (-2238) := checked (by decide +kernel)
private theorem s16561x1_2 : Sum (candidate 16561) 193 130 950 := checked (by decide +kernel)
private theorem s16561x0_2 : Sum (candidate 16561) 1 322 (-1288) := join (a:=1) (n:=192) (m:=130) (z:=(-2238)) (w:=950) s16561x0_1 s16561x1_2
private theorem p16561x0_1 : Sum (page 16561) 0 32 55596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16561x1_2 : Sum (page 16561) 32 32 (-44820) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16561x2_3 : Sum (page 16561) 64 32 (-57245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16561x1_3 : Sum (page 16561) 32 64 (-102065) := join (a:=32) (n:=32) (m:=32) (z:=(-44820)) (w:=(-57245)) p16561x1_2 p16561x2_3
private theorem p16561x0_3 : Sum (page 16561) 0 96 (-46469) := join (a:=0) (n:=32) (m:=64) (z:=55596) (w:=(-102065)) p16561x0_1 p16561x1_3
private theorem p16561x3_4 : Sum (page 16561) 96 32 40621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16561x4_5 : Sum (page 16561) 128 32 6023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16561x5_6 : Sum (page 16561) 160 23 8520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16561x4_6 : Sum (page 16561) 128 55 14543 := join (a:=128) (n:=32) (m:=23) (z:=6023) (w:=8520) p16561x4_5 p16561x5_6
private theorem p16561x3_6 : Sum (page 16561) 96 87 55164 := join (a:=96) (n:=32) (m:=55) (z:=40621) (w:=14543) p16561x3_4 p16561x4_6
private theorem p16561x0_6 : Sum (page 16561) 0 183 8695 := join (a:=0) (n:=96) (m:=87) (z:=(-46469)) (w:=55164) p16561x0_3 p16561x3_6
private theorem r16561 : Mixed 16561 16562 := rect_one (certify (K:=322) (blocks:=183) (s:=(-1288)) (t:=8695) (by decide +kernel) s16561x0_2 p16561x0_6 (by decide +kernel))
private theorem g16561 : Mixed 16562 16567 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s16567x0_1 : Sum (candidate 16567) 1 192 (-2190) := checked (by decide +kernel)
private theorem s16567x1_2 : Sum (candidate 16567) 193 130 914 := checked (by decide +kernel)
private theorem s16567x0_2 : Sum (candidate 16567) 1 322 (-1276) := join (a:=1) (n:=192) (m:=130) (z:=(-2190)) (w:=914) s16567x0_1 s16567x1_2
private theorem p16567x0_1 : Sum (page 16567) 0 32 55599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16567x1_2 : Sum (page 16567) 32 32 (-44822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16567x2_3 : Sum (page 16567) 64 32 (-57210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16567x1_3 : Sum (page 16567) 32 64 (-102032) := join (a:=32) (n:=32) (m:=32) (z:=(-44822)) (w:=(-57210)) p16567x1_2 p16567x2_3
private theorem p16567x0_3 : Sum (page 16567) 0 96 (-46433) := join (a:=0) (n:=32) (m:=64) (z:=55599) (w:=(-102032)) p16567x0_1 p16567x1_3
private theorem p16567x3_4 : Sum (page 16567) 96 32 40582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16567x4_5 : Sum (page 16567) 128 32 6055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16567x5_6 : Sum (page 16567) 160 23 8479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16567x4_6 : Sum (page 16567) 128 55 14534 := join (a:=128) (n:=32) (m:=23) (z:=6055) (w:=8479) p16567x4_5 p16567x5_6
private theorem p16567x3_6 : Sum (page 16567) 96 87 55116 := join (a:=96) (n:=32) (m:=55) (z:=40582) (w:=14534) p16567x3_4 p16567x4_6
private theorem p16567x0_6 : Sum (page 16567) 0 183 8683 := join (a:=0) (n:=96) (m:=87) (z:=(-46433)) (w:=55116) p16567x0_3 p16567x3_6
private theorem r16567 : Mixed 16567 16568 := rect_one (certify (K:=322) (blocks:=183) (s:=(-1276)) (t:=8683) (by decide +kernel) s16567x0_2 p16567x0_6 (by decide +kernel))
private theorem g16567 : Mixed 16568 16573 := from_sparse (skip_interval (n:=5) (w:=0x4248081208) (by decide +kernel))
private theorem s16573x0_1 : Sum (candidate 16573) 1 192 (-2100) := checked (by decide +kernel)
private theorem s16573x1_2 : Sum (candidate 16573) 193 129 774 := checked (by decide +kernel)
private theorem s16573x0_2 : Sum (candidate 16573) 1 321 (-1326) := join (a:=1) (n:=192) (m:=129) (z:=(-2100)) (w:=774) s16573x0_1 s16573x1_2
private theorem p16573x0_1 : Sum (page 16573) 0 32 55559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16573x1_2 : Sum (page 16573) 32 32 (-44742) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16573x2_3 : Sum (page 16573) 64 32 (-57182) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16573x1_3 : Sum (page 16573) 32 64 (-101924) := join (a:=32) (n:=32) (m:=32) (z:=(-44742)) (w:=(-57182)) p16573x1_2 p16573x2_3
private theorem p16573x0_3 : Sum (page 16573) 0 96 (-46365) := join (a:=0) (n:=32) (m:=64) (z:=55559) (w:=(-101924)) p16573x0_1 p16573x1_3
private theorem p16573x3_4 : Sum (page 16573) 96 32 40569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16573x4_5 : Sum (page 16573) 128 32 5987 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16573x5_6 : Sum (page 16573) 160 23 8519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16573x4_6 : Sum (page 16573) 128 55 14506 := join (a:=128) (n:=32) (m:=23) (z:=5987) (w:=8519) p16573x4_5 p16573x5_6
private theorem p16573x3_6 : Sum (page 16573) 96 87 55075 := join (a:=96) (n:=32) (m:=55) (z:=40569) (w:=14506) p16573x3_4 p16573x4_6
private theorem p16573x0_6 : Sum (page 16573) 0 183 8710 := join (a:=0) (n:=96) (m:=87) (z:=(-46365)) (w:=55075) p16573x0_3 p16573x3_6
private theorem r16573 : Mixed 16573 16574 := rect_one (certify (K:=321) (blocks:=183) (s:=(-1326)) (t:=8710) (by decide +kernel) s16573x0_2 p16573x0_6 (by decide +kernel))
private theorem g16573 : Mixed 16574 16603 := from_sparse (skip_interval (n:=29) (w:=0x2068200602038100a02018405e021a8101202028200e020181076023c9000602) (by decide +kernel))
private theorem s16603x0_1 : Sum (candidate 16603) 1 192 (-2195) := checked (by decide +kernel)
private theorem s16603x1_2 : Sum (candidate 16603) 193 131 966 := checked (by decide +kernel)
private theorem s16603x0_2 : Sum (candidate 16603) 1 323 (-1229) := join (a:=1) (n:=192) (m:=131) (z:=(-2195)) (w:=966) s16603x0_1 s16603x1_2
private theorem p16603x0_1 : Sum (page 16603) 0 32 55488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16603x1_2 : Sum (page 16603) 32 32 (-44750) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16603x2_3 : Sum (page 16603) 64 32 (-56990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16603x1_3 : Sum (page 16603) 32 64 (-101740) := join (a:=32) (n:=32) (m:=32) (z:=(-44750)) (w:=(-56990)) p16603x1_2 p16603x2_3
private theorem p16603x0_3 : Sum (page 16603) 0 96 (-46252) := join (a:=0) (n:=32) (m:=64) (z:=55488) (w:=(-101740)) p16603x0_1 p16603x1_3
private theorem p16603x3_4 : Sum (page 16603) 96 32 40474 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16603x4_5 : Sum (page 16603) 128 32 5969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16603x5_6 : Sum (page 16603) 160 22 11375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16603x4_6 : Sum (page 16603) 128 54 17344 := join (a:=128) (n:=32) (m:=22) (z:=5969) (w:=11375) p16603x4_5 p16603x5_6
private theorem p16603x3_6 : Sum (page 16603) 96 86 57818 := join (a:=96) (n:=32) (m:=54) (z:=40474) (w:=17344) p16603x3_4 p16603x4_6
private theorem p16603x0_6 : Sum (page 16603) 0 182 11566 := join (a:=0) (n:=96) (m:=86) (z:=(-46252)) (w:=57818) p16603x0_3 p16603x3_6
private theorem r16603 : Mixed 16603 16604 := rect_one (certify (K:=323) (blocks:=182) (s:=(-1229)) (t:=11566) (by decide +kernel) s16603x0_2 p16603x0_6 (by decide +kernel))
private theorem g16603 : Mixed 16604 16607 := from_sparse (skip_interval (n:=3) (w:=0x8a204) (by decide +kernel))
private theorem s16607x0_1 : Sum (candidate 16607) 1 192 (-2224) := checked (by decide +kernel)
private theorem s16607x1_2 : Sum (candidate 16607) 193 131 972 := checked (by decide +kernel)
private theorem s16607x0_2 : Sum (candidate 16607) 1 323 (-1252) := join (a:=1) (n:=192) (m:=131) (z:=(-2224)) (w:=972) s16607x0_1 s16607x1_2
private theorem p16607x0_1 : Sum (page 16607) 0 32 55469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16607x1_2 : Sum (page 16607) 32 32 (-44669) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16607x2_3 : Sum (page 16607) 64 32 (-57127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16607x1_3 : Sum (page 16607) 32 64 (-101796) := join (a:=32) (n:=32) (m:=32) (z:=(-44669)) (w:=(-57127)) p16607x1_2 p16607x2_3
private theorem p16607x0_3 : Sum (page 16607) 0 96 (-46327) := join (a:=0) (n:=32) (m:=64) (z:=55469) (w:=(-101796)) p16607x0_1 p16607x1_3
private theorem p16607x3_4 : Sum (page 16607) 96 32 40441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16607x4_5 : Sum (page 16607) 128 32 6076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16607x5_6 : Sum (page 16607) 160 22 11399 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16607x4_6 : Sum (page 16607) 128 54 17475 := join (a:=128) (n:=32) (m:=22) (z:=6076) (w:=11399) p16607x4_5 p16607x5_6
private theorem p16607x3_6 : Sum (page 16607) 96 86 57916 := join (a:=96) (n:=32) (m:=54) (z:=40441) (w:=17475) p16607x3_4 p16607x4_6
private theorem p16607x0_6 : Sum (page 16607) 0 182 11589 := join (a:=0) (n:=96) (m:=86) (z:=(-46327)) (w:=57916) p16607x0_3 p16607x3_6
private theorem r16607 : Mixed 16607 16608 := rect_one (certify (K:=323) (blocks:=182) (s:=(-1252)) (t:=11589) (by decide +kernel) s16607x0_2 p16607x0_6 (by decide +kernel))
private theorem g16607 : Mixed 16608 16619 := from_sparse (skip_interval (n:=11) (w:=0x80608028084a04018082220) (by decide +kernel))
private theorem s16619x0_1 : Sum (candidate 16619) 1 192 (-2288) := checked (by decide +kernel)
private theorem s16619x1_2 : Sum (candidate 16619) 193 130 952 := checked (by decide +kernel)
private theorem s16619x0_2 : Sum (candidate 16619) 1 322 (-1336) := join (a:=1) (n:=192) (m:=130) (z:=(-2288)) (w:=952) s16619x0_1 s16619x1_2
private theorem p16619x0_1 : Sum (page 16619) 0 32 55430 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16619x1_2 : Sum (page 16619) 32 32 (-44611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16619x2_3 : Sum (page 16619) 64 32 (-56991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16619x1_3 : Sum (page 16619) 32 64 (-101602) := join (a:=32) (n:=32) (m:=32) (z:=(-44611)) (w:=(-56991)) p16619x1_2 p16619x2_3
private theorem p16619x0_3 : Sum (page 16619) 0 96 (-46172) := join (a:=0) (n:=32) (m:=64) (z:=55430) (w:=(-101602)) p16619x0_1 p16619x1_3
private theorem p16619x3_4 : Sum (page 16619) 96 32 40499 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16619x4_5 : Sum (page 16619) 128 32 5986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16619x5_6 : Sum (page 16619) 160 22 11328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16619x4_6 : Sum (page 16619) 128 54 17314 := join (a:=128) (n:=32) (m:=22) (z:=5986) (w:=11328) p16619x4_5 p16619x5_6
private theorem p16619x3_6 : Sum (page 16619) 96 86 57813 := join (a:=96) (n:=32) (m:=54) (z:=40499) (w:=17314) p16619x3_4 p16619x4_6
private theorem p16619x0_6 : Sum (page 16619) 0 182 11641 := join (a:=0) (n:=96) (m:=86) (z:=(-46172)) (w:=57813) p16619x0_3 p16619x3_6
private theorem r16619 : Mixed 16619 16620 := rect_one (certify (K:=322) (blocks:=182) (s:=(-1336)) (t:=11641) (by decide +kernel) s16619x0_2 p16619x0_6 (by decide +kernel))
private theorem g16619 : Mixed 16620 16631 := from_sparse (skip_interval (n:=11) (w:=0x8060406808fa10048081604) (by decide +kernel))
private theorem s16631x0_1 : Sum (candidate 16631) 1 192 (-2116) := checked (by decide +kernel)
private theorem s16631x1_2 : Sum (candidate 16631) 193 130 943 := checked (by decide +kernel)
private theorem s16631x0_2 : Sum (candidate 16631) 1 322 (-1173) := join (a:=1) (n:=192) (m:=130) (z:=(-2116)) (w:=943) s16631x0_1 s16631x1_2
private theorem p16631x0_1 : Sum (page 16631) 0 32 55349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16631x1_2 : Sum (page 16631) 32 32 (-44550) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16631x2_3 : Sum (page 16631) 64 32 (-57064) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16631x1_3 : Sum (page 16631) 32 64 (-101614) := join (a:=32) (n:=32) (m:=32) (z:=(-44550)) (w:=(-57064)) p16631x1_2 p16631x2_3
private theorem p16631x0_3 : Sum (page 16631) 0 96 (-46265) := join (a:=0) (n:=32) (m:=64) (z:=55349) (w:=(-101614)) p16631x0_1 p16631x1_3
private theorem p16631x3_4 : Sum (page 16631) 96 32 40352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16631x4_5 : Sum (page 16631) 128 32 6024 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16631x5_6 : Sum (page 16631) 160 22 11367 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16631x4_6 : Sum (page 16631) 128 54 17391 := join (a:=128) (n:=32) (m:=22) (z:=6024) (w:=11367) p16631x4_5 p16631x5_6
private theorem p16631x3_6 : Sum (page 16631) 96 86 57743 := join (a:=96) (n:=32) (m:=54) (z:=40352) (w:=17391) p16631x3_4 p16631x4_6
private theorem p16631x0_6 : Sum (page 16631) 0 182 11478 := join (a:=0) (n:=96) (m:=86) (z:=(-46265)) (w:=57743) p16631x0_3 p16631x3_6
private theorem r16631 : Mixed 16631 16632 := rect_one (certify (K:=322) (blocks:=182) (s:=(-1173)) (t:=11478) (by decide +kernel) s16631x0_2 p16631x0_6 (by decide +kernel))
private theorem g16631 : Mixed 16632 16633 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s16633x0_1 : Sum (candidate 16633) 1 192 (-1985) := checked (by decide +kernel)
private theorem s16633x1_2 : Sum (candidate 16633) 193 130 900 := checked (by decide +kernel)
private theorem s16633x0_2 : Sum (candidate 16633) 1 322 (-1085) := join (a:=1) (n:=192) (m:=130) (z:=(-1985)) (w:=900) s16633x0_1 s16633x1_2
private theorem p16633x0_1 : Sum (page 16633) 0 32 55349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16633x1_2 : Sum (page 16633) 32 32 (-44582) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16633x2_3 : Sum (page 16633) 64 32 (-57114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16633x1_3 : Sum (page 16633) 32 64 (-101696) := join (a:=32) (n:=32) (m:=32) (z:=(-44582)) (w:=(-57114)) p16633x1_2 p16633x2_3
private theorem p16633x0_3 : Sum (page 16633) 0 96 (-46347) := join (a:=0) (n:=32) (m:=64) (z:=55349) (w:=(-101696)) p16633x0_1 p16633x1_3
private theorem p16633x3_4 : Sum (page 16633) 96 32 40383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16633x4_5 : Sum (page 16633) 128 32 5986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16633x5_6 : Sum (page 16633) 160 22 11368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16633x4_6 : Sum (page 16633) 128 54 17354 := join (a:=128) (n:=32) (m:=22) (z:=5986) (w:=11368) p16633x4_5 p16633x5_6
private theorem p16633x3_6 : Sum (page 16633) 96 86 57737 := join (a:=96) (n:=32) (m:=54) (z:=40383) (w:=17354) p16633x3_4 p16633x4_6
private theorem p16633x0_6 : Sum (page 16633) 0 182 11390 := join (a:=0) (n:=96) (m:=86) (z:=(-46347)) (w:=57737) p16633x0_3 p16633x3_6
private theorem r16633 : Mixed 16633 16634 := rect_one (certify (K:=322) (blocks:=182) (s:=(-1085)) (t:=11390) (by decide +kernel) s16633x0_2 p16633x0_6 (by decide +kernel))
private theorem g16633 : Mixed 16634 16649 := from_sparse (skip_interval (n:=15) (w:=0x200602028101602049040e023f8100602) (by decide +kernel))
private theorem s16649x0_1 : Sum (candidate 16649) 1 192 (-2150) := checked (by decide +kernel)
private theorem s16649x1_2 : Sum (candidate 16649) 193 130 845 := checked (by decide +kernel)
private theorem s16649x0_2 : Sum (candidate 16649) 1 322 (-1305) := join (a:=1) (n:=192) (m:=130) (z:=(-2150)) (w:=845) s16649x0_1 s16649x1_2
private theorem p16649x0_1 : Sum (page 16649) 0 32 55346 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16649x1_2 : Sum (page 16649) 32 32 (-44640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16649x2_3 : Sum (page 16649) 64 32 (-56896) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16649x1_3 : Sum (page 16649) 32 64 (-101536) := join (a:=32) (n:=32) (m:=32) (z:=(-44640)) (w:=(-56896)) p16649x1_2 p16649x2_3
private theorem p16649x0_3 : Sum (page 16649) 0 96 (-46190) := join (a:=0) (n:=32) (m:=64) (z:=55346) (w:=(-101536)) p16649x0_1 p16649x1_3
private theorem p16649x3_4 : Sum (page 16649) 96 32 40437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16649x4_5 : Sum (page 16649) 128 32 5999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16649x5_6 : Sum (page 16649) 160 22 11364 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16649x4_6 : Sum (page 16649) 128 54 17363 := join (a:=128) (n:=32) (m:=22) (z:=5999) (w:=11364) p16649x4_5 p16649x5_6
private theorem p16649x3_6 : Sum (page 16649) 96 86 57800 := join (a:=96) (n:=32) (m:=54) (z:=40437) (w:=17363) p16649x3_4 p16649x4_6
private theorem p16649x0_6 : Sum (page 16649) 0 182 11610 := join (a:=0) (n:=96) (m:=86) (z:=(-46190)) (w:=57800) p16649x0_3 p16649x3_6
private theorem r16649 : Mixed 16649 16650 := rect_one (certify (K:=322) (blocks:=182) (s:=(-1305)) (t:=11610) (by decide +kernel) s16649x0_2 p16649x0_6 (by decide +kernel))
private theorem g16649 : Mixed 16650 16651 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s16651x0_1 : Sum (candidate 16651) 1 192 (-2098) := checked (by decide +kernel)
private theorem s16651x1_2 : Sum (candidate 16651) 193 130 862 := checked (by decide +kernel)
private theorem s16651x0_2 : Sum (candidate 16651) 1 322 (-1236) := join (a:=1) (n:=192) (m:=130) (z:=(-2098)) (w:=862) s16651x0_1 s16651x1_2
private theorem p16651x0_1 : Sum (page 16651) 0 32 55251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16651x1_2 : Sum (page 16651) 32 32 (-44620) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16651x2_3 : Sum (page 16651) 64 32 (-56987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16651x1_3 : Sum (page 16651) 32 64 (-101607) := join (a:=32) (n:=32) (m:=32) (z:=(-44620)) (w:=(-56987)) p16651x1_2 p16651x2_3
private theorem p16651x0_3 : Sum (page 16651) 0 96 (-46356) := join (a:=0) (n:=32) (m:=64) (z:=55251) (w:=(-101607)) p16651x0_1 p16651x1_3
private theorem p16651x3_4 : Sum (page 16651) 96 32 40438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16651x4_5 : Sum (page 16651) 128 32 6080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16651x5_6 : Sum (page 16651) 160 22 11379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16651x4_6 : Sum (page 16651) 128 54 17459 := join (a:=128) (n:=32) (m:=22) (z:=6080) (w:=11379) p16651x4_5 p16651x5_6
private theorem p16651x3_6 : Sum (page 16651) 96 86 57897 := join (a:=96) (n:=32) (m:=54) (z:=40438) (w:=17459) p16651x3_4 p16651x4_6
private theorem p16651x0_6 : Sum (page 16651) 0 182 11541 := join (a:=0) (n:=96) (m:=86) (z:=(-46356)) (w:=57897) p16651x0_3 p16651x3_6
private theorem r16651 : Mixed 16651 16652 := rect_one (certify (K:=322) (blocks:=182) (s:=(-1236)) (t:=11541) (by decide +kernel) s16651x0_2 p16651x0_6 (by decide +kernel))
private theorem g16651 : Mixed 16652 16657 := from_sparse (skip_interval (n:=5) (w:=0x10028080604) (by decide +kernel))
private theorem s16657x0_1 : Sum (candidate 16657) 1 192 (-1969) := checked (by decide +kernel)
private theorem s16657x1_2 : Sum (candidate 16657) 193 130 757 := checked (by decide +kernel)
private theorem s16657x0_2 : Sum (candidate 16657) 1 322 (-1212) := join (a:=1) (n:=192) (m:=130) (z:=(-1969)) (w:=757) s16657x0_1 s16657x1_2
private theorem p16657x0_1 : Sum (page 16657) 0 32 55302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16657x1_2 : Sum (page 16657) 32 32 (-44545) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16657x2_3 : Sum (page 16657) 64 32 (-56946) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16657x1_3 : Sum (page 16657) 32 64 (-101491) := join (a:=32) (n:=32) (m:=32) (z:=(-44545)) (w:=(-56946)) p16657x1_2 p16657x2_3
private theorem p16657x0_3 : Sum (page 16657) 0 96 (-46189) := join (a:=0) (n:=32) (m:=64) (z:=55302) (w:=(-101491)) p16657x0_1 p16657x1_3
private theorem p16657x3_4 : Sum (page 16657) 96 32 40370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16657x4_5 : Sum (page 16657) 128 32 5982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16657x5_6 : Sum (page 16657) 160 22 11354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16657x4_6 : Sum (page 16657) 128 54 17336 := join (a:=128) (n:=32) (m:=22) (z:=5982) (w:=11354) p16657x4_5 p16657x5_6
private theorem p16657x3_6 : Sum (page 16657) 96 86 57706 := join (a:=96) (n:=32) (m:=54) (z:=40370) (w:=17336) p16657x3_4 p16657x4_6
private theorem p16657x0_6 : Sum (page 16657) 0 182 11517 := join (a:=0) (n:=96) (m:=86) (z:=(-46189)) (w:=57706) p16657x0_3 p16657x3_6
private theorem r16657 : Mixed 16657 16658 := rect_one (certify (K:=322) (blocks:=182) (s:=(-1212)) (t:=11517) (by decide +kernel) s16657x0_2 p16657x0_6 (by decide +kernel))
private theorem g16657 : Mixed 16658 16661 := from_sparse (skip_interval (n:=3) (w:=0x103602) (by decide +kernel))
private theorem s16661x0_1 : Sum (candidate 16661) 1 192 (-1887) := checked (by decide +kernel)
private theorem s16661x1_2 : Sum (candidate 16661) 193 130 751 := checked (by decide +kernel)
private theorem s16661x0_2 : Sum (candidate 16661) 1 322 (-1136) := join (a:=1) (n:=192) (m:=130) (z:=(-1887)) (w:=751) s16661x0_1 s16661x1_2
private theorem p16661x0_1 : Sum (page 16661) 0 32 55260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16661x1_2 : Sum (page 16661) 32 32 (-44510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16661x2_3 : Sum (page 16661) 64 32 (-56930) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16661x1_3 : Sum (page 16661) 32 64 (-101440) := join (a:=32) (n:=32) (m:=32) (z:=(-44510)) (w:=(-56930)) p16661x1_2 p16661x2_3
private theorem p16661x0_3 : Sum (page 16661) 0 96 (-46180) := join (a:=0) (n:=32) (m:=64) (z:=55260) (w:=(-101440)) p16661x0_1 p16661x1_3
private theorem p16661x3_4 : Sum (page 16661) 96 32 40308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16661x4_5 : Sum (page 16661) 128 32 5977 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16661x5_6 : Sum (page 16661) 160 22 11336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16661x4_6 : Sum (page 16661) 128 54 17313 := join (a:=128) (n:=32) (m:=22) (z:=5977) (w:=11336) p16661x4_5 p16661x5_6
private theorem p16661x3_6 : Sum (page 16661) 96 86 57621 := join (a:=96) (n:=32) (m:=54) (z:=40308) (w:=17313) p16661x3_4 p16661x4_6
private theorem p16661x0_6 : Sum (page 16661) 0 182 11441 := join (a:=0) (n:=96) (m:=86) (z:=(-46180)) (w:=57621) p16661x0_3 p16661x3_6
private theorem r16661 : Mixed 16661 16662 := rect_one (certify (K:=322) (blocks:=182) (s:=(-1136)) (t:=11441) (by decide +kernel) s16661x0_2 p16661x0_6 (by decide +kernel))
private theorem g16661 : Mixed 16662 16673 := from_sparse (skip_interval (n:=11) (w:=0x800602278100e02018202602) (by decide +kernel))
private theorem s16673x0_1 : Sum (candidate 16673) 1 192 (-1858) := checked (by decide +kernel)
private theorem s16673x1_2 : Sum (candidate 16673) 193 129 673 := checked (by decide +kernel)
private theorem s16673x0_2 : Sum (candidate 16673) 1 321 (-1185) := join (a:=1) (n:=192) (m:=129) (z:=(-1858)) (w:=673) s16673x0_1 s16673x1_2
private theorem p16673x0_1 : Sum (page 16673) 0 32 55263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16673x1_2 : Sum (page 16673) 32 32 (-44626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16673x2_3 : Sum (page 16673) 64 32 (-56799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16673x1_3 : Sum (page 16673) 32 64 (-101425) := join (a:=32) (n:=32) (m:=32) (z:=(-44626)) (w:=(-56799)) p16673x1_2 p16673x2_3
private theorem p16673x0_3 : Sum (page 16673) 0 96 (-46162) := join (a:=0) (n:=32) (m:=64) (z:=55263) (w:=(-101425)) p16673x0_1 p16673x1_3
private theorem p16673x3_4 : Sum (page 16673) 96 32 40349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16673x4_5 : Sum (page 16673) 128 32 5963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16673x5_6 : Sum (page 16673) 160 22 11308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16673x4_6 : Sum (page 16673) 128 54 17271 := join (a:=128) (n:=32) (m:=22) (z:=5963) (w:=11308) p16673x4_5 p16673x5_6
private theorem p16673x3_6 : Sum (page 16673) 96 86 57620 := join (a:=96) (n:=32) (m:=54) (z:=40349) (w:=17271) p16673x3_4 p16673x4_6
private theorem p16673x0_6 : Sum (page 16673) 0 182 11458 := join (a:=0) (n:=96) (m:=86) (z:=(-46162)) (w:=57620) p16673x0_3 p16673x3_6
private theorem r16673 : Mixed 16673 16674 := rect_one (certify (K:=321) (blocks:=182) (s:=(-1185)) (t:=11458) (by decide +kernel) s16673x0_2 p16673x0_6 (by decide +kernel))
private theorem g16673 : Mixed 16674 16691 := from_sparse (skip_interval (n:=17) (w:=0x2018401602028100602038201a02048103202) (by decide +kernel))
private theorem s16691x0_1 : Sum (candidate 16691) 1 192 (-2097) := checked (by decide +kernel)
private theorem s16691x1_2 : Sum (candidate 16691) 193 129 823 := checked (by decide +kernel)
private theorem s16691x0_2 : Sum (candidate 16691) 1 321 (-1274) := join (a:=1) (n:=192) (m:=129) (z:=(-2097)) (w:=823) s16691x0_1 s16691x1_2
private theorem p16691x0_1 : Sum (page 16691) 0 32 55205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16691x1_2 : Sum (page 16691) 32 32 (-44454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16691x2_3 : Sum (page 16691) 64 32 (-56795) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16691x1_3 : Sum (page 16691) 32 64 (-101249) := join (a:=32) (n:=32) (m:=32) (z:=(-44454)) (w:=(-56795)) p16691x1_2 p16691x2_3
private theorem p16691x0_3 : Sum (page 16691) 0 96 (-46044) := join (a:=0) (n:=32) (m:=64) (z:=55205) (w:=(-101249)) p16691x0_1 p16691x1_3
private theorem p16691x3_4 : Sum (page 16691) 96 32 40272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16691x4_5 : Sum (page 16691) 128 32 5993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16691x5_6 : Sum (page 16691) 160 22 11326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16691x4_6 : Sum (page 16691) 128 54 17319 := join (a:=128) (n:=32) (m:=22) (z:=5993) (w:=11326) p16691x4_5 p16691x5_6
private theorem p16691x3_6 : Sum (page 16691) 96 86 57591 := join (a:=96) (n:=32) (m:=54) (z:=40272) (w:=17319) p16691x3_4 p16691x4_6
private theorem p16691x0_6 : Sum (page 16691) 0 182 11547 := join (a:=0) (n:=96) (m:=86) (z:=(-46044)) (w:=57591) p16691x0_3 p16691x3_6
private theorem r16691 : Mixed 16691 16692 := rect_one (certify (K:=321) (blocks:=182) (s:=(-1274)) (t:=11547) (by decide +kernel) s16691x0_2 p16691x0_6 (by decide +kernel))
private theorem g16691 : Mixed 16692 16693 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s16693x0_1 : Sum (candidate 16693) 1 192 (-2051) := checked (by decide +kernel)
private theorem s16693x1_2 : Sum (candidate 16693) 193 129 804 := checked (by decide +kernel)
private theorem s16693x0_2 : Sum (candidate 16693) 1 321 (-1247) := join (a:=1) (n:=192) (m:=129) (z:=(-2051)) (w:=804) s16693x0_1 s16693x1_2
private theorem p16693x0_1 : Sum (page 16693) 0 32 55144 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16693x1_2 : Sum (page 16693) 32 32 (-44426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16693x2_3 : Sum (page 16693) 64 32 (-56767) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16693x1_3 : Sum (page 16693) 32 64 (-101193) := join (a:=32) (n:=32) (m:=32) (z:=(-44426)) (w:=(-56767)) p16693x1_2 p16693x2_3
private theorem p16693x0_3 : Sum (page 16693) 0 96 (-46049) := join (a:=0) (n:=32) (m:=64) (z:=55144) (w:=(-101193)) p16693x0_1 p16693x1_3
private theorem p16693x3_4 : Sum (page 16693) 96 32 40245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16693x4_5 : Sum (page 16693) 128 32 5977 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16693x5_6 : Sum (page 16693) 160 22 11347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16693x4_6 : Sum (page 16693) 128 54 17324 := join (a:=128) (n:=32) (m:=22) (z:=5977) (w:=11347) p16693x4_5 p16693x5_6
private theorem p16693x3_6 : Sum (page 16693) 96 86 57569 := join (a:=96) (n:=32) (m:=54) (z:=40245) (w:=17324) p16693x3_4 p16693x4_6
private theorem p16693x0_6 : Sum (page 16693) 0 182 11520 := join (a:=0) (n:=96) (m:=86) (z:=(-46049)) (w:=57569) p16693x0_3 p16693x3_6
private theorem r16693 : Mixed 16693 16694 := rect_one (certify (K:=321) (blocks:=182) (s:=(-1247)) (t:=11520) (by decide +kernel) s16693x0_2 p16693x0_6 (by decide +kernel))
private theorem g16693 : Mixed 16694 16699 := from_sparse (skip_interval (n:=5) (w:=0x21d8201202) (by decide +kernel))
private theorem s16699x0_1 : Sum (candidate 16699) 1 192 (-2132) := checked (by decide +kernel)
private theorem s16699x1_2 : Sum (candidate 16699) 193 129 873 := checked (by decide +kernel)
private theorem s16699x0_2 : Sum (candidate 16699) 1 321 (-1259) := join (a:=1) (n:=192) (m:=129) (z:=(-2132)) (w:=873) s16699x0_1 s16699x1_2
private theorem p16699x0_1 : Sum (page 16699) 0 32 55185 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16699x1_2 : Sum (page 16699) 32 32 (-44423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16699x2_3 : Sum (page 16699) 64 32 (-56775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16699x1_3 : Sum (page 16699) 32 64 (-101198) := join (a:=32) (n:=32) (m:=32) (z:=(-44423)) (w:=(-56775)) p16699x1_2 p16699x2_3
private theorem p16699x0_3 : Sum (page 16699) 0 96 (-46013) := join (a:=0) (n:=32) (m:=64) (z:=55185) (w:=(-101198)) p16699x0_1 p16699x1_3
private theorem p16699x3_4 : Sum (page 16699) 96 32 40220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16699x4_5 : Sum (page 16699) 128 32 6005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16699x5_6 : Sum (page 16699) 160 22 11320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16699x4_6 : Sum (page 16699) 128 54 17325 := join (a:=128) (n:=32) (m:=22) (z:=6005) (w:=11320) p16699x4_5 p16699x5_6
private theorem p16699x3_6 : Sum (page 16699) 96 86 57545 := join (a:=96) (n:=32) (m:=54) (z:=40220) (w:=17325) p16699x3_4 p16699x4_6
private theorem p16699x0_6 : Sum (page 16699) 0 182 11532 := join (a:=0) (n:=96) (m:=86) (z:=(-46013)) (w:=57545) p16699x0_3 p16699x3_6
private theorem r16699 : Mixed 16699 16700 := rect_one (certify (K:=321) (blocks:=182) (s:=(-1259)) (t:=11532) (by decide +kernel) s16699x0_2 p16699x0_6 (by decide +kernel))
private theorem g16699 : Mixed 16700 16703 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s16703x0_1 : Sum (candidate 16703) 1 192 (-2169) := checked (by decide +kernel)
private theorem s16703x1_2 : Sum (candidate 16703) 193 129 894 := checked (by decide +kernel)
private theorem s16703x0_2 : Sum (candidate 16703) 1 321 (-1275) := join (a:=1) (n:=192) (m:=129) (z:=(-2169)) (w:=894) s16703x0_1 s16703x1_2
private theorem p16703x0_1 : Sum (page 16703) 0 32 55140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16703x1_2 : Sum (page 16703) 32 32 (-44507) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16703x2_3 : Sum (page 16703) 64 32 (-56710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16703x1_3 : Sum (page 16703) 32 64 (-101217) := join (a:=32) (n:=32) (m:=32) (z:=(-44507)) (w:=(-56710)) p16703x1_2 p16703x2_3
private theorem p16703x0_3 : Sum (page 16703) 0 96 (-46077) := join (a:=0) (n:=32) (m:=64) (z:=55140) (w:=(-101217)) p16703x0_1 p16703x1_3
private theorem p16703x3_4 : Sum (page 16703) 96 32 40318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16703x4_5 : Sum (page 16703) 128 32 5972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16703x5_6 : Sum (page 16703) 160 22 11335 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16703x4_6 : Sum (page 16703) 128 54 17307 := join (a:=128) (n:=32) (m:=22) (z:=5972) (w:=11335) p16703x4_5 p16703x5_6
private theorem p16703x3_6 : Sum (page 16703) 96 86 57625 := join (a:=96) (n:=32) (m:=54) (z:=40318) (w:=17307) p16703x3_4 p16703x4_6
private theorem p16703x0_6 : Sum (page 16703) 0 182 11548 := join (a:=0) (n:=96) (m:=86) (z:=(-46077)) (w:=57625) p16703x0_3 p16703x3_6
private theorem r16703 : Mixed 16703 16704 := rect_one (certify (K:=321) (blocks:=182) (s:=(-1275)) (t:=11548) (by decide +kernel) s16703x0_2 p16703x0_6 (by decide +kernel))
private theorem g16703 : Mixed 16704 16729 := from_sparse (skip_interval (n:=25) (w:=0x8158080604038082e10018089204028083608088086204018080a40) (by decide +kernel))
private theorem s16729x0_1 : Sum (candidate 16729) 1 192 (-1859) := checked (by decide +kernel)
private theorem s16729x1_2 : Sum (candidate 16729) 193 128 551 := checked (by decide +kernel)
private theorem s16729x0_2 : Sum (candidate 16729) 1 320 (-1308) := join (a:=1) (n:=192) (m:=128) (z:=(-1859)) (w:=551) s16729x0_1 s16729x1_2
private theorem p16729x0_1 : Sum (page 16729) 0 32 55066 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16729x1_2 : Sum (page 16729) 32 32 (-44326) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16729x2_3 : Sum (page 16729) 64 32 (-56663) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16729x1_3 : Sum (page 16729) 32 64 (-100989) := join (a:=32) (n:=32) (m:=32) (z:=(-44326)) (w:=(-56663)) p16729x1_2 p16729x2_3
private theorem p16729x0_3 : Sum (page 16729) 0 96 (-45923) := join (a:=0) (n:=32) (m:=64) (z:=55066) (w:=(-100989)) p16729x0_1 p16729x1_3
private theorem p16729x3_4 : Sum (page 16729) 96 32 40195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16729x4_5 : Sum (page 16729) 128 32 5974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16729x5_6 : Sum (page 16729) 160 22 11303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16729x4_6 : Sum (page 16729) 128 54 17277 := join (a:=128) (n:=32) (m:=22) (z:=5974) (w:=11303) p16729x4_5 p16729x5_6
private theorem p16729x3_6 : Sum (page 16729) 96 86 57472 := join (a:=96) (n:=32) (m:=54) (z:=40195) (w:=17277) p16729x3_4 p16729x4_6
private theorem p16729x0_6 : Sum (page 16729) 0 182 11549 := join (a:=0) (n:=96) (m:=86) (z:=(-45923)) (w:=57472) p16729x0_3 p16729x3_6
private theorem r16729 : Mixed 16729 16730 := rect_one (certify (K:=320) (blocks:=182) (s:=(-1308)) (t:=11549) (by decide +kernel) s16729x0_2 p16729x0_6 (by decide +kernel))
private theorem g16729 : Mixed 16730 16741 := from_sparse (skip_interval (n:=11) (w:=0x102602018800a020e8101202) (by decide +kernel))
private theorem s16741x0_1 : Sum (candidate 16741) 1 192 (-1830) := checked (by decide +kernel)
private theorem s16741x1_2 : Sum (candidate 16741) 193 128 562 := checked (by decide +kernel)
private theorem s16741x0_2 : Sum (candidate 16741) 1 320 (-1268) := join (a:=1) (n:=192) (m:=128) (z:=(-1830)) (w:=562) s16741x0_1 s16741x1_2
private theorem p16741x0_1 : Sum (page 16741) 0 32 55024 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16741x1_2 : Sum (page 16741) 32 32 (-44250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16741x2_3 : Sum (page 16741) 64 32 (-56699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16741x1_3 : Sum (page 16741) 32 64 (-100949) := join (a:=32) (n:=32) (m:=32) (z:=(-44250)) (w:=(-56699)) p16741x1_2 p16741x2_3
private theorem p16741x0_3 : Sum (page 16741) 0 96 (-45925) := join (a:=0) (n:=32) (m:=64) (z:=55024) (w:=(-100949)) p16741x0_1 p16741x1_3
private theorem p16741x3_4 : Sum (page 16741) 96 32 40116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16741x4_5 : Sum (page 16741) 128 32 5999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16741x5_6 : Sum (page 16741) 160 22 11319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16741x4_6 : Sum (page 16741) 128 54 17318 := join (a:=128) (n:=32) (m:=22) (z:=5999) (w:=11319) p16741x4_5 p16741x5_6
private theorem p16741x3_6 : Sum (page 16741) 96 86 57434 := join (a:=96) (n:=32) (m:=54) (z:=40116) (w:=17318) p16741x3_4 p16741x4_6
private theorem p16741x0_6 : Sum (page 16741) 0 182 11509 := join (a:=0) (n:=96) (m:=86) (z:=(-45925)) (w:=57434) p16741x0_3 p16741x3_6
private theorem r16741 : Mixed 16741 16742 := rect_one (certify (K:=320) (blocks:=182) (s:=(-1268)) (t:=11509) (by decide +kernel) s16741x0_2 p16741x0_6 (by decide +kernel))
private theorem g16741 : Mixed 16742 16747 := from_sparse (skip_interval (n:=5) (w:=0x2028200602) (by decide +kernel))
private theorem s16747x0_1 : Sum (candidate 16747) 1 192 (-1879) := checked (by decide +kernel)
private theorem s16747x1_2 : Sum (candidate 16747) 193 128 625 := checked (by decide +kernel)
private theorem s16747x0_2 : Sum (candidate 16747) 1 320 (-1254) := join (a:=1) (n:=192) (m:=128) (z:=(-1879)) (w:=625) s16747x0_1 s16747x1_2
private theorem p16747x0_1 : Sum (page 16747) 0 32 55006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16747x1_2 : Sum (page 16747) 32 32 (-44329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16747x2_3 : Sum (page 16747) 64 32 (-56558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16747x1_3 : Sum (page 16747) 32 64 (-100887) := join (a:=32) (n:=32) (m:=32) (z:=(-44329)) (w:=(-56558)) p16747x1_2 p16747x2_3
private theorem p16747x0_3 : Sum (page 16747) 0 96 (-45881) := join (a:=0) (n:=32) (m:=64) (z:=55006) (w:=(-100887)) p16747x0_1 p16747x1_3
private theorem p16747x3_4 : Sum (page 16747) 96 32 40117 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16747x4_5 : Sum (page 16747) 128 32 5946 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16747x5_6 : Sum (page 16747) 160 22 11313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16747x4_6 : Sum (page 16747) 128 54 17259 := join (a:=128) (n:=32) (m:=22) (z:=5946) (w:=11313) p16747x4_5 p16747x5_6
private theorem p16747x3_6 : Sum (page 16747) 96 86 57376 := join (a:=96) (n:=32) (m:=54) (z:=40117) (w:=17259) p16747x3_4 p16747x4_6
private theorem p16747x0_6 : Sum (page 16747) 0 182 11495 := join (a:=0) (n:=96) (m:=86) (z:=(-45881)) (w:=57376) p16747x0_3 p16747x3_6
private theorem r16747 : Mixed 16747 16748 := rect_one (certify (K:=320) (blocks:=182) (s:=(-1254)) (t:=11495) (by decide +kernel) s16747x0_2 p16747x0_6 (by decide +kernel))
private theorem g16747 : Mixed 16748 16759 := from_sparse (skip_interval (n:=11) (w:=0x81a04018081610038081204) (by decide +kernel))
private theorem s16759x0_1 : Sum (candidate 16759) 1 192 (-1900) := checked (by decide +kernel)
private theorem s16759x1_2 : Sum (candidate 16759) 193 128 700 := checked (by decide +kernel)
private theorem s16759x0_2 : Sum (candidate 16759) 1 320 (-1200) := join (a:=1) (n:=192) (m:=128) (z:=(-1900)) (w:=700) s16759x0_1 s16759x1_2
private theorem p16759x0_1 : Sum (page 16759) 0 32 54960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16759x1_2 : Sum (page 16759) 32 32 (-44278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16759x2_3 : Sum (page 16759) 64 32 (-56572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16759x1_3 : Sum (page 16759) 32 64 (-100850) := join (a:=32) (n:=32) (m:=32) (z:=(-44278)) (w:=(-56572)) p16759x1_2 p16759x2_3
private theorem p16759x0_3 : Sum (page 16759) 0 96 (-45890) := join (a:=0) (n:=32) (m:=64) (z:=54960) (w:=(-100850)) p16759x0_1 p16759x1_3
private theorem p16759x3_4 : Sum (page 16759) 96 32 40106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16759x4_5 : Sum (page 16759) 128 32 5981 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16759x5_6 : Sum (page 16759) 160 22 11244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16759x4_6 : Sum (page 16759) 128 54 17225 := join (a:=128) (n:=32) (m:=22) (z:=5981) (w:=11244) p16759x4_5 p16759x5_6
private theorem p16759x3_6 : Sum (page 16759) 96 86 57331 := join (a:=96) (n:=32) (m:=54) (z:=40106) (w:=17225) p16759x3_4 p16759x4_6
private theorem p16759x0_6 : Sum (page 16759) 0 182 11441 := join (a:=0) (n:=96) (m:=86) (z:=(-45890)) (w:=57331) p16759x0_3 p16759x3_6
private theorem r16759 : Mixed 16759 16760 := rect_one (certify (K:=320) (blocks:=182) (s:=(-1200)) (t:=11441) (by decide +kernel) s16759x0_2 p16759x0_6 (by decide +kernel))
private theorem g16759 : Mixed 16760 16763 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s16763x0_1 : Sum (candidate 16763) 1 192 (-1877) := checked (by decide +kernel)
private theorem s16763x1_2 : Sum (candidate 16763) 193 128 695 := checked (by decide +kernel)
private theorem s16763x0_2 : Sum (candidate 16763) 1 320 (-1182) := join (a:=1) (n:=192) (m:=128) (z:=(-1877)) (w:=695) s16763x0_1 s16763x1_2
private theorem p16763x0_1 : Sum (page 16763) 0 32 54894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16763x1_2 : Sum (page 16763) 32 32 (-44241) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16763x2_3 : Sum (page 16763) 64 32 (-56540) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16763x1_3 : Sum (page 16763) 32 64 (-100781) := join (a:=32) (n:=32) (m:=32) (z:=(-44241)) (w:=(-56540)) p16763x1_2 p16763x2_3
private theorem p16763x0_3 : Sum (page 16763) 0 96 (-45887) := join (a:=0) (n:=32) (m:=64) (z:=54894) (w:=(-100781)) p16763x0_1 p16763x1_3
private theorem p16763x3_4 : Sum (page 16763) 96 32 40143 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16763x4_5 : Sum (page 16763) 128 32 5963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16763x5_6 : Sum (page 16763) 160 22 11204 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16763x4_6 : Sum (page 16763) 128 54 17167 := join (a:=128) (n:=32) (m:=22) (z:=5963) (w:=11204) p16763x4_5 p16763x5_6
private theorem p16763x3_6 : Sum (page 16763) 96 86 57310 := join (a:=96) (n:=32) (m:=54) (z:=40143) (w:=17167) p16763x3_4 p16763x4_6
private theorem p16763x0_6 : Sum (page 16763) 0 182 11423 := join (a:=0) (n:=96) (m:=86) (z:=(-45887)) (w:=57310) p16763x0_3 p16763x3_6
private theorem r16763 : Mixed 16763 16764 := rect_one (certify (K:=320) (blocks:=182) (s:=(-1182)) (t:=11423) (by decide +kernel) s16763x0_2 p16763x0_6 (by decide +kernel))
private theorem g16763 : Mixed 16764 16787 := from_sparse (skip_interval (n:=23) (w:=0x8121006808c2040180826080c80806040f80852800b8080a04) (by decide +kernel))
private theorem s16787x0_1 : Sum (candidate 16787) 1 192 (-1907) := checked (by decide +kernel)
private theorem s16787x1_2 : Sum (candidate 16787) 193 129 703 := checked (by decide +kernel)
private theorem s16787x0_2 : Sum (candidate 16787) 1 321 (-1204) := join (a:=1) (n:=192) (m:=129) (z:=(-1907)) (w:=703) s16787x0_1 s16787x1_2
private theorem p16787x0_1 : Sum (page 16787) 0 32 54930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16787x1_2 : Sum (page 16787) 32 32 (-44301) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16787x2_3 : Sum (page 16787) 64 32 (-56447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16787x1_3 : Sum (page 16787) 32 64 (-100748) := join (a:=32) (n:=32) (m:=32) (z:=(-44301)) (w:=(-56447)) p16787x1_2 p16787x2_3
private theorem p16787x0_3 : Sum (page 16787) 0 96 (-45818) := join (a:=0) (n:=32) (m:=64) (z:=54930) (w:=(-100748)) p16787x0_1 p16787x1_3
private theorem p16787x3_4 : Sum (page 16787) 96 32 40080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16787x4_5 : Sum (page 16787) 128 32 5954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16787x5_6 : Sum (page 16787) 160 21 16718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16787x4_6 : Sum (page 16787) 128 53 22672 := join (a:=128) (n:=32) (m:=21) (z:=5954) (w:=16718) p16787x4_5 p16787x5_6
private theorem p16787x3_6 : Sum (page 16787) 96 85 62752 := join (a:=96) (n:=32) (m:=53) (z:=40080) (w:=22672) p16787x3_4 p16787x4_6
private theorem p16787x0_6 : Sum (page 16787) 0 181 16934 := join (a:=0) (n:=96) (m:=85) (z:=(-45818)) (w:=62752) p16787x0_3 p16787x3_6
private theorem r16787 : Mixed 16787 16788 := rect_one (certify (K:=321) (blocks:=181) (s:=(-1204)) (t:=16934) (by decide +kernel) s16787x0_2 p16787x0_6 (by decide +kernel))
private theorem g16787 : Mixed 16788 16807 := from_sparse (skip_interval (n:=19) (w:=0x80a04048086a20358080604028080e0801808ce04) (by decide +kernel))
private theorem s16807x0_1 : Sum (candidate 16807) 1 192 (-1770) := checked (by decide +kernel)
private theorem s16807x1_2 : Sum (candidate 16807) 193 129 647 := checked (by decide +kernel)
private theorem s16807x0_2 : Sum (candidate 16807) 1 321 (-1123) := join (a:=1) (n:=192) (m:=129) (z:=(-1770)) (w:=647) s16807x0_1 s16807x1_2
private theorem p16807x0_1 : Sum (page 16807) 0 32 54755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16807x1_2 : Sum (page 16807) 32 32 (-44088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16807x2_3 : Sum (page 16807) 64 32 (-56384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16807x1_3 : Sum (page 16807) 32 64 (-100472) := join (a:=32) (n:=32) (m:=32) (z:=(-44088)) (w:=(-56384)) p16807x1_2 p16807x2_3
private theorem p16807x0_3 : Sum (page 16807) 0 96 (-45717) := join (a:=0) (n:=32) (m:=64) (z:=54755) (w:=(-100472)) p16807x0_1 p16807x1_3
private theorem p16807x3_4 : Sum (page 16807) 96 32 39998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16807x4_5 : Sum (page 16807) 128 32 5913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16807x5_6 : Sum (page 16807) 160 21 16659 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16807x4_6 : Sum (page 16807) 128 53 22572 := join (a:=128) (n:=32) (m:=21) (z:=5913) (w:=16659) p16807x4_5 p16807x5_6
private theorem p16807x3_6 : Sum (page 16807) 96 85 62570 := join (a:=96) (n:=32) (m:=53) (z:=39998) (w:=22572) p16807x3_4 p16807x4_6
private theorem p16807x0_6 : Sum (page 16807) 0 181 16853 := join (a:=0) (n:=96) (m:=85) (z:=(-45717)) (w:=62570) p16807x0_3 p16807x3_6
private theorem r16807 : Mixed 16807 16808 := rect_one (certify (K:=321) (blocks:=181) (s:=(-1123)) (t:=16853) (by decide +kernel) s16807x0_2 p16807x0_6 (by decide +kernel))
private theorem g16807 : Mixed 16808 16811 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s16811x0_1 : Sum (candidate 16811) 1 192 (-1724) := checked (by decide +kernel)
private theorem s16811x1_2 : Sum (candidate 16811) 193 128 584 := checked (by decide +kernel)
private theorem s16811x0_2 : Sum (candidate 16811) 1 320 (-1140) := join (a:=1) (n:=192) (m:=128) (z:=(-1724)) (w:=584) s16811x0_1 s16811x1_2
private theorem p16811x0_1 : Sum (page 16811) 0 32 54803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16811x1_2 : Sum (page 16811) 32 32 (-44176) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16811x2_3 : Sum (page 16811) 64 32 (-56351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16811x1_3 : Sum (page 16811) 32 64 (-100527) := join (a:=32) (n:=32) (m:=32) (z:=(-44176)) (w:=(-56351)) p16811x1_2 p16811x2_3
private theorem p16811x0_3 : Sum (page 16811) 0 96 (-45724) := join (a:=0) (n:=32) (m:=64) (z:=54803) (w:=(-100527)) p16811x0_1 p16811x1_3
private theorem p16811x3_4 : Sum (page 16811) 96 32 39980 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16811x4_5 : Sum (page 16811) 128 32 5912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16811x5_6 : Sum (page 16811) 160 21 16653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16811x4_6 : Sum (page 16811) 128 53 22565 := join (a:=128) (n:=32) (m:=21) (z:=5912) (w:=16653) p16811x4_5 p16811x5_6
private theorem p16811x3_6 : Sum (page 16811) 96 85 62545 := join (a:=96) (n:=32) (m:=53) (z:=39980) (w:=22565) p16811x3_4 p16811x4_6
private theorem p16811x0_6 : Sum (page 16811) 0 181 16821 := join (a:=0) (n:=96) (m:=85) (z:=(-45724)) (w:=62545) p16811x0_3 p16811x3_6
private theorem r16811 : Mixed 16811 16812 := rect_one (certify (K:=320) (blocks:=181) (s:=(-1140)) (t:=16821) (by decide +kernel) s16811x0_2 p16811x0_6 (by decide +kernel))
private theorem g16811 : Mixed 16812 16823 := from_sparse (skip_interval (n:=11) (w:=0x836043c8088610018082204) (by decide +kernel))
private theorem s16823x0_1 : Sum (candidate 16823) 1 192 (-1721) := checked (by decide +kernel)
private theorem s16823x1_2 : Sum (candidate 16823) 193 128 496 := checked (by decide +kernel)
private theorem s16823x0_2 : Sum (candidate 16823) 1 320 (-1225) := join (a:=1) (n:=192) (m:=128) (z:=(-1721)) (w:=496) s16823x0_1 s16823x1_2
private theorem p16823x0_1 : Sum (page 16823) 0 32 54703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16823x1_2 : Sum (page 16823) 32 32 (-44065) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16823x2_3 : Sum (page 16823) 64 32 (-56323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16823x1_3 : Sum (page 16823) 32 64 (-100388) := join (a:=32) (n:=32) (m:=32) (z:=(-44065)) (w:=(-56323)) p16823x1_2 p16823x2_3
private theorem p16823x0_3 : Sum (page 16823) 0 96 (-45685) := join (a:=0) (n:=32) (m:=64) (z:=54703) (w:=(-100388)) p16823x0_1 p16823x1_3
private theorem p16823x3_4 : Sum (page 16823) 96 32 39952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16823x4_5 : Sum (page 16823) 128 32 5992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16823x5_6 : Sum (page 16823) 160 21 16647 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16823x4_6 : Sum (page 16823) 128 53 22639 := join (a:=128) (n:=32) (m:=21) (z:=5992) (w:=16647) p16823x4_5 p16823x5_6
private theorem p16823x3_6 : Sum (page 16823) 96 85 62591 := join (a:=96) (n:=32) (m:=53) (z:=39952) (w:=22639) p16823x3_4 p16823x4_6
private theorem p16823x0_6 : Sum (page 16823) 0 181 16906 := join (a:=0) (n:=96) (m:=85) (z:=(-45685)) (w:=62591) p16823x0_3 p16823x3_6
private theorem r16823 : Mixed 16823 16824 := rect_one (certify (K:=320) (blocks:=181) (s:=(-1225)) (t:=16906) (by decide +kernel) s16823x0_2 p16823x0_6 (by decide +kernel))
private theorem g16823 : Mixed 16824 16829 := from_sparse (skip_interval (n:=5) (w:=0x4018083208) (by decide +kernel))
private theorem s16829x0_1 : Sum (candidate 16829) 1 192 (-1753) := checked (by decide +kernel)
private theorem s16829x1_2 : Sum (candidate 16829) 193 128 536 := checked (by decide +kernel)
private theorem s16829x0_2 : Sum (candidate 16829) 1 320 (-1217) := join (a:=1) (n:=192) (m:=128) (z:=(-1753)) (w:=536) s16829x0_1 s16829x1_2
private theorem p16829x0_1 : Sum (page 16829) 0 32 54729 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16829x1_2 : Sum (page 16829) 32 32 (-44084) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16829x2_3 : Sum (page 16829) 64 32 (-56329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16829x1_3 : Sum (page 16829) 32 64 (-100413) := join (a:=32) (n:=32) (m:=32) (z:=(-44084)) (w:=(-56329)) p16829x1_2 p16829x2_3
private theorem p16829x0_3 : Sum (page 16829) 0 96 (-45684) := join (a:=0) (n:=32) (m:=64) (z:=54729) (w:=(-100413)) p16829x0_1 p16829x1_3
private theorem p16829x3_4 : Sum (page 16829) 96 32 39961 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16829x4_5 : Sum (page 16829) 128 32 5900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16829x5_6 : Sum (page 16829) 160 21 16721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16829x4_6 : Sum (page 16829) 128 53 22621 := join (a:=128) (n:=32) (m:=21) (z:=5900) (w:=16721) p16829x4_5 p16829x5_6
private theorem p16829x3_6 : Sum (page 16829) 96 85 62582 := join (a:=96) (n:=32) (m:=53) (z:=39961) (w:=22621) p16829x3_4 p16829x4_6
private theorem p16829x0_6 : Sum (page 16829) 0 181 16898 := join (a:=0) (n:=96) (m:=85) (z:=(-45684)) (w:=62582) p16829x0_3 p16829x3_6
private theorem r16829 : Mixed 16829 16830 := rect_one (certify (K:=320) (blocks:=181) (s:=(-1217)) (t:=16898) (by decide +kernel) s16829x0_2 p16829x0_6 (by decide +kernel))
private theorem g16829 : Mixed 16830 16831 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s16831x0_1 : Sum (candidate 16831) 1 192 (-1660) := checked (by decide +kernel)
private theorem s16831x1_2 : Sum (candidate 16831) 193 128 641 := checked (by decide +kernel)
private theorem s16831x0_2 : Sum (candidate 16831) 1 320 (-1019) := join (a:=1) (n:=192) (m:=128) (z:=(-1660)) (w:=641) s16831x0_1 s16831x1_2
private theorem p16831x0_1 : Sum (page 16831) 0 32 54666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16831x1_2 : Sum (page 16831) 32 32 (-44206) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16831x2_3 : Sum (page 16831) 64 32 (-56324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16831x1_3 : Sum (page 16831) 32 64 (-100530) := join (a:=32) (n:=32) (m:=32) (z:=(-44206)) (w:=(-56324)) p16831x1_2 p16831x2_3
private theorem p16831x0_3 : Sum (page 16831) 0 96 (-45864) := join (a:=0) (n:=32) (m:=64) (z:=54666) (w:=(-100530)) p16831x0_1 p16831x1_3
private theorem p16831x3_4 : Sum (page 16831) 96 32 39973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16831x4_5 : Sum (page 16831) 128 32 5890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16831x5_6 : Sum (page 16831) 160 21 16701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16831x4_6 : Sum (page 16831) 128 53 22591 := join (a:=128) (n:=32) (m:=21) (z:=5890) (w:=16701) p16831x4_5 p16831x5_6
private theorem p16831x3_6 : Sum (page 16831) 96 85 62564 := join (a:=96) (n:=32) (m:=53) (z:=39973) (w:=22591) p16831x3_4 p16831x4_6
private theorem p16831x0_6 : Sum (page 16831) 0 181 16700 := join (a:=0) (n:=96) (m:=85) (z:=(-45864)) (w:=62564) p16831x0_3 p16831x3_6
private theorem r16831 : Mixed 16831 16832 := rect_one (certify (K:=320) (blocks:=181) (s:=(-1019)) (t:=16700) (by decide +kernel) s16831x0_2 p16831x0_6 (by decide +kernel))
private theorem g16831 : Mixed 16832 16843 := from_sparse (skip_interval (n:=11) (w:=0x8160804808e204028080640) (by decide +kernel))
private theorem s16843x0_1 : Sum (candidate 16843) 1 192 (-1882) := checked (by decide +kernel)
private theorem s16843x1_2 : Sum (candidate 16843) 193 128 611 := checked (by decide +kernel)
private theorem s16843x0_2 : Sum (candidate 16843) 1 320 (-1271) := join (a:=1) (n:=192) (m:=128) (z:=(-1882)) (w:=611) s16843x0_1 s16843x1_2
private theorem p16843x0_1 : Sum (page 16843) 0 32 54707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16843x1_2 : Sum (page 16843) 32 32 (-44083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16843x2_3 : Sum (page 16843) 64 32 (-56223) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16843x1_3 : Sum (page 16843) 32 64 (-100306) := join (a:=32) (n:=32) (m:=32) (z:=(-44083)) (w:=(-56223)) p16843x1_2 p16843x2_3
private theorem p16843x0_3 : Sum (page 16843) 0 96 (-45599) := join (a:=0) (n:=32) (m:=64) (z:=54707) (w:=(-100306)) p16843x0_1 p16843x1_3
private theorem p16843x3_4 : Sum (page 16843) 96 32 39934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16843x4_5 : Sum (page 16843) 128 32 5938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16843x5_6 : Sum (page 16843) 160 21 16679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16843x4_6 : Sum (page 16843) 128 53 22617 := join (a:=128) (n:=32) (m:=21) (z:=5938) (w:=16679) p16843x4_5 p16843x5_6
private theorem p16843x3_6 : Sum (page 16843) 96 85 62551 := join (a:=96) (n:=32) (m:=53) (z:=39934) (w:=22617) p16843x3_4 p16843x4_6
private theorem p16843x0_6 : Sum (page 16843) 0 181 16952 := join (a:=0) (n:=96) (m:=85) (z:=(-45599)) (w:=62551) p16843x0_3 p16843x3_6
private theorem r16843 : Mixed 16843 16844 := rect_one (certify (K:=320) (blocks:=181) (s:=(-1271)) (t:=16952) (by decide +kernel) s16843x0_2 p16843x0_6 (by decide +kernel))
private theorem g16843 : Mixed 16844 16871 := from_sparse (skip_interval (n:=27) (w:=0x80604328080a20018081a040b8081208028082604018080e10088080604) (by decide +kernel))
private theorem s16871x0_1 : Sum (candidate 16871) 1 192 (-1588) := checked (by decide +kernel)
private theorem s16871x1_2 : Sum (candidate 16871) 193 127 422 := checked (by decide +kernel)
private theorem s16871x0_2 : Sum (candidate 16871) 1 319 (-1166) := join (a:=1) (n:=192) (m:=127) (z:=(-1588)) (w:=422) s16871x0_1 s16871x1_2
private theorem p16871x0_1 : Sum (page 16871) 0 32 54585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16871x1_2 : Sum (page 16871) 32 32 (-44019) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16871x2_3 : Sum (page 16871) 64 32 (-56181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16871x1_3 : Sum (page 16871) 32 64 (-100200) := join (a:=32) (n:=32) (m:=32) (z:=(-44019)) (w:=(-56181)) p16871x1_2 p16871x2_3
private theorem p16871x0_3 : Sum (page 16871) 0 96 (-45615) := join (a:=0) (n:=32) (m:=64) (z:=54585) (w:=(-100200)) p16871x0_1 p16871x1_3
private theorem p16871x3_4 : Sum (page 16871) 96 32 39891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16871x4_5 : Sum (page 16871) 128 32 5910 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16871x5_6 : Sum (page 16871) 160 21 16612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16871x4_6 : Sum (page 16871) 128 53 22522 := join (a:=128) (n:=32) (m:=21) (z:=5910) (w:=16612) p16871x4_5 p16871x5_6
private theorem p16871x3_6 : Sum (page 16871) 96 85 62413 := join (a:=96) (n:=32) (m:=53) (z:=39891) (w:=22522) p16871x3_4 p16871x4_6
private theorem p16871x0_6 : Sum (page 16871) 0 181 16798 := join (a:=0) (n:=96) (m:=85) (z:=(-45615)) (w:=62413) p16871x0_3 p16871x3_6
private theorem r16871 : Mixed 16871 16872 := rect_one (certify (K:=319) (blocks:=181) (s:=(-1166)) (t:=16798) (by decide +kernel) s16871x0_2 p16871x0_6 (by decide +kernel))
private theorem g16871 : Mixed 16872 16879 := from_sparse (skip_interval (n:=7) (w:=0x80e040d8085e08) (by decide +kernel))
private theorem s16879x0_1 : Sum (candidate 16879) 1 192 (-1590) := checked (by decide +kernel)
private theorem s16879x1_2 : Sum (candidate 16879) 193 127 441 := checked (by decide +kernel)
private theorem s16879x0_2 : Sum (candidate 16879) 1 319 (-1149) := join (a:=1) (n:=192) (m:=127) (z:=(-1590)) (w:=441) s16879x0_1 s16879x1_2
private theorem p16879x0_1 : Sum (page 16879) 0 32 54590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16879x1_2 : Sum (page 16879) 32 32 (-44008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16879x2_3 : Sum (page 16879) 64 32 (-56166) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16879x1_3 : Sum (page 16879) 32 64 (-100174) := join (a:=32) (n:=32) (m:=32) (z:=(-44008)) (w:=(-56166)) p16879x1_2 p16879x2_3
private theorem p16879x0_3 : Sum (page 16879) 0 96 (-45584) := join (a:=0) (n:=32) (m:=64) (z:=54590) (w:=(-100174)) p16879x0_1 p16879x1_3
private theorem p16879x3_4 : Sum (page 16879) 96 32 39828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16879x4_5 : Sum (page 16879) 128 32 5900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16879x5_6 : Sum (page 16879) 160 21 16637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16879x4_6 : Sum (page 16879) 128 53 22537 := join (a:=128) (n:=32) (m:=21) (z:=5900) (w:=16637) p16879x4_5 p16879x5_6
private theorem p16879x3_6 : Sum (page 16879) 96 85 62365 := join (a:=96) (n:=32) (m:=53) (z:=39828) (w:=22537) p16879x3_4 p16879x4_6
private theorem p16879x0_6 : Sum (page 16879) 0 181 16781 := join (a:=0) (n:=96) (m:=85) (z:=(-45584)) (w:=62365) p16879x0_3 p16879x3_6
private theorem r16879 : Mixed 16879 16880 := rect_one (certify (K:=319) (blocks:=181) (s:=(-1149)) (t:=16781) (by decide +kernel) s16879x0_2 p16879x0_6 (by decide +kernel))
private theorem g16879 : Mixed 16880 16883 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s16883x0_1 : Sum (candidate 16883) 1 192 (-1525) := checked (by decide +kernel)
private theorem s16883x1_2 : Sum (candidate 16883) 193 127 421 := checked (by decide +kernel)
private theorem s16883x0_2 : Sum (candidate 16883) 1 319 (-1104) := join (a:=1) (n:=192) (m:=127) (z:=(-1525)) (w:=421) s16883x0_1 s16883x1_2
private theorem p16883x0_1 : Sum (page 16883) 0 32 54554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16883x1_2 : Sum (page 16883) 32 32 (-43902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16883x2_3 : Sum (page 16883) 64 32 (-56188) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16883x1_3 : Sum (page 16883) 32 64 (-100090) := join (a:=32) (n:=32) (m:=32) (z:=(-43902)) (w:=(-56188)) p16883x1_2 p16883x2_3
private theorem p16883x0_3 : Sum (page 16883) 0 96 (-45536) := join (a:=0) (n:=32) (m:=64) (z:=54554) (w:=(-100090)) p16883x0_1 p16883x1_3
private theorem p16883x3_4 : Sum (page 16883) 96 32 39786 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16883x4_5 : Sum (page 16883) 128 32 5876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16883x5_6 : Sum (page 16883) 160 21 16610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16883x4_6 : Sum (page 16883) 128 53 22486 := join (a:=128) (n:=32) (m:=21) (z:=5876) (w:=16610) p16883x4_5 p16883x5_6
private theorem p16883x3_6 : Sum (page 16883) 96 85 62272 := join (a:=96) (n:=32) (m:=53) (z:=39786) (w:=22486) p16883x3_4 p16883x4_6
private theorem p16883x0_6 : Sum (page 16883) 0 181 16736 := join (a:=0) (n:=96) (m:=85) (z:=(-45536)) (w:=62272) p16883x0_3 p16883x3_6
private theorem r16883 : Mixed 16883 16884 := rect_one (certify (K:=319) (blocks:=181) (s:=(-1104)) (t:=16736) (by decide +kernel) s16883x0_2 p16883x0_6 (by decide +kernel))
private theorem g16883 : Mixed 16884 16889 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s16889x0_1 : Sum (candidate 16889) 1 192 (-1535) := checked (by decide +kernel)
private theorem s16889x1_2 : Sum (candidate 16889) 193 127 342 := checked (by decide +kernel)
private theorem s16889x0_2 : Sum (candidate 16889) 1 319 (-1193) := join (a:=1) (n:=192) (m:=127) (z:=(-1535)) (w:=342) s16889x0_1 s16889x1_2
private theorem p16889x0_1 : Sum (page 16889) 0 32 54491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16889x1_2 : Sum (page 16889) 32 32 (-43999) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16889x2_3 : Sum (page 16889) 64 32 (-56081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16889x1_3 : Sum (page 16889) 32 64 (-100080) := join (a:=32) (n:=32) (m:=32) (z:=(-43999)) (w:=(-56081)) p16889x1_2 p16889x2_3
private theorem p16889x0_3 : Sum (page 16889) 0 96 (-45589) := join (a:=0) (n:=32) (m:=64) (z:=54491) (w:=(-100080)) p16889x0_1 p16889x1_3
private theorem p16889x3_4 : Sum (page 16889) 96 32 39856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16889x4_5 : Sum (page 16889) 128 32 5943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16889x5_6 : Sum (page 16889) 160 21 16615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16889x4_6 : Sum (page 16889) 128 53 22558 := join (a:=128) (n:=32) (m:=21) (z:=5943) (w:=16615) p16889x4_5 p16889x5_6
private theorem p16889x3_6 : Sum (page 16889) 96 85 62414 := join (a:=96) (n:=32) (m:=53) (z:=39856) (w:=22558) p16889x3_4 p16889x4_6
private theorem p16889x0_6 : Sum (page 16889) 0 181 16825 := join (a:=0) (n:=96) (m:=85) (z:=(-45589)) (w:=62414) p16889x0_3 p16889x3_6
private theorem r16889 : Mixed 16889 16890 := rect_one (certify (K:=319) (blocks:=181) (s:=(-1193)) (t:=16825) (by decide +kernel) s16889x0_2 p16889x0_6 (by decide +kernel))
private theorem g16889 : Mixed 16890 16901 := from_sparse (skip_interval (n:=11) (w:=0x1006021e8840a02048100e02) (by decide +kernel))
private theorem s16901x0_1 : Sum (candidate 16901) 1 192 (-1503) := checked (by decide +kernel)
private theorem s16901x1_2 : Sum (candidate 16901) 193 127 420 := checked (by decide +kernel)
private theorem s16901x0_2 : Sum (candidate 16901) 1 319 (-1083) := join (a:=1) (n:=192) (m:=127) (z:=(-1503)) (w:=420) s16901x0_1 s16901x1_2
private theorem p16901x0_1 : Sum (page 16901) 0 32 54504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16901x1_2 : Sum (page 16901) 32 32 (-43966) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16901x2_3 : Sum (page 16901) 64 32 (-56102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16901x1_3 : Sum (page 16901) 32 64 (-100068) := join (a:=32) (n:=32) (m:=32) (z:=(-43966)) (w:=(-56102)) p16901x1_2 p16901x2_3
private theorem p16901x0_3 : Sum (page 16901) 0 96 (-45564) := join (a:=0) (n:=32) (m:=64) (z:=54504) (w:=(-100068)) p16901x0_1 p16901x1_3
private theorem p16901x3_4 : Sum (page 16901) 96 32 39799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16901x4_5 : Sum (page 16901) 128 32 5901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16901x5_6 : Sum (page 16901) 160 21 16579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16901x4_6 : Sum (page 16901) 128 53 22480 := join (a:=128) (n:=32) (m:=21) (z:=5901) (w:=16579) p16901x4_5 p16901x5_6
private theorem p16901x3_6 : Sum (page 16901) 96 85 62279 := join (a:=96) (n:=32) (m:=53) (z:=39799) (w:=22480) p16901x3_4 p16901x4_6
private theorem p16901x0_6 : Sum (page 16901) 0 181 16715 := join (a:=0) (n:=96) (m:=85) (z:=(-45564)) (w:=62279) p16901x0_3 p16901x3_6
private theorem r16901 : Mixed 16901 16902 := rect_one (certify (K:=319) (blocks:=181) (s:=(-1083)) (t:=16715) (by decide +kernel) s16901x0_2 p16901x0_6 (by decide +kernel))
private theorem g16901 : Mixed 16902 16903 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s16903x0_1 : Sum (candidate 16903) 1 192 (-1504) := checked (by decide +kernel)
private theorem s16903x1_2 : Sum (candidate 16903) 193 127 489 := checked (by decide +kernel)
private theorem s16903x0_2 : Sum (candidate 16903) 1 319 (-1015) := join (a:=1) (n:=192) (m:=127) (z:=(-1504)) (w:=489) s16903x0_1 s16903x1_2
private theorem p16903x0_1 : Sum (page 16903) 0 32 54459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16903x1_2 : Sum (page 16903) 32 32 (-43954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16903x2_3 : Sum (page 16903) 64 32 (-56140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16903x1_3 : Sum (page 16903) 32 64 (-100094) := join (a:=32) (n:=32) (m:=32) (z:=(-43954)) (w:=(-56140)) p16903x1_2 p16903x2_3
private theorem p16903x0_3 : Sum (page 16903) 0 96 (-45635) := join (a:=0) (n:=32) (m:=64) (z:=54459) (w:=(-100094)) p16903x0_1 p16903x1_3
private theorem p16903x3_4 : Sum (page 16903) 96 32 39790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16903x4_5 : Sum (page 16903) 128 32 5896 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16903x5_6 : Sum (page 16903) 160 21 16596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16903x4_6 : Sum (page 16903) 128 53 22492 := join (a:=128) (n:=32) (m:=21) (z:=5896) (w:=16596) p16903x4_5 p16903x5_6
private theorem p16903x3_6 : Sum (page 16903) 96 85 62282 := join (a:=96) (n:=32) (m:=53) (z:=39790) (w:=22492) p16903x3_4 p16903x4_6
private theorem p16903x0_6 : Sum (page 16903) 0 181 16647 := join (a:=0) (n:=96) (m:=85) (z:=(-45635)) (w:=62282) p16903x0_3 p16903x3_6
private theorem r16903 : Mixed 16903 16904 := rect_one (certify (K:=319) (blocks:=181) (s:=(-1015)) (t:=16647) (by decide +kernel) s16903x0_2 p16903x0_6 (by decide +kernel))
private theorem g16903 : Mixed 16904 16921 := from_sparse (skip_interval (n:=17) (w:=0x8038080604028081a10048084a04058080608) (by decide +kernel))
private theorem s16921x0_1 : Sum (candidate 16921) 1 192 (-1676) := checked (by decide +kernel)
private theorem s16921x1_2 : Sum (candidate 16921) 193 126 514 := checked (by decide +kernel)
private theorem s16921x0_2 : Sum (candidate 16921) 1 318 (-1162) := join (a:=1) (n:=192) (m:=126) (z:=(-1676)) (w:=514) s16921x0_1 s16921x1_2
private theorem p16921x0_1 : Sum (page 16921) 0 32 54457 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16921x1_2 : Sum (page 16921) 32 32 (-43872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16921x2_3 : Sum (page 16921) 64 32 (-56083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16921x1_3 : Sum (page 16921) 32 64 (-99955) := join (a:=32) (n:=32) (m:=32) (z:=(-43872)) (w:=(-56083)) p16921x1_2 p16921x2_3
private theorem p16921x0_3 : Sum (page 16921) 0 96 (-45498) := join (a:=0) (n:=32) (m:=64) (z:=54457) (w:=(-99955)) p16921x0_1 p16921x1_3
private theorem p16921x3_4 : Sum (page 16921) 96 32 39753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16921x4_5 : Sum (page 16921) 128 32 5898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16921x5_6 : Sum (page 16921) 160 21 16592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16921x4_6 : Sum (page 16921) 128 53 22490 := join (a:=128) (n:=32) (m:=21) (z:=5898) (w:=16592) p16921x4_5 p16921x5_6
private theorem p16921x3_6 : Sum (page 16921) 96 85 62243 := join (a:=96) (n:=32) (m:=53) (z:=39753) (w:=22490) p16921x3_4 p16921x4_6
private theorem p16921x0_6 : Sum (page 16921) 0 181 16745 := join (a:=0) (n:=96) (m:=85) (z:=(-45498)) (w:=62243) p16921x0_3 p16921x3_6
private theorem r16921 : Mixed 16921 16922 := rect_one (certify (K:=318) (blocks:=181) (s:=(-1162)) (t:=16745) (by decide +kernel) s16921x0_2 p16921x0_6 (by decide +kernel))
private theorem g16921 : Mixed 16922 16927 := from_sparse (skip_interval (n:=5) (w:=0x20c8100602) (by decide +kernel))
private theorem s16927x0_1 : Sum (candidate 16927) 1 192 (-1563) := checked (by decide +kernel)
private theorem s16927x1_2 : Sum (candidate 16927) 193 126 456 := checked (by decide +kernel)
private theorem s16927x0_2 : Sum (candidate 16927) 1 318 (-1107) := join (a:=1) (n:=192) (m:=126) (z:=(-1563)) (w:=456) s16927x0_1 s16927x1_2
private theorem p16927x0_1 : Sum (page 16927) 0 32 54432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16927x1_2 : Sum (page 16927) 32 32 (-43887) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16927x2_3 : Sum (page 16927) 64 32 (-56034) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16927x1_3 : Sum (page 16927) 32 64 (-99921) := join (a:=32) (n:=32) (m:=32) (z:=(-43887)) (w:=(-56034)) p16927x1_2 p16927x2_3
private theorem p16927x0_3 : Sum (page 16927) 0 96 (-45489) := join (a:=0) (n:=32) (m:=64) (z:=54432) (w:=(-99921)) p16927x0_1 p16927x1_3
private theorem p16927x3_4 : Sum (page 16927) 96 32 39705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16927x4_5 : Sum (page 16927) 128 32 5884 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16927x5_6 : Sum (page 16927) 160 21 16590 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16927x4_6 : Sum (page 16927) 128 53 22474 := join (a:=128) (n:=32) (m:=21) (z:=5884) (w:=16590) p16927x4_5 p16927x5_6
private theorem p16927x3_6 : Sum (page 16927) 96 85 62179 := join (a:=96) (n:=32) (m:=53) (z:=39705) (w:=22474) p16927x3_4 p16927x4_6
private theorem p16927x0_6 : Sum (page 16927) 0 181 16690 := join (a:=0) (n:=96) (m:=85) (z:=(-45489)) (w:=62179) p16927x0_3 p16927x3_6
private theorem r16927 : Mixed 16927 16928 := rect_one (certify (K:=318) (blocks:=181) (s:=(-1107)) (t:=16690) (by decide +kernel) s16927x0_2 p16927x0_6 (by decide +kernel))
private theorem g16927 : Mixed 16928 16931 := from_sparse (skip_interval (n:=3) (w:=0x8a220) (by decide +kernel))
private theorem s16931x0_1 : Sum (candidate 16931) 1 192 (-1554) := checked (by decide +kernel)
private theorem s16931x1_2 : Sum (candidate 16931) 193 126 398 := checked (by decide +kernel)
private theorem s16931x0_2 : Sum (candidate 16931) 1 318 (-1156) := join (a:=1) (n:=192) (m:=126) (z:=(-1554)) (w:=398) s16931x0_1 s16931x1_2
private theorem p16931x0_1 : Sum (page 16931) 0 32 54281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16931x1_2 : Sum (page 16931) 32 32 (-43776) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16931x2_3 : Sum (page 16931) 64 32 (-55990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16931x1_3 : Sum (page 16931) 32 64 (-99766) := join (a:=32) (n:=32) (m:=32) (z:=(-43776)) (w:=(-55990)) p16931x1_2 p16931x2_3
private theorem p16931x0_3 : Sum (page 16931) 0 96 (-45485) := join (a:=0) (n:=32) (m:=64) (z:=54281) (w:=(-99766)) p16931x0_1 p16931x1_3
private theorem p16931x3_4 : Sum (page 16931) 96 32 39724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16931x4_5 : Sum (page 16931) 128 32 5895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16931x5_6 : Sum (page 16931) 160 21 16605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16931x4_6 : Sum (page 16931) 128 53 22500 := join (a:=128) (n:=32) (m:=21) (z:=5895) (w:=16605) p16931x4_5 p16931x5_6
private theorem p16931x3_6 : Sum (page 16931) 96 85 62224 := join (a:=96) (n:=32) (m:=53) (z:=39724) (w:=22500) p16931x3_4 p16931x4_6
private theorem p16931x0_6 : Sum (page 16931) 0 181 16739 := join (a:=0) (n:=96) (m:=85) (z:=(-45485)) (w:=62224) p16931x0_3 p16931x3_6
private theorem r16931 : Mixed 16931 16932 := rect_one (certify (K:=318) (blocks:=181) (s:=(-1156)) (t:=16739) (by decide +kernel) s16931x0_2 p16931x0_6 (by decide +kernel))
private theorem g16931 : Mixed 16932 16937 := from_sparse (skip_interval (n:=5) (w:=0x8018080e04) (by decide +kernel))
private theorem s16937x0_1 : Sum (candidate 16937) 1 192 (-1620) := checked (by decide +kernel)
private theorem s16937x1_2 : Sum (candidate 16937) 193 126 342 := checked (by decide +kernel)
private theorem s16937x0_2 : Sum (candidate 16937) 1 318 (-1278) := join (a:=1) (n:=192) (m:=126) (z:=(-1620)) (w:=342) s16937x0_1 s16937x1_2
private theorem p16937x0_1 : Sum (page 16937) 0 32 54397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16937x1_2 : Sum (page 16937) 32 32 (-43848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16937x2_3 : Sum (page 16937) 64 32 (-55883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16937x1_3 : Sum (page 16937) 32 64 (-99731) := join (a:=32) (n:=32) (m:=32) (z:=(-43848)) (w:=(-55883)) p16937x1_2 p16937x2_3
private theorem p16937x0_3 : Sum (page 16937) 0 96 (-45334) := join (a:=0) (n:=32) (m:=64) (z:=54397) (w:=(-99731)) p16937x0_1 p16937x1_3
private theorem p16937x3_4 : Sum (page 16937) 96 32 39686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16937x4_5 : Sum (page 16937) 128 32 5956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16937x5_6 : Sum (page 16937) 160 21 16553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16937x4_6 : Sum (page 16937) 128 53 22509 := join (a:=128) (n:=32) (m:=21) (z:=5956) (w:=16553) p16937x4_5 p16937x5_6
private theorem p16937x3_6 : Sum (page 16937) 96 85 62195 := join (a:=96) (n:=32) (m:=53) (z:=39686) (w:=22509) p16937x3_4 p16937x4_6
private theorem p16937x0_6 : Sum (page 16937) 0 181 16861 := join (a:=0) (n:=96) (m:=85) (z:=(-45334)) (w:=62195) p16937x0_3 p16937x3_6
private theorem r16937 : Mixed 16937 16938 := rect_one (certify (K:=318) (blocks:=181) (s:=(-1278)) (t:=16861) (by decide +kernel) s16937x0_2 p16937x0_6 (by decide +kernel))
private theorem g16937 : Mixed 16938 16943 := from_sparse (skip_interval (n:=5) (w:=0x2018101a02) (by decide +kernel))
private theorem h0_1 : Mixed 16453 16454 := r16453
private theorem h1_2 : Mixed 16454 16477 := g16453
private theorem h2_3 : Mixed 16477 16478 := r16477
private theorem h1_3 : Mixed 16454 16478 := mixed_join (b:=16477) h1_2 h2_3
private theorem h0_3 : Mixed 16453 16478 := mixed_join (b:=16454) h0_1 h1_3
private theorem h3_4 : Mixed 16478 16481 := g16477
private theorem h4_5 : Mixed 16481 16482 := r16481
private theorem h5_6 : Mixed 16482 16487 := g16481
private theorem h4_6 : Mixed 16481 16487 := mixed_join (b:=16482) h4_5 h5_6
private theorem h3_6 : Mixed 16478 16487 := mixed_join (b:=16481) h3_4 h4_6
private theorem h0_6 : Mixed 16453 16487 := mixed_join (b:=16478) h0_3 h3_6
private theorem h6_7 : Mixed 16487 16488 := r16487
private theorem h7_8 : Mixed 16488 16493 := g16487
private theorem h8_9 : Mixed 16493 16494 := r16493
private theorem h7_9 : Mixed 16488 16494 := mixed_join (b:=16493) h7_8 h8_9
private theorem h6_9 : Mixed 16487 16494 := mixed_join (b:=16488) h6_7 h7_9
private theorem h9_10 : Mixed 16494 16519 := g16493
private theorem h10_11 : Mixed 16519 16520 := r16519
private theorem h11_12 : Mixed 16520 16529 := g16519
private theorem h10_12 : Mixed 16519 16529 := mixed_join (b:=16520) h10_11 h11_12
private theorem h9_12 : Mixed 16494 16529 := mixed_join (b:=16519) h9_10 h10_12
private theorem h6_12 : Mixed 16487 16529 := mixed_join (b:=16494) h6_9 h9_12
private theorem h0_12 : Mixed 16453 16529 := mixed_join (b:=16487) h0_6 h6_12
private theorem h12_13 : Mixed 16529 16530 := r16529
private theorem h13_14 : Mixed 16530 16547 := g16529
private theorem h14_15 : Mixed 16547 16548 := r16547
private theorem h13_15 : Mixed 16530 16548 := mixed_join (b:=16547) h13_14 h14_15
private theorem h12_15 : Mixed 16529 16548 := mixed_join (b:=16530) h12_13 h13_15
private theorem h15_16 : Mixed 16548 16553 := g16547
private theorem h16_17 : Mixed 16553 16554 := r16553
private theorem h17_18 : Mixed 16554 16561 := g16553
private theorem h16_18 : Mixed 16553 16561 := mixed_join (b:=16554) h16_17 h17_18
private theorem h15_18 : Mixed 16548 16561 := mixed_join (b:=16553) h15_16 h16_18
private theorem h12_18 : Mixed 16529 16561 := mixed_join (b:=16548) h12_15 h15_18
private theorem h18_19 : Mixed 16561 16562 := r16561
private theorem h19_20 : Mixed 16562 16567 := g16561
private theorem h20_21 : Mixed 16567 16568 := r16567
private theorem h19_21 : Mixed 16562 16568 := mixed_join (b:=16567) h19_20 h20_21
private theorem h18_21 : Mixed 16561 16568 := mixed_join (b:=16562) h18_19 h19_21
private theorem h21_22 : Mixed 16568 16573 := g16567
private theorem h22_23 : Mixed 16573 16574 := r16573
private theorem h23_24 : Mixed 16574 16603 := g16573
private theorem h22_24 : Mixed 16573 16603 := mixed_join (b:=16574) h22_23 h23_24
private theorem h21_24 : Mixed 16568 16603 := mixed_join (b:=16573) h21_22 h22_24
private theorem h18_24 : Mixed 16561 16603 := mixed_join (b:=16568) h18_21 h21_24
private theorem h12_24 : Mixed 16529 16603 := mixed_join (b:=16561) h12_18 h18_24
private theorem h0_24 : Mixed 16453 16603 := mixed_join (b:=16529) h0_12 h12_24
private theorem h24_25 : Mixed 16603 16604 := r16603
private theorem h25_26 : Mixed 16604 16607 := g16603
private theorem h26_27 : Mixed 16607 16608 := r16607
private theorem h25_27 : Mixed 16604 16608 := mixed_join (b:=16607) h25_26 h26_27
private theorem h24_27 : Mixed 16603 16608 := mixed_join (b:=16604) h24_25 h25_27
private theorem h27_28 : Mixed 16608 16619 := g16607
private theorem h28_29 : Mixed 16619 16620 := r16619
private theorem h29_30 : Mixed 16620 16631 := g16619
private theorem h28_30 : Mixed 16619 16631 := mixed_join (b:=16620) h28_29 h29_30
private theorem h27_30 : Mixed 16608 16631 := mixed_join (b:=16619) h27_28 h28_30
private theorem h24_30 : Mixed 16603 16631 := mixed_join (b:=16608) h24_27 h27_30
private theorem h30_31 : Mixed 16631 16632 := r16631
private theorem h31_32 : Mixed 16632 16633 := g16631
private theorem h32_33 : Mixed 16633 16634 := r16633
private theorem h31_33 : Mixed 16632 16634 := mixed_join (b:=16633) h31_32 h32_33
private theorem h30_33 : Mixed 16631 16634 := mixed_join (b:=16632) h30_31 h31_33
private theorem h33_34 : Mixed 16634 16649 := g16633
private theorem h34_35 : Mixed 16649 16650 := r16649
private theorem h35_36 : Mixed 16650 16651 := g16649
private theorem h34_36 : Mixed 16649 16651 := mixed_join (b:=16650) h34_35 h35_36
private theorem h33_36 : Mixed 16634 16651 := mixed_join (b:=16649) h33_34 h34_36
private theorem h30_36 : Mixed 16631 16651 := mixed_join (b:=16634) h30_33 h33_36
private theorem h24_36 : Mixed 16603 16651 := mixed_join (b:=16631) h24_30 h30_36
private theorem h36_37 : Mixed 16651 16652 := r16651
private theorem h37_38 : Mixed 16652 16657 := g16651
private theorem h38_39 : Mixed 16657 16658 := r16657
private theorem h37_39 : Mixed 16652 16658 := mixed_join (b:=16657) h37_38 h38_39
private theorem h36_39 : Mixed 16651 16658 := mixed_join (b:=16652) h36_37 h37_39
private theorem h39_40 : Mixed 16658 16661 := g16657
private theorem h40_41 : Mixed 16661 16662 := r16661
private theorem h41_42 : Mixed 16662 16673 := g16661
private theorem h40_42 : Mixed 16661 16673 := mixed_join (b:=16662) h40_41 h41_42
private theorem h39_42 : Mixed 16658 16673 := mixed_join (b:=16661) h39_40 h40_42
private theorem h36_42 : Mixed 16651 16673 := mixed_join (b:=16658) h36_39 h39_42
private theorem h42_43 : Mixed 16673 16674 := r16673
private theorem h43_44 : Mixed 16674 16691 := g16673
private theorem h44_45 : Mixed 16691 16692 := r16691
private theorem h43_45 : Mixed 16674 16692 := mixed_join (b:=16691) h43_44 h44_45
private theorem h42_45 : Mixed 16673 16692 := mixed_join (b:=16674) h42_43 h43_45
private theorem h45_46 : Mixed 16692 16693 := g16691
private theorem h46_47 : Mixed 16693 16694 := r16693
private theorem h47_48 : Mixed 16694 16699 := g16693
private theorem h46_48 : Mixed 16693 16699 := mixed_join (b:=16694) h46_47 h47_48
private theorem h45_48 : Mixed 16692 16699 := mixed_join (b:=16693) h45_46 h46_48
private theorem h42_48 : Mixed 16673 16699 := mixed_join (b:=16692) h42_45 h45_48
private theorem h36_48 : Mixed 16651 16699 := mixed_join (b:=16673) h36_42 h42_48
private theorem h24_48 : Mixed 16603 16699 := mixed_join (b:=16651) h24_36 h36_48
private theorem h0_48 : Mixed 16453 16699 := mixed_join (b:=16603) h0_24 h24_48
private theorem h48_49 : Mixed 16699 16700 := r16699
private theorem h49_50 : Mixed 16700 16703 := g16699
private theorem h50_51 : Mixed 16703 16704 := r16703
private theorem h49_51 : Mixed 16700 16704 := mixed_join (b:=16703) h49_50 h50_51
private theorem h48_51 : Mixed 16699 16704 := mixed_join (b:=16700) h48_49 h49_51
private theorem h51_52 : Mixed 16704 16729 := g16703
private theorem h52_53 : Mixed 16729 16730 := r16729
private theorem h53_54 : Mixed 16730 16741 := g16729
private theorem h52_54 : Mixed 16729 16741 := mixed_join (b:=16730) h52_53 h53_54
private theorem h51_54 : Mixed 16704 16741 := mixed_join (b:=16729) h51_52 h52_54
private theorem h48_54 : Mixed 16699 16741 := mixed_join (b:=16704) h48_51 h51_54
private theorem h54_55 : Mixed 16741 16742 := r16741
private theorem h55_56 : Mixed 16742 16747 := g16741
private theorem h56_57 : Mixed 16747 16748 := r16747
private theorem h55_57 : Mixed 16742 16748 := mixed_join (b:=16747) h55_56 h56_57
private theorem h54_57 : Mixed 16741 16748 := mixed_join (b:=16742) h54_55 h55_57
private theorem h57_58 : Mixed 16748 16759 := g16747
private theorem h58_59 : Mixed 16759 16760 := r16759
private theorem h59_60 : Mixed 16760 16763 := g16759
private theorem h58_60 : Mixed 16759 16763 := mixed_join (b:=16760) h58_59 h59_60
private theorem h57_60 : Mixed 16748 16763 := mixed_join (b:=16759) h57_58 h58_60
private theorem h54_60 : Mixed 16741 16763 := mixed_join (b:=16748) h54_57 h57_60
private theorem h48_60 : Mixed 16699 16763 := mixed_join (b:=16741) h48_54 h54_60
private theorem h60_61 : Mixed 16763 16764 := r16763
private theorem h61_62 : Mixed 16764 16787 := g16763
private theorem h62_63 : Mixed 16787 16788 := r16787
private theorem h61_63 : Mixed 16764 16788 := mixed_join (b:=16787) h61_62 h62_63
private theorem h60_63 : Mixed 16763 16788 := mixed_join (b:=16764) h60_61 h61_63
private theorem h63_64 : Mixed 16788 16807 := g16787
private theorem h64_65 : Mixed 16807 16808 := r16807
private theorem h65_66 : Mixed 16808 16811 := g16807
private theorem h64_66 : Mixed 16807 16811 := mixed_join (b:=16808) h64_65 h65_66
private theorem h63_66 : Mixed 16788 16811 := mixed_join (b:=16807) h63_64 h64_66
private theorem h60_66 : Mixed 16763 16811 := mixed_join (b:=16788) h60_63 h63_66
private theorem h66_67 : Mixed 16811 16812 := r16811
private theorem h67_68 : Mixed 16812 16823 := g16811
private theorem h68_69 : Mixed 16823 16824 := r16823
private theorem h67_69 : Mixed 16812 16824 := mixed_join (b:=16823) h67_68 h68_69
private theorem h66_69 : Mixed 16811 16824 := mixed_join (b:=16812) h66_67 h67_69
private theorem h69_70 : Mixed 16824 16829 := g16823
private theorem h70_71 : Mixed 16829 16830 := r16829
private theorem h71_72 : Mixed 16830 16831 := g16829
private theorem h70_72 : Mixed 16829 16831 := mixed_join (b:=16830) h70_71 h71_72
private theorem h69_72 : Mixed 16824 16831 := mixed_join (b:=16829) h69_70 h70_72
private theorem h66_72 : Mixed 16811 16831 := mixed_join (b:=16824) h66_69 h69_72
private theorem h60_72 : Mixed 16763 16831 := mixed_join (b:=16811) h60_66 h66_72
private theorem h48_72 : Mixed 16699 16831 := mixed_join (b:=16763) h48_60 h60_72
private theorem h72_73 : Mixed 16831 16832 := r16831
private theorem h73_74 : Mixed 16832 16843 := g16831
private theorem h74_75 : Mixed 16843 16844 := r16843
private theorem h73_75 : Mixed 16832 16844 := mixed_join (b:=16843) h73_74 h74_75
private theorem h72_75 : Mixed 16831 16844 := mixed_join (b:=16832) h72_73 h73_75
private theorem h75_76 : Mixed 16844 16871 := g16843
private theorem h76_77 : Mixed 16871 16872 := r16871
private theorem h77_78 : Mixed 16872 16879 := g16871
private theorem h76_78 : Mixed 16871 16879 := mixed_join (b:=16872) h76_77 h77_78
private theorem h75_78 : Mixed 16844 16879 := mixed_join (b:=16871) h75_76 h76_78
private theorem h72_78 : Mixed 16831 16879 := mixed_join (b:=16844) h72_75 h75_78
private theorem h78_79 : Mixed 16879 16880 := r16879
private theorem h79_80 : Mixed 16880 16883 := g16879
private theorem h80_81 : Mixed 16883 16884 := r16883
private theorem h79_81 : Mixed 16880 16884 := mixed_join (b:=16883) h79_80 h80_81
private theorem h78_81 : Mixed 16879 16884 := mixed_join (b:=16880) h78_79 h79_81
private theorem h81_82 : Mixed 16884 16889 := g16883
private theorem h82_83 : Mixed 16889 16890 := r16889
private theorem h83_84 : Mixed 16890 16901 := g16889
private theorem h82_84 : Mixed 16889 16901 := mixed_join (b:=16890) h82_83 h83_84
private theorem h81_84 : Mixed 16884 16901 := mixed_join (b:=16889) h81_82 h82_84
private theorem h78_84 : Mixed 16879 16901 := mixed_join (b:=16884) h78_81 h81_84
private theorem h72_84 : Mixed 16831 16901 := mixed_join (b:=16879) h72_78 h78_84
private theorem h84_85 : Mixed 16901 16902 := r16901
private theorem h85_86 : Mixed 16902 16903 := g16901
private theorem h86_87 : Mixed 16903 16904 := r16903
private theorem h85_87 : Mixed 16902 16904 := mixed_join (b:=16903) h85_86 h86_87
private theorem h84_87 : Mixed 16901 16904 := mixed_join (b:=16902) h84_85 h85_87
private theorem h87_88 : Mixed 16904 16921 := g16903
private theorem h88_89 : Mixed 16921 16922 := r16921
private theorem h89_90 : Mixed 16922 16927 := g16921
private theorem h88_90 : Mixed 16921 16927 := mixed_join (b:=16922) h88_89 h89_90
private theorem h87_90 : Mixed 16904 16927 := mixed_join (b:=16921) h87_88 h88_90
private theorem h84_90 : Mixed 16901 16927 := mixed_join (b:=16904) h84_87 h87_90
private theorem h90_91 : Mixed 16927 16928 := r16927
private theorem h91_92 : Mixed 16928 16931 := g16927
private theorem h92_93 : Mixed 16931 16932 := r16931
private theorem h91_93 : Mixed 16928 16932 := mixed_join (b:=16931) h91_92 h92_93
private theorem h90_93 : Mixed 16927 16932 := mixed_join (b:=16928) h90_91 h91_93
private theorem h93_94 : Mixed 16932 16937 := g16931
private theorem h94_95 : Mixed 16937 16938 := r16937
private theorem h95_96 : Mixed 16938 16943 := g16937
private theorem h94_96 : Mixed 16937 16943 := mixed_join (b:=16938) h94_95 h95_96
private theorem h93_96 : Mixed 16932 16943 := mixed_join (b:=16937) h93_94 h94_96
private theorem h90_96 : Mixed 16927 16943 := mixed_join (b:=16932) h90_93 h93_96
private theorem h84_96 : Mixed 16901 16943 := mixed_join (b:=16927) h84_90 h90_96
private theorem h72_96 : Mixed 16831 16943 := mixed_join (b:=16901) h72_84 h84_96
private theorem h48_96 : Mixed 16699 16943 := mixed_join (b:=16831) h48_72 h72_96
private theorem h0_96 : Mixed 16453 16943 := mixed_join (b:=16699) h0_48 h48_96
public theorem rows : Mixed 16453 16943 := h0_96
end ButheNumeric.Rect.RectGroup041
