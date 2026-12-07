module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup042
private theorem s16943x0_1 : Sum (candidate 16943) 1 192 (-1441) := checked (by decide +kernel)
private theorem s16943x1_2 : Sum (candidate 16943) 193 126 259 := checked (by decide +kernel)
private theorem s16943x0_2 : Sum (candidate 16943) 1 318 (-1182) := join (a:=1) (n:=192) (m:=126) (z:=(-1441)) (w:=259) s16943x0_1 s16943x1_2
private theorem p16943x0_1 : Sum (page 16943) 0 32 54345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16943x1_2 : Sum (page 16943) 32 32 (-43828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16943x2_3 : Sum (page 16943) 64 32 (-55951) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16943x1_3 : Sum (page 16943) 32 64 (-99779) := join (a:=32) (n:=32) (m:=32) (z:=(-43828)) (w:=(-55951)) p16943x1_2 p16943x2_3
private theorem p16943x0_3 : Sum (page 16943) 0 96 (-45434) := join (a:=0) (n:=32) (m:=64) (z:=54345) (w:=(-99779)) p16943x0_1 p16943x1_3
private theorem p16943x3_4 : Sum (page 16943) 96 32 39677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16943x4_5 : Sum (page 16943) 128 32 5918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16943x5_6 : Sum (page 16943) 160 21 16604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16943x4_6 : Sum (page 16943) 128 53 22522 := join (a:=128) (n:=32) (m:=21) (z:=5918) (w:=16604) p16943x4_5 p16943x5_6
private theorem p16943x3_6 : Sum (page 16943) 96 85 62199 := join (a:=96) (n:=32) (m:=53) (z:=39677) (w:=22522) p16943x3_4 p16943x4_6
private theorem p16943x0_6 : Sum (page 16943) 0 181 16765 := join (a:=0) (n:=96) (m:=85) (z:=(-45434)) (w:=62199) p16943x0_3 p16943x3_6
private theorem r16943 : Mixed 16943 16944 := rect_one (certify (K:=318) (blocks:=181) (s:=(-1182)) (t:=16765) (by decide +kernel) s16943x0_2 p16943x0_6 (by decide +kernel))
private theorem g16943 : Mixed 16944 16963 := from_sparse (skip_interval (n:=19) (w:=0x80e40018083e04028080608058082204048080a10) (by decide +kernel))
private theorem s16963x0_1 : Sum (candidate 16963) 1 192 (-1438) := checked (by decide +kernel)
private theorem s16963x1_2 : Sum (candidate 16963) 193 127 379 := checked (by decide +kernel)
private theorem s16963x0_2 : Sum (candidate 16963) 1 319 (-1059) := join (a:=1) (n:=192) (m:=127) (z:=(-1438)) (w:=379) s16963x0_1 s16963x1_2
private theorem p16963x0_1 : Sum (page 16963) 0 32 54241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16963x1_2 : Sum (page 16963) 32 32 (-43732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16963x2_3 : Sum (page 16963) 64 32 (-55852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16963x1_3 : Sum (page 16963) 32 64 (-99584) := join (a:=32) (n:=32) (m:=32) (z:=(-43732)) (w:=(-55852)) p16963x1_2 p16963x2_3
private theorem p16963x0_3 : Sum (page 16963) 0 96 (-45343) := join (a:=0) (n:=32) (m:=64) (z:=54241) (w:=(-99584)) p16963x0_1 p16963x1_3
private theorem p16963x3_4 : Sum (page 16963) 96 32 39616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16963x4_5 : Sum (page 16963) 128 32 5907 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16963x5_6 : Sum (page 16963) 160 20 7579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16963x4_6 : Sum (page 16963) 128 52 13486 := join (a:=128) (n:=32) (m:=20) (z:=5907) (w:=7579) p16963x4_5 p16963x5_6
private theorem p16963x3_6 : Sum (page 16963) 96 84 53102 := join (a:=96) (n:=32) (m:=52) (z:=39616) (w:=13486) p16963x3_4 p16963x4_6
private theorem p16963x0_6 : Sum (page 16963) 0 180 7759 := join (a:=0) (n:=96) (m:=84) (z:=(-45343)) (w:=53102) p16963x0_3 p16963x3_6
private theorem r16963 : Mixed 16963 16964 := rect_one (certify (K:=319) (blocks:=180) (s:=(-1059)) (t:=7759) (by decide +kernel) s16963x0_2 p16963x0_6 (by decide +kernel))
private theorem g16963 : Mixed 16964 16979 := from_sparse (skip_interval (n:=15) (w:=0x806100c8081604018088e08178081204) (by decide +kernel))
private theorem s16979x0_1 : Sum (candidate 16979) 1 192 (-1442) := checked (by decide +kernel)
private theorem s16979x1_2 : Sum (candidate 16979) 193 127 322 := checked (by decide +kernel)
private theorem s16979x0_2 : Sum (candidate 16979) 1 319 (-1120) := join (a:=1) (n:=192) (m:=127) (z:=(-1442)) (w:=322) s16979x0_1 s16979x1_2
private theorem p16979x0_1 : Sum (page 16979) 0 32 54244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16979x1_2 : Sum (page 16979) 32 32 (-43658) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16979x2_3 : Sum (page 16979) 64 32 (-55848) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16979x1_3 : Sum (page 16979) 32 64 (-99506) := join (a:=32) (n:=32) (m:=32) (z:=(-43658)) (w:=(-55848)) p16979x1_2 p16979x2_3
private theorem p16979x0_3 : Sum (page 16979) 0 96 (-45262) := join (a:=0) (n:=32) (m:=64) (z:=54244) (w:=(-99506)) p16979x0_1 p16979x1_3
private theorem p16979x3_4 : Sum (page 16979) 96 32 39543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16979x4_5 : Sum (page 16979) 128 32 5956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16979x5_6 : Sum (page 16979) 160 20 7583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16979x4_6 : Sum (page 16979) 128 52 13539 := join (a:=128) (n:=32) (m:=20) (z:=5956) (w:=7583) p16979x4_5 p16979x5_6
private theorem p16979x3_6 : Sum (page 16979) 96 84 53082 := join (a:=96) (n:=32) (m:=52) (z:=39543) (w:=13539) p16979x3_4 p16979x4_6
private theorem p16979x0_6 : Sum (page 16979) 0 180 7820 := join (a:=0) (n:=96) (m:=84) (z:=(-45262)) (w:=53082) p16979x0_3 p16979x3_6
private theorem r16979 : Mixed 16979 16980 := rect_one (certify (K:=319) (blocks:=180) (s:=(-1120)) (t:=7820) (by decide +kernel) s16979x0_2 p16979x0_6 (by decide +kernel))
private theorem g16979 : Mixed 16980 16981 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s16981x0_1 : Sum (candidate 16981) 1 192 (-1415) := checked (by decide +kernel)
private theorem s16981x1_2 : Sum (candidate 16981) 193 127 323 := checked (by decide +kernel)
private theorem s16981x0_2 : Sum (candidate 16981) 1 319 (-1092) := join (a:=1) (n:=192) (m:=127) (z:=(-1415)) (w:=323) s16981x0_1 s16981x1_2
private theorem p16981x0_1 : Sum (page 16981) 0 32 54201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16981x1_2 : Sum (page 16981) 32 32 (-43637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16981x2_3 : Sum (page 16981) 64 32 (-55869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16981x1_3 : Sum (page 16981) 32 64 (-99506) := join (a:=32) (n:=32) (m:=32) (z:=(-43637)) (w:=(-55869)) p16981x1_2 p16981x2_3
private theorem p16981x0_3 : Sum (page 16981) 0 96 (-45305) := join (a:=0) (n:=32) (m:=64) (z:=54201) (w:=(-99506)) p16981x0_1 p16981x1_3
private theorem p16981x3_4 : Sum (page 16981) 96 32 39541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16981x4_5 : Sum (page 16981) 128 32 5947 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16981x5_6 : Sum (page 16981) 160 20 7609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16981x4_6 : Sum (page 16981) 128 52 13556 := join (a:=128) (n:=32) (m:=20) (z:=5947) (w:=7609) p16981x4_5 p16981x5_6
private theorem p16981x3_6 : Sum (page 16981) 96 84 53097 := join (a:=96) (n:=32) (m:=52) (z:=39541) (w:=13556) p16981x3_4 p16981x4_6
private theorem p16981x0_6 : Sum (page 16981) 0 180 7792 := join (a:=0) (n:=96) (m:=84) (z:=(-45305)) (w:=53097) p16981x0_3 p16981x3_6
private theorem r16981 : Mixed 16981 16982 := rect_one (certify (K:=319) (blocks:=180) (s:=(-1092)) (t:=7792) (by decide +kernel) s16981x0_2 p16981x0_6 (by decide +kernel))
private theorem g16981 : Mixed 16982 16987 := from_sparse (skip_interval (n:=5) (w:=0x2028203602) (by decide +kernel))
private theorem s16987x0_1 : Sum (candidate 16987) 1 192 (-1439) := checked (by decide +kernel)
private theorem s16987x1_2 : Sum (candidate 16987) 193 127 344 := checked (by decide +kernel)
private theorem s16987x0_2 : Sum (candidate 16987) 1 319 (-1095) := join (a:=1) (n:=192) (m:=127) (z:=(-1439)) (w:=344) s16987x0_1 s16987x1_2
private theorem p16987x0_1 : Sum (page 16987) 0 32 54205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16987x1_2 : Sum (page 16987) 32 32 (-43731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16987x2_3 : Sum (page 16987) 64 32 (-55879) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16987x1_3 : Sum (page 16987) 32 64 (-99610) := join (a:=32) (n:=32) (m:=32) (z:=(-43731)) (w:=(-55879)) p16987x1_2 p16987x2_3
private theorem p16987x0_3 : Sum (page 16987) 0 96 (-45405) := join (a:=0) (n:=32) (m:=64) (z:=54205) (w:=(-99610)) p16987x0_1 p16987x1_3
private theorem p16987x3_4 : Sum (page 16987) 96 32 39652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16987x4_5 : Sum (page 16987) 128 32 5931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16987x5_6 : Sum (page 16987) 160 20 7617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16987x4_6 : Sum (page 16987) 128 52 13548 := join (a:=128) (n:=32) (m:=20) (z:=5931) (w:=7617) p16987x4_5 p16987x5_6
private theorem p16987x3_6 : Sum (page 16987) 96 84 53200 := join (a:=96) (n:=32) (m:=52) (z:=39652) (w:=13548) p16987x3_4 p16987x4_6
private theorem p16987x0_6 : Sum (page 16987) 0 180 7795 := join (a:=0) (n:=96) (m:=84) (z:=(-45405)) (w:=53200) p16987x0_3 p16987x3_6
private theorem r16987 : Mixed 16987 16988 := rect_one (certify (K:=319) (blocks:=180) (s:=(-1095)) (t:=7795) (by decide +kernel) s16987x0_2 p16987x0_6 (by decide +kernel))
private theorem g16987 : Mixed 16988 16993 := from_sparse (skip_interval (n:=5) (w:=0x20068080604) (by decide +kernel))
private theorem s16993x0_1 : Sum (candidate 16993) 1 192 (-1446) := checked (by decide +kernel)
private theorem s16993x1_2 : Sum (candidate 16993) 193 127 378 := checked (by decide +kernel)
private theorem s16993x0_2 : Sum (candidate 16993) 1 319 (-1068) := join (a:=1) (n:=192) (m:=127) (z:=(-1446)) (w:=378) s16993x0_1 s16993x1_2
private theorem p16993x0_1 : Sum (page 16993) 0 32 54198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16993x1_2 : Sum (page 16993) 32 32 (-43746) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16993x2_3 : Sum (page 16993) 64 32 (-55701) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16993x1_3 : Sum (page 16993) 32 64 (-99447) := join (a:=32) (n:=32) (m:=32) (z:=(-43746)) (w:=(-55701)) p16993x1_2 p16993x2_3
private theorem p16993x0_3 : Sum (page 16993) 0 96 (-45249) := join (a:=0) (n:=32) (m:=64) (z:=54198) (w:=(-99447)) p16993x0_1 p16993x1_3
private theorem p16993x3_4 : Sum (page 16993) 96 32 39620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16993x4_5 : Sum (page 16993) 128 32 5819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16993x5_6 : Sum (page 16993) 160 20 7578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p16993x4_6 : Sum (page 16993) 128 52 13397 := join (a:=128) (n:=32) (m:=20) (z:=5819) (w:=7578) p16993x4_5 p16993x5_6
private theorem p16993x3_6 : Sum (page 16993) 96 84 53017 := join (a:=96) (n:=32) (m:=52) (z:=39620) (w:=13397) p16993x3_4 p16993x4_6
private theorem p16993x0_6 : Sum (page 16993) 0 180 7768 := join (a:=0) (n:=96) (m:=84) (z:=(-45249)) (w:=53017) p16993x0_3 p16993x3_6
private theorem r16993 : Mixed 16993 16994 := rect_one (certify (K:=319) (blocks:=180) (s:=(-1068)) (t:=7768) (by decide +kernel) s16993x0_2 p16993x0_6 (by decide +kernel))
private theorem g16993 : Mixed 16994 17011 := from_sparse (skip_interval (n:=17) (w:=0x224840060202810620204820b2020b8100602) (by decide +kernel))
private theorem s17011x0_1 : Sum (candidate 17011) 1 192 (-1395) := checked (by decide +kernel)
private theorem s17011x1_2 : Sum (candidate 17011) 193 126 347 := checked (by decide +kernel)
private theorem s17011x0_2 : Sum (candidate 17011) 1 318 (-1048) := join (a:=1) (n:=192) (m:=126) (z:=(-1395)) (w:=347) s17011x0_1 s17011x1_2
private theorem p17011x0_1 : Sum (page 17011) 0 32 54176 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17011x1_2 : Sum (page 17011) 32 32 (-43626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17011x2_3 : Sum (page 17011) 64 32 (-55741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17011x1_3 : Sum (page 17011) 32 64 (-99367) := join (a:=32) (n:=32) (m:=32) (z:=(-43626)) (w:=(-55741)) p17011x1_2 p17011x2_3
private theorem p17011x0_3 : Sum (page 17011) 0 96 (-45191) := join (a:=0) (n:=32) (m:=64) (z:=54176) (w:=(-99367)) p17011x0_1 p17011x1_3
private theorem p17011x3_4 : Sum (page 17011) 96 32 39503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17011x4_5 : Sum (page 17011) 128 32 5844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17011x5_6 : Sum (page 17011) 160 20 7571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17011x4_6 : Sum (page 17011) 128 52 13415 := join (a:=128) (n:=32) (m:=20) (z:=5844) (w:=7571) p17011x4_5 p17011x5_6
private theorem p17011x3_6 : Sum (page 17011) 96 84 52918 := join (a:=96) (n:=32) (m:=52) (z:=39503) (w:=13415) p17011x3_4 p17011x4_6
private theorem p17011x0_6 : Sum (page 17011) 0 180 7727 := join (a:=0) (n:=96) (m:=84) (z:=(-45191)) (w:=52918) p17011x0_3 p17011x3_6
private theorem r17011 : Mixed 17011 17012 := rect_one (certify (K:=318) (blocks:=180) (s:=(-1048)) (t:=7727) (by decide +kernel) s17011x0_2 p17011x0_6 (by decide +kernel))
private theorem g17011 : Mixed 17012 17021 := from_sparse (skip_interval (n:=9) (w:=0x4048080e08028080604) (by decide +kernel))
private theorem s17021x0_1 : Sum (candidate 17021) 1 192 (-1342) := checked (by decide +kernel)
private theorem s17021x1_2 : Sum (candidate 17021) 193 126 166 := checked (by decide +kernel)
private theorem s17021x0_2 : Sum (candidate 17021) 1 318 (-1176) := join (a:=1) (n:=192) (m:=126) (z:=(-1342)) (w:=166) s17021x0_1 s17021x1_2
private theorem p17021x0_1 : Sum (page 17021) 0 32 54121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17021x1_2 : Sum (page 17021) 32 32 (-43575) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17021x2_3 : Sum (page 17021) 64 32 (-55689) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17021x1_3 : Sum (page 17021) 32 64 (-99264) := join (a:=32) (n:=32) (m:=32) (z:=(-43575)) (w:=(-55689)) p17021x1_2 p17021x2_3
private theorem p17021x0_3 : Sum (page 17021) 0 96 (-45143) := join (a:=0) (n:=32) (m:=64) (z:=54121) (w:=(-99264)) p17021x0_1 p17021x1_3
private theorem p17021x3_4 : Sum (page 17021) 96 32 39559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17021x4_5 : Sum (page 17021) 128 32 5875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17021x5_6 : Sum (page 17021) 160 20 7564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17021x4_6 : Sum (page 17021) 128 52 13439 := join (a:=128) (n:=32) (m:=20) (z:=5875) (w:=7564) p17021x4_5 p17021x5_6
private theorem p17021x3_6 : Sum (page 17021) 96 84 52998 := join (a:=96) (n:=32) (m:=52) (z:=39559) (w:=13439) p17021x3_4 p17021x4_6
private theorem p17021x0_6 : Sum (page 17021) 0 180 7855 := join (a:=0) (n:=96) (m:=84) (z:=(-45143)) (w:=52998) p17021x0_3 p17021x3_6
private theorem r17021 : Mixed 17021 17022 := rect_one (certify (K:=318) (blocks:=180) (s:=(-1176)) (t:=7855) (by decide +kernel) s17021x0_2 p17021x0_6 (by decide +kernel))
private theorem g17021 : Mixed 17022 17027 := from_sparse (skip_interval (n:=5) (w:=0x201a003a02) (by decide +kernel))
private theorem s17027x0_1 : Sum (candidate 17027) 1 192 (-1334) := checked (by decide +kernel)
private theorem s17027x1_2 : Sum (candidate 17027) 193 126 251 := checked (by decide +kernel)
private theorem s17027x0_2 : Sum (candidate 17027) 1 318 (-1083) := join (a:=1) (n:=192) (m:=126) (z:=(-1334)) (w:=251) s17027x0_1 s17027x1_2
private theorem p17027x0_1 : Sum (page 17027) 0 32 54085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17027x1_2 : Sum (page 17027) 32 32 (-43677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17027x2_3 : Sum (page 17027) 64 32 (-55677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17027x1_3 : Sum (page 17027) 32 64 (-99354) := join (a:=32) (n:=32) (m:=32) (z:=(-43677)) (w:=(-55677)) p17027x1_2 p17027x2_3
private theorem p17027x0_3 : Sum (page 17027) 0 96 (-45269) := join (a:=0) (n:=32) (m:=64) (z:=54085) (w:=(-99354)) p17027x0_1 p17027x1_3
private theorem p17027x3_4 : Sum (page 17027) 96 32 39527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17027x4_5 : Sum (page 17027) 128 32 5934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17027x5_6 : Sum (page 17027) 160 20 7570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17027x4_6 : Sum (page 17027) 128 52 13504 := join (a:=128) (n:=32) (m:=20) (z:=5934) (w:=7570) p17027x4_5 p17027x5_6
private theorem p17027x3_6 : Sum (page 17027) 96 84 53031 := join (a:=96) (n:=32) (m:=52) (z:=39527) (w:=13504) p17027x3_4 p17027x4_6
private theorem p17027x0_6 : Sum (page 17027) 0 180 7762 := join (a:=0) (n:=96) (m:=84) (z:=(-45269)) (w:=53031) p17027x0_3 p17027x3_6
private theorem r17027 : Mixed 17027 17028 := rect_one (certify (K:=318) (blocks:=180) (s:=(-1083)) (t:=7762) (by decide +kernel) s17027x0_2 p17027x0_6 (by decide +kernel))
private theorem g17027 : Mixed 17028 17029 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s17029x0_1 : Sum (candidate 17029) 1 192 (-1309) := checked (by decide +kernel)
private theorem s17029x1_2 : Sum (candidate 17029) 193 126 276 := checked (by decide +kernel)
private theorem s17029x0_2 : Sum (candidate 17029) 1 318 (-1033) := join (a:=1) (n:=192) (m:=126) (z:=(-1309)) (w:=276) s17029x0_1 s17029x1_2
private theorem p17029x0_1 : Sum (page 17029) 0 32 54087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17029x1_2 : Sum (page 17029) 32 32 (-43626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17029x2_3 : Sum (page 17029) 64 32 (-55699) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17029x1_3 : Sum (page 17029) 32 64 (-99325) := join (a:=32) (n:=32) (m:=32) (z:=(-43626)) (w:=(-55699)) p17029x1_2 p17029x2_3
private theorem p17029x0_3 : Sum (page 17029) 0 96 (-45238) := join (a:=0) (n:=32) (m:=64) (z:=54087) (w:=(-99325)) p17029x0_1 p17029x1_3
private theorem p17029x3_4 : Sum (page 17029) 96 32 39479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17029x4_5 : Sum (page 17029) 128 32 5908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17029x5_6 : Sum (page 17029) 160 20 7563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17029x4_6 : Sum (page 17029) 128 52 13471 := join (a:=128) (n:=32) (m:=20) (z:=5908) (w:=7563) p17029x4_5 p17029x5_6
private theorem p17029x3_6 : Sum (page 17029) 96 84 52950 := join (a:=96) (n:=32) (m:=52) (z:=39479) (w:=13471) p17029x3_4 p17029x4_6
private theorem p17029x0_6 : Sum (page 17029) 0 180 7712 := join (a:=0) (n:=96) (m:=84) (z:=(-45238)) (w:=52950) p17029x0_3 p17029x3_6
private theorem r17029 : Mixed 17029 17030 := rect_one (certify (K:=318) (blocks:=180) (s:=(-1033)) (t:=7712) (by decide +kernel) s17029x0_2 p17029x0_6 (by decide +kernel))
private theorem g17029 : Mixed 17030 17033 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s17033x0_1 : Sum (candidate 17033) 1 192 (-1300) := checked (by decide +kernel)
private theorem s17033x1_2 : Sum (candidate 17033) 193 126 227 := checked (by decide +kernel)
private theorem s17033x0_2 : Sum (candidate 17033) 1 318 (-1073) := join (a:=1) (n:=192) (m:=126) (z:=(-1300)) (w:=227) s17033x0_1 s17033x1_2
private theorem p17033x0_1 : Sum (page 17033) 0 32 54077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17033x1_2 : Sum (page 17033) 32 32 (-43562) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17033x2_3 : Sum (page 17033) 64 32 (-55667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17033x1_3 : Sum (page 17033) 32 64 (-99229) := join (a:=32) (n:=32) (m:=32) (z:=(-43562)) (w:=(-55667)) p17033x1_2 p17033x2_3
private theorem p17033x0_3 : Sum (page 17033) 0 96 (-45152) := join (a:=0) (n:=32) (m:=64) (z:=54077) (w:=(-99229)) p17033x0_1 p17033x1_3
private theorem p17033x3_4 : Sum (page 17033) 96 32 39458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17033x4_5 : Sum (page 17033) 128 32 5866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17033x5_6 : Sum (page 17033) 160 20 7580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17033x4_6 : Sum (page 17033) 128 52 13446 := join (a:=128) (n:=32) (m:=20) (z:=5866) (w:=7580) p17033x4_5 p17033x5_6
private theorem p17033x3_6 : Sum (page 17033) 96 84 52904 := join (a:=96) (n:=32) (m:=52) (z:=39458) (w:=13446) p17033x3_4 p17033x4_6
private theorem p17033x0_6 : Sum (page 17033) 0 180 7752 := join (a:=0) (n:=96) (m:=84) (z:=(-45152)) (w:=52904) p17033x0_3 p17033x3_6
private theorem r17033 : Mixed 17033 17034 := rect_one (certify (K:=318) (blocks:=180) (s:=(-1073)) (t:=7752) (by decide +kernel) s17033x0_2 p17033x0_6 (by decide +kernel))
private theorem g17033 : Mixed 17034 17041 := from_sparse (skip_interval (n:=7) (w:=0x4016020d8100a02) (by decide +kernel))
private theorem s17041x0_1 : Sum (candidate 17041) 1 192 (-1150) := checked (by decide +kernel)
private theorem s17041x1_2 : Sum (candidate 17041) 193 126 185 := checked (by decide +kernel)
private theorem s17041x0_2 : Sum (candidate 17041) 1 318 (-965) := join (a:=1) (n:=192) (m:=126) (z:=(-1150)) (w:=185) s17041x0_1 s17041x1_2
private theorem p17041x0_1 : Sum (page 17041) 0 32 54027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17041x1_2 : Sum (page 17041) 32 32 (-43563) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17041x2_3 : Sum (page 17041) 64 32 (-55646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17041x1_3 : Sum (page 17041) 32 64 (-99209) := join (a:=32) (n:=32) (m:=32) (z:=(-43563)) (w:=(-55646)) p17041x1_2 p17041x2_3
private theorem p17041x0_3 : Sum (page 17041) 0 96 (-45182) := join (a:=0) (n:=32) (m:=64) (z:=54027) (w:=(-99209)) p17041x0_1 p17041x1_3
private theorem p17041x3_4 : Sum (page 17041) 96 32 39408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17041x4_5 : Sum (page 17041) 128 32 5856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17041x5_6 : Sum (page 17041) 160 20 7562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17041x4_6 : Sum (page 17041) 128 52 13418 := join (a:=128) (n:=32) (m:=20) (z:=5856) (w:=7562) p17041x4_5 p17041x5_6
private theorem p17041x3_6 : Sum (page 17041) 96 84 52826 := join (a:=96) (n:=32) (m:=52) (z:=39408) (w:=13418) p17041x3_4 p17041x4_6
private theorem p17041x0_6 : Sum (page 17041) 0 180 7644 := join (a:=0) (n:=96) (m:=84) (z:=(-45182)) (w:=52826) p17041x0_3 p17041x3_6
private theorem r17041 : Mixed 17041 17042 := rect_one (certify (K:=318) (blocks:=180) (s:=(-965)) (t:=7644) (by decide +kernel) s17041x0_2 p17041x0_6 (by decide +kernel))
private theorem g17041 : Mixed 17042 17047 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s17047x0_1 : Sum (candidate 17047) 1 192 (-1266) := checked (by decide +kernel)
private theorem s17047x1_2 : Sum (candidate 17047) 193 126 270 := checked (by decide +kernel)
private theorem s17047x0_2 : Sum (candidate 17047) 1 318 (-996) := join (a:=1) (n:=192) (m:=126) (z:=(-1266)) (w:=270) s17047x0_1 s17047x1_2
private theorem p17047x0_1 : Sum (page 17047) 0 32 54022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17047x1_2 : Sum (page 17047) 32 32 (-43570) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17047x2_3 : Sum (page 17047) 64 32 (-55621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17047x1_3 : Sum (page 17047) 32 64 (-99191) := join (a:=32) (n:=32) (m:=32) (z:=(-43570)) (w:=(-55621)) p17047x1_2 p17047x2_3
private theorem p17047x0_3 : Sum (page 17047) 0 96 (-45169) := join (a:=0) (n:=32) (m:=64) (z:=54022) (w:=(-99191)) p17047x0_1 p17047x1_3
private theorem p17047x3_4 : Sum (page 17047) 96 32 39433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17047x4_5 : Sum (page 17047) 128 32 5858 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17047x5_6 : Sum (page 17047) 160 20 7553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17047x4_6 : Sum (page 17047) 128 52 13411 := join (a:=128) (n:=32) (m:=20) (z:=5858) (w:=7553) p17047x4_5 p17047x5_6
private theorem p17047x3_6 : Sum (page 17047) 96 84 52844 := join (a:=96) (n:=32) (m:=52) (z:=39433) (w:=13411) p17047x3_4 p17047x4_6
private theorem p17047x0_6 : Sum (page 17047) 0 180 7675 := join (a:=0) (n:=96) (m:=84) (z:=(-45169)) (w:=52844) p17047x0_3 p17047x3_6
private theorem r17047 : Mixed 17047 17048 := rect_one (certify (K:=318) (blocks:=180) (s:=(-996)) (t:=7675) (by decide +kernel) s17047x0_2 p17047x0_6 (by decide +kernel))
private theorem g17047 : Mixed 17048 17053 := from_sparse (skip_interval (n:=5) (w:=0x41d8080608) (by decide +kernel))
private theorem s17053x0_1 : Sum (candidate 17053) 1 192 (-1349) := checked (by decide +kernel)
private theorem s17053x1_2 : Sum (candidate 17053) 193 126 167 := checked (by decide +kernel)
private theorem s17053x0_2 : Sum (candidate 17053) 1 318 (-1182) := join (a:=1) (n:=192) (m:=126) (z:=(-1349)) (w:=167) s17053x0_1 s17053x1_2
private theorem p17053x0_1 : Sum (page 17053) 0 32 54026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17053x1_2 : Sum (page 17053) 32 32 (-43426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17053x2_3 : Sum (page 17053) 64 32 (-55573) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17053x1_3 : Sum (page 17053) 32 64 (-98999) := join (a:=32) (n:=32) (m:=32) (z:=(-43426)) (w:=(-55573)) p17053x1_2 p17053x2_3
private theorem p17053x0_3 : Sum (page 17053) 0 96 (-44973) := join (a:=0) (n:=32) (m:=64) (z:=54026) (w:=(-98999)) p17053x0_1 p17053x1_3
private theorem p17053x3_4 : Sum (page 17053) 96 32 39458 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17053x4_5 : Sum (page 17053) 128 32 5819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17053x5_6 : Sum (page 17053) 160 20 7557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17053x4_6 : Sum (page 17053) 128 52 13376 := join (a:=128) (n:=32) (m:=20) (z:=5819) (w:=7557) p17053x4_5 p17053x5_6
private theorem p17053x3_6 : Sum (page 17053) 96 84 52834 := join (a:=96) (n:=32) (m:=52) (z:=39458) (w:=13376) p17053x3_4 p17053x4_6
private theorem p17053x0_6 : Sum (page 17053) 0 180 7861 := join (a:=0) (n:=96) (m:=84) (z:=(-44973)) (w:=52834) p17053x0_3 p17053x3_6
private theorem r17053 : Mixed 17053 17054 := rect_one (certify (K:=318) (blocks:=180) (s:=(-1182)) (t:=7861) (by decide +kernel) s17053x0_2 p17053x0_6 (by decide +kernel))
private theorem g17053 : Mixed 17054 17077 := from_sparse (skip_interval (n:=23) (w:=0x10320204840560232810060202820e202018100e02128801202) (by decide +kernel))
private theorem s17077x0_1 : Sum (candidate 17077) 1 192 (-1346) := checked (by decide +kernel)
private theorem s17077x1_2 : Sum (candidate 17077) 193 125 256 := checked (by decide +kernel)
private theorem s17077x0_2 : Sum (candidate 17077) 1 317 (-1090) := join (a:=1) (n:=192) (m:=125) (z:=(-1346)) (w:=256) s17077x0_1 s17077x1_2
private theorem p17077x0_1 : Sum (page 17077) 0 32 53924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17077x1_2 : Sum (page 17077) 32 32 (-43482) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17077x2_3 : Sum (page 17077) 64 32 (-55443) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17077x1_3 : Sum (page 17077) 32 64 (-98925) := join (a:=32) (n:=32) (m:=32) (z:=(-43482)) (w:=(-55443)) p17077x1_2 p17077x2_3
private theorem p17077x0_3 : Sum (page 17077) 0 96 (-45001) := join (a:=0) (n:=32) (m:=64) (z:=53924) (w:=(-98925)) p17077x0_1 p17077x1_3
private theorem p17077x3_4 : Sum (page 17077) 96 32 39342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17077x4_5 : Sum (page 17077) 128 32 5851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17077x5_6 : Sum (page 17077) 160 20 7556 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17077x4_6 : Sum (page 17077) 128 52 13407 := join (a:=128) (n:=32) (m:=20) (z:=5851) (w:=7556) p17077x4_5 p17077x5_6
private theorem p17077x3_6 : Sum (page 17077) 96 84 52749 := join (a:=96) (n:=32) (m:=52) (z:=39342) (w:=13407) p17077x3_4 p17077x4_6
private theorem p17077x0_6 : Sum (page 17077) 0 180 7748 := join (a:=0) (n:=96) (m:=84) (z:=(-45001)) (w:=52749) p17077x0_3 p17077x3_6
private theorem r17077 : Mixed 17077 17078 := rect_one (certify (K:=317) (blocks:=180) (s:=(-1090)) (t:=7748) (by decide +kernel) s17077x0_2 p17077x0_6 (by decide +kernel))
private theorem g17077 : Mixed 17078 17093 := from_sparse (skip_interval (n:=15) (w:=0x10a2020b9000e02018101602098200602) (by decide +kernel))
private theorem s17093x0_1 : Sum (candidate 17093) 1 192 (-1219) := checked (by decide +kernel)
private theorem s17093x1_2 : Sum (candidate 17093) 193 125 213 := checked (by decide +kernel)
private theorem s17093x0_2 : Sum (candidate 17093) 1 317 (-1006) := join (a:=1) (n:=192) (m:=125) (z:=(-1219)) (w:=213) s17093x0_1 s17093x1_2
private theorem p17093x0_1 : Sum (page 17093) 0 32 53865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17093x1_2 : Sum (page 17093) 32 32 (-43486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17093x2_3 : Sum (page 17093) 64 32 (-55435) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17093x1_3 : Sum (page 17093) 32 64 (-98921) := join (a:=32) (n:=32) (m:=32) (z:=(-43486)) (w:=(-55435)) p17093x1_2 p17093x2_3
private theorem p17093x0_3 : Sum (page 17093) 0 96 (-45056) := join (a:=0) (n:=32) (m:=64) (z:=53865) (w:=(-98921)) p17093x0_1 p17093x1_3
private theorem p17093x3_4 : Sum (page 17093) 96 32 39345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17093x4_5 : Sum (page 17093) 128 32 5846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17093x5_6 : Sum (page 17093) 160 20 7529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17093x4_6 : Sum (page 17093) 128 52 13375 := join (a:=128) (n:=32) (m:=20) (z:=5846) (w:=7529) p17093x4_5 p17093x5_6
private theorem p17093x3_6 : Sum (page 17093) 96 84 52720 := join (a:=96) (n:=32) (m:=52) (z:=39345) (w:=13375) p17093x3_4 p17093x4_6
private theorem p17093x0_6 : Sum (page 17093) 0 180 7664 := join (a:=0) (n:=96) (m:=84) (z:=(-45056)) (w:=52720) p17093x0_3 p17093x3_6
private theorem r17093 : Mixed 17093 17094 := rect_one (certify (K:=317) (blocks:=180) (s:=(-1006)) (t:=7664) (by decide +kernel) s17093x0_2 p17093x0_6 (by decide +kernel))
private theorem g17093 : Mixed 17094 17099 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s17099x0_1 : Sum (candidate 17099) 1 192 (-1206) := checked (by decide +kernel)
private theorem s17099x1_2 : Sum (candidate 17099) 193 125 96 := checked (by decide +kernel)
private theorem s17099x0_2 : Sum (candidate 17099) 1 317 (-1110) := join (a:=1) (n:=192) (m:=125) (z:=(-1206)) (w:=96) s17099x0_1 s17099x1_2
private theorem p17099x0_1 : Sum (page 17099) 0 32 53836 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17099x1_2 : Sum (page 17099) 32 32 (-43405) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17099x2_3 : Sum (page 17099) 64 32 (-55419) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17099x1_3 : Sum (page 17099) 32 64 (-98824) := join (a:=32) (n:=32) (m:=32) (z:=(-43405)) (w:=(-55419)) p17099x1_2 p17099x2_3
private theorem p17099x0_3 : Sum (page 17099) 0 96 (-44988) := join (a:=0) (n:=32) (m:=64) (z:=53836) (w:=(-98824)) p17099x0_1 p17099x1_3
private theorem p17099x3_4 : Sum (page 17099) 96 32 39372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17099x4_5 : Sum (page 17099) 128 32 5822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17099x5_6 : Sum (page 17099) 160 20 7562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17099x4_6 : Sum (page 17099) 128 52 13384 := join (a:=128) (n:=32) (m:=20) (z:=5822) (w:=7562) p17099x4_5 p17099x5_6
private theorem p17099x3_6 : Sum (page 17099) 96 84 52756 := join (a:=96) (n:=32) (m:=52) (z:=39372) (w:=13384) p17099x3_4 p17099x4_6
private theorem p17099x0_6 : Sum (page 17099) 0 180 7768 := join (a:=0) (n:=96) (m:=84) (z:=(-44988)) (w:=52756) p17099x0_3 p17099x3_6
private theorem r17099 : Mixed 17099 17100 := rect_one (certify (K:=317) (blocks:=180) (s:=(-1110)) (t:=7768) (by decide +kernel) s17099x0_2 p17099x0_6 (by decide +kernel))
private theorem g17099 : Mixed 17100 17107 := from_sparse (skip_interval (n:=7) (w:=0x80a10018086204) (by decide +kernel))
private theorem s17107x0_1 : Sum (candidate 17107) 1 192 (-1165) := checked (by decide +kernel)
private theorem s17107x1_2 : Sum (candidate 17107) 193 125 120 := checked (by decide +kernel)
private theorem s17107x0_2 : Sum (candidate 17107) 1 317 (-1045) := join (a:=1) (n:=192) (m:=125) (z:=(-1165)) (w:=120) s17107x0_1 s17107x1_2
private theorem p17107x0_1 : Sum (page 17107) 0 32 53852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17107x1_2 : Sum (page 17107) 32 32 (-43375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17107x2_3 : Sum (page 17107) 64 32 (-55447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17107x1_3 : Sum (page 17107) 32 64 (-98822) := join (a:=32) (n:=32) (m:=32) (z:=(-43375)) (w:=(-55447)) p17107x1_2 p17107x2_3
private theorem p17107x0_3 : Sum (page 17107) 0 96 (-44970) := join (a:=0) (n:=32) (m:=64) (z:=53852) (w:=(-98822)) p17107x0_1 p17107x1_3
private theorem p17107x3_4 : Sum (page 17107) 96 32 39306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17107x4_5 : Sum (page 17107) 128 32 5817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17107x5_6 : Sum (page 17107) 160 20 7550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17107x4_6 : Sum (page 17107) 128 52 13367 := join (a:=128) (n:=32) (m:=20) (z:=5817) (w:=7550) p17107x4_5 p17107x5_6
private theorem p17107x3_6 : Sum (page 17107) 96 84 52673 := join (a:=96) (n:=32) (m:=52) (z:=39306) (w:=13367) p17107x3_4 p17107x4_6
private theorem p17107x0_6 : Sum (page 17107) 0 180 7703 := join (a:=0) (n:=96) (m:=84) (z:=(-44970)) (w:=52673) p17107x0_3 p17107x3_6
private theorem r17107 : Mixed 17107 17108 := rect_one (certify (K:=317) (blocks:=180) (s:=(-1045)) (t:=7703) (by decide +kernel) s17107x0_2 p17107x0_6 (by decide +kernel))
private theorem g17107 : Mixed 17108 17117 := from_sparse (skip_interval (n:=9) (w:=0x401808da08238081204) (by decide +kernel))
private theorem s17117x0_1 : Sum (candidate 17117) 1 192 (-1153) := checked (by decide +kernel)
private theorem s17117x1_2 : Sum (candidate 17117) 193 124 39 := checked (by decide +kernel)
private theorem s17117x0_2 : Sum (candidate 17117) 1 316 (-1114) := join (a:=1) (n:=192) (m:=124) (z:=(-1153)) (w:=39) s17117x0_1 s17117x1_2
private theorem p17117x0_1 : Sum (page 17117) 0 32 53825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17117x1_2 : Sum (page 17117) 32 32 (-43421) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17117x2_3 : Sum (page 17117) 64 32 (-55341) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17117x1_3 : Sum (page 17117) 32 64 (-98762) := join (a:=32) (n:=32) (m:=32) (z:=(-43421)) (w:=(-55341)) p17117x1_2 p17117x2_3
private theorem p17117x0_3 : Sum (page 17117) 0 96 (-44937) := join (a:=0) (n:=32) (m:=64) (z:=53825) (w:=(-98762)) p17117x0_1 p17117x1_3
private theorem p17117x3_4 : Sum (page 17117) 96 32 39274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17117x4_5 : Sum (page 17117) 128 32 5883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17117x5_6 : Sum (page 17117) 160 20 7531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17117x4_6 : Sum (page 17117) 128 52 13414 := join (a:=128) (n:=32) (m:=20) (z:=5883) (w:=7531) p17117x4_5 p17117x5_6
private theorem p17117x3_6 : Sum (page 17117) 96 84 52688 := join (a:=96) (n:=32) (m:=52) (z:=39274) (w:=13414) p17117x3_4 p17117x4_6
private theorem p17117x0_6 : Sum (page 17117) 0 180 7751 := join (a:=0) (n:=96) (m:=84) (z:=(-44937)) (w:=52688) p17117x0_3 p17117x3_6
private theorem r17117 : Mixed 17117 17118 := rect_one (certify (K:=316) (blocks:=180) (s:=(-1114)) (t:=7751) (by decide +kernel) s17117x0_2 p17117x0_6 (by decide +kernel))
private theorem g17117 : Mixed 17118 17123 := from_sparse (skip_interval (n:=5) (w:=0x2018802202) (by decide +kernel))
private theorem s17123x0_1 : Sum (candidate 17123) 1 192 (-1190) := checked (by decide +kernel)
private theorem s17123x1_2 : Sum (candidate 17123) 193 124 103 := checked (by decide +kernel)
private theorem s17123x0_2 : Sum (candidate 17123) 1 316 (-1087) := join (a:=1) (n:=192) (m:=124) (z:=(-1190)) (w:=103) s17123x0_1 s17123x1_2
private theorem p17123x0_1 : Sum (page 17123) 0 32 53801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17123x1_2 : Sum (page 17123) 32 32 (-43346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17123x2_3 : Sum (page 17123) 64 32 (-55362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17123x1_3 : Sum (page 17123) 32 64 (-98708) := join (a:=32) (n:=32) (m:=32) (z:=(-43346)) (w:=(-55362)) p17123x1_2 p17123x2_3
private theorem p17123x0_3 : Sum (page 17123) 0 96 (-44907) := join (a:=0) (n:=32) (m:=64) (z:=53801) (w:=(-98708)) p17123x0_1 p17123x1_3
private theorem p17123x3_4 : Sum (page 17123) 96 32 39234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17123x4_5 : Sum (page 17123) 128 32 5873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17123x5_6 : Sum (page 17123) 160 20 7524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17123x4_6 : Sum (page 17123) 128 52 13397 := join (a:=128) (n:=32) (m:=20) (z:=5873) (w:=7524) p17123x4_5 p17123x5_6
private theorem p17123x3_6 : Sum (page 17123) 96 84 52631 := join (a:=96) (n:=32) (m:=52) (z:=39234) (w:=13397) p17123x3_4 p17123x4_6
private theorem p17123x0_6 : Sum (page 17123) 0 180 7724 := join (a:=0) (n:=96) (m:=84) (z:=(-44907)) (w:=52631) p17123x0_3 p17123x3_6
private theorem r17123 : Mixed 17123 17124 := rect_one (certify (K:=316) (blocks:=180) (s:=(-1087)) (t:=7724) (by decide +kernel) s17123x0_2 p17123x0_6 (by decide +kernel))
private theorem g17123 : Mixed 17124 17137 := from_sparse (skip_interval (n:=13) (w:=0x10028080604128080e0804808fa04) (by decide +kernel))
private theorem s17137x0_1 : Sum (candidate 17137) 1 192 (-1184) := checked (by decide +kernel)
private theorem s17137x1_2 : Sum (candidate 17137) 193 124 121 := checked (by decide +kernel)
private theorem s17137x0_2 : Sum (candidate 17137) 1 316 (-1063) := join (a:=1) (n:=192) (m:=124) (z:=(-1184)) (w:=121) s17137x0_1 s17137x1_2
private theorem p17137x0_1 : Sum (page 17137) 0 32 53752 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17137x1_2 : Sum (page 17137) 32 32 (-43339) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17137x2_3 : Sum (page 17137) 64 32 (-55267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17137x1_3 : Sum (page 17137) 32 64 (-98606) := join (a:=32) (n:=32) (m:=32) (z:=(-43339)) (w:=(-55267)) p17137x1_2 p17137x2_3
private theorem p17137x0_3 : Sum (page 17137) 0 96 (-44854) := join (a:=0) (n:=32) (m:=64) (z:=53752) (w:=(-98606)) p17137x0_1 p17137x1_3
private theorem p17137x3_4 : Sum (page 17137) 96 32 39246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17137x4_5 : Sum (page 17137) 128 32 5796 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17137x5_6 : Sum (page 17137) 160 20 7512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17137x4_6 : Sum (page 17137) 128 52 13308 := join (a:=128) (n:=32) (m:=20) (z:=5796) (w:=7512) p17137x4_5 p17137x5_6
private theorem p17137x3_6 : Sum (page 17137) 96 84 52554 := join (a:=96) (n:=32) (m:=52) (z:=39246) (w:=13308) p17137x3_4 p17137x4_6
private theorem p17137x0_6 : Sum (page 17137) 0 180 7700 := join (a:=0) (n:=96) (m:=84) (z:=(-44854)) (w:=52554) p17137x0_3 p17137x3_6
private theorem r17137 : Mixed 17137 17138 := rect_one (certify (K:=316) (blocks:=180) (s:=(-1063)) (t:=7700) (by decide +kernel) s17137x0_2 p17137x0_6 (by decide +kernel))
private theorem g17137 : Mixed 17138 17159 := from_sparse (skip_interval (n:=21) (w:=0x2018100a020890c0602058101a020d8200e021e8100602) (by decide +kernel))
private theorem s17159x0_1 : Sum (candidate 17159) 1 192 (-1055) := checked (by decide +kernel)
private theorem s17159x1_2 : Sum (candidate 17159) 193 125 (-12) := checked (by decide +kernel)
private theorem s17159x0_2 : Sum (candidate 17159) 1 317 (-1067) := join (a:=1) (n:=192) (m:=125) (z:=(-1055)) (w:=(-12)) s17159x0_1 s17159x1_2
private theorem p17159x0_1 : Sum (page 17159) 0 32 53676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17159x1_2 : Sum (page 17159) 32 32 (-43263) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17159x2_3 : Sum (page 17159) 64 32 (-55224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17159x1_3 : Sum (page 17159) 32 64 (-98487) := join (a:=32) (n:=32) (m:=32) (z:=(-43263)) (w:=(-55224)) p17159x1_2 p17159x2_3
private theorem p17159x0_3 : Sum (page 17159) 0 96 (-44811) := join (a:=0) (n:=32) (m:=64) (z:=53676) (w:=(-98487)) p17159x0_1 p17159x1_3
private theorem p17159x3_4 : Sum (page 17159) 96 32 39227 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17159x4_5 : Sum (page 17159) 128 32 5802 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17159x5_6 : Sum (page 17159) 160 19 19553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17159x4_6 : Sum (page 17159) 128 51 25355 := join (a:=128) (n:=32) (m:=19) (z:=5802) (w:=19553) p17159x4_5 p17159x5_6
private theorem p17159x3_6 : Sum (page 17159) 96 83 64582 := join (a:=96) (n:=32) (m:=51) (z:=39227) (w:=25355) p17159x3_4 p17159x4_6
private theorem p17159x0_6 : Sum (page 17159) 0 179 19771 := join (a:=0) (n:=96) (m:=83) (z:=(-44811)) (w:=64582) p17159x0_3 p17159x3_6
private theorem r17159 : Mixed 17159 17160 := rect_one (certify (K:=317) (blocks:=179) (s:=(-1067)) (t:=19771) (by decide +kernel) s17159x0_2 p17159x0_6 (by decide +kernel))
private theorem g17159 : Mixed 17160 17161 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s17161x0_1 : Sum (candidate 17161) 1 192 (-1038) := checked (by decide +kernel)
private theorem s17161x1_2 : Sum (candidate 17161) 193 125 (-59) := checked (by decide +kernel)
private theorem s17161x0_2 : Sum (candidate 17161) 1 317 (-1097) := join (a:=1) (n:=192) (m:=125) (z:=(-1038)) (w:=(-59)) s17161x0_1 s17161x1_2
private theorem p17161x0_1 : Sum (page 17161) 0 32 53649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17161x1_2 : Sum (page 17161) 32 32 (-43229) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17161x2_3 : Sum (page 17161) 64 32 (-55220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17161x1_3 : Sum (page 17161) 32 64 (-98449) := join (a:=32) (n:=32) (m:=32) (z:=(-43229)) (w:=(-55220)) p17161x1_2 p17161x2_3
private theorem p17161x0_3 : Sum (page 17161) 0 96 (-44800) := join (a:=0) (n:=32) (m:=64) (z:=53649) (w:=(-98449)) p17161x0_1 p17161x1_3
private theorem p17161x3_4 : Sum (page 17161) 96 32 39222 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17161x4_5 : Sum (page 17161) 128 32 5838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17161x5_6 : Sum (page 17161) 160 19 19541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17161x4_6 : Sum (page 17161) 128 51 25379 := join (a:=128) (n:=32) (m:=19) (z:=5838) (w:=19541) p17161x4_5 p17161x5_6
private theorem p17161x3_6 : Sum (page 17161) 96 83 64601 := join (a:=96) (n:=32) (m:=51) (z:=39222) (w:=25379) p17161x3_4 p17161x4_6
private theorem p17161x0_6 : Sum (page 17161) 0 179 19801 := join (a:=0) (n:=96) (m:=83) (z:=(-44800)) (w:=64601) p17161x0_3 p17161x3_6
private theorem r17161 : Mixed 17161 17162 := rect_one (certify (K:=317) (blocks:=179) (s:=(-1097)) (t:=19801) (by decide +kernel) s17161x0_2 p17161x0_6 (by decide +kernel))
private theorem g17161 : Mixed 17162 17167 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s17167x0_1 : Sum (candidate 17167) 1 192 (-1138) := checked (by decide +kernel)
private theorem s17167x1_2 : Sum (candidate 17167) 193 125 92 := checked (by decide +kernel)
private theorem s17167x0_2 : Sum (candidate 17167) 1 317 (-1046) := join (a:=1) (n:=192) (m:=125) (z:=(-1138)) (w:=92) s17167x0_1 s17167x1_2
private theorem p17167x0_1 : Sum (page 17167) 0 32 53609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17167x1_2 : Sum (page 17167) 32 32 (-43224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17167x2_3 : Sum (page 17167) 64 32 (-55207) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17167x1_3 : Sum (page 17167) 32 64 (-98431) := join (a:=32) (n:=32) (m:=32) (z:=(-43224)) (w:=(-55207)) p17167x1_2 p17167x2_3
private theorem p17167x0_3 : Sum (page 17167) 0 96 (-44822) := join (a:=0) (n:=32) (m:=64) (z:=53609) (w:=(-98431)) p17167x0_1 p17167x1_3
private theorem p17167x3_4 : Sum (page 17167) 96 32 39196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17167x4_5 : Sum (page 17167) 128 32 5847 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17167x5_6 : Sum (page 17167) 160 19 19529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17167x4_6 : Sum (page 17167) 128 51 25376 := join (a:=128) (n:=32) (m:=19) (z:=5847) (w:=19529) p17167x4_5 p17167x5_6
private theorem p17167x3_6 : Sum (page 17167) 96 83 64572 := join (a:=96) (n:=32) (m:=51) (z:=39196) (w:=25376) p17167x3_4 p17167x4_6
private theorem p17167x0_6 : Sum (page 17167) 0 179 19750 := join (a:=0) (n:=96) (m:=83) (z:=(-44822)) (w:=64572) p17167x0_3 p17167x3_6
private theorem r17167 : Mixed 17167 17168 := rect_one (certify (K:=317) (blocks:=179) (s:=(-1046)) (t:=19750) (by decide +kernel) s17167x0_2 p17167x0_6 (by decide +kernel))
private theorem g17167 : Mixed 17168 17183 := from_sparse (skip_interval (n:=15) (w:=0x8120414808b208018081a04038080610) (by decide +kernel))
private theorem s17183x0_1 : Sum (candidate 17183) 1 192 (-969) := checked (by decide +kernel)
private theorem s17183x1_2 : Sum (candidate 17183) 193 125 110 := checked (by decide +kernel)
private theorem s17183x0_2 : Sum (candidate 17183) 1 317 (-859) := join (a:=1) (n:=192) (m:=125) (z:=(-969)) (w:=110) s17183x0_1 s17183x1_2
private theorem p17183x0_1 : Sum (page 17183) 0 32 53519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17183x1_2 : Sum (page 17183) 32 32 (-43147) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17183x2_3 : Sum (page 17183) 64 32 (-55171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17183x1_3 : Sum (page 17183) 32 64 (-98318) := join (a:=32) (n:=32) (m:=32) (z:=(-43147)) (w:=(-55171)) p17183x1_2 p17183x2_3
private theorem p17183x0_3 : Sum (page 17183) 0 96 (-44799) := join (a:=0) (n:=32) (m:=64) (z:=53519) (w:=(-98318)) p17183x0_1 p17183x1_3
private theorem p17183x3_4 : Sum (page 17183) 96 32 39072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17183x4_5 : Sum (page 17183) 128 32 5766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17183x5_6 : Sum (page 17183) 160 19 19524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17183x4_6 : Sum (page 17183) 128 51 25290 := join (a:=128) (n:=32) (m:=19) (z:=5766) (w:=19524) p17183x4_5 p17183x5_6
private theorem p17183x3_6 : Sum (page 17183) 96 83 64362 := join (a:=96) (n:=32) (m:=51) (z:=39072) (w:=25290) p17183x3_4 p17183x4_6
private theorem p17183x0_6 : Sum (page 17183) 0 179 19563 := join (a:=0) (n:=96) (m:=83) (z:=(-44799)) (w:=64362) p17183x0_3 p17183x3_6
private theorem r17183 : Mixed 17183 17184 := rect_one (certify (K:=317) (blocks:=179) (s:=(-859)) (t:=19563) (by decide +kernel) s17183x0_2 p17183x0_6 (by decide +kernel))
private theorem g17183 : Mixed 17184 17189 := from_sparse (skip_interval (n:=5) (w:=0x4018080a20) (by decide +kernel))
private theorem s17189x0_1 : Sum (candidate 17189) 1 192 (-948) := checked (by decide +kernel)
private theorem s17189x1_2 : Sum (candidate 17189) 193 125 6 := checked (by decide +kernel)
private theorem s17189x0_2 : Sum (candidate 17189) 1 317 (-942) := join (a:=1) (n:=192) (m:=125) (z:=(-948)) (w:=6) s17189x0_1 s17189x1_2
private theorem p17189x0_1 : Sum (page 17189) 0 32 53569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17189x1_2 : Sum (page 17189) 32 32 (-43209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17189x2_3 : Sum (page 17189) 64 32 (-55084) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17189x1_3 : Sum (page 17189) 32 64 (-98293) := join (a:=32) (n:=32) (m:=32) (z:=(-43209)) (w:=(-55084)) p17189x1_2 p17189x2_3
private theorem p17189x0_3 : Sum (page 17189) 0 96 (-44724) := join (a:=0) (n:=32) (m:=64) (z:=53569) (w:=(-98293)) p17189x0_1 p17189x1_3
private theorem p17189x3_4 : Sum (page 17189) 96 32 39094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17189x4_5 : Sum (page 17189) 128 32 5773 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17189x5_6 : Sum (page 17189) 160 19 19503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17189x4_6 : Sum (page 17189) 128 51 25276 := join (a:=128) (n:=32) (m:=19) (z:=5773) (w:=19503) p17189x4_5 p17189x5_6
private theorem p17189x3_6 : Sum (page 17189) 96 83 64370 := join (a:=96) (n:=32) (m:=51) (z:=39094) (w:=25276) p17189x3_4 p17189x4_6
private theorem p17189x0_6 : Sum (page 17189) 0 179 19646 := join (a:=0) (n:=96) (m:=83) (z:=(-44724)) (w:=64370) p17189x0_3 p17189x3_6
private theorem r17189 : Mixed 17189 17190 := rect_one (certify (K:=317) (blocks:=179) (s:=(-942)) (t:=19646) (by decide +kernel) s17189x0_2 p17189x0_6 (by decide +kernel))
private theorem g17189 : Mixed 17190 17191 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s17191x0_1 : Sum (candidate 17191) 1 192 (-925) := checked (by decide +kernel)
private theorem s17191x1_2 : Sum (candidate 17191) 193 125 18 := checked (by decide +kernel)
private theorem s17191x0_2 : Sum (candidate 17191) 1 317 (-907) := join (a:=1) (n:=192) (m:=125) (z:=(-925)) (w:=18) s17191x0_1 s17191x1_2
private theorem p17191x0_1 : Sum (page 17191) 0 32 53541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17191x1_2 : Sum (page 17191) 32 32 (-43174) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17191x2_3 : Sum (page 17191) 64 32 (-55063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17191x1_3 : Sum (page 17191) 32 64 (-98237) := join (a:=32) (n:=32) (m:=32) (z:=(-43174)) (w:=(-55063)) p17191x1_2 p17191x2_3
private theorem p17191x0_3 : Sum (page 17191) 0 96 (-44696) := join (a:=0) (n:=32) (m:=64) (z:=53541) (w:=(-98237)) p17191x0_1 p17191x1_3
private theorem p17191x3_4 : Sum (page 17191) 96 32 39075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17191x4_5 : Sum (page 17191) 128 32 5746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17191x5_6 : Sum (page 17191) 160 19 19486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17191x4_6 : Sum (page 17191) 128 51 25232 := join (a:=128) (n:=32) (m:=19) (z:=5746) (w:=19486) p17191x4_5 p17191x5_6
private theorem p17191x3_6 : Sum (page 17191) 96 83 64307 := join (a:=96) (n:=32) (m:=51) (z:=39075) (w:=25232) p17191x3_4 p17191x4_6
private theorem p17191x0_6 : Sum (page 17191) 0 179 19611 := join (a:=0) (n:=96) (m:=83) (z:=(-44696)) (w:=64307) p17191x0_3 p17191x3_6
private theorem r17191 : Mixed 17191 17192 := rect_one (certify (K:=317) (blocks:=179) (s:=(-907)) (t:=19611) (by decide +kernel) s17191x0_2 p17191x0_6 (by decide +kernel))
private theorem g17191 : Mixed 17192 17203 := from_sparse (skip_interval (n:=11) (w:=0x8ce100d8083a04028080608) (by decide +kernel))
private theorem s17203x0_1 : Sum (candidate 17203) 1 192 (-1023) := checked (by decide +kernel)
private theorem s17203x1_2 : Sum (candidate 17203) 193 125 66 := checked (by decide +kernel)
private theorem s17203x0_2 : Sum (candidate 17203) 1 317 (-957) := join (a:=1) (n:=192) (m:=125) (z:=(-1023)) (w:=66) s17203x0_1 s17203x1_2
private theorem p17203x0_1 : Sum (page 17203) 0 32 53563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17203x1_2 : Sum (page 17203) 32 32 (-43164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17203x2_3 : Sum (page 17203) 64 32 (-55204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17203x1_3 : Sum (page 17203) 32 64 (-98368) := join (a:=32) (n:=32) (m:=32) (z:=(-43164)) (w:=(-55204)) p17203x1_2 p17203x2_3
private theorem p17203x0_3 : Sum (page 17203) 0 96 (-44805) := join (a:=0) (n:=32) (m:=64) (z:=53563) (w:=(-98368)) p17203x0_1 p17203x1_3
private theorem p17203x3_4 : Sum (page 17203) 96 32 39135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17203x4_5 : Sum (page 17203) 128 32 5827 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17203x5_6 : Sum (page 17203) 160 19 19504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17203x4_6 : Sum (page 17203) 128 51 25331 := join (a:=128) (n:=32) (m:=19) (z:=5827) (w:=19504) p17203x4_5 p17203x5_6
private theorem p17203x3_6 : Sum (page 17203) 96 83 64466 := join (a:=96) (n:=32) (m:=51) (z:=39135) (w:=25331) p17203x3_4 p17203x4_6
private theorem p17203x0_6 : Sum (page 17203) 0 179 19661 := join (a:=0) (n:=96) (m:=83) (z:=(-44805)) (w:=64466) p17203x0_3 p17203x3_6
private theorem r17203 : Mixed 17203 17204 := rect_one (certify (K:=317) (blocks:=179) (s:=(-957)) (t:=19661) (by decide +kernel) s17203x0_2 p17203x0_6 (by decide +kernel))
private theorem g17203 : Mixed 17204 17207 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s17207x0_1 : Sum (candidate 17207) 1 192 (-1032) := checked (by decide +kernel)
private theorem s17207x1_2 : Sum (candidate 17207) 193 125 79 := checked (by decide +kernel)
private theorem s17207x0_2 : Sum (candidate 17207) 1 317 (-953) := join (a:=1) (n:=192) (m:=125) (z:=(-1032)) (w:=79) s17207x0_1 s17207x1_2
private theorem p17207x0_1 : Sum (page 17207) 0 32 53481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17207x1_2 : Sum (page 17207) 32 32 (-43122) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17207x2_3 : Sum (page 17207) 64 32 (-55164) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17207x1_3 : Sum (page 17207) 32 64 (-98286) := join (a:=32) (n:=32) (m:=32) (z:=(-43122)) (w:=(-55164)) p17207x1_2 p17207x2_3
private theorem p17207x0_3 : Sum (page 17207) 0 96 (-44805) := join (a:=0) (n:=32) (m:=64) (z:=53481) (w:=(-98286)) p17207x0_1 p17207x1_3
private theorem p17207x3_4 : Sum (page 17207) 96 32 39115 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17207x4_5 : Sum (page 17207) 128 32 5806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17207x5_6 : Sum (page 17207) 160 19 19541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17207x4_6 : Sum (page 17207) 128 51 25347 := join (a:=128) (n:=32) (m:=19) (z:=5806) (w:=19541) p17207x4_5 p17207x5_6
private theorem p17207x3_6 : Sum (page 17207) 96 83 64462 := join (a:=96) (n:=32) (m:=51) (z:=39115) (w:=25347) p17207x3_4 p17207x4_6
private theorem p17207x0_6 : Sum (page 17207) 0 179 19657 := join (a:=0) (n:=96) (m:=83) (z:=(-44805)) (w:=64462) p17207x0_3 p17207x3_6
private theorem r17207 : Mixed 17207 17208 := rect_one (certify (K:=317) (blocks:=179) (s:=(-953)) (t:=19657) (by decide +kernel) s17207x0_2 p17207x0_6 (by decide +kernel))
private theorem g17207 : Mixed 17208 17209 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s17209x0_1 : Sum (candidate 17209) 1 192 (-1029) := checked (by decide +kernel)
private theorem s17209x1_2 : Sum (candidate 17209) 193 125 58 := checked (by decide +kernel)
private theorem s17209x0_2 : Sum (candidate 17209) 1 317 (-971) := join (a:=1) (n:=192) (m:=125) (z:=(-1029)) (w:=58) s17209x0_1 s17209x1_2
private theorem p17209x0_1 : Sum (page 17209) 0 32 53580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17209x1_2 : Sum (page 17209) 32 32 (-43174) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17209x2_3 : Sum (page 17209) 64 32 (-55111) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17209x1_3 : Sum (page 17209) 32 64 (-98285) := join (a:=32) (n:=32) (m:=32) (z:=(-43174)) (w:=(-55111)) p17209x1_2 p17209x2_3
private theorem p17209x0_3 : Sum (page 17209) 0 96 (-44705) := join (a:=0) (n:=32) (m:=64) (z:=53580) (w:=(-98285)) p17209x0_1 p17209x1_3
private theorem p17209x3_4 : Sum (page 17209) 96 32 39103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17209x4_5 : Sum (page 17209) 128 32 5797 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17209x5_6 : Sum (page 17209) 160 19 19480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17209x4_6 : Sum (page 17209) 128 51 25277 := join (a:=128) (n:=32) (m:=19) (z:=5797) (w:=19480) p17209x4_5 p17209x5_6
private theorem p17209x3_6 : Sum (page 17209) 96 83 64380 := join (a:=96) (n:=32) (m:=51) (z:=39103) (w:=25277) p17209x3_4 p17209x4_6
private theorem p17209x0_6 : Sum (page 17209) 0 179 19675 := join (a:=0) (n:=96) (m:=83) (z:=(-44705)) (w:=64380) p17209x0_3 p17209x3_6
private theorem r17209 : Mixed 17209 17210 := rect_one (certify (K:=317) (blocks:=179) (s:=(-971)) (t:=19675) (by decide +kernel) s17209x0_2 p17209x0_6 (by decide +kernel))
private theorem g17209 : Mixed 17210 17231 := from_sparse (skip_interval (n:=21) (w:=0x2018100e020c8200602088108602049000a02038100602) (by decide +kernel))
private theorem s17231x0_1 : Sum (candidate 17231) 1 192 (-807) := checked (by decide +kernel)
private theorem s17231x1_2 : Sum (candidate 17231) 193 124 (-139) := checked (by decide +kernel)
private theorem s17231x0_2 : Sum (candidate 17231) 1 316 (-946) := join (a:=1) (n:=192) (m:=124) (z:=(-807)) (w:=(-139)) s17231x0_1 s17231x1_2
private theorem p17231x0_1 : Sum (page 17231) 0 32 53502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17231x1_2 : Sum (page 17231) 32 32 (-43128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17231x2_3 : Sum (page 17231) 64 32 (-55037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17231x1_3 : Sum (page 17231) 32 64 (-98165) := join (a:=32) (n:=32) (m:=32) (z:=(-43128)) (w:=(-55037)) p17231x1_2 p17231x2_3
private theorem p17231x0_3 : Sum (page 17231) 0 96 (-44663) := join (a:=0) (n:=32) (m:=64) (z:=53502) (w:=(-98165)) p17231x0_1 p17231x1_3
private theorem p17231x3_4 : Sum (page 17231) 96 32 39026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17231x4_5 : Sum (page 17231) 128 32 5736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17231x5_6 : Sum (page 17231) 160 19 19492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17231x4_6 : Sum (page 17231) 128 51 25228 := join (a:=128) (n:=32) (m:=19) (z:=5736) (w:=19492) p17231x4_5 p17231x5_6
private theorem p17231x3_6 : Sum (page 17231) 96 83 64254 := join (a:=96) (n:=32) (m:=51) (z:=39026) (w:=25228) p17231x3_4 p17231x4_6
private theorem p17231x0_6 : Sum (page 17231) 0 179 19591 := join (a:=0) (n:=96) (m:=83) (z:=(-44663)) (w:=64254) p17231x0_3 p17231x3_6
private theorem r17231 : Mixed 17231 17232 := rect_one (certify (K:=316) (blocks:=179) (s:=(-946)) (t:=19591) (by decide +kernel) s17231x0_2 p17231x0_6 (by decide +kernel))
private theorem g17231 : Mixed 17232 17239 := from_sparse (skip_interval (n:=7) (w:=0x81604048082610) (by decide +kernel))
private theorem s17239x0_1 : Sum (candidate 17239) 1 192 (-799) := checked (by decide +kernel)
private theorem s17239x1_2 : Sum (candidate 17239) 193 124 (-181) := checked (by decide +kernel)
private theorem s17239x0_2 : Sum (candidate 17239) 1 316 (-980) := join (a:=1) (n:=192) (m:=124) (z:=(-799)) (w:=(-181)) s17239x0_1 s17239x1_2
private theorem p17239x0_1 : Sum (page 17239) 0 32 53444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17239x1_2 : Sum (page 17239) 32 32 (-43124) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17239x2_3 : Sum (page 17239) 64 32 (-54895) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17239x1_3 : Sum (page 17239) 32 64 (-98019) := join (a:=32) (n:=32) (m:=32) (z:=(-43124)) (w:=(-54895)) p17239x1_2 p17239x2_3
private theorem p17239x0_3 : Sum (page 17239) 0 96 (-44575) := join (a:=0) (n:=32) (m:=64) (z:=53444) (w:=(-98019)) p17239x0_1 p17239x1_3
private theorem p17239x3_4 : Sum (page 17239) 96 32 39019 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17239x4_5 : Sum (page 17239) 128 32 5743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17239x5_6 : Sum (page 17239) 160 19 19438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17239x4_6 : Sum (page 17239) 128 51 25181 := join (a:=128) (n:=32) (m:=19) (z:=5743) (w:=19438) p17239x4_5 p17239x5_6
private theorem p17239x3_6 : Sum (page 17239) 96 83 64200 := join (a:=96) (n:=32) (m:=51) (z:=39019) (w:=25181) p17239x3_4 p17239x4_6
private theorem p17239x0_6 : Sum (page 17239) 0 179 19625 := join (a:=0) (n:=96) (m:=83) (z:=(-44575)) (w:=64200) p17239x0_3 p17239x3_6
private theorem r17239 : Mixed 17239 17240 := rect_one (certify (K:=316) (blocks:=179) (s:=(-980)) (t:=19625) (by decide +kernel) s17239x0_2 p17239x0_6 (by decide +kernel))
private theorem g17239 : Mixed 17240 17257 := from_sparse (skip_interval (n:=17) (w:=0x8028088e04068085e20018080a04158080608) (by decide +kernel))
private theorem s17257x0_1 : Sum (candidate 17257) 1 192 (-956) := checked (by decide +kernel)
private theorem s17257x1_2 : Sum (candidate 17257) 193 124 15 := checked (by decide +kernel)
private theorem s17257x0_2 : Sum (candidate 17257) 1 316 (-941) := join (a:=1) (n:=192) (m:=124) (z:=(-956)) (w:=15) s17257x0_1 s17257x1_2
private theorem p17257x0_1 : Sum (page 17257) 0 32 53433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17257x1_2 : Sum (page 17257) 32 32 (-43060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17257x2_3 : Sum (page 17257) 64 32 (-54990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17257x1_3 : Sum (page 17257) 32 64 (-98050) := join (a:=32) (n:=32) (m:=32) (z:=(-43060)) (w:=(-54990)) p17257x1_2 p17257x2_3
private theorem p17257x0_3 : Sum (page 17257) 0 96 (-44617) := join (a:=0) (n:=32) (m:=64) (z:=53433) (w:=(-98050)) p17257x0_1 p17257x1_3
private theorem p17257x3_4 : Sum (page 17257) 96 32 38925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17257x4_5 : Sum (page 17257) 128 32 5815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17257x5_6 : Sum (page 17257) 160 19 19463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17257x4_6 : Sum (page 17257) 128 51 25278 := join (a:=128) (n:=32) (m:=19) (z:=5815) (w:=19463) p17257x4_5 p17257x5_6
private theorem p17257x3_6 : Sum (page 17257) 96 83 64203 := join (a:=96) (n:=32) (m:=51) (z:=38925) (w:=25278) p17257x3_4 p17257x4_6
private theorem p17257x0_6 : Sum (page 17257) 0 179 19586 := join (a:=0) (n:=96) (m:=83) (z:=(-44617)) (w:=64203) p17257x0_3 p17257x3_6
private theorem r17257 : Mixed 17257 17258 := rect_one (certify (K:=316) (blocks:=179) (s:=(-941)) (t:=19586) (by decide +kernel) s17257x0_2 p17257x0_6 (by decide +kernel))
private theorem g17257 : Mixed 17258 17291 := from_sparse (skip_interval (n:=33) (w:=0x204820760202810060205a004a020181032020b8201202038103e02018407a02148100602) (by decide +kernel))
private theorem s17291x0_1 : Sum (candidate 17291) 1 192 (-736) := checked (by decide +kernel)
private theorem s17291x1_2 : Sum (candidate 17291) 193 123 (-311) := checked (by decide +kernel)
private theorem s17291x0_2 : Sum (candidate 17291) 1 315 (-1047) := join (a:=1) (n:=192) (m:=123) (z:=(-736)) (w:=(-311)) s17291x0_1 s17291x1_2
private theorem p17291x0_1 : Sum (page 17291) 0 32 53239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17291x1_2 : Sum (page 17291) 32 32 (-42847) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17291x2_3 : Sum (page 17291) 64 32 (-54777) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17291x1_3 : Sum (page 17291) 32 64 (-97624) := join (a:=32) (n:=32) (m:=32) (z:=(-42847)) (w:=(-54777)) p17291x1_2 p17291x2_3
private theorem p17291x0_3 : Sum (page 17291) 0 96 (-44385) := join (a:=0) (n:=32) (m:=64) (z:=53239) (w:=(-97624)) p17291x0_1 p17291x1_3
private theorem p17291x3_4 : Sum (page 17291) 96 32 38847 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17291x4_5 : Sum (page 17291) 128 32 5817 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17291x5_6 : Sum (page 17291) 160 19 19354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17291x4_6 : Sum (page 17291) 128 51 25171 := join (a:=128) (n:=32) (m:=19) (z:=5817) (w:=19354) p17291x4_5 p17291x5_6
private theorem p17291x3_6 : Sum (page 17291) 96 83 64018 := join (a:=96) (n:=32) (m:=51) (z:=38847) (w:=25171) p17291x3_4 p17291x4_6
private theorem p17291x0_6 : Sum (page 17291) 0 179 19633 := join (a:=0) (n:=96) (m:=83) (z:=(-44385)) (w:=64018) p17291x0_3 p17291x3_6
private theorem r17291 : Mixed 17291 17292 := rect_one (certify (K:=315) (blocks:=179) (s:=(-1047)) (t:=19633) (by decide +kernel) s17291x0_2 p17291x0_6 (by decide +kernel))
private theorem g17291 : Mixed 17292 17293 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s17293x0_1 : Sum (candidate 17293) 1 192 (-760) := checked (by decide +kernel)
private theorem s17293x1_2 : Sum (candidate 17293) 193 123 (-289) := checked (by decide +kernel)
private theorem s17293x0_2 : Sum (candidate 17293) 1 315 (-1049) := join (a:=1) (n:=192) (m:=123) (z:=(-760)) (w:=(-289)) s17293x0_1 s17293x1_2
private theorem p17293x0_1 : Sum (page 17293) 0 32 53254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17293x1_2 : Sum (page 17293) 32 32 (-42882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17293x2_3 : Sum (page 17293) 64 32 (-54827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17293x1_3 : Sum (page 17293) 32 64 (-97709) := join (a:=32) (n:=32) (m:=32) (z:=(-42882)) (w:=(-54827)) p17293x1_2 p17293x2_3
private theorem p17293x0_3 : Sum (page 17293) 0 96 (-44455) := join (a:=0) (n:=32) (m:=64) (z:=53254) (w:=(-97709)) p17293x0_1 p17293x1_3
private theorem p17293x3_4 : Sum (page 17293) 96 32 38874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17293x4_5 : Sum (page 17293) 128 32 5829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17293x5_6 : Sum (page 17293) 160 19 19387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17293x4_6 : Sum (page 17293) 128 51 25216 := join (a:=128) (n:=32) (m:=19) (z:=5829) (w:=19387) p17293x4_5 p17293x5_6
private theorem p17293x3_6 : Sum (page 17293) 96 83 64090 := join (a:=96) (n:=32) (m:=51) (z:=38874) (w:=25216) p17293x3_4 p17293x4_6
private theorem p17293x0_6 : Sum (page 17293) 0 179 19635 := join (a:=0) (n:=96) (m:=83) (z:=(-44455)) (w:=64090) p17293x0_3 p17293x3_6
private theorem r17293 : Mixed 17293 17294 := rect_one (certify (K:=315) (blocks:=179) (s:=(-1049)) (t:=19635) (by decide +kernel) s17293x0_2 p17293x0_6 (by decide +kernel))
private theorem g17293 : Mixed 17294 17299 := from_sparse (skip_interval (n:=5) (w:=0x2188400602) (by decide +kernel))
private theorem s17299x0_1 : Sum (candidate 17299) 1 192 (-773) := checked (by decide +kernel)
private theorem s17299x1_2 : Sum (candidate 17299) 193 123 (-229) := checked (by decide +kernel)
private theorem s17299x0_2 : Sum (candidate 17299) 1 315 (-1002) := join (a:=1) (n:=192) (m:=123) (z:=(-773)) (w:=(-229)) s17299x0_1 s17299x1_2
private theorem p17299x0_1 : Sum (page 17299) 0 32 53278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17299x1_2 : Sum (page 17299) 32 32 (-42978) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17299x2_3 : Sum (page 17299) 64 32 (-54764) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17299x1_3 : Sum (page 17299) 32 64 (-97742) := join (a:=32) (n:=32) (m:=32) (z:=(-42978)) (w:=(-54764)) p17299x1_2 p17299x2_3
private theorem p17299x0_3 : Sum (page 17299) 0 96 (-44464) := join (a:=0) (n:=32) (m:=64) (z:=53278) (w:=(-97742)) p17299x0_1 p17299x1_3
private theorem p17299x3_4 : Sum (page 17299) 96 32 38848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17299x4_5 : Sum (page 17299) 128 32 5782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17299x5_6 : Sum (page 17299) 160 19 19422 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17299x4_6 : Sum (page 17299) 128 51 25204 := join (a:=128) (n:=32) (m:=19) (z:=5782) (w:=19422) p17299x4_5 p17299x5_6
private theorem p17299x3_6 : Sum (page 17299) 96 83 64052 := join (a:=96) (n:=32) (m:=51) (z:=38848) (w:=25204) p17299x3_4 p17299x4_6
private theorem p17299x0_6 : Sum (page 17299) 0 179 19588 := join (a:=0) (n:=96) (m:=83) (z:=(-44464)) (w:=64052) p17299x0_3 p17299x3_6
private theorem r17299 : Mixed 17299 17300 := rect_one (certify (K:=315) (blocks:=179) (s:=(-1002)) (t:=19588) (by decide +kernel) s17299x0_2 p17299x0_6 (by decide +kernel))
private theorem g17299 : Mixed 17300 17317 := from_sparse (skip_interval (n:=17) (w:=0x40280806200380826040d8080a08068080604) (by decide +kernel))
private theorem s17317x0_1 : Sum (candidate 17317) 1 192 (-735) := checked (by decide +kernel)
private theorem s17317x1_2 : Sum (candidate 17317) 193 123 (-262) := checked (by decide +kernel)
private theorem s17317x0_2 : Sum (candidate 17317) 1 315 (-997) := join (a:=1) (n:=192) (m:=123) (z:=(-735)) (w:=(-262)) s17317x0_1 s17317x1_2
private theorem p17317x0_1 : Sum (page 17317) 0 32 53188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17317x1_2 : Sum (page 17317) 32 32 (-42871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17317x2_3 : Sum (page 17317) 64 32 (-54723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17317x1_3 : Sum (page 17317) 32 64 (-97594) := join (a:=32) (n:=32) (m:=32) (z:=(-42871)) (w:=(-54723)) p17317x1_2 p17317x2_3
private theorem p17317x0_3 : Sum (page 17317) 0 96 (-44406) := join (a:=0) (n:=32) (m:=64) (z:=53188) (w:=(-97594)) p17317x0_1 p17317x1_3
private theorem p17317x3_4 : Sum (page 17317) 96 32 38871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17317x4_5 : Sum (page 17317) 128 32 5746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17317x5_6 : Sum (page 17317) 160 19 19372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17317x4_6 : Sum (page 17317) 128 51 25118 := join (a:=128) (n:=32) (m:=19) (z:=5746) (w:=19372) p17317x4_5 p17317x5_6
private theorem p17317x3_6 : Sum (page 17317) 96 83 63989 := join (a:=96) (n:=32) (m:=51) (z:=38871) (w:=25118) p17317x3_4 p17317x4_6
private theorem p17317x0_6 : Sum (page 17317) 0 179 19583 := join (a:=0) (n:=96) (m:=83) (z:=(-44406)) (w:=63989) p17317x0_3 p17317x3_6
private theorem r17317 : Mixed 17317 17318 := rect_one (certify (K:=315) (blocks:=179) (s:=(-997)) (t:=19583) (by decide +kernel) s17317x0_2 p17317x0_6 (by decide +kernel))
private theorem g17317 : Mixed 17318 17321 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s17321x0_1 : Sum (candidate 17321) 1 192 (-697) := checked (by decide +kernel)
private theorem s17321x1_2 : Sum (candidate 17321) 193 122 (-237) := checked (by decide +kernel)
private theorem s17321x0_2 : Sum (candidate 17321) 1 314 (-934) := join (a:=1) (n:=192) (m:=122) (z:=(-697)) (w:=(-237)) s17321x0_1 s17321x1_2
private theorem p17321x0_1 : Sum (page 17321) 0 32 53169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17321x1_2 : Sum (page 17321) 32 32 (-42899) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17321x2_3 : Sum (page 17321) 64 32 (-54691) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17321x1_3 : Sum (page 17321) 32 64 (-97590) := join (a:=32) (n:=32) (m:=32) (z:=(-42899)) (w:=(-54691)) p17321x1_2 p17321x2_3
private theorem p17321x0_3 : Sum (page 17321) 0 96 (-44421) := join (a:=0) (n:=32) (m:=64) (z:=53169) (w:=(-97590)) p17321x0_1 p17321x1_3
private theorem p17321x3_4 : Sum (page 17321) 96 32 38846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17321x4_5 : Sum (page 17321) 128 32 5706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17321x5_6 : Sum (page 17321) 160 19 19330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17321x4_6 : Sum (page 17321) 128 51 25036 := join (a:=128) (n:=32) (m:=19) (z:=5706) (w:=19330) p17321x4_5 p17321x5_6
private theorem p17321x3_6 : Sum (page 17321) 96 83 63882 := join (a:=96) (n:=32) (m:=51) (z:=38846) (w:=25036) p17321x3_4 p17321x4_6
private theorem p17321x0_6 : Sum (page 17321) 0 179 19461 := join (a:=0) (n:=96) (m:=83) (z:=(-44421)) (w:=63882) p17321x0_3 p17321x3_6
private theorem r17321 : Mixed 17321 17322 := rect_one (certify (K:=314) (blocks:=179) (s:=(-934)) (t:=19461) (by decide +kernel) s17321x0_2 p17321x0_6 (by decide +kernel))
private theorem g17321 : Mixed 17322 17327 := from_sparse (skip_interval (n:=5) (w:=0x2048102202) (by decide +kernel))
private theorem s17327x0_1 : Sum (candidate 17327) 1 192 (-730) := checked (by decide +kernel)
private theorem s17327x1_2 : Sum (candidate 17327) 193 122 (-319) := checked (by decide +kernel)
private theorem s17327x0_2 : Sum (candidate 17327) 1 314 (-1049) := join (a:=1) (n:=192) (m:=122) (z:=(-730)) (w:=(-319)) s17327x0_1 s17327x1_2
private theorem p17327x0_1 : Sum (page 17327) 0 32 53150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17327x1_2 : Sum (page 17327) 32 32 (-42777) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17327x2_3 : Sum (page 17327) 64 32 (-54692) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17327x1_3 : Sum (page 17327) 32 64 (-97469) := join (a:=32) (n:=32) (m:=32) (z:=(-42777)) (w:=(-54692)) p17327x1_2 p17327x2_3
private theorem p17327x0_3 : Sum (page 17327) 0 96 (-44319) := join (a:=0) (n:=32) (m:=64) (z:=53150) (w:=(-97469)) p17327x0_1 p17327x1_3
private theorem p17327x3_4 : Sum (page 17327) 96 32 38796 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17327x4_5 : Sum (page 17327) 128 32 5731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17327x5_6 : Sum (page 17327) 160 19 19368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17327x4_6 : Sum (page 17327) 128 51 25099 := join (a:=128) (n:=32) (m:=19) (z:=5731) (w:=19368) p17327x4_5 p17327x5_6
private theorem p17327x3_6 : Sum (page 17327) 96 83 63895 := join (a:=96) (n:=32) (m:=51) (z:=38796) (w:=25099) p17327x3_4 p17327x4_6
private theorem p17327x0_6 : Sum (page 17327) 0 179 19576 := join (a:=0) (n:=96) (m:=83) (z:=(-44319)) (w:=63895) p17327x0_3 p17327x3_6
private theorem r17327 : Mixed 17327 17328 := rect_one (certify (K:=314) (blocks:=179) (s:=(-1049)) (t:=19576) (by decide +kernel) s17327x0_2 p17327x0_6 (by decide +kernel))
private theorem g17327 : Mixed 17328 17333 := from_sparse (skip_interval (n:=5) (w:=0x4018081a10) (by decide +kernel))
private theorem s17333x0_1 : Sum (candidate 17333) 1 192 (-608) := checked (by decide +kernel)
private theorem s17333x1_2 : Sum (candidate 17333) 193 122 (-325) := checked (by decide +kernel)
private theorem s17333x0_2 : Sum (candidate 17333) 1 314 (-933) := join (a:=1) (n:=192) (m:=122) (z:=(-608)) (w:=(-325)) s17333x0_1 s17333x1_2
private theorem p17333x0_1 : Sum (page 17333) 0 32 53162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17333x1_2 : Sum (page 17333) 32 32 (-42881) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17333x2_3 : Sum (page 17333) 64 32 (-54732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17333x1_3 : Sum (page 17333) 32 64 (-97613) := join (a:=32) (n:=32) (m:=32) (z:=(-42881)) (w:=(-54732)) p17333x1_2 p17333x2_3
private theorem p17333x0_3 : Sum (page 17333) 0 96 (-44451) := join (a:=0) (n:=32) (m:=64) (z:=53162) (w:=(-97613)) p17333x0_1 p17333x1_3
private theorem p17333x3_4 : Sum (page 17333) 96 32 38761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17333x4_5 : Sum (page 17333) 128 32 5807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17333x5_6 : Sum (page 17333) 160 19 19343 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17333x4_6 : Sum (page 17333) 128 51 25150 := join (a:=128) (n:=32) (m:=19) (z:=5807) (w:=19343) p17333x4_5 p17333x5_6
private theorem p17333x3_6 : Sum (page 17333) 96 83 63911 := join (a:=96) (n:=32) (m:=51) (z:=38761) (w:=25150) p17333x3_4 p17333x4_6
private theorem p17333x0_6 : Sum (page 17333) 0 179 19460 := join (a:=0) (n:=96) (m:=83) (z:=(-44451)) (w:=63911) p17333x0_3 p17333x3_6
private theorem r17333 : Mixed 17333 17334 := rect_one (certify (K:=314) (blocks:=179) (s:=(-933)) (t:=19460) (by decide +kernel) s17333x0_2 p17333x0_6 (by decide +kernel))
private theorem g17333 : Mixed 17334 17341 := from_sparse (skip_interval (n:=7) (w:=0x100e02018200a02) (by decide +kernel))
private theorem s17341x0_1 : Sum (candidate 17341) 1 192 (-674) := checked (by decide +kernel)
private theorem s17341x1_2 : Sum (candidate 17341) 193 124 (-174) := checked (by decide +kernel)
private theorem s17341x0_2 : Sum (candidate 17341) 1 316 (-848) := join (a:=1) (n:=192) (m:=124) (z:=(-674)) (w:=(-174)) s17341x0_1 s17341x1_2
private theorem p17341x0_1 : Sum (page 17341) 0 32 53123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17341x1_2 : Sum (page 17341) 32 32 (-42762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17341x2_3 : Sum (page 17341) 64 32 (-54632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17341x1_3 : Sum (page 17341) 32 64 (-97394) := join (a:=32) (n:=32) (m:=32) (z:=(-42762)) (w:=(-54632)) p17341x1_2 p17341x2_3
private theorem p17341x0_3 : Sum (page 17341) 0 96 (-44271) := join (a:=0) (n:=32) (m:=64) (z:=53123) (w:=(-97394)) p17341x0_1 p17341x1_3
private theorem p17341x3_4 : Sum (page 17341) 96 32 38723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17341x4_5 : Sum (page 17341) 128 32 5742 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17341x5_6 : Sum (page 17341) 160 18 15507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17341x4_6 : Sum (page 17341) 128 50 21249 := join (a:=128) (n:=32) (m:=18) (z:=5742) (w:=15507) p17341x4_5 p17341x5_6
private theorem p17341x3_6 : Sum (page 17341) 96 82 59972 := join (a:=96) (n:=32) (m:=50) (z:=38723) (w:=21249) p17341x3_4 p17341x4_6
private theorem p17341x0_6 : Sum (page 17341) 0 178 15701 := join (a:=0) (n:=96) (m:=82) (z:=(-44271)) (w:=59972) p17341x0_3 p17341x3_6
private theorem r17341 : Mixed 17341 17342 := rect_one (certify (K:=316) (blocks:=178) (s:=(-848)) (t:=15701) (by decide +kernel) s17341x0_2 p17341x0_6 (by decide +kernel))
private theorem g17341 : Mixed 17342 17351 := from_sparse (skip_interval (n:=9) (w:=0x2018101602029001202) (by decide +kernel))
private theorem s17351x0_1 : Sum (candidate 17351) 1 192 (-685) := checked (by decide +kernel)
private theorem s17351x1_2 : Sum (candidate 17351) 193 124 (-175) := checked (by decide +kernel)
private theorem s17351x0_2 : Sum (candidate 17351) 1 316 (-860) := join (a:=1) (n:=192) (m:=124) (z:=(-685)) (w:=(-175)) s17351x0_1 s17351x1_2
private theorem p17351x0_1 : Sum (page 17351) 0 32 53108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17351x1_2 : Sum (page 17351) 32 32 (-42782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17351x2_3 : Sum (page 17351) 64 32 (-54688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17351x1_3 : Sum (page 17351) 32 64 (-97470) := join (a:=32) (n:=32) (m:=32) (z:=(-42782)) (w:=(-54688)) p17351x1_2 p17351x2_3
private theorem p17351x0_3 : Sum (page 17351) 0 96 (-44362) := join (a:=0) (n:=32) (m:=64) (z:=53108) (w:=(-97470)) p17351x0_1 p17351x1_3
private theorem p17351x3_4 : Sum (page 17351) 96 32 38768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17351x4_5 : Sum (page 17351) 128 32 5735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17351x5_6 : Sum (page 17351) 160 18 15572 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17351x4_6 : Sum (page 17351) 128 50 21307 := join (a:=128) (n:=32) (m:=18) (z:=5735) (w:=15572) p17351x4_5 p17351x5_6
private theorem p17351x3_6 : Sum (page 17351) 96 82 60075 := join (a:=96) (n:=32) (m:=50) (z:=38768) (w:=21307) p17351x3_4 p17351x4_6
private theorem p17351x0_6 : Sum (page 17351) 0 178 15713 := join (a:=0) (n:=96) (m:=82) (z:=(-44362)) (w:=60075) p17351x0_3 p17351x3_6
private theorem r17351 : Mixed 17351 17352 := rect_one (certify (K:=316) (blocks:=178) (s:=(-860)) (t:=15713) (by decide +kernel) s17351x0_2 p17351x0_6 (by decide +kernel))
private theorem g17351 : Mixed 17352 17359 := from_sparse (skip_interval (n:=7) (w:=0x82204018080e08) (by decide +kernel))
private theorem s17359x0_1 : Sum (candidate 17359) 1 192 (-683) := checked (by decide +kernel)
private theorem s17359x1_2 : Sum (candidate 17359) 193 124 (-223) := checked (by decide +kernel)
private theorem s17359x0_2 : Sum (candidate 17359) 1 316 (-906) := join (a:=1) (n:=192) (m:=124) (z:=(-683)) (w:=(-223)) s17359x0_1 s17359x1_2
private theorem p17359x0_1 : Sum (page 17359) 0 32 53011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17359x1_2 : Sum (page 17359) 32 32 (-42718) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17359x2_3 : Sum (page 17359) 64 32 (-54597) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17359x1_3 : Sum (page 17359) 32 64 (-97315) := join (a:=32) (n:=32) (m:=32) (z:=(-42718)) (w:=(-54597)) p17359x1_2 p17359x2_3
private theorem p17359x0_3 : Sum (page 17359) 0 96 (-44304) := join (a:=0) (n:=32) (m:=64) (z:=53011) (w:=(-97315)) p17359x0_1 p17359x1_3
private theorem p17359x3_4 : Sum (page 17359) 96 32 38757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17359x4_5 : Sum (page 17359) 128 32 5717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17359x5_6 : Sum (page 17359) 160 18 15589 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17359x4_6 : Sum (page 17359) 128 50 21306 := join (a:=128) (n:=32) (m:=18) (z:=5717) (w:=15589) p17359x4_5 p17359x5_6
private theorem p17359x3_6 : Sum (page 17359) 96 82 60063 := join (a:=96) (n:=32) (m:=50) (z:=38757) (w:=21306) p17359x3_4 p17359x4_6
private theorem p17359x0_6 : Sum (page 17359) 0 178 15759 := join (a:=0) (n:=96) (m:=82) (z:=(-44304)) (w:=60063) p17359x0_3 p17359x3_6
private theorem r17359 : Mixed 17359 17360 := rect_one (certify (K:=316) (blocks:=178) (s:=(-906)) (t:=15759) (by decide +kernel) s17359x0_2 p17359x0_6 (by decide +kernel))
private theorem g17359 : Mixed 17360 17377 := from_sparse (skip_interval (n:=17) (w:=0x203e80806040e8081608018080a04308083610) (by decide +kernel))
private theorem s17377x0_1 : Sum (candidate 17377) 1 192 (-556) := checked (by decide +kernel)
private theorem s17377x1_2 : Sum (candidate 17377) 193 123 (-391) := checked (by decide +kernel)
private theorem s17377x0_2 : Sum (candidate 17377) 1 315 (-947) := join (a:=1) (n:=192) (m:=123) (z:=(-556)) (w:=(-391)) s17377x0_1 s17377x1_2
private theorem p17377x0_1 : Sum (page 17377) 0 32 52998 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17377x1_2 : Sum (page 17377) 32 32 (-42655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17377x2_3 : Sum (page 17377) 64 32 (-54589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17377x1_3 : Sum (page 17377) 32 64 (-97244) := join (a:=32) (n:=32) (m:=32) (z:=(-42655)) (w:=(-54589)) p17377x1_2 p17377x2_3
private theorem p17377x0_3 : Sum (page 17377) 0 96 (-44246) := join (a:=0) (n:=32) (m:=64) (z:=52998) (w:=(-97244)) p17377x0_1 p17377x1_3
private theorem p17377x3_4 : Sum (page 17377) 96 32 38662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17377x4_5 : Sum (page 17377) 128 32 5805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17377x5_6 : Sum (page 17377) 160 18 15532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17377x4_6 : Sum (page 17377) 128 50 21337 := join (a:=128) (n:=32) (m:=18) (z:=5805) (w:=15532) p17377x4_5 p17377x5_6
private theorem p17377x3_6 : Sum (page 17377) 96 82 59999 := join (a:=96) (n:=32) (m:=50) (z:=38662) (w:=21337) p17377x3_4 p17377x4_6
private theorem p17377x0_6 : Sum (page 17377) 0 178 15753 := join (a:=0) (n:=96) (m:=82) (z:=(-44246)) (w:=59999) p17377x0_3 p17377x3_6
private theorem r17377 : Mixed 17377 17378 := rect_one (certify (K:=315) (blocks:=178) (s:=(-947)) (t:=15753) (by decide +kernel) s17377x0_2 p17377x0_6 (by decide +kernel))
private theorem g17377 : Mixed 17378 17383 := from_sparse (skip_interval (n:=5) (w:=0x2038101202) (by decide +kernel))
private theorem s17383x0_1 : Sum (candidate 17383) 1 192 (-492) := checked (by decide +kernel)
private theorem s17383x1_2 : Sum (candidate 17383) 193 123 (-389) := checked (by decide +kernel)
private theorem s17383x0_2 : Sum (candidate 17383) 1 315 (-881) := join (a:=1) (n:=192) (m:=123) (z:=(-492)) (w:=(-389)) s17383x0_1 s17383x1_2
private theorem p17383x0_1 : Sum (page 17383) 0 32 52993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17383x1_2 : Sum (page 17383) 32 32 (-42774) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17383x2_3 : Sum (page 17383) 64 32 (-54538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17383x1_3 : Sum (page 17383) 32 64 (-97312) := join (a:=32) (n:=32) (m:=32) (z:=(-42774)) (w:=(-54538)) p17383x1_2 p17383x2_3
private theorem p17383x0_3 : Sum (page 17383) 0 96 (-44319) := join (a:=0) (n:=32) (m:=64) (z:=52993) (w:=(-97312)) p17383x0_1 p17383x1_3
private theorem p17383x3_4 : Sum (page 17383) 96 32 38723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17383x4_5 : Sum (page 17383) 128 32 5761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17383x5_6 : Sum (page 17383) 160 18 15522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17383x4_6 : Sum (page 17383) 128 50 21283 := join (a:=128) (n:=32) (m:=18) (z:=5761) (w:=15522) p17383x4_5 p17383x5_6
private theorem p17383x3_6 : Sum (page 17383) 96 82 60006 := join (a:=96) (n:=32) (m:=50) (z:=38723) (w:=21283) p17383x3_4 p17383x4_6
private theorem p17383x0_6 : Sum (page 17383) 0 178 15687 := join (a:=0) (n:=96) (m:=82) (z:=(-44319)) (w:=60006) p17383x0_3 p17383x3_6
private theorem r17383 : Mixed 17383 17384 := rect_one (certify (K:=315) (blocks:=178) (s:=(-881)) (t:=15687) (by decide +kernel) s17383x0_2 p17383x0_6 (by decide +kernel))
private theorem g17383 : Mixed 17384 17387 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s17387x0_1 : Sum (candidate 17387) 1 192 (-583) := checked (by decide +kernel)
private theorem s17387x1_2 : Sum (candidate 17387) 193 123 (-374) := checked (by decide +kernel)
private theorem s17387x0_2 : Sum (candidate 17387) 1 315 (-957) := join (a:=1) (n:=192) (m:=123) (z:=(-583)) (w:=(-374)) s17387x0_1 s17387x1_2
private theorem p17387x0_1 : Sum (page 17387) 0 32 52968 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17387x1_2 : Sum (page 17387) 32 32 (-42662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17387x2_3 : Sum (page 17387) 64 32 (-54463) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17387x1_3 : Sum (page 17387) 32 64 (-97125) := join (a:=32) (n:=32) (m:=32) (z:=(-42662)) (w:=(-54463)) p17387x1_2 p17387x2_3
private theorem p17387x0_3 : Sum (page 17387) 0 96 (-44157) := join (a:=0) (n:=32) (m:=64) (z:=52968) (w:=(-97125)) p17387x0_1 p17387x1_3
private theorem p17387x3_4 : Sum (page 17387) 96 32 38675 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17387x4_5 : Sum (page 17387) 128 32 5729 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17387x5_6 : Sum (page 17387) 160 18 15516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17387x4_6 : Sum (page 17387) 128 50 21245 := join (a:=128) (n:=32) (m:=18) (z:=5729) (w:=15516) p17387x4_5 p17387x5_6
private theorem p17387x3_6 : Sum (page 17387) 96 82 59920 := join (a:=96) (n:=32) (m:=50) (z:=38675) (w:=21245) p17387x3_4 p17387x4_6
private theorem p17387x0_6 : Sum (page 17387) 0 178 15763 := join (a:=0) (n:=96) (m:=82) (z:=(-44157)) (w:=59920) p17387x0_3 p17387x3_6
private theorem r17387 : Mixed 17387 17388 := rect_one (certify (K:=315) (blocks:=178) (s:=(-957)) (t:=15763) (by decide +kernel) s17387x0_2 p17387x0_6 (by decide +kernel))
private theorem g17387 : Mixed 17388 17389 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s17389x0_1 : Sum (candidate 17389) 1 192 (-519) := checked (by decide +kernel)
private theorem s17389x1_2 : Sum (candidate 17389) 193 123 (-426) := checked (by decide +kernel)
private theorem s17389x0_2 : Sum (candidate 17389) 1 315 (-945) := join (a:=1) (n:=192) (m:=123) (z:=(-519)) (w:=(-426)) s17389x0_1 s17389x1_2
private theorem p17389x0_1 : Sum (page 17389) 0 32 52983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17389x1_2 : Sum (page 17389) 32 32 (-42650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17389x2_3 : Sum (page 17389) 64 32 (-54489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17389x1_3 : Sum (page 17389) 32 64 (-97139) := join (a:=32) (n:=32) (m:=32) (z:=(-42650)) (w:=(-54489)) p17389x1_2 p17389x2_3
private theorem p17389x0_3 : Sum (page 17389) 0 96 (-44156) := join (a:=0) (n:=32) (m:=64) (z:=52983) (w:=(-97139)) p17389x0_1 p17389x1_3
private theorem p17389x3_4 : Sum (page 17389) 96 32 38674 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17389x4_5 : Sum (page 17389) 128 32 5725 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17389x5_6 : Sum (page 17389) 160 18 15508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17389x4_6 : Sum (page 17389) 128 50 21233 := join (a:=128) (n:=32) (m:=18) (z:=5725) (w:=15508) p17389x4_5 p17389x5_6
private theorem p17389x3_6 : Sum (page 17389) 96 82 59907 := join (a:=96) (n:=32) (m:=50) (z:=38674) (w:=21233) p17389x3_4 p17389x4_6
private theorem p17389x0_6 : Sum (page 17389) 0 178 15751 := join (a:=0) (n:=96) (m:=82) (z:=(-44156)) (w:=59907) p17389x0_3 p17389x3_6
private theorem r17389 : Mixed 17389 17390 := rect_one (certify (K:=315) (blocks:=178) (s:=(-945)) (t:=15751) (by decide +kernel) s17389x0_2 p17389x0_6 (by decide +kernel))
private theorem g17389 : Mixed 17390 17393 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s17393x0_1 : Sum (candidate 17393) 1 192 (-518) := checked (by decide +kernel)
private theorem s17393x1_2 : Sum (candidate 17393) 193 123 (-382) := checked (by decide +kernel)
private theorem s17393x0_2 : Sum (candidate 17393) 1 315 (-900) := join (a:=1) (n:=192) (m:=123) (z:=(-518)) (w:=(-382)) s17393x0_1 s17393x1_2
private theorem p17393x0_1 : Sum (page 17393) 0 32 52953 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17393x1_2 : Sum (page 17393) 32 32 (-42707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17393x2_3 : Sum (page 17393) 64 32 (-54442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17393x1_3 : Sum (page 17393) 32 64 (-97149) := join (a:=32) (n:=32) (m:=32) (z:=(-42707)) (w:=(-54442)) p17393x1_2 p17393x2_3
private theorem p17393x0_3 : Sum (page 17393) 0 96 (-44196) := join (a:=0) (n:=32) (m:=64) (z:=52953) (w:=(-97149)) p17393x0_1 p17393x1_3
private theorem p17393x3_4 : Sum (page 17393) 96 32 38702 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17393x4_5 : Sum (page 17393) 128 32 5708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17393x5_6 : Sum (page 17393) 160 18 15492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17393x4_6 : Sum (page 17393) 128 50 21200 := join (a:=128) (n:=32) (m:=18) (z:=5708) (w:=15492) p17393x4_5 p17393x5_6
private theorem p17393x3_6 : Sum (page 17393) 96 82 59902 := join (a:=96) (n:=32) (m:=50) (z:=38702) (w:=21200) p17393x3_4 p17393x4_6
private theorem p17393x0_6 : Sum (page 17393) 0 178 15706 := join (a:=0) (n:=96) (m:=82) (z:=(-44196)) (w:=59902) p17393x0_3 p17393x3_6
private theorem r17393 : Mixed 17393 17394 := rect_one (certify (K:=315) (blocks:=178) (s:=(-900)) (t:=15706) (by decide +kernel) s17393x0_2 p17393x0_6 (by decide +kernel))
private theorem g17393 : Mixed 17394 17401 := from_sparse (skip_interval (n:=7) (w:=0x20fe02048100a02) (by decide +kernel))
private theorem h0_1 : Mixed 16943 16944 := r16943
private theorem h1_2 : Mixed 16944 16963 := g16943
private theorem h2_3 : Mixed 16963 16964 := r16963
private theorem h1_3 : Mixed 16944 16964 := mixed_join (b:=16963) h1_2 h2_3
private theorem h0_3 : Mixed 16943 16964 := mixed_join (b:=16944) h0_1 h1_3
private theorem h3_4 : Mixed 16964 16979 := g16963
private theorem h4_5 : Mixed 16979 16980 := r16979
private theorem h5_6 : Mixed 16980 16981 := g16979
private theorem h4_6 : Mixed 16979 16981 := mixed_join (b:=16980) h4_5 h5_6
private theorem h3_6 : Mixed 16964 16981 := mixed_join (b:=16979) h3_4 h4_6
private theorem h0_6 : Mixed 16943 16981 := mixed_join (b:=16964) h0_3 h3_6
private theorem h6_7 : Mixed 16981 16982 := r16981
private theorem h7_8 : Mixed 16982 16987 := g16981
private theorem h8_9 : Mixed 16987 16988 := r16987
private theorem h7_9 : Mixed 16982 16988 := mixed_join (b:=16987) h7_8 h8_9
private theorem h6_9 : Mixed 16981 16988 := mixed_join (b:=16982) h6_7 h7_9
private theorem h9_10 : Mixed 16988 16993 := g16987
private theorem h10_11 : Mixed 16993 16994 := r16993
private theorem h11_12 : Mixed 16994 17011 := g16993
private theorem h10_12 : Mixed 16993 17011 := mixed_join (b:=16994) h10_11 h11_12
private theorem h9_12 : Mixed 16988 17011 := mixed_join (b:=16993) h9_10 h10_12
private theorem h6_12 : Mixed 16981 17011 := mixed_join (b:=16988) h6_9 h9_12
private theorem h0_12 : Mixed 16943 17011 := mixed_join (b:=16981) h0_6 h6_12
private theorem h12_13 : Mixed 17011 17012 := r17011
private theorem h13_14 : Mixed 17012 17021 := g17011
private theorem h14_15 : Mixed 17021 17022 := r17021
private theorem h13_15 : Mixed 17012 17022 := mixed_join (b:=17021) h13_14 h14_15
private theorem h12_15 : Mixed 17011 17022 := mixed_join (b:=17012) h12_13 h13_15
private theorem h15_16 : Mixed 17022 17027 := g17021
private theorem h16_17 : Mixed 17027 17028 := r17027
private theorem h17_18 : Mixed 17028 17029 := g17027
private theorem h16_18 : Mixed 17027 17029 := mixed_join (b:=17028) h16_17 h17_18
private theorem h15_18 : Mixed 17022 17029 := mixed_join (b:=17027) h15_16 h16_18
private theorem h12_18 : Mixed 17011 17029 := mixed_join (b:=17022) h12_15 h15_18
private theorem h18_19 : Mixed 17029 17030 := r17029
private theorem h19_20 : Mixed 17030 17033 := g17029
private theorem h20_21 : Mixed 17033 17034 := r17033
private theorem h19_21 : Mixed 17030 17034 := mixed_join (b:=17033) h19_20 h20_21
private theorem h18_21 : Mixed 17029 17034 := mixed_join (b:=17030) h18_19 h19_21
private theorem h21_22 : Mixed 17034 17041 := g17033
private theorem h22_23 : Mixed 17041 17042 := r17041
private theorem h23_24 : Mixed 17042 17047 := g17041
private theorem h22_24 : Mixed 17041 17047 := mixed_join (b:=17042) h22_23 h23_24
private theorem h21_24 : Mixed 17034 17047 := mixed_join (b:=17041) h21_22 h22_24
private theorem h18_24 : Mixed 17029 17047 := mixed_join (b:=17034) h18_21 h21_24
private theorem h12_24 : Mixed 17011 17047 := mixed_join (b:=17029) h12_18 h18_24
private theorem h0_24 : Mixed 16943 17047 := mixed_join (b:=17011) h0_12 h12_24
private theorem h24_25 : Mixed 17047 17048 := r17047
private theorem h25_26 : Mixed 17048 17053 := g17047
private theorem h26_27 : Mixed 17053 17054 := r17053
private theorem h25_27 : Mixed 17048 17054 := mixed_join (b:=17053) h25_26 h26_27
private theorem h24_27 : Mixed 17047 17054 := mixed_join (b:=17048) h24_25 h25_27
private theorem h27_28 : Mixed 17054 17077 := g17053
private theorem h28_29 : Mixed 17077 17078 := r17077
private theorem h29_30 : Mixed 17078 17093 := g17077
private theorem h28_30 : Mixed 17077 17093 := mixed_join (b:=17078) h28_29 h29_30
private theorem h27_30 : Mixed 17054 17093 := mixed_join (b:=17077) h27_28 h28_30
private theorem h24_30 : Mixed 17047 17093 := mixed_join (b:=17054) h24_27 h27_30
private theorem h30_31 : Mixed 17093 17094 := r17093
private theorem h31_32 : Mixed 17094 17099 := g17093
private theorem h32_33 : Mixed 17099 17100 := r17099
private theorem h31_33 : Mixed 17094 17100 := mixed_join (b:=17099) h31_32 h32_33
private theorem h30_33 : Mixed 17093 17100 := mixed_join (b:=17094) h30_31 h31_33
private theorem h33_34 : Mixed 17100 17107 := g17099
private theorem h34_35 : Mixed 17107 17108 := r17107
private theorem h35_36 : Mixed 17108 17117 := g17107
private theorem h34_36 : Mixed 17107 17117 := mixed_join (b:=17108) h34_35 h35_36
private theorem h33_36 : Mixed 17100 17117 := mixed_join (b:=17107) h33_34 h34_36
private theorem h30_36 : Mixed 17093 17117 := mixed_join (b:=17100) h30_33 h33_36
private theorem h24_36 : Mixed 17047 17117 := mixed_join (b:=17093) h24_30 h30_36
private theorem h36_37 : Mixed 17117 17118 := r17117
private theorem h37_38 : Mixed 17118 17123 := g17117
private theorem h38_39 : Mixed 17123 17124 := r17123
private theorem h37_39 : Mixed 17118 17124 := mixed_join (b:=17123) h37_38 h38_39
private theorem h36_39 : Mixed 17117 17124 := mixed_join (b:=17118) h36_37 h37_39
private theorem h39_40 : Mixed 17124 17137 := g17123
private theorem h40_41 : Mixed 17137 17138 := r17137
private theorem h41_42 : Mixed 17138 17159 := g17137
private theorem h40_42 : Mixed 17137 17159 := mixed_join (b:=17138) h40_41 h41_42
private theorem h39_42 : Mixed 17124 17159 := mixed_join (b:=17137) h39_40 h40_42
private theorem h36_42 : Mixed 17117 17159 := mixed_join (b:=17124) h36_39 h39_42
private theorem h42_43 : Mixed 17159 17160 := r17159
private theorem h43_44 : Mixed 17160 17161 := g17159
private theorem h44_45 : Mixed 17161 17162 := r17161
private theorem h43_45 : Mixed 17160 17162 := mixed_join (b:=17161) h43_44 h44_45
private theorem h42_45 : Mixed 17159 17162 := mixed_join (b:=17160) h42_43 h43_45
private theorem h45_46 : Mixed 17162 17167 := g17161
private theorem h46_47 : Mixed 17167 17168 := r17167
private theorem h47_48 : Mixed 17168 17183 := g17167
private theorem h46_48 : Mixed 17167 17183 := mixed_join (b:=17168) h46_47 h47_48
private theorem h45_48 : Mixed 17162 17183 := mixed_join (b:=17167) h45_46 h46_48
private theorem h42_48 : Mixed 17159 17183 := mixed_join (b:=17162) h42_45 h45_48
private theorem h36_48 : Mixed 17117 17183 := mixed_join (b:=17159) h36_42 h42_48
private theorem h24_48 : Mixed 17047 17183 := mixed_join (b:=17117) h24_36 h36_48
private theorem h0_48 : Mixed 16943 17183 := mixed_join (b:=17047) h0_24 h24_48
private theorem h48_49 : Mixed 17183 17184 := r17183
private theorem h49_50 : Mixed 17184 17189 := g17183
private theorem h50_51 : Mixed 17189 17190 := r17189
private theorem h49_51 : Mixed 17184 17190 := mixed_join (b:=17189) h49_50 h50_51
private theorem h48_51 : Mixed 17183 17190 := mixed_join (b:=17184) h48_49 h49_51
private theorem h51_52 : Mixed 17190 17191 := g17189
private theorem h52_53 : Mixed 17191 17192 := r17191
private theorem h53_54 : Mixed 17192 17203 := g17191
private theorem h52_54 : Mixed 17191 17203 := mixed_join (b:=17192) h52_53 h53_54
private theorem h51_54 : Mixed 17190 17203 := mixed_join (b:=17191) h51_52 h52_54
private theorem h48_54 : Mixed 17183 17203 := mixed_join (b:=17190) h48_51 h51_54
private theorem h54_55 : Mixed 17203 17204 := r17203
private theorem h55_56 : Mixed 17204 17207 := g17203
private theorem h56_57 : Mixed 17207 17208 := r17207
private theorem h55_57 : Mixed 17204 17208 := mixed_join (b:=17207) h55_56 h56_57
private theorem h54_57 : Mixed 17203 17208 := mixed_join (b:=17204) h54_55 h55_57
private theorem h57_58 : Mixed 17208 17209 := g17207
private theorem h58_59 : Mixed 17209 17210 := r17209
private theorem h59_60 : Mixed 17210 17231 := g17209
private theorem h58_60 : Mixed 17209 17231 := mixed_join (b:=17210) h58_59 h59_60
private theorem h57_60 : Mixed 17208 17231 := mixed_join (b:=17209) h57_58 h58_60
private theorem h54_60 : Mixed 17203 17231 := mixed_join (b:=17208) h54_57 h57_60
private theorem h48_60 : Mixed 17183 17231 := mixed_join (b:=17203) h48_54 h54_60
private theorem h60_61 : Mixed 17231 17232 := r17231
private theorem h61_62 : Mixed 17232 17239 := g17231
private theorem h62_63 : Mixed 17239 17240 := r17239
private theorem h61_63 : Mixed 17232 17240 := mixed_join (b:=17239) h61_62 h62_63
private theorem h60_63 : Mixed 17231 17240 := mixed_join (b:=17232) h60_61 h61_63
private theorem h63_64 : Mixed 17240 17257 := g17239
private theorem h64_65 : Mixed 17257 17258 := r17257
private theorem h65_66 : Mixed 17258 17291 := g17257
private theorem h64_66 : Mixed 17257 17291 := mixed_join (b:=17258) h64_65 h65_66
private theorem h63_66 : Mixed 17240 17291 := mixed_join (b:=17257) h63_64 h64_66
private theorem h60_66 : Mixed 17231 17291 := mixed_join (b:=17240) h60_63 h63_66
private theorem h66_67 : Mixed 17291 17292 := r17291
private theorem h67_68 : Mixed 17292 17293 := g17291
private theorem h68_69 : Mixed 17293 17294 := r17293
private theorem h67_69 : Mixed 17292 17294 := mixed_join (b:=17293) h67_68 h68_69
private theorem h66_69 : Mixed 17291 17294 := mixed_join (b:=17292) h66_67 h67_69
private theorem h69_70 : Mixed 17294 17299 := g17293
private theorem h70_71 : Mixed 17299 17300 := r17299
private theorem h71_72 : Mixed 17300 17317 := g17299
private theorem h70_72 : Mixed 17299 17317 := mixed_join (b:=17300) h70_71 h71_72
private theorem h69_72 : Mixed 17294 17317 := mixed_join (b:=17299) h69_70 h70_72
private theorem h66_72 : Mixed 17291 17317 := mixed_join (b:=17294) h66_69 h69_72
private theorem h60_72 : Mixed 17231 17317 := mixed_join (b:=17291) h60_66 h66_72
private theorem h48_72 : Mixed 17183 17317 := mixed_join (b:=17231) h48_60 h60_72
private theorem h72_73 : Mixed 17317 17318 := r17317
private theorem h73_74 : Mixed 17318 17321 := g17317
private theorem h74_75 : Mixed 17321 17322 := r17321
private theorem h73_75 : Mixed 17318 17322 := mixed_join (b:=17321) h73_74 h74_75
private theorem h72_75 : Mixed 17317 17322 := mixed_join (b:=17318) h72_73 h73_75
private theorem h75_76 : Mixed 17322 17327 := g17321
private theorem h76_77 : Mixed 17327 17328 := r17327
private theorem h77_78 : Mixed 17328 17333 := g17327
private theorem h76_78 : Mixed 17327 17333 := mixed_join (b:=17328) h76_77 h77_78
private theorem h75_78 : Mixed 17322 17333 := mixed_join (b:=17327) h75_76 h76_78
private theorem h72_78 : Mixed 17317 17333 := mixed_join (b:=17322) h72_75 h75_78
private theorem h78_79 : Mixed 17333 17334 := r17333
private theorem h79_80 : Mixed 17334 17341 := g17333
private theorem h80_81 : Mixed 17341 17342 := r17341
private theorem h79_81 : Mixed 17334 17342 := mixed_join (b:=17341) h79_80 h80_81
private theorem h78_81 : Mixed 17333 17342 := mixed_join (b:=17334) h78_79 h79_81
private theorem h81_82 : Mixed 17342 17351 := g17341
private theorem h82_83 : Mixed 17351 17352 := r17351
private theorem h83_84 : Mixed 17352 17359 := g17351
private theorem h82_84 : Mixed 17351 17359 := mixed_join (b:=17352) h82_83 h83_84
private theorem h81_84 : Mixed 17342 17359 := mixed_join (b:=17351) h81_82 h82_84
private theorem h78_84 : Mixed 17333 17359 := mixed_join (b:=17342) h78_81 h81_84
private theorem h72_84 : Mixed 17317 17359 := mixed_join (b:=17333) h72_78 h78_84
private theorem h84_85 : Mixed 17359 17360 := r17359
private theorem h85_86 : Mixed 17360 17377 := g17359
private theorem h86_87 : Mixed 17377 17378 := r17377
private theorem h85_87 : Mixed 17360 17378 := mixed_join (b:=17377) h85_86 h86_87
private theorem h84_87 : Mixed 17359 17378 := mixed_join (b:=17360) h84_85 h85_87
private theorem h87_88 : Mixed 17378 17383 := g17377
private theorem h88_89 : Mixed 17383 17384 := r17383
private theorem h89_90 : Mixed 17384 17387 := g17383
private theorem h88_90 : Mixed 17383 17387 := mixed_join (b:=17384) h88_89 h89_90
private theorem h87_90 : Mixed 17378 17387 := mixed_join (b:=17383) h87_88 h88_90
private theorem h84_90 : Mixed 17359 17387 := mixed_join (b:=17378) h84_87 h87_90
private theorem h90_91 : Mixed 17387 17388 := r17387
private theorem h91_92 : Mixed 17388 17389 := g17387
private theorem h92_93 : Mixed 17389 17390 := r17389
private theorem h91_93 : Mixed 17388 17390 := mixed_join (b:=17389) h91_92 h92_93
private theorem h90_93 : Mixed 17387 17390 := mixed_join (b:=17388) h90_91 h91_93
private theorem h93_94 : Mixed 17390 17393 := g17389
private theorem h94_95 : Mixed 17393 17394 := r17393
private theorem h95_96 : Mixed 17394 17401 := g17393
private theorem h94_96 : Mixed 17393 17401 := mixed_join (b:=17394) h94_95 h95_96
private theorem h93_96 : Mixed 17390 17401 := mixed_join (b:=17393) h93_94 h94_96
private theorem h90_96 : Mixed 17387 17401 := mixed_join (b:=17390) h90_93 h93_96
private theorem h84_96 : Mixed 17359 17401 := mixed_join (b:=17387) h84_90 h90_96
private theorem h72_96 : Mixed 17317 17401 := mixed_join (b:=17359) h72_84 h84_96
private theorem h48_96 : Mixed 17183 17401 := mixed_join (b:=17317) h48_72 h72_96
private theorem h0_96 : Mixed 16943 17401 := mixed_join (b:=17183) h0_48 h48_96
public theorem rows : Mixed 16943 17401 := h0_96
end ButheNumeric.Rect.RectGroup042
