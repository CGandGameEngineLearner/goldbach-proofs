module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup091
private theorem s40939x0_1 : Sum (candidate 40939) 1 192 (-1222) := checked (by decide +kernel)
private theorem s40939x1_2 : Sum (candidate 40939) 193 13 731 := checked (by decide +kernel)
private theorem s40939x0_2 : Sum (candidate 40939) 1 205 (-491) := join (a:=1) (n:=192) (m:=13) (z:=(-1222)) (w:=731) s40939x0_1 s40939x1_2
private theorem p40939x0_1 : Sum (page 40939) 0 32 22513 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40939x1_2 : Sum (page 40939) 32 32 (-18144) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40939x0_2 : Sum (page 40939) 0 64 4369 := join (a:=0) (n:=32) (m:=32) (z:=22513) (w:=(-18144)) p40939x0_1 p40939x1_2
private theorem p40939x2_3 : Sum (page 40939) 64 32 (-23123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40939x3_4 : Sum (page 40939) 96 20 40976 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40939x2_4 : Sum (page 40939) 64 52 17853 := join (a:=64) (n:=32) (m:=20) (z:=(-23123)) (w:=40976) p40939x2_3 p40939x3_4
private theorem p40939x0_4 : Sum (page 40939) 0 116 22222 := join (a:=0) (n:=64) (m:=52) (z:=4369) (w:=17853) p40939x0_2 p40939x2_4
private theorem r40939 : Mixed 40939 40940 := rect_one (certify (K:=205) (blocks:=116) (s:=(-491)) (t:=22222) (by decide +kernel) s40939x0_2 p40939x0_4 (by decide +kernel))
private theorem g40939 : Mixed 40940 40949 := from_sparse (skip_interval (n:=9) (w:=0x4018080a10038081204) (by decide +kernel))
private theorem s40949x0_1 : Sum (candidate 40949) 1 192 (-1201) := checked (by decide +kernel)
private theorem s40949x1_2 : Sum (candidate 40949) 193 13 728 := checked (by decide +kernel)
private theorem s40949x0_2 : Sum (candidate 40949) 1 205 (-473) := join (a:=1) (n:=192) (m:=13) (z:=(-1201)) (w:=728) s40949x0_1 s40949x1_2
private theorem p40949x0_1 : Sum (page 40949) 0 32 22430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40949x1_2 : Sum (page 40949) 32 32 (-18093) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40949x0_2 : Sum (page 40949) 0 64 4337 := join (a:=0) (n:=32) (m:=32) (z:=22430) (w:=(-18093)) p40949x0_1 p40949x1_2
private theorem p40949x2_3 : Sum (page 40949) 64 32 (-23108) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40949x3_4 : Sum (page 40949) 96 20 40975 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40949x2_4 : Sum (page 40949) 64 52 17867 := join (a:=64) (n:=32) (m:=20) (z:=(-23108)) (w:=40975) p40949x2_3 p40949x3_4
private theorem p40949x0_4 : Sum (page 40949) 0 116 22204 := join (a:=0) (n:=64) (m:=52) (z:=4337) (w:=17867) p40949x0_2 p40949x2_4
private theorem r40949 : Mixed 40949 40950 := rect_one (certify (K:=205) (blocks:=116) (s:=(-473)) (t:=22204) (by decide +kernel) s40949x0_2 p40949x0_4 (by decide +kernel))
private theorem g40949 : Mixed 40950 40961 := from_sparse (skip_interval (n:=11) (w:=0x143602038100a02018203e02) (by decide +kernel))
private theorem s40961x0_1 : Sum (candidate 40961) 1 192 (-1223) := checked (by decide +kernel)
private theorem s40961x1_2 : Sum (candidate 40961) 193 13 718 := checked (by decide +kernel)
private theorem s40961x0_2 : Sum (candidate 40961) 1 205 (-505) := join (a:=1) (n:=192) (m:=13) (z:=(-1223)) (w:=718) s40961x0_1 s40961x1_2
private theorem p40961x0_1 : Sum (page 40961) 0 32 22450 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40961x1_2 : Sum (page 40961) 32 32 (-18159) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40961x0_2 : Sum (page 40961) 0 64 4291 := join (a:=0) (n:=32) (m:=32) (z:=22450) (w:=(-18159)) p40961x0_1 p40961x1_2
private theorem p40961x2_3 : Sum (page 40961) 64 32 (-23066) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40961x3_4 : Sum (page 40961) 96 20 41011 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40961x2_4 : Sum (page 40961) 64 52 17945 := join (a:=64) (n:=32) (m:=20) (z:=(-23066)) (w:=41011) p40961x2_3 p40961x3_4
private theorem p40961x0_4 : Sum (page 40961) 0 116 22236 := join (a:=0) (n:=64) (m:=52) (z:=4291) (w:=17945) p40961x0_2 p40961x2_4
private theorem r40961 : Mixed 40961 40962 := rect_one (certify (K:=205) (blocks:=116) (s:=(-505)) (t:=22236) (by decide +kernel) s40961x0_2 p40961x0_4 (by decide +kernel))
private theorem g40961 : Mixed 40962 40973 := from_sparse (skip_interval (n:=11) (w:=0x1006021a8208e02018101a02) (by decide +kernel))
private theorem s40973x0_1 : Sum (candidate 40973) 1 192 (-1255) := checked (by decide +kernel)
private theorem s40973x1_2 : Sum (candidate 40973) 193 13 724 := checked (by decide +kernel)
private theorem s40973x0_2 : Sum (candidate 40973) 1 205 (-531) := join (a:=1) (n:=192) (m:=13) (z:=(-1255)) (w:=724) s40973x0_1 s40973x1_2
private theorem p40973x0_1 : Sum (page 40973) 0 32 22505 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40973x1_2 : Sum (page 40973) 32 32 (-18120) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40973x0_2 : Sum (page 40973) 0 64 4385 := join (a:=0) (n:=32) (m:=32) (z:=22505) (w:=(-18120)) p40973x0_1 p40973x1_2
private theorem p40973x2_3 : Sum (page 40973) 64 32 (-23120) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40973x3_4 : Sum (page 40973) 96 20 40997 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40973x2_4 : Sum (page 40973) 64 52 17877 := join (a:=64) (n:=32) (m:=20) (z:=(-23120)) (w:=40997) p40973x2_3 p40973x3_4
private theorem p40973x0_4 : Sum (page 40973) 0 116 22262 := join (a:=0) (n:=64) (m:=52) (z:=4385) (w:=17877) p40973x0_2 p40973x2_4
private theorem r40973 : Mixed 40973 40974 := rect_one (certify (K:=205) (blocks:=116) (s:=(-531)) (t:=22262) (by decide +kernel) s40973x0_2 p40973x0_4 (by decide +kernel))
private theorem g40973 : Mixed 40974 40993 := from_sparse (skip_interval (n:=19) (w:=0x816602018102202028200602358105602048403202) (by decide +kernel))
private theorem s40993x0_1 : Sum (candidate 40993) 1 192 (-1214) := checked (by decide +kernel)
private theorem s40993x1_2 : Sum (candidate 40993) 193 13 756 := checked (by decide +kernel)
private theorem s40993x0_2 : Sum (candidate 40993) 1 205 (-458) := join (a:=1) (n:=192) (m:=13) (z:=(-1214)) (w:=756) s40993x0_1 s40993x1_2
private theorem p40993x0_1 : Sum (page 40993) 0 32 22436 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40993x1_2 : Sum (page 40993) 32 32 (-18023) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40993x0_2 : Sum (page 40993) 0 64 4413 := join (a:=0) (n:=32) (m:=32) (z:=22436) (w:=(-18023)) p40993x0_1 p40993x1_2
private theorem p40993x2_3 : Sum (page 40993) 64 32 (-23108) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40993x3_4 : Sum (page 40993) 96 20 40884 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p40993x2_4 : Sum (page 40993) 64 52 17776 := join (a:=64) (n:=32) (m:=20) (z:=(-23108)) (w:=40884) p40993x2_3 p40993x3_4
private theorem p40993x0_4 : Sum (page 40993) 0 116 22189 := join (a:=0) (n:=64) (m:=52) (z:=4413) (w:=17776) p40993x0_2 p40993x2_4
private theorem r40993 : Mixed 40993 40994 := rect_one (certify (K:=205) (blocks:=116) (s:=(-458)) (t:=22189) (by decide +kernel) s40993x0_2 p40993x0_4 (by decide +kernel))
private theorem g40993 : Mixed 40994 41011 := from_sparse (skip_interval (n:=17) (w:=0x20b8400602028110602018200e02058101202) (by decide +kernel))
private theorem s41011x0_1 : Sum (candidate 41011) 1 192 (-1202) := checked (by decide +kernel)
private theorem s41011x1_2 : Sum (candidate 41011) 193 13 778 := checked (by decide +kernel)
private theorem s41011x0_2 : Sum (candidate 41011) 1 205 (-424) := join (a:=1) (n:=192) (m:=13) (z:=(-1202)) (w:=778) s41011x0_1 s41011x1_2
private theorem p41011x0_1 : Sum (page 41011) 0 32 22441 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41011x1_2 : Sum (page 41011) 32 32 (-18064) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41011x0_2 : Sum (page 41011) 0 64 4377 := join (a:=0) (n:=32) (m:=32) (z:=22441) (w:=(-18064)) p41011x0_1 p41011x1_2
private theorem p41011x2_3 : Sum (page 41011) 64 32 (-23095) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41011x3_4 : Sum (page 41011) 96 20 40873 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41011x2_4 : Sum (page 41011) 64 52 17778 := join (a:=64) (n:=32) (m:=20) (z:=(-23095)) (w:=40873) p41011x2_3 p41011x3_4
private theorem p41011x0_4 : Sum (page 41011) 0 116 22155 := join (a:=0) (n:=64) (m:=52) (z:=4377) (w:=17778) p41011x0_2 p41011x2_4
private theorem r41011 : Mixed 41011 41012 := rect_one (certify (K:=205) (blocks:=116) (s:=(-424)) (t:=22155) (by decide +kernel) s41011x0_2 p41011x0_4 (by decide +kernel))
private theorem g41011 : Mixed 41012 41017 := from_sparse (skip_interval (n:=5) (w:=0x8028083604) (by decide +kernel))
private theorem s41017x0_1 : Sum (candidate 41017) 1 192 (-1157) := checked (by decide +kernel)
private theorem s41017x1_2 : Sum (candidate 41017) 193 13 769 := checked (by decide +kernel)
private theorem s41017x0_2 : Sum (candidate 41017) 1 205 (-388) := join (a:=1) (n:=192) (m:=13) (z:=(-1157)) (w:=769) s41017x0_1 s41017x1_2
private theorem p41017x0_1 : Sum (page 41017) 0 32 22440 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41017x1_2 : Sum (page 41017) 32 32 (-18104) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41017x0_2 : Sum (page 41017) 0 64 4336 := join (a:=0) (n:=32) (m:=32) (z:=22440) (w:=(-18104)) p41017x0_1 p41017x1_2
private theorem p41017x2_3 : Sum (page 41017) 64 32 (-23106) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41017x3_4 : Sum (page 41017) 96 20 40889 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41017x2_4 : Sum (page 41017) 64 52 17783 := join (a:=64) (n:=32) (m:=20) (z:=(-23106)) (w:=40889) p41017x2_3 p41017x3_4
private theorem p41017x0_4 : Sum (page 41017) 0 116 22119 := join (a:=0) (n:=64) (m:=52) (z:=4336) (w:=17783) p41017x0_2 p41017x2_4
private theorem r41017 : Mixed 41017 41018 := rect_one (certify (K:=205) (blocks:=116) (s:=(-388)) (t:=22119) (by decide +kernel) s41017x0_2 p41017x0_4 (by decide +kernel))
private theorem g41017 : Mixed 41018 41023 := from_sparse (skip_interval (n:=5) (w:=0x2088100602) (by decide +kernel))
private theorem s41023x0_1 : Sum (candidate 41023) 1 192 (-1105) := checked (by decide +kernel)
private theorem s41023x1_2 : Sum (candidate 41023) 193 13 786 := checked (by decide +kernel)
private theorem s41023x0_2 : Sum (candidate 41023) 1 205 (-319) := join (a:=1) (n:=192) (m:=13) (z:=(-1105)) (w:=786) s41023x0_1 s41023x1_2
private theorem p41023x0_1 : Sum (page 41023) 0 32 22434 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41023x1_2 : Sum (page 41023) 32 32 (-18170) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41023x0_2 : Sum (page 41023) 0 64 4264 := join (a:=0) (n:=32) (m:=32) (z:=22434) (w:=(-18170)) p41023x0_1 p41023x1_2
private theorem p41023x2_3 : Sum (page 41023) 64 32 (-23098) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41023x3_4 : Sum (page 41023) 96 20 40884 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41023x2_4 : Sum (page 41023) 64 52 17786 := join (a:=64) (n:=32) (m:=20) (z:=(-23098)) (w:=40884) p41023x2_3 p41023x3_4
private theorem p41023x0_4 : Sum (page 41023) 0 116 22050 := join (a:=0) (n:=64) (m:=52) (z:=4264) (w:=17786) p41023x0_2 p41023x2_4
private theorem r41023 : Mixed 41023 41024 := rect_one (certify (K:=205) (blocks:=116) (s:=(-319)) (t:=22050) (by decide +kernel) s41023x0_2 p41023x0_4 (by decide +kernel))
private theorem g41023 : Mixed 41024 41039 := from_sparse (skip_interval (n:=15) (w:=0x80604028084a0804808b204038080640) (by decide +kernel))
private theorem s41039x0_1 : Sum (candidate 41039) 1 192 (-1098) := checked (by decide +kernel)
private theorem s41039x1_2 : Sum (candidate 41039) 193 13 775 := checked (by decide +kernel)
private theorem s41039x0_2 : Sum (candidate 41039) 1 205 (-323) := join (a:=1) (n:=192) (m:=13) (z:=(-1098)) (w:=775) s41039x0_1 s41039x1_2
private theorem p41039x0_1 : Sum (page 41039) 0 32 22439 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41039x1_2 : Sum (page 41039) 32 32 (-18090) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41039x0_2 : Sum (page 41039) 0 64 4349 := join (a:=0) (n:=32) (m:=32) (z:=22439) (w:=(-18090)) p41039x0_1 p41039x1_2
private theorem p41039x2_3 : Sum (page 41039) 64 32 (-23128) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41039x3_4 : Sum (page 41039) 96 20 40833 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41039x2_4 : Sum (page 41039) 64 52 17705 := join (a:=64) (n:=32) (m:=20) (z:=(-23128)) (w:=40833) p41039x2_3 p41039x3_4
private theorem p41039x0_4 : Sum (page 41039) 0 116 22054 := join (a:=0) (n:=64) (m:=52) (z:=4349) (w:=17705) p41039x0_2 p41039x2_4
private theorem r41039 : Mixed 41039 41040 := rect_one (certify (K:=205) (blocks:=116) (s:=(-323)) (t:=22054) (by decide +kernel) s41039x0_2 p41039x0_4 (by decide +kernel))
private theorem g41039 : Mixed 41040 41047 := from_sparse (skip_interval (n:=7) (w:=0x80a04018080e10) (by decide +kernel))
private theorem s41047x0_1 : Sum (candidate 41047) 1 192 (-1081) := checked (by decide +kernel)
private theorem s41047x1_2 : Sum (candidate 41047) 193 13 757 := checked (by decide +kernel)
private theorem s41047x0_2 : Sum (candidate 41047) 1 205 (-324) := join (a:=1) (n:=192) (m:=13) (z:=(-1081)) (w:=757) s41047x0_1 s41047x1_2
private theorem p41047x0_1 : Sum (page 41047) 0 32 22444 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41047x1_2 : Sum (page 41047) 32 32 (-18083) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41047x0_2 : Sum (page 41047) 0 64 4361 := join (a:=0) (n:=32) (m:=32) (z:=22444) (w:=(-18083)) p41047x0_1 p41047x1_2
private theorem p41047x2_3 : Sum (page 41047) 64 32 (-23140) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41047x3_4 : Sum (page 41047) 96 20 40834 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41047x2_4 : Sum (page 41047) 64 52 17694 := join (a:=64) (n:=32) (m:=20) (z:=(-23140)) (w:=40834) p41047x2_3 p41047x3_4
private theorem p41047x0_4 : Sum (page 41047) 0 116 22055 := join (a:=0) (n:=64) (m:=52) (z:=4361) (w:=17694) p41047x0_2 p41047x2_4
private theorem r41047 : Mixed 41047 41048 := rect_one (certify (K:=205) (blocks:=116) (s:=(-324)) (t:=22055) (by decide +kernel) s41047x0_2 p41047x0_4 (by decide +kernel))
private theorem g41047 : Mixed 41048 41051 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s41051x0_1 : Sum (candidate 41051) 1 192 (-1124) := checked (by decide +kernel)
private theorem s41051x1_2 : Sum (candidate 41051) 193 13 748 := checked (by decide +kernel)
private theorem s41051x0_2 : Sum (candidate 41051) 1 205 (-376) := join (a:=1) (n:=192) (m:=13) (z:=(-1124)) (w:=748) s41051x0_1 s41051x1_2
private theorem p41051x0_1 : Sum (page 41051) 0 32 22459 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41051x1_2 : Sum (page 41051) 32 32 (-18074) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41051x0_2 : Sum (page 41051) 0 64 4385 := join (a:=0) (n:=32) (m:=32) (z:=22459) (w:=(-18074)) p41051x0_1 p41051x1_2
private theorem p41051x2_3 : Sum (page 41051) 64 32 (-23092) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41051x3_4 : Sum (page 41051) 96 20 40814 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41051x2_4 : Sum (page 41051) 64 52 17722 := join (a:=64) (n:=32) (m:=20) (z:=(-23092)) (w:=40814) p41051x2_3 p41051x3_4
private theorem p41051x0_4 : Sum (page 41051) 0 116 22107 := join (a:=0) (n:=64) (m:=52) (z:=4385) (w:=17722) p41051x0_2 p41051x2_4
private theorem r41051 : Mixed 41051 41052 := rect_one (certify (K:=205) (blocks:=116) (s:=(-376)) (t:=22107) (by decide +kernel) s41051x0_2 p41051x0_4 (by decide +kernel))
private theorem g41051 : Mixed 41052 41057 := from_sparse (skip_interval (n:=5) (w:=0x20018087a04) (by decide +kernel))
private theorem s41057x0_1 : Sum (candidate 41057) 1 192 (-1093) := checked (by decide +kernel)
private theorem s41057x1_2 : Sum (candidate 41057) 193 13 730 := checked (by decide +kernel)
private theorem s41057x0_2 : Sum (candidate 41057) 1 205 (-363) := join (a:=1) (n:=192) (m:=13) (z:=(-1093)) (w:=730) s41057x0_1 s41057x1_2
private theorem p41057x0_1 : Sum (page 41057) 0 32 22449 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41057x1_2 : Sum (page 41057) 32 32 (-18071) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41057x0_2 : Sum (page 41057) 0 64 4378 := join (a:=0) (n:=32) (m:=32) (z:=22449) (w:=(-18071)) p41057x0_1 p41057x1_2
private theorem p41057x2_3 : Sum (page 41057) 64 32 (-23086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41057x3_4 : Sum (page 41057) 96 20 40802 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41057x2_4 : Sum (page 41057) 64 52 17716 := join (a:=64) (n:=32) (m:=20) (z:=(-23086)) (w:=40802) p41057x2_3 p41057x3_4
private theorem p41057x0_4 : Sum (page 41057) 0 116 22094 := join (a:=0) (n:=64) (m:=52) (z:=4378) (w:=17716) p41057x0_2 p41057x2_4
private theorem r41057 : Mixed 41057 41058 := rect_one (certify (K:=205) (blocks:=116) (s:=(-363)) (t:=22094) (by decide +kernel) s41057x0_2 p41057x0_4 (by decide +kernel))
private theorem g41057 : Mixed 41058 41077 := from_sparse (skip_interval (n:=19) (w:=0x103202018408602038115202028201602018102602) (by decide +kernel))
private theorem s41077x0_1 : Sum (candidate 41077) 1 192 (-1087) := checked (by decide +kernel)
private theorem s41077x1_2 : Sum (candidate 41077) 193 12 637 := checked (by decide +kernel)
private theorem s41077x0_2 : Sum (candidate 41077) 1 204 (-450) := join (a:=1) (n:=192) (m:=12) (z:=(-1087)) (w:=637) s41077x0_1 s41077x1_2
private theorem p41077x0_1 : Sum (page 41077) 0 32 22452 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41077x1_2 : Sum (page 41077) 32 32 (-18099) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41077x0_2 : Sum (page 41077) 0 64 4353 := join (a:=0) (n:=32) (m:=32) (z:=22452) (w:=(-18099)) p41077x0_1 p41077x1_2
private theorem p41077x2_3 : Sum (page 41077) 64 32 (-23048) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41077x3_4 : Sum (page 41077) 96 20 40770 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41077x2_4 : Sum (page 41077) 64 52 17722 := join (a:=64) (n:=32) (m:=20) (z:=(-23048)) (w:=40770) p41077x2_3 p41077x3_4
private theorem p41077x0_4 : Sum (page 41077) 0 116 22075 := join (a:=0) (n:=64) (m:=52) (z:=4353) (w:=17722) p41077x0_2 p41077x2_4
private theorem r41077 : Mixed 41077 41078 := rect_one (certify (K:=204) (blocks:=116) (s:=(-450)) (t:=22075) (by decide +kernel) s41077x0_2 p41077x0_4 (by decide +kernel))
private theorem g41077 : Mixed 41078 41081 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s41081x0_1 : Sum (candidate 41081) 1 192 (-1076) := checked (by decide +kernel)
private theorem s41081x1_2 : Sum (candidate 41081) 193 12 633 := checked (by decide +kernel)
private theorem s41081x0_2 : Sum (candidate 41081) 1 204 (-443) := join (a:=1) (n:=192) (m:=12) (z:=(-1076)) (w:=633) s41081x0_1 s41081x1_2
private theorem p41081x0_1 : Sum (page 41081) 0 32 22454 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41081x1_2 : Sum (page 41081) 32 32 (-18070) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41081x0_2 : Sum (page 41081) 0 64 4384 := join (a:=0) (n:=32) (m:=32) (z:=22454) (w:=(-18070)) p41081x0_1 p41081x1_2
private theorem p41081x2_3 : Sum (page 41081) 64 32 (-23046) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41081x3_4 : Sum (page 41081) 96 20 40730 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41081x2_4 : Sum (page 41081) 64 52 17684 := join (a:=64) (n:=32) (m:=20) (z:=(-23046)) (w:=40730) p41081x2_3 p41081x3_4
private theorem p41081x0_4 : Sum (page 41081) 0 116 22068 := join (a:=0) (n:=64) (m:=52) (z:=4384) (w:=17684) p41081x0_2 p41081x2_4
private theorem r41081 : Mixed 41081 41082 := rect_one (certify (K:=204) (blocks:=116) (s:=(-443)) (t:=22068) (by decide +kernel) s41081x0_2 p41081x0_4 (by decide +kernel))
private theorem g41081 : Mixed 41082 41113 := from_sparse (skip_interval (n:=31) (w:=0x2062020181016020284012020b8109202018200a0206810060208a016a02048100e02) (by decide +kernel))
private theorem s41113x0_1 : Sum (candidate 41113) 1 192 (-1226) := checked (by decide +kernel)
private theorem s41113x1_2 : Sum (candidate 41113) 193 12 682 := checked (by decide +kernel)
private theorem s41113x0_2 : Sum (candidate 41113) 1 204 (-544) := join (a:=1) (n:=192) (m:=12) (z:=(-1226)) (w:=682) s41113x0_1 s41113x1_2
private theorem p41113x0_1 : Sum (page 41113) 0 32 22394 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41113x1_2 : Sum (page 41113) 32 32 (-18017) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41113x0_2 : Sum (page 41113) 0 64 4377 := join (a:=0) (n:=32) (m:=32) (z:=22394) (w:=(-18017)) p41113x0_1 p41113x1_2
private theorem p41113x2_3 : Sum (page 41113) 64 32 (-23003) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41113x3_4 : Sum (page 41113) 96 20 40795 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41113x2_4 : Sum (page 41113) 64 52 17792 := join (a:=64) (n:=32) (m:=20) (z:=(-23003)) (w:=40795) p41113x2_3 p41113x3_4
private theorem p41113x0_4 : Sum (page 41113) 0 116 22169 := join (a:=0) (n:=64) (m:=52) (z:=4377) (w:=17792) p41113x0_2 p41113x2_4
private theorem r41113 : Mixed 41113 41114 := rect_one (certify (K:=204) (blocks:=116) (s:=(-544)) (t:=22169) (by decide +kernel) s41113x0_2 p41113x0_4 (by decide +kernel))
private theorem g41113 : Mixed 41114 41117 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s41117x0_1 : Sum (candidate 41117) 1 192 (-1189) := checked (by decide +kernel)
private theorem s41117x1_2 : Sum (candidate 41117) 193 12 697 := checked (by decide +kernel)
private theorem s41117x0_2 : Sum (candidate 41117) 1 204 (-492) := join (a:=1) (n:=192) (m:=12) (z:=(-1189)) (w:=697) s41117x0_1 s41117x1_2
private theorem p41117x0_1 : Sum (page 41117) 0 32 22387 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41117x1_2 : Sum (page 41117) 32 32 (-18051) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41117x0_2 : Sum (page 41117) 0 64 4336 := join (a:=0) (n:=32) (m:=32) (z:=22387) (w:=(-18051)) p41117x0_1 p41117x1_2
private theorem p41117x2_3 : Sum (page 41117) 64 32 (-22999) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41117x3_4 : Sum (page 41117) 96 20 40780 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41117x2_4 : Sum (page 41117) 64 52 17781 := join (a:=64) (n:=32) (m:=20) (z:=(-22999)) (w:=40780) p41117x2_3 p41117x3_4
private theorem p41117x0_4 : Sum (page 41117) 0 116 22117 := join (a:=0) (n:=64) (m:=52) (z:=4336) (w:=17781) p41117x0_2 p41117x2_4
private theorem r41117 : Mixed 41117 41118 := rect_one (certify (K:=204) (blocks:=116) (s:=(-492)) (t:=22117) (by decide +kernel) s41117x0_2 p41117x0_4 (by decide +kernel))
private theorem g41117 : Mixed 41118 41131 := from_sparse (skip_interval (n:=13) (w:=0x20582006023e81022020d8801a02) (by decide +kernel))
private theorem s41131x0_1 : Sum (candidate 41131) 1 192 (-1196) := checked (by decide +kernel)
private theorem s41131x1_2 : Sum (candidate 41131) 193 12 722 := checked (by decide +kernel)
private theorem s41131x0_2 : Sum (candidate 41131) 1 204 (-474) := join (a:=1) (n:=192) (m:=12) (z:=(-1196)) (w:=722) s41131x0_1 s41131x1_2
private theorem p41131x0_1 : Sum (page 41131) 0 32 22406 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41131x1_2 : Sum (page 41131) 32 32 (-18115) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41131x0_2 : Sum (page 41131) 0 64 4291 := join (a:=0) (n:=32) (m:=32) (z:=22406) (w:=(-18115)) p41131x0_1 p41131x1_2
private theorem p41131x2_3 : Sum (page 41131) 64 32 (-23010) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41131x3_4 : Sum (page 41131) 96 20 40818 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41131x2_4 : Sum (page 41131) 64 52 17808 := join (a:=64) (n:=32) (m:=20) (z:=(-23010)) (w:=40818) p41131x2_3 p41131x3_4
private theorem p41131x0_4 : Sum (page 41131) 0 116 22099 := join (a:=0) (n:=64) (m:=52) (z:=4291) (w:=17808) p41131x0_2 p41131x2_4
private theorem r41131 : Mixed 41131 41132 := rect_one (certify (K:=204) (blocks:=116) (s:=(-474)) (t:=22099) (by decide +kernel) s41131x0_2 p41131x0_4 (by decide +kernel))
private theorem g41131 : Mixed 41132 41141 := from_sparse (skip_interval (n:=9) (w:=0x4048083e10028080604) (by decide +kernel))
private theorem s41141x0_1 : Sum (candidate 41141) 1 192 (-1222) := checked (by decide +kernel)
private theorem s41141x1_2 : Sum (candidate 41141) 193 12 725 := checked (by decide +kernel)
private theorem s41141x0_2 : Sum (candidate 41141) 1 204 (-497) := join (a:=1) (n:=192) (m:=12) (z:=(-1222)) (w:=725) s41141x0_1 s41141x1_2
private theorem p41141x0_1 : Sum (page 41141) 0 32 22416 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41141x1_2 : Sum (page 41141) 32 32 (-18108) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41141x0_2 : Sum (page 41141) 0 64 4308 := join (a:=0) (n:=32) (m:=32) (z:=22416) (w:=(-18108)) p41141x0_1 p41141x1_2
private theorem p41141x2_3 : Sum (page 41141) 64 32 (-22997) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41141x3_4 : Sum (page 41141) 96 20 40811 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41141x2_4 : Sum (page 41141) 64 52 17814 := join (a:=64) (n:=32) (m:=20) (z:=(-22997)) (w:=40811) p41141x2_3 p41141x3_4
private theorem p41141x0_4 : Sum (page 41141) 0 116 22122 := join (a:=0) (n:=64) (m:=52) (z:=4308) (w:=17814) p41141x0_2 p41141x2_4
private theorem r41141 : Mixed 41141 41142 := rect_one (certify (K:=204) (blocks:=116) (s:=(-497)) (t:=22122) (by decide +kernel) s41141x0_2 p41141x0_4 (by decide +kernel))
private theorem g41141 : Mixed 41142 41143 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s41143x0_1 : Sum (candidate 41143) 1 192 (-1221) := checked (by decide +kernel)
private theorem s41143x1_2 : Sum (candidate 41143) 193 12 724 := checked (by decide +kernel)
private theorem s41143x0_2 : Sum (candidate 41143) 1 204 (-497) := join (a:=1) (n:=192) (m:=12) (z:=(-1221)) (w:=724) s41143x0_1 s41143x1_2
private theorem p41143x0_1 : Sum (page 41143) 0 32 22392 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41143x1_2 : Sum (page 41143) 32 32 (-18110) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41143x0_2 : Sum (page 41143) 0 64 4282 := join (a:=0) (n:=32) (m:=32) (z:=22392) (w:=(-18110)) p41143x0_1 p41143x1_2
private theorem p41143x2_3 : Sum (page 41143) 64 32 (-22970) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41143x3_4 : Sum (page 41143) 96 20 40810 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41143x2_4 : Sum (page 41143) 64 52 17840 := join (a:=64) (n:=32) (m:=20) (z:=(-22970)) (w:=40810) p41143x2_3 p41143x3_4
private theorem p41143x0_4 : Sum (page 41143) 0 116 22122 := join (a:=0) (n:=64) (m:=52) (z:=4282) (w:=17840) p41143x0_2 p41143x2_4
private theorem r41143 : Mixed 41143 41144 := rect_one (certify (K:=204) (blocks:=116) (s:=(-497)) (t:=22122) (by decide +kernel) s41143x0_2 p41143x0_4 (by decide +kernel))
private theorem g41143 : Mixed 41144 41149 := from_sparse (skip_interval (n:=5) (w:=0x40b8080608) (by decide +kernel))
private theorem s41149x0_1 : Sum (candidate 41149) 1 192 (-1181) := checked (by decide +kernel)
private theorem s41149x1_2 : Sum (candidate 41149) 193 12 709 := checked (by decide +kernel)
private theorem s41149x0_2 : Sum (candidate 41149) 1 204 (-472) := join (a:=1) (n:=192) (m:=12) (z:=(-1181)) (w:=709) s41149x0_1 s41149x1_2
private theorem p41149x0_1 : Sum (page 41149) 0 32 22322 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41149x1_2 : Sum (page 41149) 32 32 (-18070) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41149x0_2 : Sum (page 41149) 0 64 4252 := join (a:=0) (n:=32) (m:=32) (z:=22322) (w:=(-18070)) p41149x0_1 p41149x1_2
private theorem p41149x2_3 : Sum (page 41149) 64 32 (-22979) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41149x3_4 : Sum (page 41149) 96 20 40824 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41149x2_4 : Sum (page 41149) 64 52 17845 := join (a:=64) (n:=32) (m:=20) (z:=(-22979)) (w:=40824) p41149x2_3 p41149x3_4
private theorem p41149x0_4 : Sum (page 41149) 0 116 22097 := join (a:=0) (n:=64) (m:=52) (z:=4252) (w:=17845) p41149x0_2 p41149x2_4
private theorem r41149 : Mixed 41149 41150 := rect_one (certify (K:=204) (blocks:=116) (s:=(-472)) (t:=22097) (by decide +kernel) s41149x0_2 p41149x0_4 (by decide +kernel))
private theorem g41149 : Mixed 41150 41161 := from_sparse (skip_interval (n:=11) (w:=0x209e02048100a02039000602) (by decide +kernel))
private theorem s41161x0_1 : Sum (candidate 41161) 1 192 (-1181) := checked (by decide +kernel)
private theorem s41161x1_2 : Sum (candidate 41161) 193 12 706 := checked (by decide +kernel)
private theorem s41161x0_2 : Sum (candidate 41161) 1 204 (-475) := join (a:=1) (n:=192) (m:=12) (z:=(-1181)) (w:=706) s41161x0_1 s41161x1_2
private theorem p41161x0_1 : Sum (page 41161) 0 32 22346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41161x1_2 : Sum (page 41161) 32 32 (-18011) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41161x0_2 : Sum (page 41161) 0 64 4335 := join (a:=0) (n:=32) (m:=32) (z:=22346) (w:=(-18011)) p41161x0_1 p41161x1_2
private theorem p41161x2_3 : Sum (page 41161) 64 32 (-23026) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41161x3_4 : Sum (page 41161) 96 20 40791 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41161x2_4 : Sum (page 41161) 64 52 17765 := join (a:=64) (n:=32) (m:=20) (z:=(-23026)) (w:=40791) p41161x2_3 p41161x3_4
private theorem p41161x0_4 : Sum (page 41161) 0 116 22100 := join (a:=0) (n:=64) (m:=52) (z:=4335) (w:=17765) p41161x0_2 p41161x2_4
private theorem r41161 : Mixed 41161 41162 := rect_one (certify (K:=204) (blocks:=116) (s:=(-475)) (t:=22100) (by decide +kernel) s41161x0_2 p41161x0_4 (by decide +kernel))
private theorem g41161 : Mixed 41162 41177 := from_sparse (skip_interval (n:=15) (w:=0x203602058101a02018400e02028100602) (by decide +kernel))
private theorem s41177x0_1 : Sum (candidate 41177) 1 192 (-1207) := checked (by decide +kernel)
private theorem s41177x1_2 : Sum (candidate 41177) 193 12 725 := checked (by decide +kernel)
private theorem s41177x0_2 : Sum (candidate 41177) 1 204 (-482) := join (a:=1) (n:=192) (m:=12) (z:=(-1207)) (w:=725) s41177x0_1 s41177x1_2
private theorem p41177x0_1 : Sum (page 41177) 0 32 22374 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41177x1_2 : Sum (page 41177) 32 32 (-17920) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41177x0_2 : Sum (page 41177) 0 64 4454 := join (a:=0) (n:=32) (m:=32) (z:=22374) (w:=(-17920)) p41177x0_1 p41177x1_2
private theorem p41177x2_3 : Sum (page 41177) 64 32 (-23047) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41177x3_4 : Sum (page 41177) 96 20 40700 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41177x2_4 : Sum (page 41177) 64 52 17653 := join (a:=64) (n:=32) (m:=20) (z:=(-23047)) (w:=40700) p41177x2_3 p41177x3_4
private theorem p41177x0_4 : Sum (page 41177) 0 116 22107 := join (a:=0) (n:=64) (m:=52) (z:=4454) (w:=17653) p41177x0_2 p41177x2_4
private theorem r41177 : Mixed 41177 41178 := rect_one (certify (K:=204) (blocks:=116) (s:=(-482)) (t:=22107) (by decide +kernel) s41177x0_2 p41177x0_4 (by decide +kernel))
private theorem g41177 : Mixed 41178 41179 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s41179x0_1 : Sum (candidate 41179) 1 192 (-1150) := checked (by decide +kernel)
private theorem s41179x1_2 : Sum (candidate 41179) 193 12 716 := checked (by decide +kernel)
private theorem s41179x0_2 : Sum (candidate 41179) 1 204 (-434) := join (a:=1) (n:=192) (m:=12) (z:=(-1150)) (w:=716) s41179x0_1 s41179x1_2
private theorem p41179x0_1 : Sum (page 41179) 0 32 22359 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41179x1_2 : Sum (page 41179) 32 32 (-17969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41179x0_2 : Sum (page 41179) 0 64 4390 := join (a:=0) (n:=32) (m:=32) (z:=22359) (w:=(-17969)) p41179x0_1 p41179x1_2
private theorem p41179x2_3 : Sum (page 41179) 64 32 (-23046) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41179x3_4 : Sum (page 41179) 96 20 40715 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41179x2_4 : Sum (page 41179) 64 52 17669 := join (a:=64) (n:=32) (m:=20) (z:=(-23046)) (w:=40715) p41179x2_3 p41179x3_4
private theorem p41179x0_4 : Sum (page 41179) 0 116 22059 := join (a:=0) (n:=64) (m:=52) (z:=4390) (w:=17669) p41179x0_2 p41179x2_4
private theorem r41179 : Mixed 41179 41180 := rect_one (certify (K:=204) (blocks:=116) (s:=(-434)) (t:=22059) (by decide +kernel) s41179x0_2 p41179x0_4 (by decide +kernel))
private theorem g41179 : Mixed 41180 41183 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s41183x0_1 : Sum (candidate 41183) 1 192 (-1185) := checked (by decide +kernel)
private theorem s41183x1_2 : Sum (candidate 41183) 193 12 724 := checked (by decide +kernel)
private theorem s41183x0_2 : Sum (candidate 41183) 1 204 (-461) := join (a:=1) (n:=192) (m:=12) (z:=(-1185)) (w:=724) s41183x0_1 s41183x1_2
private theorem p41183x0_1 : Sum (page 41183) 0 32 22382 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41183x1_2 : Sum (page 41183) 32 32 (-17974) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41183x0_2 : Sum (page 41183) 0 64 4408 := join (a:=0) (n:=32) (m:=32) (z:=22382) (w:=(-17974)) p41183x0_1 p41183x1_2
private theorem p41183x2_3 : Sum (page 41183) 64 32 (-23041) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41183x3_4 : Sum (page 41183) 96 20 40719 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41183x2_4 : Sum (page 41183) 64 52 17678 := join (a:=64) (n:=32) (m:=20) (z:=(-23041)) (w:=40719) p41183x2_3 p41183x3_4
private theorem p41183x0_4 : Sum (page 41183) 0 116 22086 := join (a:=0) (n:=64) (m:=52) (z:=4408) (w:=17678) p41183x0_2 p41183x2_4
private theorem r41183 : Mixed 41183 41184 := rect_one (certify (K:=204) (blocks:=116) (s:=(-461)) (t:=22086) (by decide +kernel) s41183x0_2 p41183x0_4 (by decide +kernel))
private theorem g41183 : Mixed 41184 41189 := from_sparse (skip_interval (n:=5) (w:=0x4018080a20) (by decide +kernel))
private theorem s41189x0_1 : Sum (candidate 41189) 1 192 (-1151) := checked (by decide +kernel)
private theorem s41189x1_2 : Sum (candidate 41189) 193 12 727 := checked (by decide +kernel)
private theorem s41189x0_2 : Sum (candidate 41189) 1 204 (-424) := join (a:=1) (n:=192) (m:=12) (z:=(-1151)) (w:=727) s41189x0_1 s41189x1_2
private theorem p41189x0_1 : Sum (page 41189) 0 32 22336 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41189x1_2 : Sum (page 41189) 32 32 (-17977) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41189x0_2 : Sum (page 41189) 0 64 4359 := join (a:=0) (n:=32) (m:=32) (z:=22336) (w:=(-17977)) p41189x0_1 p41189x1_2
private theorem p41189x2_3 : Sum (page 41189) 64 32 (-23011) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41189x3_4 : Sum (page 41189) 96 20 40701 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41189x2_4 : Sum (page 41189) 64 52 17690 := join (a:=64) (n:=32) (m:=20) (z:=(-23011)) (w:=40701) p41189x2_3 p41189x3_4
private theorem p41189x0_4 : Sum (page 41189) 0 116 22049 := join (a:=0) (n:=64) (m:=52) (z:=4359) (w:=17690) p41189x0_2 p41189x2_4
private theorem r41189 : Mixed 41189 41190 := rect_one (certify (K:=204) (blocks:=116) (s:=(-424)) (t:=22049) (by decide +kernel) s41189x0_2 p41189x0_4 (by decide +kernel))
private theorem g41189 : Mixed 41190 41201 := from_sparse (skip_interval (n:=11) (w:=0x400602068100a02048202202) (by decide +kernel))
private theorem s41201x0_1 : Sum (candidate 41201) 1 192 (-1108) := checked (by decide +kernel)
private theorem s41201x1_2 : Sum (candidate 41201) 193 12 740 := checked (by decide +kernel)
private theorem s41201x0_2 : Sum (candidate 41201) 1 204 (-368) := join (a:=1) (n:=192) (m:=12) (z:=(-1108)) (w:=740) s41201x0_1 s41201x1_2
private theorem p41201x0_1 : Sum (page 41201) 0 32 22337 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41201x1_2 : Sum (page 41201) 32 32 (-18044) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41201x0_2 : Sum (page 41201) 0 64 4293 := join (a:=0) (n:=32) (m:=32) (z:=22337) (w:=(-18044)) p41201x0_1 p41201x1_2
private theorem p41201x2_3 : Sum (page 41201) 64 32 (-22970) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41201x3_4 : Sum (page 41201) 96 20 40670 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41201x2_4 : Sum (page 41201) 64 52 17700 := join (a:=64) (n:=32) (m:=20) (z:=(-22970)) (w:=40670) p41201x2_3 p41201x3_4
private theorem p41201x0_4 : Sum (page 41201) 0 116 21993 := join (a:=0) (n:=64) (m:=52) (z:=4293) (w:=17700) p41201x0_2 p41201x2_4
private theorem r41201 : Mixed 41201 41202 := rect_one (certify (K:=204) (blocks:=116) (s:=(-368)) (t:=21993) (by decide +kernel) s41201x0_2 p41201x0_4 (by decide +kernel))
private theorem g41201 : Mixed 41202 41203 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s41203x0_1 : Sum (candidate 41203) 1 192 (-1103) := checked (by decide +kernel)
private theorem s41203x1_2 : Sum (candidate 41203) 193 12 750 := checked (by decide +kernel)
private theorem s41203x0_2 : Sum (candidate 41203) 1 204 (-353) := join (a:=1) (n:=192) (m:=12) (z:=(-1103)) (w:=750) s41203x0_1 s41203x1_2
private theorem p41203x0_1 : Sum (page 41203) 0 32 22321 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41203x1_2 : Sum (page 41203) 32 32 (-18042) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41203x0_2 : Sum (page 41203) 0 64 4279 := join (a:=0) (n:=32) (m:=32) (z:=22321) (w:=(-18042)) p41203x0_1 p41203x1_2
private theorem p41203x2_3 : Sum (page 41203) 64 32 (-22982) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41203x3_4 : Sum (page 41203) 96 20 40681 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41203x2_4 : Sum (page 41203) 64 52 17699 := join (a:=64) (n:=32) (m:=20) (z:=(-22982)) (w:=40681) p41203x2_3 p41203x3_4
private theorem p41203x0_4 : Sum (page 41203) 0 116 21978 := join (a:=0) (n:=64) (m:=52) (z:=4279) (w:=17699) p41203x0_2 p41203x2_4
private theorem r41203 : Mixed 41203 41204 := rect_one (certify (K:=204) (blocks:=116) (s:=(-353)) (t:=21978) (by decide +kernel) s41203x0_2 p41203x0_4 (by decide +kernel))
private theorem g41203 : Mixed 41204 41213 := from_sparse (skip_interval (n:=9) (w:=0x40480862082c8080604) (by decide +kernel))
private theorem s41213x0_1 : Sum (candidate 41213) 1 192 (-1159) := checked (by decide +kernel)
private theorem s41213x1_2 : Sum (candidate 41213) 193 12 766 := checked (by decide +kernel)
private theorem s41213x0_2 : Sum (candidate 41213) 1 204 (-393) := join (a:=1) (n:=192) (m:=12) (z:=(-1159)) (w:=766) s41213x0_1 s41213x1_2
private theorem p41213x0_1 : Sum (page 41213) 0 32 22315 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41213x1_2 : Sum (page 41213) 32 32 (-17991) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41213x0_2 : Sum (page 41213) 0 64 4324 := join (a:=0) (n:=32) (m:=32) (z:=22315) (w:=(-17991)) p41213x0_1 p41213x1_2
private theorem p41213x2_3 : Sum (page 41213) 64 32 (-22985) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41213x3_4 : Sum (page 41213) 96 20 40679 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41213x2_4 : Sum (page 41213) 64 52 17694 := join (a:=64) (n:=32) (m:=20) (z:=(-22985)) (w:=40679) p41213x2_3 p41213x3_4
private theorem p41213x0_4 : Sum (page 41213) 0 116 22018 := join (a:=0) (n:=64) (m:=52) (z:=4324) (w:=17694) p41213x0_2 p41213x2_4
private theorem r41213 : Mixed 41213 41214 := rect_one (certify (K:=204) (blocks:=116) (s:=(-393)) (t:=22018) (by decide +kernel) s41213x0_2 p41213x0_4 (by decide +kernel))
private theorem g41213 : Mixed 41214 41221 := from_sparse (skip_interval (n:=7) (w:=0x105e0201a840a02) (by decide +kernel))
private theorem s41221x0_1 : Sum (candidate 41221) 1 192 (-1213) := checked (by decide +kernel)
private theorem s41221x1_2 : Sum (candidate 41221) 193 12 753 := checked (by decide +kernel)
private theorem s41221x0_2 : Sum (candidate 41221) 1 204 (-460) := join (a:=1) (n:=192) (m:=12) (z:=(-1213)) (w:=753) s41221x0_1 s41221x1_2
private theorem p41221x0_1 : Sum (page 41221) 0 32 22390 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41221x1_2 : Sum (page 41221) 32 32 (-18016) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41221x0_2 : Sum (page 41221) 0 64 4374 := join (a:=0) (n:=32) (m:=32) (z:=22390) (w:=(-18016)) p41221x0_1 p41221x1_2
private theorem p41221x2_3 : Sum (page 41221) 64 32 (-22951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41221x3_4 : Sum (page 41221) 96 20 40662 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41221x2_4 : Sum (page 41221) 64 52 17711 := join (a:=64) (n:=32) (m:=20) (z:=(-22951)) (w:=40662) p41221x2_3 p41221x3_4
private theorem p41221x0_4 : Sum (page 41221) 0 116 22085 := join (a:=0) (n:=64) (m:=52) (z:=4374) (w:=17711) p41221x0_2 p41221x2_4
private theorem r41221 : Mixed 41221 41222 := rect_one (certify (K:=204) (blocks:=116) (s:=(-460)) (t:=22085) (by decide +kernel) s41221x0_2 p41221x0_4 (by decide +kernel))
private theorem g41221 : Mixed 41222 41227 := from_sparse (skip_interval (n:=5) (w:=0x20c8200602) (by decide +kernel))
private theorem s41227x0_1 : Sum (candidate 41227) 1 192 (-1187) := checked (by decide +kernel)
private theorem s41227x1_2 : Sum (candidate 41227) 193 12 764 := checked (by decide +kernel)
private theorem s41227x0_2 : Sum (candidate 41227) 1 204 (-423) := join (a:=1) (n:=192) (m:=12) (z:=(-1187)) (w:=764) s41227x0_1 s41227x1_2
private theorem p41227x0_1 : Sum (page 41227) 0 32 22352 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41227x1_2 : Sum (page 41227) 32 32 (-18019) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41227x0_2 : Sum (page 41227) 0 64 4333 := join (a:=0) (n:=32) (m:=32) (z:=22352) (w:=(-18019)) p41227x0_1 p41227x1_2
private theorem p41227x2_3 : Sum (page 41227) 64 32 (-22955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41227x3_4 : Sum (page 41227) 96 20 40670 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41227x2_4 : Sum (page 41227) 64 52 17715 := join (a:=64) (n:=32) (m:=20) (z:=(-22955)) (w:=40670) p41227x2_3 p41227x3_4
private theorem p41227x0_4 : Sum (page 41227) 0 116 22048 := join (a:=0) (n:=64) (m:=52) (z:=4333) (w:=17715) p41227x0_2 p41227x2_4
private theorem r41227 : Mixed 41227 41228 := rect_one (certify (K:=204) (blocks:=116) (s:=(-423)) (t:=22048) (by decide +kernel) s41227x0_2 p41227x0_4 (by decide +kernel))
private theorem g41227 : Mixed 41228 41231 := from_sparse (skip_interval (n:=3) (w:=0x8a204) (by decide +kernel))
private theorem s41231x0_1 : Sum (candidate 41231) 1 192 (-1134) := checked (by decide +kernel)
private theorem s41231x1_2 : Sum (candidate 41231) 193 12 760 := checked (by decide +kernel)
private theorem s41231x0_2 : Sum (candidate 41231) 1 204 (-374) := join (a:=1) (n:=192) (m:=12) (z:=(-1134)) (w:=760) s41231x0_1 s41231x1_2
private theorem p41231x0_1 : Sum (page 41231) 0 32 22336 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41231x1_2 : Sum (page 41231) 32 32 (-18020) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41231x0_2 : Sum (page 41231) 0 64 4316 := join (a:=0) (n:=32) (m:=32) (z:=22336) (w:=(-18020)) p41231x0_1 p41231x1_2
private theorem p41231x2_3 : Sum (page 41231) 64 32 (-22951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41231x3_4 : Sum (page 41231) 96 20 40634 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41231x2_4 : Sum (page 41231) 64 52 17683 := join (a:=64) (n:=32) (m:=20) (z:=(-22951)) (w:=40634) p41231x2_3 p41231x3_4
private theorem p41231x0_4 : Sum (page 41231) 0 116 21999 := join (a:=0) (n:=64) (m:=52) (z:=4316) (w:=17683) p41231x0_2 p41231x2_4
private theorem r41231 : Mixed 41231 41232 := rect_one (certify (K:=204) (blocks:=116) (s:=(-374)) (t:=21999) (by decide +kernel) s41231x0_2 p41231x0_4 (by decide +kernel))
private theorem g41231 : Mixed 41232 41233 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s41233x0_1 : Sum (candidate 41233) 1 192 (-1170) := checked (by decide +kernel)
private theorem s41233x1_2 : Sum (candidate 41233) 193 12 766 := checked (by decide +kernel)
private theorem s41233x0_2 : Sum (candidate 41233) 1 204 (-404) := join (a:=1) (n:=192) (m:=12) (z:=(-1170)) (w:=766) s41233x0_1 s41233x1_2
private theorem p41233x0_1 : Sum (page 41233) 0 32 22333 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41233x1_2 : Sum (page 41233) 32 32 (-18016) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41233x0_2 : Sum (page 41233) 0 64 4317 := join (a:=0) (n:=32) (m:=32) (z:=22333) (w:=(-18016)) p41233x0_1 p41233x1_2
private theorem p41233x2_3 : Sum (page 41233) 64 32 (-22936) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41233x3_4 : Sum (page 41233) 96 20 40648 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41233x2_4 : Sum (page 41233) 64 52 17712 := join (a:=64) (n:=32) (m:=20) (z:=(-22936)) (w:=40648) p41233x2_3 p41233x3_4
private theorem p41233x0_4 : Sum (page 41233) 0 116 22029 := join (a:=0) (n:=64) (m:=52) (z:=4317) (w:=17712) p41233x0_2 p41233x2_4
private theorem r41233 : Mixed 41233 41234 := rect_one (certify (K:=204) (blocks:=116) (s:=(-404)) (t:=22029) (by decide +kernel) s41233x0_2 p41233x0_4 (by decide +kernel))
private theorem g41233 : Mixed 41234 41243 := from_sparse (skip_interval (n:=9) (w:=0x2018201602038100602) (by decide +kernel))
private theorem s41243x0_1 : Sum (candidate 41243) 1 192 (-1161) := checked (by decide +kernel)
private theorem s41243x1_2 : Sum (candidate 41243) 193 12 765 := checked (by decide +kernel)
private theorem s41243x0_2 : Sum (candidate 41243) 1 204 (-396) := join (a:=1) (n:=192) (m:=12) (z:=(-1161)) (w:=765) s41243x0_1 s41243x1_2
private theorem p41243x0_1 : Sum (page 41243) 0 32 22298 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41243x1_2 : Sum (page 41243) 32 32 (-17968) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41243x0_2 : Sum (page 41243) 0 64 4330 := join (a:=0) (n:=32) (m:=32) (z:=22298) (w:=(-17968)) p41243x0_1 p41243x1_2
private theorem p41243x2_3 : Sum (page 41243) 64 32 (-22923) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41243x3_4 : Sum (page 41243) 96 20 40614 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41243x2_4 : Sum (page 41243) 64 52 17691 := join (a:=64) (n:=32) (m:=20) (z:=(-22923)) (w:=40614) p41243x2_3 p41243x3_4
private theorem p41243x0_4 : Sum (page 41243) 0 116 22021 := join (a:=0) (n:=64) (m:=52) (z:=4330) (w:=17691) p41243x0_2 p41243x2_4
private theorem r41243 : Mixed 41243 41244 := rect_one (certify (K:=204) (blocks:=116) (s:=(-396)) (t:=22021) (by decide +kernel) s41243x0_2 p41243x0_4 (by decide +kernel))
private theorem g41243 : Mixed 41244 41257 := from_sparse (skip_interval (n:=13) (w:=0x8028080604038081a20048080a04) (by decide +kernel))
private theorem s41257x0_1 : Sum (candidate 41257) 1 192 (-1121) := checked (by decide +kernel)
private theorem s41257x1_2 : Sum (candidate 41257) 193 12 735 := checked (by decide +kernel)
private theorem s41257x0_2 : Sum (candidate 41257) 1 204 (-386) := join (a:=1) (n:=192) (m:=12) (z:=(-1121)) (w:=735) s41257x0_1 s41257x1_2
private theorem p41257x0_1 : Sum (page 41257) 0 32 22306 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41257x1_2 : Sum (page 41257) 32 32 (-17987) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41257x0_2 : Sum (page 41257) 0 64 4319 := join (a:=0) (n:=32) (m:=32) (z:=22306) (w:=(-17987)) p41257x0_1 p41257x1_2
private theorem p41257x2_3 : Sum (page 41257) 64 32 (-22894) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41257x3_4 : Sum (page 41257) 96 20 40586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41257x2_4 : Sum (page 41257) 64 52 17692 := join (a:=64) (n:=32) (m:=20) (z:=(-22894)) (w:=40586) p41257x2_3 p41257x3_4
private theorem p41257x0_4 : Sum (page 41257) 0 116 22011 := join (a:=0) (n:=64) (m:=52) (z:=4319) (w:=17692) p41257x0_2 p41257x2_4
private theorem r41257 : Mixed 41257 41258 := rect_one (certify (K:=204) (blocks:=116) (s:=(-386)) (t:=22011) (by decide +kernel) s41257x0_2 p41257x0_4 (by decide +kernel))
private theorem g41257 : Mixed 41258 41263 := from_sparse (skip_interval (n:=5) (w:=0x20f8100602) (by decide +kernel))
private theorem s41263x0_1 : Sum (candidate 41263) 1 192 (-1078) := checked (by decide +kernel)
private theorem s41263x1_2 : Sum (candidate 41263) 193 12 734 := checked (by decide +kernel)
private theorem s41263x0_2 : Sum (candidate 41263) 1 204 (-344) := join (a:=1) (n:=192) (m:=12) (z:=(-1078)) (w:=734) s41263x0_1 s41263x1_2
private theorem p41263x0_1 : Sum (page 41263) 0 32 22319 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41263x1_2 : Sum (page 41263) 32 32 (-17971) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41263x0_2 : Sum (page 41263) 0 64 4348 := join (a:=0) (n:=32) (m:=32) (z:=22319) (w:=(-17971)) p41263x0_1 p41263x1_2
private theorem p41263x2_3 : Sum (page 41263) 64 32 (-22930) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41263x3_4 : Sum (page 41263) 96 20 40551 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41263x2_4 : Sum (page 41263) 64 52 17621 := join (a:=64) (n:=32) (m:=20) (z:=(-22930)) (w:=40551) p41263x2_3 p41263x3_4
private theorem p41263x0_4 : Sum (page 41263) 0 116 21969 := join (a:=0) (n:=64) (m:=52) (z:=4348) (w:=17621) p41263x0_2 p41263x2_4
private theorem r41263 : Mixed 41263 41264 := rect_one (certify (K:=204) (blocks:=116) (s:=(-344)) (t:=21969) (by decide +kernel) s41263x0_2 p41263x0_4 (by decide +kernel))
private theorem g41263 : Mixed 41264 41269 := from_sparse (skip_interval (n:=5) (w:=0x40e8081210) (by decide +kernel))
private theorem s41269x0_1 : Sum (candidate 41269) 1 192 (-1078) := checked (by decide +kernel)
private theorem s41269x1_2 : Sum (candidate 41269) 193 11 641 := checked (by decide +kernel)
private theorem s41269x0_2 : Sum (candidate 41269) 1 203 (-437) := join (a:=1) (n:=192) (m:=11) (z:=(-1078)) (w:=641) s41269x0_1 s41269x1_2
private theorem p41269x0_1 : Sum (page 41269) 0 32 22329 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41269x1_2 : Sum (page 41269) 32 32 (-17989) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41269x0_2 : Sum (page 41269) 0 64 4340 := join (a:=0) (n:=32) (m:=32) (z:=22329) (w:=(-17989)) p41269x0_1 p41269x1_2
private theorem p41269x2_3 : Sum (page 41269) 64 32 (-22933) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41269x3_4 : Sum (page 41269) 96 20 40549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41269x2_4 : Sum (page 41269) 64 52 17616 := join (a:=64) (n:=32) (m:=20) (z:=(-22933)) (w:=40549) p41269x2_3 p41269x3_4
private theorem p41269x0_4 : Sum (page 41269) 0 116 21956 := join (a:=0) (n:=64) (m:=52) (z:=4340) (w:=17616) p41269x0_2 p41269x2_4
private theorem r41269 : Mixed 41269 41270 := rect_one (certify (K:=203) (blocks:=116) (s:=(-437)) (t:=21956) (by decide +kernel) s41269x0_2 p41269x0_4 (by decide +kernel))
private theorem g41269 : Mixed 41270 41281 := from_sparse (skip_interval (n:=11) (w:=0x1000e020181032024a8200602) (by decide +kernel))
private theorem s41281x0_1 : Sum (candidate 41281) 1 192 (-1122) := checked (by decide +kernel)
private theorem s41281x1_2 : Sum (candidate 41281) 193 11 626 := checked (by decide +kernel)
private theorem s41281x0_2 : Sum (candidate 41281) 1 203 (-496) := join (a:=1) (n:=192) (m:=11) (z:=(-1122)) (w:=626) s41281x0_1 s41281x1_2
private theorem p41281x0_1 : Sum (page 41281) 0 32 22281 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41281x1_2 : Sum (page 41281) 32 32 (-17944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41281x0_2 : Sum (page 41281) 0 64 4337 := join (a:=0) (n:=32) (m:=32) (z:=22281) (w:=(-17944)) p41281x0_1 p41281x1_2
private theorem p41281x2_3 : Sum (page 41281) 64 32 (-22911) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41281x3_4 : Sum (page 41281) 96 20 40589 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41281x2_4 : Sum (page 41281) 64 52 17678 := join (a:=64) (n:=32) (m:=20) (z:=(-22911)) (w:=40589) p41281x2_3 p41281x3_4
private theorem p41281x0_4 : Sum (page 41281) 0 116 22015 := join (a:=0) (n:=64) (m:=52) (z:=4337) (w:=17678) p41281x0_2 p41281x2_4
private theorem r41281 : Mixed 41281 41282 := rect_one (certify (K:=203) (blocks:=116) (s:=(-496)) (t:=22015) (by decide +kernel) s41281x0_2 p41281x0_4 (by decide +kernel))
private theorem g41281 : Mixed 41282 41299 := from_sparse (skip_interval (n:=17) (w:=0x21e8400602038113a02018202602028103602) (by decide +kernel))
private theorem s41299x0_1 : Sum (candidate 41299) 1 192 (-1139) := checked (by decide +kernel)
private theorem s41299x1_2 : Sum (candidate 41299) 193 11 635 := checked (by decide +kernel)
private theorem s41299x0_2 : Sum (candidate 41299) 1 203 (-504) := join (a:=1) (n:=192) (m:=11) (z:=(-1139)) (w:=635) s41299x0_1 s41299x1_2
private theorem p41299x0_1 : Sum (page 41299) 0 32 22270 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41299x1_2 : Sum (page 41299) 32 32 (-17920) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41299x0_2 : Sum (page 41299) 0 64 4350 := join (a:=0) (n:=32) (m:=32) (z:=22270) (w:=(-17920)) p41299x0_1 p41299x1_2
private theorem p41299x2_3 : Sum (page 41299) 64 32 (-22930) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41299x3_4 : Sum (page 41299) 96 20 40603 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41299x2_4 : Sum (page 41299) 64 52 17673 := join (a:=64) (n:=32) (m:=20) (z:=(-22930)) (w:=40603) p41299x2_3 p41299x3_4
private theorem p41299x0_4 : Sum (page 41299) 0 116 22023 := join (a:=0) (n:=64) (m:=52) (z:=4350) (w:=17673) p41299x0_2 p41299x2_4
private theorem r41299 : Mixed 41299 41300 := rect_one (certify (K:=203) (blocks:=116) (s:=(-504)) (t:=22023) (by decide +kernel) s41299x0_2 p41299x0_4 (by decide +kernel))
private theorem g41299 : Mixed 41300 41333 := from_sparse (skip_interval (n:=33) (w:=0x4018084a10058080604158080e08048089e0402808062036808ca04018080a08338081204) (by decide +kernel))
private theorem s41333x0_1 : Sum (candidate 41333) 1 192 (-1101) := checked (by decide +kernel)
private theorem s41333x1_2 : Sum (candidate 41333) 193 11 704 := checked (by decide +kernel)
private theorem s41333x0_2 : Sum (candidate 41333) 1 203 (-397) := join (a:=1) (n:=192) (m:=11) (z:=(-1101)) (w:=704) s41333x0_1 s41333x1_2
private theorem p41333x0_1 : Sum (page 41333) 0 32 22285 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41333x1_2 : Sum (page 41333) 32 32 (-17977) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41333x0_2 : Sum (page 41333) 0 64 4308 := join (a:=0) (n:=32) (m:=32) (z:=22285) (w:=(-17977)) p41333x0_1 p41333x1_2
private theorem p41333x2_3 : Sum (page 41333) 64 32 (-22976) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41333x3_4 : Sum (page 41333) 96 20 40584 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41333x2_4 : Sum (page 41333) 64 52 17608 := join (a:=64) (n:=32) (m:=20) (z:=(-22976)) (w:=40584) p41333x2_3 p41333x3_4
private theorem p41333x0_4 : Sum (page 41333) 0 116 21916 := join (a:=0) (n:=64) (m:=52) (z:=4308) (w:=17608) p41333x0_2 p41333x2_4
private theorem r41333 : Mixed 41333 41334 := rect_one (certify (K:=203) (blocks:=116) (s:=(-397)) (t:=21916) (by decide +kernel) s41333x0_2 p41333x0_4 (by decide +kernel))
private theorem g41333 : Mixed 41334 41341 := from_sparse (skip_interval (n:=7) (w:=0x1086020d8200a02) (by decide +kernel))
private theorem s41341x0_1 : Sum (candidate 41341) 1 192 (-1133) := checked (by decide +kernel)
private theorem s41341x1_2 : Sum (candidate 41341) 193 11 716 := checked (by decide +kernel)
private theorem s41341x0_2 : Sum (candidate 41341) 1 203 (-417) := join (a:=1) (n:=192) (m:=11) (z:=(-1133)) (w:=716) s41341x0_1 s41341x1_2
private theorem p41341x0_1 : Sum (page 41341) 0 32 22287 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41341x1_2 : Sum (page 41341) 32 32 (-17984) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41341x0_2 : Sum (page 41341) 0 64 4303 := join (a:=0) (n:=32) (m:=32) (z:=22287) (w:=(-17984)) p41341x0_1 p41341x1_2
private theorem p41341x2_3 : Sum (page 41341) 64 32 (-22955) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41341x3_4 : Sum (page 41341) 96 20 40588 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41341x2_4 : Sum (page 41341) 64 52 17633 := join (a:=64) (n:=32) (m:=20) (z:=(-22955)) (w:=40588) p41341x2_3 p41341x3_4
private theorem p41341x0_4 : Sum (page 41341) 0 116 21936 := join (a:=0) (n:=64) (m:=52) (z:=4303) (w:=17633) p41341x0_2 p41341x2_4
private theorem r41341 : Mixed 41341 41342 := rect_one (certify (K:=203) (blocks:=116) (s:=(-417)) (t:=21936) (by decide +kernel) s41341x0_2 p41341x0_4 (by decide +kernel))
private theorem g41341 : Mixed 41342 41351 := from_sparse (skip_interval (n:=9) (w:=0x2018115a0202a000602) (by decide +kernel))
private theorem s41351x0_1 : Sum (candidate 41351) 1 192 (-1192) := checked (by decide +kernel)
private theorem s41351x1_2 : Sum (candidate 41351) 193 11 714 := checked (by decide +kernel)
private theorem s41351x0_2 : Sum (candidate 41351) 1 203 (-478) := join (a:=1) (n:=192) (m:=11) (z:=(-1192)) (w:=714) s41351x0_1 s41351x1_2
private theorem p41351x0_1 : Sum (page 41351) 0 32 22235 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41351x1_2 : Sum (page 41351) 32 32 (-17973) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41351x0_2 : Sum (page 41351) 0 64 4262 := join (a:=0) (n:=32) (m:=32) (z:=22235) (w:=(-17973)) p41351x0_1 p41351x1_2
private theorem p41351x2_3 : Sum (page 41351) 64 32 (-22851) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41351x3_4 : Sum (page 41351) 96 20 40586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41351x2_4 : Sum (page 41351) 64 52 17735 := join (a:=64) (n:=32) (m:=20) (z:=(-22851)) (w:=40586) p41351x2_3 p41351x3_4
private theorem p41351x0_4 : Sum (page 41351) 0 116 21997 := join (a:=0) (n:=64) (m:=52) (z:=4262) (w:=17735) p41351x0_2 p41351x2_4
private theorem r41351 : Mixed 41351 41352 := rect_one (certify (K:=203) (blocks:=116) (s:=(-478)) (t:=21997) (by decide +kernel) s41351x0_2 p41351x0_4 (by decide +kernel))
private theorem g41351 : Mixed 41352 41357 := from_sparse (skip_interval (n:=5) (w:=0x4048081a08) (by decide +kernel))
private theorem s41357x0_1 : Sum (candidate 41357) 1 192 (-1178) := checked (by decide +kernel)
private theorem s41357x1_2 : Sum (candidate 41357) 193 11 701 := checked (by decide +kernel)
private theorem s41357x0_2 : Sum (candidate 41357) 1 203 (-477) := join (a:=1) (n:=192) (m:=11) (z:=(-1178)) (w:=701) s41357x0_1 s41357x1_2
private theorem p41357x0_1 : Sum (page 41357) 0 32 22221 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41357x1_2 : Sum (page 41357) 32 32 (-17933) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41357x0_2 : Sum (page 41357) 0 64 4288 := join (a:=0) (n:=32) (m:=32) (z:=22221) (w:=(-17933)) p41357x0_1 p41357x1_2
private theorem p41357x2_3 : Sum (page 41357) 64 32 (-22873) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41357x3_4 : Sum (page 41357) 96 20 40581 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41357x2_4 : Sum (page 41357) 64 52 17708 := join (a:=64) (n:=32) (m:=20) (z:=(-22873)) (w:=40581) p41357x2_3 p41357x3_4
private theorem p41357x0_4 : Sum (page 41357) 0 116 21996 := join (a:=0) (n:=64) (m:=52) (z:=4288) (w:=17708) p41357x0_2 p41357x2_4
private theorem r41357 : Mixed 41357 41358 := rect_one (certify (K:=203) (blocks:=116) (s:=(-477)) (t:=21996) (by decide +kernel) s41357x0_2 p41357x0_4 (by decide +kernel))
private theorem g41357 : Mixed 41358 41381 := from_sparse (skip_interval (n:=23) (w:=0x10060203880fa02048101602148200602028100e02018407602) (by decide +kernel))
private theorem s41381x0_1 : Sum (candidate 41381) 1 192 (-1188) := checked (by decide +kernel)
private theorem s41381x1_2 : Sum (candidate 41381) 193 11 719 := checked (by decide +kernel)
private theorem s41381x0_2 : Sum (candidate 41381) 1 203 (-469) := join (a:=1) (n:=192) (m:=11) (z:=(-1188)) (w:=719) s41381x0_1 s41381x1_2
private theorem p41381x0_1 : Sum (page 41381) 0 32 22231 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41381x1_2 : Sum (page 41381) 32 32 (-17871) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41381x0_2 : Sum (page 41381) 0 64 4360 := join (a:=0) (n:=32) (m:=32) (z:=22231) (w:=(-17871)) p41381x0_1 p41381x1_2
private theorem p41381x2_3 : Sum (page 41381) 64 32 (-22861) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41381x3_4 : Sum (page 41381) 96 20 40489 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41381x2_4 : Sum (page 41381) 64 52 17628 := join (a:=64) (n:=32) (m:=20) (z:=(-22861)) (w:=40489) p41381x2_3 p41381x3_4
private theorem p41381x0_4 : Sum (page 41381) 0 116 21988 := join (a:=0) (n:=64) (m:=52) (z:=4360) (w:=17628) p41381x0_2 p41381x2_4
private theorem r41381 : Mixed 41381 41382 := rect_one (certify (K:=203) (blocks:=116) (s:=(-469)) (t:=21988) (by decide +kernel) s41381x0_2 p41381x0_4 (by decide +kernel))
private theorem g41381 : Mixed 41382 41387 := from_sparse (skip_interval (n:=5) (w:=0x2018203a02) (by decide +kernel))
private theorem s41387x0_1 : Sum (candidate 41387) 1 192 (-1219) := checked (by decide +kernel)
private theorem s41387x1_2 : Sum (candidate 41387) 193 11 736 := checked (by decide +kernel)
private theorem s41387x0_2 : Sum (candidate 41387) 1 203 (-483) := join (a:=1) (n:=192) (m:=11) (z:=(-1219)) (w:=736) s41387x0_1 s41387x1_2
private theorem p41387x0_1 : Sum (page 41387) 0 32 22241 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41387x1_2 : Sum (page 41387) 32 32 (-17889) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41387x0_2 : Sum (page 41387) 0 64 4352 := join (a:=0) (n:=32) (m:=32) (z:=22241) (w:=(-17889)) p41387x0_1 p41387x1_2
private theorem p41387x2_3 : Sum (page 41387) 64 32 (-22856) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41387x3_4 : Sum (page 41387) 96 20 40506 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41387x2_4 : Sum (page 41387) 64 52 17650 := join (a:=64) (n:=32) (m:=20) (z:=(-22856)) (w:=40506) p41387x2_3 p41387x3_4
private theorem p41387x0_4 : Sum (page 41387) 0 116 22002 := join (a:=0) (n:=64) (m:=52) (z:=4352) (w:=17650) p41387x0_2 p41387x2_4
private theorem r41387 : Mixed 41387 41388 := rect_one (certify (K:=203) (blocks:=116) (s:=(-483)) (t:=22002) (by decide +kernel) s41387x0_2 p41387x0_4 (by decide +kernel))
private theorem g41387 : Mixed 41388 41389 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s41389x0_1 : Sum (candidate 41389) 1 192 (-1210) := checked (by decide +kernel)
private theorem s41389x1_2 : Sum (candidate 41389) 193 11 736 := checked (by decide +kernel)
private theorem s41389x0_2 : Sum (candidate 41389) 1 203 (-474) := join (a:=1) (n:=192) (m:=11) (z:=(-1210)) (w:=736) s41389x0_1 s41389x1_2
private theorem p41389x0_1 : Sum (page 41389) 0 32 22240 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41389x1_2 : Sum (page 41389) 32 32 (-17887) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41389x0_2 : Sum (page 41389) 0 64 4353 := join (a:=0) (n:=32) (m:=32) (z:=22240) (w:=(-17887)) p41389x0_1 p41389x1_2
private theorem p41389x2_3 : Sum (page 41389) 64 32 (-22860) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41389x3_4 : Sum (page 41389) 96 20 40500 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41389x2_4 : Sum (page 41389) 64 52 17640 := join (a:=64) (n:=32) (m:=20) (z:=(-22860)) (w:=40500) p41389x2_3 p41389x3_4
private theorem p41389x0_4 : Sum (page 41389) 0 116 21993 := join (a:=0) (n:=64) (m:=52) (z:=4353) (w:=17640) p41389x0_2 p41389x2_4
private theorem r41389 : Mixed 41389 41390 := rect_one (certify (K:=203) (blocks:=116) (s:=(-474)) (t:=21993) (by decide +kernel) s41389x0_2 p41389x0_4 (by decide +kernel))
private theorem g41389 : Mixed 41390 41399 := from_sparse (skip_interval (n:=9) (w:=0x2018100a0205840a202) (by decide +kernel))
private theorem s41399x0_1 : Sum (candidate 41399) 1 192 (-1197) := checked (by decide +kernel)
private theorem s41399x1_2 : Sum (candidate 41399) 193 11 719 := checked (by decide +kernel)
private theorem s41399x0_2 : Sum (candidate 41399) 1 203 (-478) := join (a:=1) (n:=192) (m:=11) (z:=(-1197)) (w:=719) s41399x0_1 s41399x1_2
private theorem p41399x0_1 : Sum (page 41399) 0 32 22242 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41399x1_2 : Sum (page 41399) 32 32 (-17877) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41399x0_2 : Sum (page 41399) 0 64 4365 := join (a:=0) (n:=32) (m:=32) (z:=22242) (w:=(-17877)) p41399x0_1 p41399x1_2
private theorem p41399x2_3 : Sum (page 41399) 64 32 (-22875) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41399x3_4 : Sum (page 41399) 96 20 40507 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41399x2_4 : Sum (page 41399) 64 52 17632 := join (a:=64) (n:=32) (m:=20) (z:=(-22875)) (w:=40507) p41399x2_3 p41399x3_4
private theorem p41399x0_4 : Sum (page 41399) 0 116 21997 := join (a:=0) (n:=64) (m:=52) (z:=4365) (w:=17632) p41399x0_2 p41399x2_4
private theorem r41399 : Mixed 41399 41400 := rect_one (certify (K:=203) (blocks:=116) (s:=(-478)) (t:=21997) (by decide +kernel) s41399x0_2 p41399x0_4 (by decide +kernel))
private theorem g41399 : Mixed 41400 41411 := from_sparse (skip_interval (n:=11) (w:=0x81240178080a04018082608) (by decide +kernel))
private theorem s41411x0_1 : Sum (candidate 41411) 1 192 (-1219) := checked (by decide +kernel)
private theorem s41411x1_2 : Sum (candidate 41411) 193 11 750 := checked (by decide +kernel)
private theorem s41411x0_2 : Sum (candidate 41411) 1 203 (-469) := join (a:=1) (n:=192) (m:=11) (z:=(-1219)) (w:=750) s41411x0_1 s41411x1_2
private theorem p41411x0_1 : Sum (page 41411) 0 32 22272 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41411x1_2 : Sum (page 41411) 32 32 (-17931) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41411x0_2 : Sum (page 41411) 0 64 4341 := join (a:=0) (n:=32) (m:=32) (z:=22272) (w:=(-17931)) p41411x0_1 p41411x1_2
private theorem p41411x2_3 : Sum (page 41411) 64 32 (-22849) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41411x3_4 : Sum (page 41411) 96 20 40496 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41411x2_4 : Sum (page 41411) 64 52 17647 := join (a:=64) (n:=32) (m:=20) (z:=(-22849)) (w:=40496) p41411x2_3 p41411x3_4
private theorem p41411x0_4 : Sum (page 41411) 0 116 21988 := join (a:=0) (n:=64) (m:=52) (z:=4341) (w:=17647) p41411x0_2 p41411x2_4
private theorem r41411 : Mixed 41411 41412 := rect_one (certify (K:=203) (blocks:=116) (s:=(-469)) (t:=21988) (by decide +kernel) s41411x0_2 p41411x0_4 (by decide +kernel))
private theorem g41411 : Mixed 41412 41413 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s41413x0_1 : Sum (candidate 41413) 1 192 (-1208) := checked (by decide +kernel)
private theorem s41413x1_2 : Sum (candidate 41413) 193 11 754 := checked (by decide +kernel)
private theorem s41413x0_2 : Sum (candidate 41413) 1 203 (-454) := join (a:=1) (n:=192) (m:=11) (z:=(-1208)) (w:=754) s41413x0_1 s41413x1_2
private theorem p41413x0_1 : Sum (page 41413) 0 32 22257 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41413x1_2 : Sum (page 41413) 32 32 (-17960) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41413x0_2 : Sum (page 41413) 0 64 4297 := join (a:=0) (n:=32) (m:=32) (z:=22257) (w:=(-17960)) p41413x0_1 p41413x1_2
private theorem p41413x2_3 : Sum (page 41413) 64 32 (-22818) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41413x3_4 : Sum (page 41413) 96 20 40494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p41413x2_4 : Sum (page 41413) 64 52 17676 := join (a:=64) (n:=32) (m:=20) (z:=(-22818)) (w:=40494) p41413x2_3 p41413x3_4
private theorem p41413x0_4 : Sum (page 41413) 0 116 21973 := join (a:=0) (n:=64) (m:=52) (z:=4297) (w:=17676) p41413x0_2 p41413x2_4
private theorem r41413 : Mixed 41413 41414 := rect_one (certify (K:=203) (blocks:=116) (s:=(-454)) (t:=21973) (by decide +kernel) s41413x0_2 p41413x0_4 (by decide +kernel))
private theorem g41413 : Mixed 41414 41443 := from_sparse (skip_interval (n:=29) (w:=0x20e8800602058100a02018201a020881012020c8402e02018100e02298200602) (by decide +kernel))
private theorem h0_1 : Mixed 40939 40940 := r40939
private theorem h1_2 : Mixed 40940 40949 := g40939
private theorem h2_3 : Mixed 40949 40950 := r40949
private theorem h1_3 : Mixed 40940 40950 := mixed_join (b:=40949) h1_2 h2_3
private theorem h0_3 : Mixed 40939 40950 := mixed_join (b:=40940) h0_1 h1_3
private theorem h3_4 : Mixed 40950 40961 := g40949
private theorem h4_5 : Mixed 40961 40962 := r40961
private theorem h5_6 : Mixed 40962 40973 := g40961
private theorem h4_6 : Mixed 40961 40973 := mixed_join (b:=40962) h4_5 h5_6
private theorem h3_6 : Mixed 40950 40973 := mixed_join (b:=40961) h3_4 h4_6
private theorem h0_6 : Mixed 40939 40973 := mixed_join (b:=40950) h0_3 h3_6
private theorem h6_7 : Mixed 40973 40974 := r40973
private theorem h7_8 : Mixed 40974 40993 := g40973
private theorem h8_9 : Mixed 40993 40994 := r40993
private theorem h7_9 : Mixed 40974 40994 := mixed_join (b:=40993) h7_8 h8_9
private theorem h6_9 : Mixed 40973 40994 := mixed_join (b:=40974) h6_7 h7_9
private theorem h9_10 : Mixed 40994 41011 := g40993
private theorem h10_11 : Mixed 41011 41012 := r41011
private theorem h11_12 : Mixed 41012 41017 := g41011
private theorem h10_12 : Mixed 41011 41017 := mixed_join (b:=41012) h10_11 h11_12
private theorem h9_12 : Mixed 40994 41017 := mixed_join (b:=41011) h9_10 h10_12
private theorem h6_12 : Mixed 40973 41017 := mixed_join (b:=40994) h6_9 h9_12
private theorem h0_12 : Mixed 40939 41017 := mixed_join (b:=40973) h0_6 h6_12
private theorem h12_13 : Mixed 41017 41018 := r41017
private theorem h13_14 : Mixed 41018 41023 := g41017
private theorem h14_15 : Mixed 41023 41024 := r41023
private theorem h13_15 : Mixed 41018 41024 := mixed_join (b:=41023) h13_14 h14_15
private theorem h12_15 : Mixed 41017 41024 := mixed_join (b:=41018) h12_13 h13_15
private theorem h15_16 : Mixed 41024 41039 := g41023
private theorem h16_17 : Mixed 41039 41040 := r41039
private theorem h17_18 : Mixed 41040 41047 := g41039
private theorem h16_18 : Mixed 41039 41047 := mixed_join (b:=41040) h16_17 h17_18
private theorem h15_18 : Mixed 41024 41047 := mixed_join (b:=41039) h15_16 h16_18
private theorem h12_18 : Mixed 41017 41047 := mixed_join (b:=41024) h12_15 h15_18
private theorem h18_19 : Mixed 41047 41048 := r41047
private theorem h19_20 : Mixed 41048 41051 := g41047
private theorem h20_21 : Mixed 41051 41052 := r41051
private theorem h19_21 : Mixed 41048 41052 := mixed_join (b:=41051) h19_20 h20_21
private theorem h18_21 : Mixed 41047 41052 := mixed_join (b:=41048) h18_19 h19_21
private theorem h21_22 : Mixed 41052 41057 := g41051
private theorem h22_23 : Mixed 41057 41058 := r41057
private theorem h23_24 : Mixed 41058 41077 := g41057
private theorem h22_24 : Mixed 41057 41077 := mixed_join (b:=41058) h22_23 h23_24
private theorem h21_24 : Mixed 41052 41077 := mixed_join (b:=41057) h21_22 h22_24
private theorem h18_24 : Mixed 41047 41077 := mixed_join (b:=41052) h18_21 h21_24
private theorem h12_24 : Mixed 41017 41077 := mixed_join (b:=41047) h12_18 h18_24
private theorem h0_24 : Mixed 40939 41077 := mixed_join (b:=41017) h0_12 h12_24
private theorem h24_25 : Mixed 41077 41078 := r41077
private theorem h25_26 : Mixed 41078 41081 := g41077
private theorem h26_27 : Mixed 41081 41082 := r41081
private theorem h25_27 : Mixed 41078 41082 := mixed_join (b:=41081) h25_26 h26_27
private theorem h24_27 : Mixed 41077 41082 := mixed_join (b:=41078) h24_25 h25_27
private theorem h27_28 : Mixed 41082 41113 := g41081
private theorem h28_29 : Mixed 41113 41114 := r41113
private theorem h29_30 : Mixed 41114 41117 := g41113
private theorem h28_30 : Mixed 41113 41117 := mixed_join (b:=41114) h28_29 h29_30
private theorem h27_30 : Mixed 41082 41117 := mixed_join (b:=41113) h27_28 h28_30
private theorem h24_30 : Mixed 41077 41117 := mixed_join (b:=41082) h24_27 h27_30
private theorem h30_31 : Mixed 41117 41118 := r41117
private theorem h31_32 : Mixed 41118 41131 := g41117
private theorem h32_33 : Mixed 41131 41132 := r41131
private theorem h31_33 : Mixed 41118 41132 := mixed_join (b:=41131) h31_32 h32_33
private theorem h30_33 : Mixed 41117 41132 := mixed_join (b:=41118) h30_31 h31_33
private theorem h33_34 : Mixed 41132 41141 := g41131
private theorem h34_35 : Mixed 41141 41142 := r41141
private theorem h35_36 : Mixed 41142 41143 := g41141
private theorem h34_36 : Mixed 41141 41143 := mixed_join (b:=41142) h34_35 h35_36
private theorem h33_36 : Mixed 41132 41143 := mixed_join (b:=41141) h33_34 h34_36
private theorem h30_36 : Mixed 41117 41143 := mixed_join (b:=41132) h30_33 h33_36
private theorem h24_36 : Mixed 41077 41143 := mixed_join (b:=41117) h24_30 h30_36
private theorem h36_37 : Mixed 41143 41144 := r41143
private theorem h37_38 : Mixed 41144 41149 := g41143
private theorem h38_39 : Mixed 41149 41150 := r41149
private theorem h37_39 : Mixed 41144 41150 := mixed_join (b:=41149) h37_38 h38_39
private theorem h36_39 : Mixed 41143 41150 := mixed_join (b:=41144) h36_37 h37_39
private theorem h39_40 : Mixed 41150 41161 := g41149
private theorem h40_41 : Mixed 41161 41162 := r41161
private theorem h41_42 : Mixed 41162 41177 := g41161
private theorem h40_42 : Mixed 41161 41177 := mixed_join (b:=41162) h40_41 h41_42
private theorem h39_42 : Mixed 41150 41177 := mixed_join (b:=41161) h39_40 h40_42
private theorem h36_42 : Mixed 41143 41177 := mixed_join (b:=41150) h36_39 h39_42
private theorem h42_43 : Mixed 41177 41178 := r41177
private theorem h43_44 : Mixed 41178 41179 := g41177
private theorem h44_45 : Mixed 41179 41180 := r41179
private theorem h43_45 : Mixed 41178 41180 := mixed_join (b:=41179) h43_44 h44_45
private theorem h42_45 : Mixed 41177 41180 := mixed_join (b:=41178) h42_43 h43_45
private theorem h45_46 : Mixed 41180 41183 := g41179
private theorem h46_47 : Mixed 41183 41184 := r41183
private theorem h47_48 : Mixed 41184 41189 := g41183
private theorem h46_48 : Mixed 41183 41189 := mixed_join (b:=41184) h46_47 h47_48
private theorem h45_48 : Mixed 41180 41189 := mixed_join (b:=41183) h45_46 h46_48
private theorem h42_48 : Mixed 41177 41189 := mixed_join (b:=41180) h42_45 h45_48
private theorem h36_48 : Mixed 41143 41189 := mixed_join (b:=41177) h36_42 h42_48
private theorem h24_48 : Mixed 41077 41189 := mixed_join (b:=41143) h24_36 h36_48
private theorem h0_48 : Mixed 40939 41189 := mixed_join (b:=41077) h0_24 h24_48
private theorem h48_49 : Mixed 41189 41190 := r41189
private theorem h49_50 : Mixed 41190 41201 := g41189
private theorem h50_51 : Mixed 41201 41202 := r41201
private theorem h49_51 : Mixed 41190 41202 := mixed_join (b:=41201) h49_50 h50_51
private theorem h48_51 : Mixed 41189 41202 := mixed_join (b:=41190) h48_49 h49_51
private theorem h51_52 : Mixed 41202 41203 := g41201
private theorem h52_53 : Mixed 41203 41204 := r41203
private theorem h53_54 : Mixed 41204 41213 := g41203
private theorem h52_54 : Mixed 41203 41213 := mixed_join (b:=41204) h52_53 h53_54
private theorem h51_54 : Mixed 41202 41213 := mixed_join (b:=41203) h51_52 h52_54
private theorem h48_54 : Mixed 41189 41213 := mixed_join (b:=41202) h48_51 h51_54
private theorem h54_55 : Mixed 41213 41214 := r41213
private theorem h55_56 : Mixed 41214 41221 := g41213
private theorem h56_57 : Mixed 41221 41222 := r41221
private theorem h55_57 : Mixed 41214 41222 := mixed_join (b:=41221) h55_56 h56_57
private theorem h54_57 : Mixed 41213 41222 := mixed_join (b:=41214) h54_55 h55_57
private theorem h57_58 : Mixed 41222 41227 := g41221
private theorem h58_59 : Mixed 41227 41228 := r41227
private theorem h59_60 : Mixed 41228 41231 := g41227
private theorem h58_60 : Mixed 41227 41231 := mixed_join (b:=41228) h58_59 h59_60
private theorem h57_60 : Mixed 41222 41231 := mixed_join (b:=41227) h57_58 h58_60
private theorem h54_60 : Mixed 41213 41231 := mixed_join (b:=41222) h54_57 h57_60
private theorem h48_60 : Mixed 41189 41231 := mixed_join (b:=41213) h48_54 h54_60
private theorem h60_61 : Mixed 41231 41232 := r41231
private theorem h61_62 : Mixed 41232 41233 := g41231
private theorem h62_63 : Mixed 41233 41234 := r41233
private theorem h61_63 : Mixed 41232 41234 := mixed_join (b:=41233) h61_62 h62_63
private theorem h60_63 : Mixed 41231 41234 := mixed_join (b:=41232) h60_61 h61_63
private theorem h63_64 : Mixed 41234 41243 := g41233
private theorem h64_65 : Mixed 41243 41244 := r41243
private theorem h65_66 : Mixed 41244 41257 := g41243
private theorem h64_66 : Mixed 41243 41257 := mixed_join (b:=41244) h64_65 h65_66
private theorem h63_66 : Mixed 41234 41257 := mixed_join (b:=41243) h63_64 h64_66
private theorem h60_66 : Mixed 41231 41257 := mixed_join (b:=41234) h60_63 h63_66
private theorem h66_67 : Mixed 41257 41258 := r41257
private theorem h67_68 : Mixed 41258 41263 := g41257
private theorem h68_69 : Mixed 41263 41264 := r41263
private theorem h67_69 : Mixed 41258 41264 := mixed_join (b:=41263) h67_68 h68_69
private theorem h66_69 : Mixed 41257 41264 := mixed_join (b:=41258) h66_67 h67_69
private theorem h69_70 : Mixed 41264 41269 := g41263
private theorem h70_71 : Mixed 41269 41270 := r41269
private theorem h71_72 : Mixed 41270 41281 := g41269
private theorem h70_72 : Mixed 41269 41281 := mixed_join (b:=41270) h70_71 h71_72
private theorem h69_72 : Mixed 41264 41281 := mixed_join (b:=41269) h69_70 h70_72
private theorem h66_72 : Mixed 41257 41281 := mixed_join (b:=41264) h66_69 h69_72
private theorem h60_72 : Mixed 41231 41281 := mixed_join (b:=41257) h60_66 h66_72
private theorem h48_72 : Mixed 41189 41281 := mixed_join (b:=41231) h48_60 h60_72
private theorem h72_73 : Mixed 41281 41282 := r41281
private theorem h73_74 : Mixed 41282 41299 := g41281
private theorem h74_75 : Mixed 41299 41300 := r41299
private theorem h73_75 : Mixed 41282 41300 := mixed_join (b:=41299) h73_74 h74_75
private theorem h72_75 : Mixed 41281 41300 := mixed_join (b:=41282) h72_73 h73_75
private theorem h75_76 : Mixed 41300 41333 := g41299
private theorem h76_77 : Mixed 41333 41334 := r41333
private theorem h77_78 : Mixed 41334 41341 := g41333
private theorem h76_78 : Mixed 41333 41341 := mixed_join (b:=41334) h76_77 h77_78
private theorem h75_78 : Mixed 41300 41341 := mixed_join (b:=41333) h75_76 h76_78
private theorem h72_78 : Mixed 41281 41341 := mixed_join (b:=41300) h72_75 h75_78
private theorem h78_79 : Mixed 41341 41342 := r41341
private theorem h79_80 : Mixed 41342 41351 := g41341
private theorem h80_81 : Mixed 41351 41352 := r41351
private theorem h79_81 : Mixed 41342 41352 := mixed_join (b:=41351) h79_80 h80_81
private theorem h78_81 : Mixed 41341 41352 := mixed_join (b:=41342) h78_79 h79_81
private theorem h81_82 : Mixed 41352 41357 := g41351
private theorem h82_83 : Mixed 41357 41358 := r41357
private theorem h83_84 : Mixed 41358 41381 := g41357
private theorem h82_84 : Mixed 41357 41381 := mixed_join (b:=41358) h82_83 h83_84
private theorem h81_84 : Mixed 41352 41381 := mixed_join (b:=41357) h81_82 h82_84
private theorem h78_84 : Mixed 41341 41381 := mixed_join (b:=41352) h78_81 h81_84
private theorem h72_84 : Mixed 41281 41381 := mixed_join (b:=41341) h72_78 h78_84
private theorem h84_85 : Mixed 41381 41382 := r41381
private theorem h85_86 : Mixed 41382 41387 := g41381
private theorem h86_87 : Mixed 41387 41388 := r41387
private theorem h85_87 : Mixed 41382 41388 := mixed_join (b:=41387) h85_86 h86_87
private theorem h84_87 : Mixed 41381 41388 := mixed_join (b:=41382) h84_85 h85_87
private theorem h87_88 : Mixed 41388 41389 := g41387
private theorem h88_89 : Mixed 41389 41390 := r41389
private theorem h89_90 : Mixed 41390 41399 := g41389
private theorem h88_90 : Mixed 41389 41399 := mixed_join (b:=41390) h88_89 h89_90
private theorem h87_90 : Mixed 41388 41399 := mixed_join (b:=41389) h87_88 h88_90
private theorem h84_90 : Mixed 41381 41399 := mixed_join (b:=41388) h84_87 h87_90
private theorem h90_91 : Mixed 41399 41400 := r41399
private theorem h91_92 : Mixed 41400 41411 := g41399
private theorem h92_93 : Mixed 41411 41412 := r41411
private theorem h91_93 : Mixed 41400 41412 := mixed_join (b:=41411) h91_92 h92_93
private theorem h90_93 : Mixed 41399 41412 := mixed_join (b:=41400) h90_91 h91_93
private theorem h93_94 : Mixed 41412 41413 := g41411
private theorem h94_95 : Mixed 41413 41414 := r41413
private theorem h95_96 : Mixed 41414 41443 := g41413
private theorem h94_96 : Mixed 41413 41443 := mixed_join (b:=41414) h94_95 h95_96
private theorem h93_96 : Mixed 41412 41443 := mixed_join (b:=41413) h93_94 h94_96
private theorem h90_96 : Mixed 41399 41443 := mixed_join (b:=41412) h90_93 h93_96
private theorem h84_96 : Mixed 41381 41443 := mixed_join (b:=41399) h84_90 h90_96
private theorem h72_96 : Mixed 41281 41443 := mixed_join (b:=41381) h72_84 h84_96
private theorem h48_96 : Mixed 41189 41443 := mixed_join (b:=41281) h48_72 h72_96
private theorem h0_96 : Mixed 40939 41443 := mixed_join (b:=41189) h0_48 h48_96
public theorem rows : Mixed 40939 41443 := h0_96
end ButheNumeric.Rect.RectGroup091
