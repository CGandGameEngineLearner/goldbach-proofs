module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup019
private theorem s6719x0_1 : Sum (candidate 6719) 1 192 (-2425) := checked (by decide +kernel)
private theorem s6719x1_2 : Sum (candidate 6719) 193 192 4792 := checked (by decide +kernel)
private theorem s6719x2_3 : Sum (candidate 6719) 385 124 (-2197) := checked (by decide +kernel)
private theorem s6719x1_3 : Sum (candidate 6719) 193 316 2595 := join (a:=193) (n:=192) (m:=124) (z:=4792) (w:=(-2197)) s6719x1_2 s6719x2_3
private theorem s6719x0_3 : Sum (candidate 6719) 1 508 170 := join (a:=1) (n:=192) (m:=316) (z:=(-2425)) (w:=2595) s6719x0_1 s6719x1_3
private theorem p6719x0_1 : Sum (page 6719) 0 32 137132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6719x1_2 : Sum (page 6719) 32 32 (-110489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6719x0_2 : Sum (page 6719) 0 64 26643 := join (a:=0) (n:=32) (m:=32) (z:=137132) (w:=(-110489)) p6719x0_1 p6719x1_2
private theorem p6719x2_3 : Sum (page 6719) 64 32 (-141105) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6719x3_4 : Sum (page 6719) 96 32 100076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6719x2_4 : Sum (page 6719) 64 64 (-41029) := join (a:=64) (n:=32) (m:=32) (z:=(-141105)) (w:=100076) p6719x2_3 p6719x3_4
private theorem p6719x0_4 : Sum (page 6719) 0 128 (-14386) := join (a:=0) (n:=64) (m:=64) (z:=26643) (w:=(-41029)) p6719x0_2 p6719x2_4
private theorem p6719x4_5 : Sum (page 6719) 128 32 14887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6719x5_6 : Sum (page 6719) 160 32 4788 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6719x4_6 : Sum (page 6719) 128 64 19675 := join (a:=128) (n:=32) (m:=32) (z:=14887) (w:=4788) p6719x4_5 p6719x5_6
private theorem p6719x6_7 : Sum (page 6719) 192 32 (-65199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6719x7_8 : Sum (page 6719) 224 32 71898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6719x8_9 : Sum (page 6719) 256 30 35595 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6719x7_9 : Sum (page 6719) 224 62 107493 := join (a:=224) (n:=32) (m:=30) (z:=71898) (w:=35595) p6719x7_8 p6719x8_9
private theorem p6719x6_9 : Sum (page 6719) 192 94 42294 := join (a:=192) (n:=32) (m:=62) (z:=(-65199)) (w:=107493) p6719x6_7 p6719x7_9
private theorem p6719x4_9 : Sum (page 6719) 128 158 61969 := join (a:=128) (n:=64) (m:=94) (z:=19675) (w:=42294) p6719x4_6 p6719x6_9
private theorem p6719x0_9 : Sum (page 6719) 0 286 47583 := join (a:=0) (n:=128) (m:=158) (z:=(-14386)) (w:=61969) p6719x0_4 p6719x4_9
private theorem r6719 : Mixed 6719 6720 := rect_one (certify (K:=508) (blocks:=286) (s:=170) (t:=47583) (by decide +kernel) s6719x0_3 p6719x0_9 (by decide +kernel))
private theorem g6719 : Mixed 6720 6733 := from_sparse (skip_interval (n:=13) (w:=0x41a8080608038083204288081640) (by decide +kernel))
private theorem s6733x0_1 : Sum (candidate 6733) 1 192 (-2731) := checked (by decide +kernel)
private theorem s6733x1_2 : Sum (candidate 6733) 193 192 4988 := checked (by decide +kernel)
private theorem s6733x2_3 : Sum (candidate 6733) 385 123 (-2191) := checked (by decide +kernel)
private theorem s6733x1_3 : Sum (candidate 6733) 193 315 2797 := join (a:=193) (n:=192) (m:=123) (z:=4988) (w:=(-2191)) s6733x1_2 s6733x2_3
private theorem s6733x0_3 : Sum (candidate 6733) 1 507 66 := join (a:=1) (n:=192) (m:=315) (z:=(-2731)) (w:=2797) s6733x0_1 s6733x1_3
private theorem p6733x0_1 : Sum (page 6733) 0 32 136800 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6733x1_2 : Sum (page 6733) 32 32 (-110225) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6733x0_2 : Sum (page 6733) 0 64 26575 := join (a:=0) (n:=32) (m:=32) (z:=136800) (w:=(-110225)) p6733x0_1 p6733x1_2
private theorem p6733x2_3 : Sum (page 6733) 64 32 (-140834) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6733x3_4 : Sum (page 6733) 96 32 99973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6733x2_4 : Sum (page 6733) 64 64 (-40861) := join (a:=64) (n:=32) (m:=32) (z:=(-140834)) (w:=99973) p6733x2_3 p6733x3_4
private theorem p6733x0_4 : Sum (page 6733) 0 128 (-14286) := join (a:=0) (n:=64) (m:=64) (z:=26575) (w:=(-40861)) p6733x0_2 p6733x2_4
private theorem p6733x4_5 : Sum (page 6733) 128 32 14882 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6733x5_6 : Sum (page 6733) 160 32 4705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6733x4_6 : Sum (page 6733) 128 64 19587 := join (a:=128) (n:=32) (m:=32) (z:=14882) (w:=4705) p6733x4_5 p6733x5_6
private theorem p6733x6_7 : Sum (page 6733) 192 32 (-65067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6733x7_8 : Sum (page 6733) 224 32 71788 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6733x8_9 : Sum (page 6733) 256 30 35571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6733x7_9 : Sum (page 6733) 224 62 107359 := join (a:=224) (n:=32) (m:=30) (z:=71788) (w:=35571) p6733x7_8 p6733x8_9
private theorem p6733x6_9 : Sum (page 6733) 192 94 42292 := join (a:=192) (n:=32) (m:=62) (z:=(-65067)) (w:=107359) p6733x6_7 p6733x7_9
private theorem p6733x4_9 : Sum (page 6733) 128 158 61879 := join (a:=128) (n:=64) (m:=94) (z:=19587) (w:=42292) p6733x4_6 p6733x6_9
private theorem p6733x0_9 : Sum (page 6733) 0 286 47593 := join (a:=0) (n:=128) (m:=158) (z:=(-14286)) (w:=61879) p6733x0_4 p6733x4_9
private theorem r6733 : Mixed 6733 6734 := rect_one (certify (K:=507) (blocks:=286) (s:=66) (t:=47593) (by decide +kernel) s6733x0_3 p6733x0_9 (by decide +kernel))
private theorem g6733 : Mixed 6734 6737 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s6737x0_1 : Sum (candidate 6737) 1 192 (-2769) := checked (by decide +kernel)
private theorem s6737x1_2 : Sum (candidate 6737) 193 192 5000 := checked (by decide +kernel)
private theorem s6737x2_3 : Sum (candidate 6737) 385 122 (-2346) := checked (by decide +kernel)
private theorem s6737x1_3 : Sum (candidate 6737) 193 314 2654 := join (a:=193) (n:=192) (m:=122) (z:=5000) (w:=(-2346)) s6737x1_2 s6737x2_3
private theorem s6737x0_3 : Sum (candidate 6737) 1 506 (-115) := join (a:=1) (n:=192) (m:=314) (z:=(-2769)) (w:=2654) s6737x0_1 s6737x1_3
private theorem p6737x0_1 : Sum (page 6737) 0 32 136700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6737x1_2 : Sum (page 6737) 32 32 (-110125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6737x0_2 : Sum (page 6737) 0 64 26575 := join (a:=0) (n:=32) (m:=32) (z:=136700) (w:=(-110125)) p6737x0_1 p6737x1_2
private theorem p6737x2_3 : Sum (page 6737) 64 32 (-140767) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6737x3_4 : Sum (page 6737) 96 32 99829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6737x2_4 : Sum (page 6737) 64 64 (-40938) := join (a:=64) (n:=32) (m:=32) (z:=(-140767)) (w:=99829) p6737x2_3 p6737x3_4
private theorem p6737x0_4 : Sum (page 6737) 0 128 (-14363) := join (a:=0) (n:=64) (m:=64) (z:=26575) (w:=(-40938)) p6737x0_2 p6737x2_4
private theorem p6737x4_5 : Sum (page 6737) 128 32 14804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6737x5_6 : Sum (page 6737) 160 32 4864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6737x4_6 : Sum (page 6737) 128 64 19668 := join (a:=128) (n:=32) (m:=32) (z:=14804) (w:=4864) p6737x4_5 p6737x5_6
private theorem p6737x6_7 : Sum (page 6737) 192 32 (-64941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6737x7_8 : Sum (page 6737) 224 32 71748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6737x8_9 : Sum (page 6737) 256 30 35568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6737x7_9 : Sum (page 6737) 224 62 107316 := join (a:=224) (n:=32) (m:=30) (z:=71748) (w:=35568) p6737x7_8 p6737x8_9
private theorem p6737x6_9 : Sum (page 6737) 192 94 42375 := join (a:=192) (n:=32) (m:=62) (z:=(-64941)) (w:=107316) p6737x6_7 p6737x7_9
private theorem p6737x4_9 : Sum (page 6737) 128 158 62043 := join (a:=128) (n:=64) (m:=94) (z:=19668) (w:=42375) p6737x4_6 p6737x6_9
private theorem p6737x0_9 : Sum (page 6737) 0 286 47680 := join (a:=0) (n:=128) (m:=158) (z:=(-14363)) (w:=62043) p6737x0_4 p6737x4_9
private theorem r6737 : Mixed 6737 6738 := rect_one (certify (K:=506) (blocks:=286) (s:=(-115)) (t:=47680) (by decide +kernel) s6737x0_3 p6737x0_9 (by decide +kernel))
private theorem g6737 : Mixed 6738 6761 := from_sparse (skip_interval (n:=23) (w:=0x2012020e8100a02018805602088100602028201602048102e02) (by decide +kernel))
private theorem s6761x0_1 : Sum (candidate 6761) 1 192 (-2301) := checked (by decide +kernel)
private theorem s6761x1_2 : Sum (candidate 6761) 193 192 4723 := checked (by decide +kernel)
private theorem s6761x2_3 : Sum (candidate 6761) 385 121 (-2305) := checked (by decide +kernel)
private theorem s6761x1_3 : Sum (candidate 6761) 193 313 2418 := join (a:=193) (n:=192) (m:=121) (z:=4723) (w:=(-2305)) s6761x1_2 s6761x2_3
private theorem s6761x0_3 : Sum (candidate 6761) 1 505 117 := join (a:=1) (n:=192) (m:=313) (z:=(-2301)) (w:=2418) s6761x0_1 s6761x1_3
private theorem p6761x0_1 : Sum (page 6761) 0 32 136257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6761x1_2 : Sum (page 6761) 32 32 (-109794) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6761x0_2 : Sum (page 6761) 0 64 26463 := join (a:=0) (n:=32) (m:=32) (z:=136257) (w:=(-109794)) p6761x0_1 p6761x1_2
private theorem p6761x2_3 : Sum (page 6761) 64 32 (-140384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6761x3_4 : Sum (page 6761) 96 32 99565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6761x2_4 : Sum (page 6761) 64 64 (-40819) := join (a:=64) (n:=32) (m:=32) (z:=(-140384)) (w:=99565) p6761x2_3 p6761x3_4
private theorem p6761x0_4 : Sum (page 6761) 0 128 (-14356) := join (a:=0) (n:=64) (m:=64) (z:=26463) (w:=(-40819)) p6761x0_2 p6761x2_4
private theorem p6761x4_5 : Sum (page 6761) 128 32 14763 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6761x5_6 : Sum (page 6761) 160 32 4857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6761x4_6 : Sum (page 6761) 128 64 19620 := join (a:=128) (n:=32) (m:=32) (z:=14763) (w:=4857) p6761x4_5 p6761x5_6
private theorem p6761x6_7 : Sum (page 6761) 192 32 (-64833) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6761x7_8 : Sum (page 6761) 224 32 71482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6761x8_9 : Sum (page 6761) 256 30 35441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6761x7_9 : Sum (page 6761) 224 62 106923 := join (a:=224) (n:=32) (m:=30) (z:=71482) (w:=35441) p6761x7_8 p6761x8_9
private theorem p6761x6_9 : Sum (page 6761) 192 94 42090 := join (a:=192) (n:=32) (m:=62) (z:=(-64833)) (w:=106923) p6761x6_7 p6761x7_9
private theorem p6761x4_9 : Sum (page 6761) 128 158 61710 := join (a:=128) (n:=64) (m:=94) (z:=19620) (w:=42090) p6761x4_6 p6761x6_9
private theorem p6761x0_9 : Sum (page 6761) 0 286 47354 := join (a:=0) (n:=128) (m:=158) (z:=(-14356)) (w:=61710) p6761x0_4 p6761x4_9
private theorem r6761 : Mixed 6761 6762 := rect_one (certify (K:=505) (blocks:=286) (s:=117) (t:=47354) (by decide +kernel) s6761x0_3 p6761x0_9 (by decide +kernel))
private theorem g6761 : Mixed 6762 6763 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s6763x0_1 : Sum (candidate 6763) 1 192 (-2514) := checked (by decide +kernel)
private theorem s6763x1_2 : Sum (candidate 6763) 193 192 4793 := checked (by decide +kernel)
private theorem s6763x2_3 : Sum (candidate 6763) 385 122 (-2139) := checked (by decide +kernel)
private theorem s6763x1_3 : Sum (candidate 6763) 193 314 2654 := join (a:=193) (n:=192) (m:=122) (z:=4793) (w:=(-2139)) s6763x1_2 s6763x2_3
private theorem s6763x0_3 : Sum (candidate 6763) 1 506 140 := join (a:=1) (n:=192) (m:=314) (z:=(-2514)) (w:=2654) s6763x0_1 s6763x1_3
private theorem p6763x0_1 : Sum (page 6763) 0 32 136185 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6763x1_2 : Sum (page 6763) 32 32 (-109660) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6763x0_2 : Sum (page 6763) 0 64 26525 := join (a:=0) (n:=32) (m:=32) (z:=136185) (w:=(-109660)) p6763x0_1 p6763x1_2
private theorem p6763x2_3 : Sum (page 6763) 64 32 (-140188) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6763x3_4 : Sum (page 6763) 96 32 99434 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6763x2_4 : Sum (page 6763) 64 64 (-40754) := join (a:=64) (n:=32) (m:=32) (z:=(-140188)) (w:=99434) p6763x2_3 p6763x3_4
private theorem p6763x0_4 : Sum (page 6763) 0 128 (-14229) := join (a:=0) (n:=64) (m:=64) (z:=26525) (w:=(-40754)) p6763x0_2 p6763x2_4
private theorem p6763x4_5 : Sum (page 6763) 128 32 14761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6763x5_6 : Sum (page 6763) 160 32 4816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6763x4_6 : Sum (page 6763) 128 64 19577 := join (a:=128) (n:=32) (m:=32) (z:=14761) (w:=4816) p6763x4_5 p6763x5_6
private theorem p6763x6_7 : Sum (page 6763) 192 32 (-64831) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6763x7_8 : Sum (page 6763) 224 32 71496 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6763x8_9 : Sum (page 6763) 256 29 37436 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6763x7_9 : Sum (page 6763) 224 61 108932 := join (a:=224) (n:=32) (m:=29) (z:=71496) (w:=37436) p6763x7_8 p6763x8_9
private theorem p6763x6_9 : Sum (page 6763) 192 93 44101 := join (a:=192) (n:=32) (m:=61) (z:=(-64831)) (w:=108932) p6763x6_7 p6763x7_9
private theorem p6763x4_9 : Sum (page 6763) 128 157 63678 := join (a:=128) (n:=64) (m:=93) (z:=19577) (w:=44101) p6763x4_6 p6763x6_9
private theorem p6763x0_9 : Sum (page 6763) 0 285 49449 := join (a:=0) (n:=128) (m:=157) (z:=(-14229)) (w:=63678) p6763x0_4 p6763x4_9
private theorem r6763 : Mixed 6763 6764 := rect_one (certify (K:=506) (blocks:=285) (s:=140) (t:=49449) (by decide +kernel) s6763x0_3 p6763x0_9 (by decide +kernel))
private theorem g6763 : Mixed 6764 6779 := from_sparse (skip_interval (n:=15) (w:=0x836080c8081a04018080e10218080604) (by decide +kernel))
private theorem s6779x0_1 : Sum (candidate 6779) 1 192 (-2327) := checked (by decide +kernel)
private theorem s6779x1_2 : Sum (candidate 6779) 193 192 4641 := checked (by decide +kernel)
private theorem s6779x2_3 : Sum (candidate 6779) 385 121 (-2109) := checked (by decide +kernel)
private theorem s6779x1_3 : Sum (candidate 6779) 193 313 2532 := join (a:=193) (n:=192) (m:=121) (z:=4641) (w:=(-2109)) s6779x1_2 s6779x2_3
private theorem s6779x0_3 : Sum (candidate 6779) 1 505 205 := join (a:=1) (n:=192) (m:=313) (z:=(-2327)) (w:=2532) s6779x0_1 s6779x1_3
private theorem p6779x0_1 : Sum (page 6779) 0 32 135844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6779x1_2 : Sum (page 6779) 32 32 (-109467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6779x0_2 : Sum (page 6779) 0 64 26377 := join (a:=0) (n:=32) (m:=32) (z:=135844) (w:=(-109467)) p6779x0_1 p6779x1_2
private theorem p6779x2_3 : Sum (page 6779) 64 32 (-139846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6779x3_4 : Sum (page 6779) 96 32 99194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6779x2_4 : Sum (page 6779) 64 64 (-40652) := join (a:=64) (n:=32) (m:=32) (z:=(-139846)) (w:=99194) p6779x2_3 p6779x3_4
private theorem p6779x0_4 : Sum (page 6779) 0 128 (-14275) := join (a:=0) (n:=64) (m:=64) (z:=26377) (w:=(-40652)) p6779x0_2 p6779x2_4
private theorem p6779x4_5 : Sum (page 6779) 128 32 14762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6779x5_6 : Sum (page 6779) 160 32 4760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6779x4_6 : Sum (page 6779) 128 64 19522 := join (a:=128) (n:=32) (m:=32) (z:=14762) (w:=4760) p6779x4_5 p6779x5_6
private theorem p6779x6_7 : Sum (page 6779) 192 32 (-64562) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6779x7_8 : Sum (page 6779) 224 32 71292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6779x8_9 : Sum (page 6779) 256 29 37309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6779x7_9 : Sum (page 6779) 224 61 108601 := join (a:=224) (n:=32) (m:=29) (z:=71292) (w:=37309) p6779x7_8 p6779x8_9
private theorem p6779x6_9 : Sum (page 6779) 192 93 44039 := join (a:=192) (n:=32) (m:=61) (z:=(-64562)) (w:=108601) p6779x6_7 p6779x7_9
private theorem p6779x4_9 : Sum (page 6779) 128 157 63561 := join (a:=128) (n:=64) (m:=93) (z:=19522) (w:=44039) p6779x4_6 p6779x6_9
private theorem p6779x0_9 : Sum (page 6779) 0 285 49286 := join (a:=0) (n:=128) (m:=157) (z:=(-14275)) (w:=63561) p6779x0_4 p6779x4_9
private theorem r6779 : Mixed 6779 6780 := rect_one (certify (K:=505) (blocks:=285) (s:=205) (t:=49286) (by decide +kernel) s6779x0_3 p6779x0_9 (by decide +kernel))
private theorem g6779 : Mixed 6780 6781 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s6781x0_1 : Sum (candidate 6781) 1 192 (-2283) := checked (by decide +kernel)
private theorem s6781x1_2 : Sum (candidate 6781) 193 192 4780 := checked (by decide +kernel)
private theorem s6781x2_3 : Sum (candidate 6781) 385 121 (-2134) := checked (by decide +kernel)
private theorem s6781x1_3 : Sum (candidate 6781) 193 313 2646 := join (a:=193) (n:=192) (m:=121) (z:=4780) (w:=(-2134)) s6781x1_2 s6781x2_3
private theorem s6781x0_3 : Sum (candidate 6781) 1 505 363 := join (a:=1) (n:=192) (m:=313) (z:=(-2283)) (w:=2646) s6781x0_1 s6781x1_3
private theorem p6781x0_1 : Sum (page 6781) 0 32 135797 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6781x1_2 : Sum (page 6781) 32 32 (-109481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6781x0_2 : Sum (page 6781) 0 64 26316 := join (a:=0) (n:=32) (m:=32) (z:=135797) (w:=(-109481)) p6781x0_1 p6781x1_2
private theorem p6781x2_3 : Sum (page 6781) 64 32 (-139836) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6781x3_4 : Sum (page 6781) 96 32 99195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6781x2_4 : Sum (page 6781) 64 64 (-40641) := join (a:=64) (n:=32) (m:=32) (z:=(-139836)) (w:=99195) p6781x2_3 p6781x3_4
private theorem p6781x0_4 : Sum (page 6781) 0 128 (-14325) := join (a:=0) (n:=64) (m:=64) (z:=26316) (w:=(-40641)) p6781x0_2 p6781x2_4
private theorem p6781x4_5 : Sum (page 6781) 128 32 14737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6781x5_6 : Sum (page 6781) 160 32 4844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6781x4_6 : Sum (page 6781) 128 64 19581 := join (a:=128) (n:=32) (m:=32) (z:=14737) (w:=4844) p6781x4_5 p6781x5_6
private theorem p6781x6_7 : Sum (page 6781) 192 32 (-64679) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6781x7_8 : Sum (page 6781) 224 32 71244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6781x8_9 : Sum (page 6781) 256 29 37307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6781x7_9 : Sum (page 6781) 224 61 108551 := join (a:=224) (n:=32) (m:=29) (z:=71244) (w:=37307) p6781x7_8 p6781x8_9
private theorem p6781x6_9 : Sum (page 6781) 192 93 43872 := join (a:=192) (n:=32) (m:=61) (z:=(-64679)) (w:=108551) p6781x6_7 p6781x7_9
private theorem p6781x4_9 : Sum (page 6781) 128 157 63453 := join (a:=128) (n:=64) (m:=93) (z:=19581) (w:=43872) p6781x4_6 p6781x6_9
private theorem p6781x0_9 : Sum (page 6781) 0 285 49128 := join (a:=0) (n:=128) (m:=157) (z:=(-14325)) (w:=63453) p6781x0_4 p6781x4_9
private theorem r6781 : Mixed 6781 6782 := rect_one (certify (K:=505) (blocks:=285) (s:=363) (t:=49128) (by decide +kernel) s6781x0_3 p6781x0_9 (by decide +kernel))
private theorem g6781 : Mixed 6782 6791 := from_sparse (skip_interval (n:=9) (w:=0x2018101602028d40602) (by decide +kernel))
private theorem s6791x0_1 : Sum (candidate 6791) 1 192 (-2545) := checked (by decide +kernel)
private theorem s6791x1_2 : Sum (candidate 6791) 193 192 4957 := checked (by decide +kernel)
private theorem s6791x2_3 : Sum (candidate 6791) 385 120 (-2122) := checked (by decide +kernel)
private theorem s6791x1_3 : Sum (candidate 6791) 193 312 2835 := join (a:=193) (n:=192) (m:=120) (z:=4957) (w:=(-2122)) s6791x1_2 s6791x2_3
private theorem s6791x0_3 : Sum (candidate 6791) 1 504 290 := join (a:=1) (n:=192) (m:=312) (z:=(-2545)) (w:=2835) s6791x0_1 s6791x1_3
private theorem p6791x0_1 : Sum (page 6791) 0 32 135653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6791x1_2 : Sum (page 6791) 32 32 (-109345) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6791x0_2 : Sum (page 6791) 0 64 26308 := join (a:=0) (n:=32) (m:=32) (z:=135653) (w:=(-109345)) p6791x0_1 p6791x1_2
private theorem p6791x2_3 : Sum (page 6791) 64 32 (-139617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6791x3_4 : Sum (page 6791) 96 32 99041 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6791x2_4 : Sum (page 6791) 64 64 (-40576) := join (a:=64) (n:=32) (m:=32) (z:=(-139617)) (w:=99041) p6791x2_3 p6791x3_4
private theorem p6791x0_4 : Sum (page 6791) 0 128 (-14268) := join (a:=0) (n:=64) (m:=64) (z:=26308) (w:=(-40576)) p6791x0_2 p6791x2_4
private theorem p6791x4_5 : Sum (page 6791) 128 32 14736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6791x5_6 : Sum (page 6791) 160 32 4790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6791x4_6 : Sum (page 6791) 128 64 19526 := join (a:=128) (n:=32) (m:=32) (z:=14736) (w:=4790) p6791x4_5 p6791x5_6
private theorem p6791x6_7 : Sum (page 6791) 192 32 (-64574) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6791x7_8 : Sum (page 6791) 224 32 71162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6791x8_9 : Sum (page 6791) 256 29 37257 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6791x7_9 : Sum (page 6791) 224 61 108419 := join (a:=224) (n:=32) (m:=29) (z:=71162) (w:=37257) p6791x7_8 p6791x8_9
private theorem p6791x6_9 : Sum (page 6791) 192 93 43845 := join (a:=192) (n:=32) (m:=61) (z:=(-64574)) (w:=108419) p6791x6_7 p6791x7_9
private theorem p6791x4_9 : Sum (page 6791) 128 157 63371 := join (a:=128) (n:=64) (m:=93) (z:=19526) (w:=43845) p6791x4_6 p6791x6_9
private theorem p6791x0_9 : Sum (page 6791) 0 285 49103 := join (a:=0) (n:=128) (m:=157) (z:=(-14268)) (w:=63371) p6791x0_4 p6791x4_9
private theorem r6791 : Mixed 6791 6792 := rect_one (certify (K:=504) (blocks:=285) (s:=290) (t:=49103) (by decide +kernel) s6791x0_3 p6791x0_9 (by decide +kernel))
private theorem g6791 : Mixed 6792 6793 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s6793x0_1 : Sum (candidate 6793) 1 192 (-2455) := checked (by decide +kernel)
private theorem s6793x1_2 : Sum (candidate 6793) 193 192 4900 := checked (by decide +kernel)
private theorem s6793x2_3 : Sum (candidate 6793) 385 120 (-2047) := checked (by decide +kernel)
private theorem s6793x1_3 : Sum (candidate 6793) 193 312 2853 := join (a:=193) (n:=192) (m:=120) (z:=4900) (w:=(-2047)) s6793x1_2 s6793x2_3
private theorem s6793x0_3 : Sum (candidate 6793) 1 504 398 := join (a:=1) (n:=192) (m:=312) (z:=(-2455)) (w:=2853) s6793x0_1 s6793x1_3
private theorem p6793x0_1 : Sum (page 6793) 0 32 135605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6793x1_2 : Sum (page 6793) 32 32 (-109369) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6793x0_2 : Sum (page 6793) 0 64 26236 := join (a:=0) (n:=32) (m:=32) (z:=135605) (w:=(-109369)) p6793x0_1 p6793x1_2
private theorem p6793x2_3 : Sum (page 6793) 64 32 (-139622) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6793x3_4 : Sum (page 6793) 96 32 99037 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6793x2_4 : Sum (page 6793) 64 64 (-40585) := join (a:=64) (n:=32) (m:=32) (z:=(-139622)) (w:=99037) p6793x2_3 p6793x3_4
private theorem p6793x0_4 : Sum (page 6793) 0 128 (-14349) := join (a:=0) (n:=64) (m:=64) (z:=26236) (w:=(-40585)) p6793x0_2 p6793x2_4
private theorem p6793x4_5 : Sum (page 6793) 128 32 14745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6793x5_6 : Sum (page 6793) 160 32 4740 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6793x4_6 : Sum (page 6793) 128 64 19485 := join (a:=128) (n:=32) (m:=32) (z:=14745) (w:=4740) p6793x4_5 p6793x5_6
private theorem p6793x6_7 : Sum (page 6793) 192 32 (-64459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6793x7_8 : Sum (page 6793) 224 32 71074 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6793x8_9 : Sum (page 6793) 256 29 37244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6793x7_9 : Sum (page 6793) 224 61 108318 := join (a:=224) (n:=32) (m:=29) (z:=71074) (w:=37244) p6793x7_8 p6793x8_9
private theorem p6793x6_9 : Sum (page 6793) 192 93 43859 := join (a:=192) (n:=32) (m:=61) (z:=(-64459)) (w:=108318) p6793x6_7 p6793x7_9
private theorem p6793x4_9 : Sum (page 6793) 128 157 63344 := join (a:=128) (n:=64) (m:=93) (z:=19485) (w:=43859) p6793x4_6 p6793x6_9
private theorem p6793x0_9 : Sum (page 6793) 0 285 48995 := join (a:=0) (n:=128) (m:=157) (z:=(-14349)) (w:=63344) p6793x0_4 p6793x4_9
private theorem r6793 : Mixed 6793 6794 := rect_one (certify (K:=504) (blocks:=285) (s:=398) (t:=48995) (by decide +kernel) s6793x0_3 p6793x0_9 (by decide +kernel))
private theorem g6793 : Mixed 6794 6803 := from_sparse (skip_interval (n:=9) (w:=0x2018401a02038101202) (by decide +kernel))
private theorem s6803x0_1 : Sum (candidate 6803) 1 192 (-2396) := checked (by decide +kernel)
private theorem s6803x1_2 : Sum (candidate 6803) 193 192 4838 := checked (by decide +kernel)
private theorem s6803x2_3 : Sum (candidate 6803) 385 119 (-2085) := checked (by decide +kernel)
private theorem s6803x1_3 : Sum (candidate 6803) 193 311 2753 := join (a:=193) (n:=192) (m:=119) (z:=4838) (w:=(-2085)) s6803x1_2 s6803x2_3
private theorem s6803x0_3 : Sum (candidate 6803) 1 503 357 := join (a:=1) (n:=192) (m:=311) (z:=(-2396)) (w:=2753) s6803x0_1 s6803x1_3
private theorem p6803x0_1 : Sum (page 6803) 0 32 135395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6803x1_2 : Sum (page 6803) 32 32 (-109038) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6803x0_2 : Sum (page 6803) 0 64 26357 := join (a:=0) (n:=32) (m:=32) (z:=135395) (w:=(-109038)) p6803x0_1 p6803x1_2
private theorem p6803x2_3 : Sum (page 6803) 64 32 (-139413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6803x3_4 : Sum (page 6803) 96 32 98837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6803x2_4 : Sum (page 6803) 64 64 (-40576) := join (a:=64) (n:=32) (m:=32) (z:=(-139413)) (w:=98837) p6803x2_3 p6803x3_4
private theorem p6803x0_4 : Sum (page 6803) 0 128 (-14219) := join (a:=0) (n:=64) (m:=64) (z:=26357) (w:=(-40576)) p6803x0_2 p6803x2_4
private theorem p6803x4_5 : Sum (page 6803) 128 32 14600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6803x5_6 : Sum (page 6803) 160 32 4733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6803x4_6 : Sum (page 6803) 128 64 19333 := join (a:=128) (n:=32) (m:=32) (z:=14600) (w:=4733) p6803x4_5 p6803x5_6
private theorem p6803x6_7 : Sum (page 6803) 192 32 (-64384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6803x7_8 : Sum (page 6803) 224 32 71000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6803x8_9 : Sum (page 6803) 256 29 37208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6803x7_9 : Sum (page 6803) 224 61 108208 := join (a:=224) (n:=32) (m:=29) (z:=71000) (w:=37208) p6803x7_8 p6803x8_9
private theorem p6803x6_9 : Sum (page 6803) 192 93 43824 := join (a:=192) (n:=32) (m:=61) (z:=(-64384)) (w:=108208) p6803x6_7 p6803x7_9
private theorem p6803x4_9 : Sum (page 6803) 128 157 63157 := join (a:=128) (n:=64) (m:=93) (z:=19333) (w:=43824) p6803x4_6 p6803x6_9
private theorem p6803x0_9 : Sum (page 6803) 0 285 48938 := join (a:=0) (n:=128) (m:=157) (z:=(-14219)) (w:=63157) p6803x0_4 p6803x4_9
private theorem r6803 : Mixed 6803 6804 := rect_one (certify (K:=503) (blocks:=285) (s:=357) (t:=48938) (by decide +kernel) s6803x0_3 p6803x0_9 (by decide +kernel))
private theorem g6803 : Mixed 6804 6823 := from_sparse (skip_interval (n:=19) (w:=0x82604018082220028081204188081608018080a04) (by decide +kernel))
private theorem s6823x0_1 : Sum (candidate 6823) 1 192 (-2312) := checked (by decide +kernel)
private theorem s6823x1_2 : Sum (candidate 6823) 193 192 4770 := checked (by decide +kernel)
private theorem s6823x2_3 : Sum (candidate 6823) 385 119 (-2139) := checked (by decide +kernel)
private theorem s6823x1_3 : Sum (candidate 6823) 193 311 2631 := join (a:=193) (n:=192) (m:=119) (z:=4770) (w:=(-2139)) s6823x1_2 s6823x2_3
private theorem s6823x0_3 : Sum (candidate 6823) 1 503 319 := join (a:=1) (n:=192) (m:=311) (z:=(-2312)) (w:=2631) s6823x0_1 s6823x1_3
private theorem p6823x0_1 : Sum (page 6823) 0 32 135050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6823x1_2 : Sum (page 6823) 32 32 (-108758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6823x0_2 : Sum (page 6823) 0 64 26292 := join (a:=0) (n:=32) (m:=32) (z:=135050) (w:=(-108758)) p6823x0_1 p6823x1_2
private theorem p6823x2_3 : Sum (page 6823) 64 32 (-139003) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6823x3_4 : Sum (page 6823) 96 32 98578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6823x2_4 : Sum (page 6823) 64 64 (-40425) := join (a:=64) (n:=32) (m:=32) (z:=(-139003)) (w:=98578) p6823x2_3 p6823x3_4
private theorem p6823x0_4 : Sum (page 6823) 0 128 (-14133) := join (a:=0) (n:=64) (m:=64) (z:=26292) (w:=(-40425)) p6823x0_2 p6823x2_4
private theorem p6823x4_5 : Sum (page 6823) 128 32 14626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6823x5_6 : Sum (page 6823) 160 32 4806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6823x4_6 : Sum (page 6823) 128 64 19432 := join (a:=128) (n:=32) (m:=32) (z:=14626) (w:=4806) p6823x4_5 p6823x5_6
private theorem p6823x6_7 : Sum (page 6823) 192 32 (-64239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6823x7_8 : Sum (page 6823) 224 32 70887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6823x8_9 : Sum (page 6823) 256 28 38035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6823x7_9 : Sum (page 6823) 224 60 108922 := join (a:=224) (n:=32) (m:=28) (z:=70887) (w:=38035) p6823x7_8 p6823x8_9
private theorem p6823x6_9 : Sum (page 6823) 192 92 44683 := join (a:=192) (n:=32) (m:=60) (z:=(-64239)) (w:=108922) p6823x6_7 p6823x7_9
private theorem p6823x4_9 : Sum (page 6823) 128 156 64115 := join (a:=128) (n:=64) (m:=92) (z:=19432) (w:=44683) p6823x4_6 p6823x6_9
private theorem p6823x0_9 : Sum (page 6823) 0 284 49982 := join (a:=0) (n:=128) (m:=156) (z:=(-14133)) (w:=64115) p6823x0_4 p6823x4_9
private theorem r6823 : Mixed 6823 6824 := rect_one (certify (K:=503) (blocks:=284) (s:=319) (t:=49982) (by decide +kernel) s6823x0_3 p6823x0_9 (by decide +kernel))
private theorem g6823 : Mixed 6824 6827 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s6827x0_1 : Sum (candidate 6827) 1 192 (-2221) := checked (by decide +kernel)
private theorem s6827x1_2 : Sum (candidate 6827) 193 192 4543 := checked (by decide +kernel)
private theorem s6827x2_3 : Sum (candidate 6827) 385 119 (-1936) := checked (by decide +kernel)
private theorem s6827x1_3 : Sum (candidate 6827) 193 311 2607 := join (a:=193) (n:=192) (m:=119) (z:=4543) (w:=(-1936)) s6827x1_2 s6827x2_3
private theorem s6827x0_3 : Sum (candidate 6827) 1 503 386 := join (a:=1) (n:=192) (m:=311) (z:=(-2221)) (w:=2607) s6827x0_1 s6827x1_3
private theorem p6827x0_1 : Sum (page 6827) 0 32 134951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6827x1_2 : Sum (page 6827) 32 32 (-108778) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6827x0_2 : Sum (page 6827) 0 64 26173 := join (a:=0) (n:=32) (m:=32) (z:=134951) (w:=(-108778)) p6827x0_1 p6827x1_2
private theorem p6827x2_3 : Sum (page 6827) 64 32 (-138897) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6827x3_4 : Sum (page 6827) 96 32 98543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6827x2_4 : Sum (page 6827) 64 64 (-40354) := join (a:=64) (n:=32) (m:=32) (z:=(-138897)) (w:=98543) p6827x2_3 p6827x3_4
private theorem p6827x0_4 : Sum (page 6827) 0 128 (-14181) := join (a:=0) (n:=64) (m:=64) (z:=26173) (w:=(-40354)) p6827x0_2 p6827x2_4
private theorem p6827x4_5 : Sum (page 6827) 128 32 14630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6827x5_6 : Sum (page 6827) 160 32 4746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6827x4_6 : Sum (page 6827) 128 64 19376 := join (a:=128) (n:=32) (m:=32) (z:=14630) (w:=4746) p6827x4_5 p6827x5_6
private theorem p6827x6_7 : Sum (page 6827) 192 32 (-64066) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6827x7_8 : Sum (page 6827) 224 32 70708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6827x8_9 : Sum (page 6827) 256 28 38078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6827x7_9 : Sum (page 6827) 224 60 108786 := join (a:=224) (n:=32) (m:=28) (z:=70708) (w:=38078) p6827x7_8 p6827x8_9
private theorem p6827x6_9 : Sum (page 6827) 192 92 44720 := join (a:=192) (n:=32) (m:=60) (z:=(-64066)) (w:=108786) p6827x6_7 p6827x7_9
private theorem p6827x4_9 : Sum (page 6827) 128 156 64096 := join (a:=128) (n:=64) (m:=92) (z:=19376) (w:=44720) p6827x4_6 p6827x6_9
private theorem p6827x0_9 : Sum (page 6827) 0 284 49915 := join (a:=0) (n:=128) (m:=156) (z:=(-14181)) (w:=64096) p6827x0_4 p6827x4_9
private theorem r6827 : Mixed 6827 6828 := rect_one (certify (K:=503) (blocks:=284) (s:=386) (t:=49915) (by decide +kernel) s6827x0_3 p6827x0_9 (by decide +kernel))
private theorem g6827 : Mixed 6828 6829 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s6829x0_1 : Sum (candidate 6829) 1 192 (-2325) := checked (by decide +kernel)
private theorem s6829x1_2 : Sum (candidate 6829) 193 192 4753 := checked (by decide +kernel)
private theorem s6829x2_3 : Sum (candidate 6829) 385 119 (-1913) := checked (by decide +kernel)
private theorem s6829x1_3 : Sum (candidate 6829) 193 311 2840 := join (a:=193) (n:=192) (m:=119) (z:=4753) (w:=(-1913)) s6829x1_2 s6829x2_3
private theorem s6829x0_3 : Sum (candidate 6829) 1 503 515 := join (a:=1) (n:=192) (m:=311) (z:=(-2325)) (w:=2840) s6829x0_1 s6829x1_3
private theorem p6829x0_1 : Sum (page 6829) 0 32 134899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6829x1_2 : Sum (page 6829) 32 32 (-108754) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6829x0_2 : Sum (page 6829) 0 64 26145 := join (a:=0) (n:=32) (m:=32) (z:=134899) (w:=(-108754)) p6829x0_1 p6829x1_2
private theorem p6829x2_3 : Sum (page 6829) 64 32 (-138833) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6829x3_4 : Sum (page 6829) 96 32 98464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6829x2_4 : Sum (page 6829) 64 64 (-40369) := join (a:=64) (n:=32) (m:=32) (z:=(-138833)) (w:=98464) p6829x2_3 p6829x3_4
private theorem p6829x0_4 : Sum (page 6829) 0 128 (-14224) := join (a:=0) (n:=64) (m:=64) (z:=26145) (w:=(-40369)) p6829x0_2 p6829x2_4
private theorem p6829x4_5 : Sum (page 6829) 128 32 14614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6829x5_6 : Sum (page 6829) 160 32 4731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6829x4_6 : Sum (page 6829) 128 64 19345 := join (a:=128) (n:=32) (m:=32) (z:=14614) (w:=4731) p6829x4_5 p6829x5_6
private theorem p6829x6_7 : Sum (page 6829) 192 32 (-64123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6829x7_8 : Sum (page 6829) 224 32 70739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6829x8_9 : Sum (page 6829) 256 28 38049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6829x7_9 : Sum (page 6829) 224 60 108788 := join (a:=224) (n:=32) (m:=28) (z:=70739) (w:=38049) p6829x7_8 p6829x8_9
private theorem p6829x6_9 : Sum (page 6829) 192 92 44665 := join (a:=192) (n:=32) (m:=60) (z:=(-64123)) (w:=108788) p6829x6_7 p6829x7_9
private theorem p6829x4_9 : Sum (page 6829) 128 156 64010 := join (a:=128) (n:=64) (m:=92) (z:=19345) (w:=44665) p6829x4_6 p6829x6_9
private theorem p6829x0_9 : Sum (page 6829) 0 284 49786 := join (a:=0) (n:=128) (m:=156) (z:=(-14224)) (w:=64010) p6829x0_4 p6829x4_9
private theorem r6829 : Mixed 6829 6830 := rect_one (certify (K:=503) (blocks:=284) (s:=515) (t:=49786) (by decide +kernel) s6829x0_3 p6829x0_9 (by decide +kernel))
private theorem g6829 : Mixed 6830 6833 := from_sparse (skip_interval (n:=3) (w:=0x403602) (by decide +kernel))
private theorem s6833x0_1 : Sum (candidate 6833) 1 192 (-2533) := checked (by decide +kernel)
private theorem s6833x1_2 : Sum (candidate 6833) 193 192 5033 := checked (by decide +kernel)
private theorem s6833x2_3 : Sum (candidate 6833) 385 119 (-1969) := checked (by decide +kernel)
private theorem s6833x1_3 : Sum (candidate 6833) 193 311 3064 := join (a:=193) (n:=192) (m:=119) (z:=5033) (w:=(-1969)) s6833x1_2 s6833x2_3
private theorem s6833x0_3 : Sum (candidate 6833) 1 503 531 := join (a:=1) (n:=192) (m:=311) (z:=(-2533)) (w:=3064) s6833x0_1 s6833x1_3
private theorem p6833x0_1 : Sum (page 6833) 0 32 134828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6833x1_2 : Sum (page 6833) 32 32 (-108687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6833x0_2 : Sum (page 6833) 0 64 26141 := join (a:=0) (n:=32) (m:=32) (z:=134828) (w:=(-108687)) p6833x0_1 p6833x1_2
private theorem p6833x2_3 : Sum (page 6833) 64 32 (-138734) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6833x3_4 : Sum (page 6833) 96 32 98420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6833x2_4 : Sum (page 6833) 64 64 (-40314) := join (a:=64) (n:=32) (m:=32) (z:=(-138734)) (w:=98420) p6833x2_3 p6833x3_4
private theorem p6833x0_4 : Sum (page 6833) 0 128 (-14173) := join (a:=0) (n:=64) (m:=64) (z:=26141) (w:=(-40314)) p6833x0_2 p6833x2_4
private theorem p6833x4_5 : Sum (page 6833) 128 32 14535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6833x5_6 : Sum (page 6833) 160 32 4707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6833x4_6 : Sum (page 6833) 128 64 19242 := join (a:=128) (n:=32) (m:=32) (z:=14535) (w:=4707) p6833x4_5 p6833x5_6
private theorem p6833x6_7 : Sum (page 6833) 192 32 (-64156) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6833x7_8 : Sum (page 6833) 224 32 70814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6833x8_9 : Sum (page 6833) 256 28 38043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6833x7_9 : Sum (page 6833) 224 60 108857 := join (a:=224) (n:=32) (m:=28) (z:=70814) (w:=38043) p6833x7_8 p6833x8_9
private theorem p6833x6_9 : Sum (page 6833) 192 92 44701 := join (a:=192) (n:=32) (m:=60) (z:=(-64156)) (w:=108857) p6833x6_7 p6833x7_9
private theorem p6833x4_9 : Sum (page 6833) 128 156 63943 := join (a:=128) (n:=64) (m:=92) (z:=19242) (w:=44701) p6833x4_6 p6833x6_9
private theorem p6833x0_9 : Sum (page 6833) 0 284 49770 := join (a:=0) (n:=128) (m:=156) (z:=(-14173)) (w:=63943) p6833x0_4 p6833x4_9
private theorem r6833 : Mixed 6833 6834 := rect_one (certify (K:=503) (blocks:=284) (s:=531) (t:=49770) (by decide +kernel) s6833x0_3 p6833x0_9 (by decide +kernel))
private theorem g6833 : Mixed 6834 6841 := from_sparse (skip_interval (n:=7) (w:=0x200e02018100a02) (by decide +kernel))
private theorem s6841x0_1 : Sum (candidate 6841) 1 192 (-2291) := checked (by decide +kernel)
private theorem s6841x1_2 : Sum (candidate 6841) 193 192 4720 := checked (by decide +kernel)
private theorem s6841x2_3 : Sum (candidate 6841) 385 118 (-1985) := checked (by decide +kernel)
private theorem s6841x1_3 : Sum (candidate 6841) 193 310 2735 := join (a:=193) (n:=192) (m:=118) (z:=4720) (w:=(-1985)) s6841x1_2 s6841x2_3
private theorem s6841x0_3 : Sum (candidate 6841) 1 502 444 := join (a:=1) (n:=192) (m:=310) (z:=(-2291)) (w:=2735) s6841x0_1 s6841x1_3
private theorem p6841x0_1 : Sum (page 6841) 0 32 134592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6841x1_2 : Sum (page 6841) 32 32 (-108496) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6841x0_2 : Sum (page 6841) 0 64 26096 := join (a:=0) (n:=32) (m:=32) (z:=134592) (w:=(-108496)) p6841x0_1 p6841x1_2
private theorem p6841x2_3 : Sum (page 6841) 64 32 (-138589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6841x3_4 : Sum (page 6841) 96 32 98333 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6841x2_4 : Sum (page 6841) 64 64 (-40256) := join (a:=64) (n:=32) (m:=32) (z:=(-138589)) (w:=98333) p6841x2_3 p6841x3_4
private theorem p6841x0_4 : Sum (page 6841) 0 128 (-14160) := join (a:=0) (n:=64) (m:=64) (z:=26096) (w:=(-40256)) p6841x0_2 p6841x2_4
private theorem p6841x4_5 : Sum (page 6841) 128 32 14613 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6841x5_6 : Sum (page 6841) 160 32 4741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6841x4_6 : Sum (page 6841) 128 64 19354 := join (a:=128) (n:=32) (m:=32) (z:=14613) (w:=4741) p6841x4_5 p6841x5_6
private theorem p6841x6_7 : Sum (page 6841) 192 32 (-64035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6841x7_8 : Sum (page 6841) 224 32 70596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6841x8_9 : Sum (page 6841) 256 28 38002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6841x7_9 : Sum (page 6841) 224 60 108598 := join (a:=224) (n:=32) (m:=28) (z:=70596) (w:=38002) p6841x7_8 p6841x8_9
private theorem p6841x6_9 : Sum (page 6841) 192 92 44563 := join (a:=192) (n:=32) (m:=60) (z:=(-64035)) (w:=108598) p6841x6_7 p6841x7_9
private theorem p6841x4_9 : Sum (page 6841) 128 156 63917 := join (a:=128) (n:=64) (m:=92) (z:=19354) (w:=44563) p6841x4_6 p6841x6_9
private theorem p6841x0_9 : Sum (page 6841) 0 284 49757 := join (a:=0) (n:=128) (m:=156) (z:=(-14160)) (w:=63917) p6841x0_4 p6841x4_9
private theorem r6841 : Mixed 6841 6842 := rect_one (certify (K:=502) (blocks:=284) (s:=444) (t:=49757) (by decide +kernel) s6841x0_3 p6841x0_9 (by decide +kernel))
private theorem g6841 : Mixed 6842 6857 := from_sparse (skip_interval (n:=15) (w:=0x200602038101a02049005202028100602) (by decide +kernel))
private theorem s6857x0_1 : Sum (candidate 6857) 1 192 (-2443) := checked (by decide +kernel)
private theorem s6857x1_2 : Sum (candidate 6857) 193 192 4812 := checked (by decide +kernel)
private theorem s6857x2_3 : Sum (candidate 6857) 385 117 (-2059) := checked (by decide +kernel)
private theorem s6857x1_3 : Sum (candidate 6857) 193 309 2753 := join (a:=193) (n:=192) (m:=117) (z:=4812) (w:=(-2059)) s6857x1_2 s6857x2_3
private theorem s6857x0_3 : Sum (candidate 6857) 1 501 310 := join (a:=1) (n:=192) (m:=309) (z:=(-2443)) (w:=2753) s6857x0_1 s6857x1_3
private theorem p6857x0_1 : Sum (page 6857) 0 32 134303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6857x1_2 : Sum (page 6857) 32 32 (-108255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6857x0_2 : Sum (page 6857) 0 64 26048 := join (a:=0) (n:=32) (m:=32) (z:=134303) (w:=(-108255)) p6857x0_1 p6857x1_2
private theorem p6857x2_3 : Sum (page 6857) 64 32 (-138262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6857x3_4 : Sum (page 6857) 96 32 98110 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6857x2_4 : Sum (page 6857) 64 64 (-40152) := join (a:=64) (n:=32) (m:=32) (z:=(-138262)) (w:=98110) p6857x2_3 p6857x3_4
private theorem p6857x0_4 : Sum (page 6857) 0 128 (-14104) := join (a:=0) (n:=64) (m:=64) (z:=26048) (w:=(-40152)) p6857x0_2 p6857x2_4
private theorem p6857x4_5 : Sum (page 6857) 128 32 14642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6857x5_6 : Sum (page 6857) 160 32 4684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6857x4_6 : Sum (page 6857) 128 64 19326 := join (a:=128) (n:=32) (m:=32) (z:=14642) (w:=4684) p6857x4_5 p6857x5_6
private theorem p6857x6_7 : Sum (page 6857) 192 32 (-63822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6857x7_8 : Sum (page 6857) 224 32 70530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6857x8_9 : Sum (page 6857) 256 28 37861 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6857x7_9 : Sum (page 6857) 224 60 108391 := join (a:=224) (n:=32) (m:=28) (z:=70530) (w:=37861) p6857x7_8 p6857x8_9
private theorem p6857x6_9 : Sum (page 6857) 192 92 44569 := join (a:=192) (n:=32) (m:=60) (z:=(-63822)) (w:=108391) p6857x6_7 p6857x7_9
private theorem p6857x4_9 : Sum (page 6857) 128 156 63895 := join (a:=128) (n:=64) (m:=92) (z:=19326) (w:=44569) p6857x4_6 p6857x6_9
private theorem p6857x0_9 : Sum (page 6857) 0 284 49791 := join (a:=0) (n:=128) (m:=156) (z:=(-14104)) (w:=63895) p6857x0_4 p6857x4_9
private theorem r6857 : Mixed 6857 6858 := rect_one (certify (K:=501) (blocks:=284) (s:=310) (t:=49791) (by decide +kernel) s6857x0_3 p6857x0_9 (by decide +kernel))
private theorem g6857 : Mixed 6858 6859 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s6859x0_1 : Sum (candidate 6859) 1 192 (-2395) := checked (by decide +kernel)
private theorem s6859x1_2 : Sum (candidate 6859) 193 192 4688 := checked (by decide +kernel)
private theorem s6859x2_3 : Sum (candidate 6859) 385 119 (-1678) := checked (by decide +kernel)
private theorem s6859x1_3 : Sum (candidate 6859) 193 311 3010 := join (a:=193) (n:=192) (m:=119) (z:=4688) (w:=(-1678)) s6859x1_2 s6859x2_3
private theorem s6859x0_3 : Sum (candidate 6859) 1 503 615 := join (a:=1) (n:=192) (m:=311) (z:=(-2395)) (w:=3010) s6859x0_1 s6859x1_3
private theorem p6859x0_1 : Sum (page 6859) 0 32 134330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6859x1_2 : Sum (page 6859) 32 32 (-108255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6859x0_2 : Sum (page 6859) 0 64 26075 := join (a:=0) (n:=32) (m:=32) (z:=134330) (w:=(-108255)) p6859x0_1 p6859x1_2
private theorem p6859x2_3 : Sum (page 6859) 64 32 (-138338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6859x3_4 : Sum (page 6859) 96 32 98039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6859x2_4 : Sum (page 6859) 64 64 (-40299) := join (a:=64) (n:=32) (m:=32) (z:=(-138338)) (w:=98039) p6859x2_3 p6859x3_4
private theorem p6859x0_4 : Sum (page 6859) 0 128 (-14224) := join (a:=0) (n:=64) (m:=64) (z:=26075) (w:=(-40299)) p6859x0_2 p6859x2_4
private theorem p6859x4_5 : Sum (page 6859) 128 32 14553 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6859x5_6 : Sum (page 6859) 160 32 4728 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6859x4_6 : Sum (page 6859) 128 64 19281 := join (a:=128) (n:=32) (m:=32) (z:=14553) (w:=4728) p6859x4_5 p6859x5_6
private theorem p6859x6_7 : Sum (page 6859) 192 32 (-63765) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6859x7_8 : Sum (page 6859) 224 32 70488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6859x8_9 : Sum (page 6859) 256 27 41930 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6859x7_9 : Sum (page 6859) 224 59 112418 := join (a:=224) (n:=32) (m:=27) (z:=70488) (w:=41930) p6859x7_8 p6859x8_9
private theorem p6859x6_9 : Sum (page 6859) 192 91 48653 := join (a:=192) (n:=32) (m:=59) (z:=(-63765)) (w:=112418) p6859x6_7 p6859x7_9
private theorem p6859x4_9 : Sum (page 6859) 128 155 67934 := join (a:=128) (n:=64) (m:=91) (z:=19281) (w:=48653) p6859x4_6 p6859x6_9
private theorem p6859x0_9 : Sum (page 6859) 0 283 53710 := join (a:=0) (n:=128) (m:=155) (z:=(-14224)) (w:=67934) p6859x0_4 p6859x4_9
private theorem r6859 : Mixed 6859 6860 := rect_one (certify (K:=503) (blocks:=283) (s:=615) (t:=53710) (by decide +kernel) s6859x0_3 p6859x0_9 (by decide +kernel))
private theorem g6859 : Mixed 6860 6863 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s6863x0_1 : Sum (candidate 6863) 1 192 (-2298) := checked (by decide +kernel)
private theorem s6863x1_2 : Sum (candidate 6863) 193 192 4728 := checked (by decide +kernel)
private theorem s6863x2_3 : Sum (candidate 6863) 385 118 (-1856) := checked (by decide +kernel)
private theorem s6863x1_3 : Sum (candidate 6863) 193 310 2872 := join (a:=193) (n:=192) (m:=118) (z:=4728) (w:=(-1856)) s6863x1_2 s6863x2_3
private theorem s6863x0_3 : Sum (candidate 6863) 1 502 574 := join (a:=1) (n:=192) (m:=310) (z:=(-2298)) (w:=2872) s6863x0_1 s6863x1_3
private theorem p6863x0_1 : Sum (page 6863) 0 32 134236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6863x1_2 : Sum (page 6863) 32 32 (-108148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6863x0_2 : Sum (page 6863) 0 64 26088 := join (a:=0) (n:=32) (m:=32) (z:=134236) (w:=(-108148)) p6863x0_1 p6863x1_2
private theorem p6863x2_3 : Sum (page 6863) 64 32 (-138150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6863x3_4 : Sum (page 6863) 96 32 98018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6863x2_4 : Sum (page 6863) 64 64 (-40132) := join (a:=64) (n:=32) (m:=32) (z:=(-138150)) (w:=98018) p6863x2_3 p6863x3_4
private theorem p6863x0_4 : Sum (page 6863) 0 128 (-14044) := join (a:=0) (n:=64) (m:=64) (z:=26088) (w:=(-40132)) p6863x0_2 p6863x2_4
private theorem p6863x4_5 : Sum (page 6863) 128 32 14585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6863x5_6 : Sum (page 6863) 160 32 4790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6863x4_6 : Sum (page 6863) 128 64 19375 := join (a:=128) (n:=32) (m:=32) (z:=14585) (w:=4790) p6863x4_5 p6863x5_6
private theorem p6863x6_7 : Sum (page 6863) 192 32 (-63891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6863x7_8 : Sum (page 6863) 224 32 70331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6863x8_9 : Sum (page 6863) 256 27 41872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6863x7_9 : Sum (page 6863) 224 59 112203 := join (a:=224) (n:=32) (m:=27) (z:=70331) (w:=41872) p6863x7_8 p6863x8_9
private theorem p6863x6_9 : Sum (page 6863) 192 91 48312 := join (a:=192) (n:=32) (m:=59) (z:=(-63891)) (w:=112203) p6863x6_7 p6863x7_9
private theorem p6863x4_9 : Sum (page 6863) 128 155 67687 := join (a:=128) (n:=64) (m:=91) (z:=19375) (w:=48312) p6863x4_6 p6863x6_9
private theorem p6863x0_9 : Sum (page 6863) 0 283 53643 := join (a:=0) (n:=128) (m:=155) (z:=(-14044)) (w:=67687) p6863x0_4 p6863x4_9
private theorem r6863 : Mixed 6863 6864 := rect_one (certify (K:=502) (blocks:=283) (s:=574) (t:=53643) (by decide +kernel) s6863x0_3 p6863x0_9 (by decide +kernel))
private theorem g6863 : Mixed 6864 6869 := from_sparse (skip_interval (n:=5) (w:=0x4048080a10) (by decide +kernel))
private theorem s6869x0_1 : Sum (candidate 6869) 1 192 (-1960) := checked (by decide +kernel)
private theorem s6869x1_2 : Sum (candidate 6869) 193 192 4382 := checked (by decide +kernel)
private theorem s6869x2_3 : Sum (candidate 6869) 385 118 (-1966) := checked (by decide +kernel)
private theorem s6869x1_3 : Sum (candidate 6869) 193 310 2416 := join (a:=193) (n:=192) (m:=118) (z:=4382) (w:=(-1966)) s6869x1_2 s6869x2_3
private theorem s6869x0_3 : Sum (candidate 6869) 1 502 456 := join (a:=1) (n:=192) (m:=310) (z:=(-1960)) (w:=2416) s6869x0_1 s6869x1_3
private theorem p6869x0_1 : Sum (page 6869) 0 32 134100 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6869x1_2 : Sum (page 6869) 32 32 (-108054) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6869x0_2 : Sum (page 6869) 0 64 26046 := join (a:=0) (n:=32) (m:=32) (z:=134100) (w:=(-108054)) p6869x0_1 p6869x1_2
private theorem p6869x2_3 : Sum (page 6869) 64 32 (-138087) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6869x3_4 : Sum (page 6869) 96 32 97917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6869x2_4 : Sum (page 6869) 64 64 (-40170) := join (a:=64) (n:=32) (m:=32) (z:=(-138087)) (w:=97917) p6869x2_3 p6869x3_4
private theorem p6869x0_4 : Sum (page 6869) 0 128 (-14124) := join (a:=0) (n:=64) (m:=64) (z:=26046) (w:=(-40170)) p6869x0_2 p6869x2_4
private theorem p6869x4_5 : Sum (page 6869) 128 32 14617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6869x5_6 : Sum (page 6869) 160 32 4709 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6869x4_6 : Sum (page 6869) 128 64 19326 := join (a:=128) (n:=32) (m:=32) (z:=14617) (w:=4709) p6869x4_5 p6869x5_6
private theorem p6869x6_7 : Sum (page 6869) 192 32 (-63683) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6869x7_8 : Sum (page 6869) 224 32 70389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6869x8_9 : Sum (page 6869) 256 27 41853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6869x7_9 : Sum (page 6869) 224 59 112242 := join (a:=224) (n:=32) (m:=27) (z:=70389) (w:=41853) p6869x7_8 p6869x8_9
private theorem p6869x6_9 : Sum (page 6869) 192 91 48559 := join (a:=192) (n:=32) (m:=59) (z:=(-63683)) (w:=112242) p6869x6_7 p6869x7_9
private theorem p6869x4_9 : Sum (page 6869) 128 155 67885 := join (a:=128) (n:=64) (m:=91) (z:=19326) (w:=48559) p6869x4_6 p6869x6_9
private theorem p6869x0_9 : Sum (page 6869) 0 283 53761 := join (a:=0) (n:=128) (m:=155) (z:=(-14124)) (w:=67885) p6869x0_4 p6869x4_9
private theorem r6869 : Mixed 6869 6870 := rect_one (certify (K:=502) (blocks:=283) (s:=456) (t:=53761) (by decide +kernel) s6869x0_3 p6869x0_9 (by decide +kernel))
private theorem g6869 : Mixed 6870 6871 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s6871x0_1 : Sum (candidate 6871) 1 192 (-2051) := checked (by decide +kernel)
private theorem s6871x1_2 : Sum (candidate 6871) 193 192 4446 := checked (by decide +kernel)
private theorem s6871x2_3 : Sum (candidate 6871) 385 118 (-1915) := checked (by decide +kernel)
private theorem s6871x1_3 : Sum (candidate 6871) 193 310 2531 := join (a:=193) (n:=192) (m:=118) (z:=4446) (w:=(-1915)) s6871x1_2 s6871x2_3
private theorem s6871x0_3 : Sum (candidate 6871) 1 502 480 := join (a:=1) (n:=192) (m:=310) (z:=(-2051)) (w:=2531) s6871x0_1 s6871x1_3
private theorem p6871x0_1 : Sum (page 6871) 0 32 134068 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6871x1_2 : Sum (page 6871) 32 32 (-108016) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6871x0_2 : Sum (page 6871) 0 64 26052 := join (a:=0) (n:=32) (m:=32) (z:=134068) (w:=(-108016)) p6871x0_1 p6871x1_2
private theorem p6871x2_3 : Sum (page 6871) 64 32 (-137998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6871x3_4 : Sum (page 6871) 96 32 97900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6871x2_4 : Sum (page 6871) 64 64 (-40098) := join (a:=64) (n:=32) (m:=32) (z:=(-137998)) (w:=97900) p6871x2_3 p6871x3_4
private theorem p6871x0_4 : Sum (page 6871) 0 128 (-14046) := join (a:=0) (n:=64) (m:=64) (z:=26052) (w:=(-40098)) p6871x0_2 p6871x2_4
private theorem p6871x4_5 : Sum (page 6871) 128 32 14563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6871x5_6 : Sum (page 6871) 160 32 4799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6871x4_6 : Sum (page 6871) 128 64 19362 := join (a:=128) (n:=32) (m:=32) (z:=14563) (w:=4799) p6871x4_5 p6871x5_6
private theorem p6871x6_7 : Sum (page 6871) 192 32 (-63773) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6871x7_8 : Sum (page 6871) 224 32 70345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6871x8_9 : Sum (page 6871) 256 27 41849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6871x7_9 : Sum (page 6871) 224 59 112194 := join (a:=224) (n:=32) (m:=27) (z:=70345) (w:=41849) p6871x7_8 p6871x8_9
private theorem p6871x6_9 : Sum (page 6871) 192 91 48421 := join (a:=192) (n:=32) (m:=59) (z:=(-63773)) (w:=112194) p6871x6_7 p6871x7_9
private theorem p6871x4_9 : Sum (page 6871) 128 155 67783 := join (a:=128) (n:=64) (m:=91) (z:=19362) (w:=48421) p6871x4_6 p6871x6_9
private theorem p6871x0_9 : Sum (page 6871) 0 283 53737 := join (a:=0) (n:=128) (m:=155) (z:=(-14046)) (w:=67783) p6871x0_4 p6871x4_9
private theorem r6871 : Mixed 6871 6872 := rect_one (certify (K:=502) (blocks:=283) (s:=480) (t:=53737) (by decide +kernel) s6871x0_3 p6871x0_9 (by decide +kernel))
private theorem g6871 : Mixed 6872 6883 := from_sparse (skip_interval (n:=11) (w:=0x80e20018081a04058080608) (by decide +kernel))
private theorem s6883x0_1 : Sum (candidate 6883) 1 192 (-2159) := checked (by decide +kernel)
private theorem s6883x1_2 : Sum (candidate 6883) 193 192 4842 := checked (by decide +kernel)
private theorem s6883x2_3 : Sum (candidate 6883) 385 117 (-1933) := checked (by decide +kernel)
private theorem s6883x1_3 : Sum (candidate 6883) 193 309 2909 := join (a:=193) (n:=192) (m:=117) (z:=4842) (w:=(-1933)) s6883x1_2 s6883x2_3
private theorem s6883x0_3 : Sum (candidate 6883) 1 501 750 := join (a:=1) (n:=192) (m:=309) (z:=(-2159)) (w:=2909) s6883x0_1 s6883x1_3
private theorem p6883x0_1 : Sum (page 6883) 0 32 133804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6883x1_2 : Sum (page 6883) 32 32 (-107813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6883x0_2 : Sum (page 6883) 0 64 25991 := join (a:=0) (n:=32) (m:=32) (z:=133804) (w:=(-107813)) p6883x0_1 p6883x1_2
private theorem p6883x2_3 : Sum (page 6883) 64 32 (-137762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6883x3_4 : Sum (page 6883) 96 32 97689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6883x2_4 : Sum (page 6883) 64 64 (-40073) := join (a:=64) (n:=32) (m:=32) (z:=(-137762)) (w:=97689) p6883x2_3 p6883x3_4
private theorem p6883x0_4 : Sum (page 6883) 0 128 (-14082) := join (a:=0) (n:=64) (m:=64) (z:=25991) (w:=(-40073)) p6883x0_2 p6883x2_4
private theorem p6883x4_5 : Sum (page 6883) 128 32 14512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6883x5_6 : Sum (page 6883) 160 32 4650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6883x4_6 : Sum (page 6883) 128 64 19162 := join (a:=128) (n:=32) (m:=32) (z:=14512) (w:=4650) p6883x4_5 p6883x5_6
private theorem p6883x6_7 : Sum (page 6883) 192 32 (-63676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6883x7_8 : Sum (page 6883) 224 32 70201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6883x8_9 : Sum (page 6883) 256 27 41754 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6883x7_9 : Sum (page 6883) 224 59 111955 := join (a:=224) (n:=32) (m:=27) (z:=70201) (w:=41754) p6883x7_8 p6883x8_9
private theorem p6883x6_9 : Sum (page 6883) 192 91 48279 := join (a:=192) (n:=32) (m:=59) (z:=(-63676)) (w:=111955) p6883x6_7 p6883x7_9
private theorem p6883x4_9 : Sum (page 6883) 128 155 67441 := join (a:=128) (n:=64) (m:=91) (z:=19162) (w:=48279) p6883x4_6 p6883x6_9
private theorem p6883x0_9 : Sum (page 6883) 0 283 53359 := join (a:=0) (n:=128) (m:=155) (z:=(-14082)) (w:=67441) p6883x0_4 p6883x4_9
private theorem r6883 : Mixed 6883 6884 := rect_one (certify (K:=501) (blocks:=283) (s:=750) (t:=53359) (by decide +kernel) s6883x0_3 p6883x0_9 (by decide +kernel))
private theorem g6883 : Mixed 6884 6889 := from_sparse (skip_interval (n:=5) (w:=0x823808a204) (by decide +kernel))
private theorem s6889x0_1 : Sum (candidate 6889) 1 192 (-2246) := checked (by decide +kernel)
private theorem s6889x1_2 : Sum (candidate 6889) 193 192 4621 := checked (by decide +kernel)
private theorem s6889x2_3 : Sum (candidate 6889) 385 116 (-2005) := checked (by decide +kernel)
private theorem s6889x1_3 : Sum (candidate 6889) 193 308 2616 := join (a:=193) (n:=192) (m:=116) (z:=4621) (w:=(-2005)) s6889x1_2 s6889x2_3
private theorem s6889x0_3 : Sum (candidate 6889) 1 500 370 := join (a:=1) (n:=192) (m:=308) (z:=(-2246)) (w:=2616) s6889x0_1 s6889x1_3
private theorem p6889x0_1 : Sum (page 6889) 0 32 133719 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6889x1_2 : Sum (page 6889) 32 32 (-107774) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6889x0_2 : Sum (page 6889) 0 64 25945 := join (a:=0) (n:=32) (m:=32) (z:=133719) (w:=(-107774)) p6889x0_1 p6889x1_2
private theorem p6889x2_3 : Sum (page 6889) 64 32 (-137613) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6889x3_4 : Sum (page 6889) 96 32 97658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6889x2_4 : Sum (page 6889) 64 64 (-39955) := join (a:=64) (n:=32) (m:=32) (z:=(-137613)) (w:=97658) p6889x2_3 p6889x3_4
private theorem p6889x0_4 : Sum (page 6889) 0 128 (-14010) := join (a:=0) (n:=64) (m:=64) (z:=25945) (w:=(-39955)) p6889x0_2 p6889x2_4
private theorem p6889x4_5 : Sum (page 6889) 128 32 14471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6889x5_6 : Sum (page 6889) 160 32 4734 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6889x4_6 : Sum (page 6889) 128 64 19205 := join (a:=128) (n:=32) (m:=32) (z:=14471) (w:=4734) p6889x4_5 p6889x5_6
private theorem p6889x6_7 : Sum (page 6889) 192 32 (-63497) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6889x7_8 : Sum (page 6889) 224 32 70217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6889x8_9 : Sum (page 6889) 256 27 41716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6889x7_9 : Sum (page 6889) 224 59 111933 := join (a:=224) (n:=32) (m:=27) (z:=70217) (w:=41716) p6889x7_8 p6889x8_9
private theorem p6889x6_9 : Sum (page 6889) 192 91 48436 := join (a:=192) (n:=32) (m:=59) (z:=(-63497)) (w:=111933) p6889x6_7 p6889x7_9
private theorem p6889x4_9 : Sum (page 6889) 128 155 67641 := join (a:=128) (n:=64) (m:=91) (z:=19205) (w:=48436) p6889x4_6 p6889x6_9
private theorem p6889x0_9 : Sum (page 6889) 0 283 53631 := join (a:=0) (n:=128) (m:=155) (z:=(-14010)) (w:=67641) p6889x0_4 p6889x4_9
private theorem r6889 : Mixed 6889 6890 := rect_one (certify (K:=500) (blocks:=283) (s:=370) (t:=53631) (by decide +kernel) s6889x0_3 p6889x0_9 (by decide +kernel))
private theorem g6889 : Mixed 6890 6899 := from_sparse (skip_interval (n:=9) (w:=0x2018400a021e8100602) (by decide +kernel))
private theorem s6899x0_1 : Sum (candidate 6899) 1 192 (-2028) := checked (by decide +kernel)
private theorem s6899x1_2 : Sum (candidate 6899) 193 192 4519 := checked (by decide +kernel)
private theorem s6899x2_3 : Sum (candidate 6899) 385 116 (-1948) := checked (by decide +kernel)
private theorem s6899x1_3 : Sum (candidate 6899) 193 308 2571 := join (a:=193) (n:=192) (m:=116) (z:=4519) (w:=(-1948)) s6899x1_2 s6899x2_3
private theorem s6899x0_3 : Sum (candidate 6899) 1 500 543 := join (a:=1) (n:=192) (m:=308) (z:=(-2028)) (w:=2571) s6899x0_1 s6899x1_3
private theorem p6899x0_1 : Sum (page 6899) 0 32 133526 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6899x1_2 : Sum (page 6899) 32 32 (-107607) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6899x0_2 : Sum (page 6899) 0 64 25919 := join (a:=0) (n:=32) (m:=32) (z:=133526) (w:=(-107607)) p6899x0_1 p6899x1_2
private theorem p6899x2_3 : Sum (page 6899) 64 32 (-137449) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6899x3_4 : Sum (page 6899) 96 32 97472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6899x2_4 : Sum (page 6899) 64 64 (-39977) := join (a:=64) (n:=32) (m:=32) (z:=(-137449)) (w:=97472) p6899x2_3 p6899x3_4
private theorem p6899x0_4 : Sum (page 6899) 0 128 (-14058) := join (a:=0) (n:=64) (m:=64) (z:=25919) (w:=(-39977)) p6899x0_2 p6899x2_4
private theorem p6899x4_5 : Sum (page 6899) 128 32 14463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6899x5_6 : Sum (page 6899) 160 32 4745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6899x4_6 : Sum (page 6899) 128 64 19208 := join (a:=128) (n:=32) (m:=32) (z:=14463) (w:=4745) p6899x4_5 p6899x5_6
private theorem p6899x6_7 : Sum (page 6899) 192 32 (-63436) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6899x7_8 : Sum (page 6899) 224 32 70058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6899x8_9 : Sum (page 6899) 256 27 41686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6899x7_9 : Sum (page 6899) 224 59 111744 := join (a:=224) (n:=32) (m:=27) (z:=70058) (w:=41686) p6899x7_8 p6899x8_9
private theorem p6899x6_9 : Sum (page 6899) 192 91 48308 := join (a:=192) (n:=32) (m:=59) (z:=(-63436)) (w:=111744) p6899x6_7 p6899x7_9
private theorem p6899x4_9 : Sum (page 6899) 128 155 67516 := join (a:=128) (n:=64) (m:=91) (z:=19208) (w:=48308) p6899x4_6 p6899x6_9
private theorem p6899x0_9 : Sum (page 6899) 0 283 53458 := join (a:=0) (n:=128) (m:=155) (z:=(-14058)) (w:=67516) p6899x0_4 p6899x4_9
private theorem r6899 : Mixed 6899 6900 := rect_one (certify (K:=500) (blocks:=283) (s:=543) (t:=53458) (by decide +kernel) s6899x0_3 p6899x0_9 (by decide +kernel))
private theorem g6899 : Mixed 6900 6907 := from_sparse (skip_interval (n:=7) (w:=0x80a08048088604) (by decide +kernel))
private theorem s6907x0_1 : Sum (candidate 6907) 1 192 (-2175) := checked (by decide +kernel)
private theorem s6907x1_2 : Sum (candidate 6907) 193 192 4404 := checked (by decide +kernel)
private theorem s6907x2_3 : Sum (candidate 6907) 385 117 (-1565) := checked (by decide +kernel)
private theorem s6907x1_3 : Sum (candidate 6907) 193 309 2839 := join (a:=193) (n:=192) (m:=117) (z:=4404) (w:=(-1565)) s6907x1_2 s6907x2_3
private theorem s6907x0_3 : Sum (candidate 6907) 1 501 664 := join (a:=1) (n:=192) (m:=309) (z:=(-2175)) (w:=2839) s6907x0_1 s6907x1_3
private theorem p6907x0_1 : Sum (page 6907) 0 32 133390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6907x1_2 : Sum (page 6907) 32 32 (-107467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6907x0_2 : Sum (page 6907) 0 64 25923 := join (a:=0) (n:=32) (m:=32) (z:=133390) (w:=(-107467)) p6907x0_1 p6907x1_2
private theorem p6907x2_3 : Sum (page 6907) 64 32 (-137330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6907x3_4 : Sum (page 6907) 96 32 97403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6907x2_4 : Sum (page 6907) 64 64 (-39927) := join (a:=64) (n:=32) (m:=32) (z:=(-137330)) (w:=97403) p6907x2_3 p6907x3_4
private theorem p6907x0_4 : Sum (page 6907) 0 128 (-14004) := join (a:=0) (n:=64) (m:=64) (z:=25923) (w:=(-39927)) p6907x0_2 p6907x2_4
private theorem p6907x4_5 : Sum (page 6907) 128 32 14470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6907x5_6 : Sum (page 6907) 160 32 4768 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6907x4_6 : Sum (page 6907) 128 64 19238 := join (a:=128) (n:=32) (m:=32) (z:=14470) (w:=4768) p6907x4_5 p6907x5_6
private theorem p6907x6_7 : Sum (page 6907) 192 32 (-63392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6907x7_8 : Sum (page 6907) 224 32 70016 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6907x8_9 : Sum (page 6907) 256 26 46597 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6907x7_9 : Sum (page 6907) 224 58 116613 := join (a:=224) (n:=32) (m:=26) (z:=70016) (w:=46597) p6907x7_8 p6907x8_9
private theorem p6907x6_9 : Sum (page 6907) 192 90 53221 := join (a:=192) (n:=32) (m:=58) (z:=(-63392)) (w:=116613) p6907x6_7 p6907x7_9
private theorem p6907x4_9 : Sum (page 6907) 128 154 72459 := join (a:=128) (n:=64) (m:=90) (z:=19238) (w:=53221) p6907x4_6 p6907x6_9
private theorem p6907x0_9 : Sum (page 6907) 0 282 58455 := join (a:=0) (n:=128) (m:=154) (z:=(-14004)) (w:=72459) p6907x0_4 p6907x4_9
private theorem r6907 : Mixed 6907 6908 := rect_one (certify (K:=501) (blocks:=282) (s:=664) (t:=58455) (by decide +kernel) s6907x0_3 p6907x0_9 (by decide +kernel))
private theorem g6907 : Mixed 6908 6911 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s6911x0_1 : Sum (candidate 6911) 1 192 (-2213) := checked (by decide +kernel)
private theorem s6911x1_2 : Sum (candidate 6911) 193 192 4624 := checked (by decide +kernel)
private theorem s6911x2_3 : Sum (candidate 6911) 385 117 (-1522) := checked (by decide +kernel)
private theorem s6911x1_3 : Sum (candidate 6911) 193 309 3102 := join (a:=193) (n:=192) (m:=117) (z:=4624) (w:=(-1522)) s6911x1_2 s6911x2_3
private theorem s6911x0_3 : Sum (candidate 6911) 1 501 889 := join (a:=1) (n:=192) (m:=309) (z:=(-2213)) (w:=3102) s6911x0_1 s6911x1_3
private theorem p6911x0_1 : Sum (page 6911) 0 32 133344 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6911x1_2 : Sum (page 6911) 32 32 (-107397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6911x0_2 : Sum (page 6911) 0 64 25947 := join (a:=0) (n:=32) (m:=32) (z:=133344) (w:=(-107397)) p6911x0_1 p6911x1_2
private theorem p6911x2_3 : Sum (page 6911) 64 32 (-137262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6911x3_4 : Sum (page 6911) 96 32 97310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6911x2_4 : Sum (page 6911) 64 64 (-39952) := join (a:=64) (n:=32) (m:=32) (z:=(-137262)) (w:=97310) p6911x2_3 p6911x3_4
private theorem p6911x0_4 : Sum (page 6911) 0 128 (-14005) := join (a:=0) (n:=64) (m:=64) (z:=25947) (w:=(-39952)) p6911x0_2 p6911x2_4
private theorem p6911x4_5 : Sum (page 6911) 128 32 14444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6911x5_6 : Sum (page 6911) 160 32 4632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6911x4_6 : Sum (page 6911) 128 64 19076 := join (a:=128) (n:=32) (m:=32) (z:=14444) (w:=4632) p6911x4_5 p6911x5_6
private theorem p6911x6_7 : Sum (page 6911) 192 32 (-63386) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6911x7_8 : Sum (page 6911) 224 32 69963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6911x8_9 : Sum (page 6911) 256 26 46582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6911x7_9 : Sum (page 6911) 224 58 116545 := join (a:=224) (n:=32) (m:=26) (z:=69963) (w:=46582) p6911x7_8 p6911x8_9
private theorem p6911x6_9 : Sum (page 6911) 192 90 53159 := join (a:=192) (n:=32) (m:=58) (z:=(-63386)) (w:=116545) p6911x6_7 p6911x7_9
private theorem p6911x4_9 : Sum (page 6911) 128 154 72235 := join (a:=128) (n:=64) (m:=90) (z:=19076) (w:=53159) p6911x4_6 p6911x6_9
private theorem p6911x0_9 : Sum (page 6911) 0 282 58230 := join (a:=0) (n:=128) (m:=154) (z:=(-14005)) (w:=72235) p6911x0_4 p6911x4_9
private theorem r6911 : Mixed 6911 6912 := rect_one (certify (K:=501) (blocks:=282) (s:=889) (t:=58230) (by decide +kernel) s6911x0_3 p6911x0_9 (by decide +kernel))
private theorem g6911 : Mixed 6912 6917 := from_sparse (skip_interval (n:=5) (w:=0x4018083e1b) (by decide +kernel))
private theorem s6917x0_1 : Sum (candidate 6917) 1 192 (-1929) := checked (by decide +kernel)
private theorem s6917x1_2 : Sum (candidate 6917) 193 192 4462 := checked (by decide +kernel)
private theorem s6917x2_3 : Sum (candidate 6917) 385 116 (-1761) := checked (by decide +kernel)
private theorem s6917x1_3 : Sum (candidate 6917) 193 308 2701 := join (a:=193) (n:=192) (m:=116) (z:=4462) (w:=(-1761)) s6917x1_2 s6917x2_3
private theorem s6917x0_3 : Sum (candidate 6917) 1 500 772 := join (a:=1) (n:=192) (m:=308) (z:=(-1929)) (w:=2701) s6917x0_1 s6917x1_3
private theorem p6917x0_1 : Sum (page 6917) 0 32 133119 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6917x1_2 : Sum (page 6917) 32 32 (-107346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6917x0_2 : Sum (page 6917) 0 64 25773 := join (a:=0) (n:=32) (m:=32) (z:=133119) (w:=(-107346)) p6917x0_1 p6917x1_2
private theorem p6917x2_3 : Sum (page 6917) 64 32 (-137114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6917x3_4 : Sum (page 6917) 96 32 97271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6917x2_4 : Sum (page 6917) 64 64 (-39843) := join (a:=64) (n:=32) (m:=32) (z:=(-137114)) (w:=97271) p6917x2_3 p6917x3_4
private theorem p6917x0_4 : Sum (page 6917) 0 128 (-14070) := join (a:=0) (n:=64) (m:=64) (z:=25773) (w:=(-39843)) p6917x0_2 p6917x2_4
private theorem p6917x4_5 : Sum (page 6917) 128 32 14487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6917x5_6 : Sum (page 6917) 160 32 4679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6917x4_6 : Sum (page 6917) 128 64 19166 := join (a:=128) (n:=32) (m:=32) (z:=14487) (w:=4679) p6917x4_5 p6917x5_6
private theorem p6917x6_7 : Sum (page 6917) 192 32 (-63282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6917x7_8 : Sum (page 6917) 224 32 69887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6917x8_9 : Sum (page 6917) 256 26 46528 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6917x7_9 : Sum (page 6917) 224 58 116415 := join (a:=224) (n:=32) (m:=26) (z:=69887) (w:=46528) p6917x7_8 p6917x8_9
private theorem p6917x6_9 : Sum (page 6917) 192 90 53133 := join (a:=192) (n:=32) (m:=58) (z:=(-63282)) (w:=116415) p6917x6_7 p6917x7_9
private theorem p6917x4_9 : Sum (page 6917) 128 154 72299 := join (a:=128) (n:=64) (m:=90) (z:=19166) (w:=53133) p6917x4_6 p6917x6_9
private theorem p6917x0_9 : Sum (page 6917) 0 282 58229 := join (a:=0) (n:=128) (m:=154) (z:=(-14070)) (w:=72299) p6917x0_4 p6917x4_9
private theorem r6917 : Mixed 6917 6918 := rect_one (certify (K:=500) (blocks:=282) (s:=772) (t:=58229) (by decide +kernel) s6917x0_3 p6917x0_9 (by decide +kernel))
private theorem g6917 : Mixed 6918 6947 := from_sparse (skip_interval (n:=29) (w:=0x2018806a02058103602038200a02018103a021484006020c8100e02048201602) (by decide +kernel))
private theorem s6947x0_1 : Sum (candidate 6947) 1 192 (-1865) := checked (by decide +kernel)
private theorem s6947x1_2 : Sum (candidate 6947) 193 192 4413 := checked (by decide +kernel)
private theorem s6947x2_3 : Sum (candidate 6947) 385 114 (-1703) := checked (by decide +kernel)
private theorem s6947x1_3 : Sum (candidate 6947) 193 306 2710 := join (a:=193) (n:=192) (m:=114) (z:=4413) (w:=(-1703)) s6947x1_2 s6947x2_3
private theorem s6947x0_3 : Sum (candidate 6947) 1 498 845 := join (a:=1) (n:=192) (m:=306) (z:=(-1865)) (w:=2710) s6947x0_1 s6947x1_3
private theorem p6947x0_1 : Sum (page 6947) 0 32 132546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6947x1_2 : Sum (page 6947) 32 32 (-106835) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6947x0_2 : Sum (page 6947) 0 64 25711 := join (a:=0) (n:=32) (m:=32) (z:=132546) (w:=(-106835)) p6947x0_1 p6947x1_2
private theorem p6947x2_3 : Sum (page 6947) 64 32 (-136538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6947x3_4 : Sum (page 6947) 96 32 96788 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6947x2_4 : Sum (page 6947) 64 64 (-39750) := join (a:=64) (n:=32) (m:=32) (z:=(-136538)) (w:=96788) p6947x2_3 p6947x3_4
private theorem p6947x0_4 : Sum (page 6947) 0 128 (-14039) := join (a:=0) (n:=64) (m:=64) (z:=25711) (w:=(-39750)) p6947x0_2 p6947x2_4
private theorem p6947x4_5 : Sum (page 6947) 128 32 14333 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6947x5_6 : Sum (page 6947) 160 32 4672 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6947x4_6 : Sum (page 6947) 128 64 19005 := join (a:=128) (n:=32) (m:=32) (z:=14333) (w:=4672) p6947x4_5 p6947x5_6
private theorem p6947x6_7 : Sum (page 6947) 192 32 (-63027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6947x7_8 : Sum (page 6947) 224 32 69607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6947x8_9 : Sum (page 6947) 256 26 46374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6947x7_9 : Sum (page 6947) 224 58 115981 := join (a:=224) (n:=32) (m:=26) (z:=69607) (w:=46374) p6947x7_8 p6947x8_9
private theorem p6947x6_9 : Sum (page 6947) 192 90 52954 := join (a:=192) (n:=32) (m:=58) (z:=(-63027)) (w:=115981) p6947x6_7 p6947x7_9
private theorem p6947x4_9 : Sum (page 6947) 128 154 71959 := join (a:=128) (n:=64) (m:=90) (z:=19005) (w:=52954) p6947x4_6 p6947x6_9
private theorem p6947x0_9 : Sum (page 6947) 0 282 57920 := join (a:=0) (n:=128) (m:=154) (z:=(-14039)) (w:=71959) p6947x0_4 p6947x4_9
private theorem r6947 : Mixed 6947 6948 := rect_one (certify (K:=498) (blocks:=282) (s:=845) (t:=57920) (by decide +kernel) s6947x0_3 p6947x0_9 (by decide +kernel))
private theorem g6947 : Mixed 6948 6949 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s6949x0_1 : Sum (candidate 6949) 1 192 (-1819) := checked (by decide +kernel)
private theorem s6949x1_2 : Sum (candidate 6949) 193 192 4347 := checked (by decide +kernel)
private theorem s6949x2_3 : Sum (candidate 6949) 385 114 (-1718) := checked (by decide +kernel)
private theorem s6949x1_3 : Sum (candidate 6949) 193 306 2629 := join (a:=193) (n:=192) (m:=114) (z:=4347) (w:=(-1718)) s6949x1_2 s6949x2_3
private theorem s6949x0_3 : Sum (candidate 6949) 1 498 810 := join (a:=1) (n:=192) (m:=306) (z:=(-1819)) (w:=2629) s6949x0_1 s6949x1_3
private theorem p6949x0_1 : Sum (page 6949) 0 32 132605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6949x1_2 : Sum (page 6949) 32 32 (-106875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6949x0_2 : Sum (page 6949) 0 64 25730 := join (a:=0) (n:=32) (m:=32) (z:=132605) (w:=(-106875)) p6949x0_1 p6949x1_2
private theorem p6949x2_3 : Sum (page 6949) 64 32 (-136456) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6949x3_4 : Sum (page 6949) 96 32 96848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6949x2_4 : Sum (page 6949) 64 64 (-39608) := join (a:=64) (n:=32) (m:=32) (z:=(-136456)) (w:=96848) p6949x2_3 p6949x3_4
private theorem p6949x0_4 : Sum (page 6949) 0 128 (-13878) := join (a:=0) (n:=64) (m:=64) (z:=25730) (w:=(-39608)) p6949x0_2 p6949x2_4
private theorem p6949x4_5 : Sum (page 6949) 128 32 14410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6949x5_6 : Sum (page 6949) 160 32 4604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6949x4_6 : Sum (page 6949) 128 64 19014 := join (a:=128) (n:=32) (m:=32) (z:=14410) (w:=4604) p6949x4_5 p6949x5_6
private theorem p6949x6_7 : Sum (page 6949) 192 32 (-62998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6949x7_8 : Sum (page 6949) 224 32 69499 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6949x8_9 : Sum (page 6949) 256 26 46318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6949x7_9 : Sum (page 6949) 224 58 115817 := join (a:=224) (n:=32) (m:=26) (z:=69499) (w:=46318) p6949x7_8 p6949x8_9
private theorem p6949x6_9 : Sum (page 6949) 192 90 52819 := join (a:=192) (n:=32) (m:=58) (z:=(-62998)) (w:=115817) p6949x6_7 p6949x7_9
private theorem p6949x4_9 : Sum (page 6949) 128 154 71833 := join (a:=128) (n:=64) (m:=90) (z:=19014) (w:=52819) p6949x4_6 p6949x6_9
private theorem p6949x0_9 : Sum (page 6949) 0 282 57955 := join (a:=0) (n:=128) (m:=154) (z:=(-13878)) (w:=71833) p6949x0_4 p6949x4_9
private theorem r6949 : Mixed 6949 6950 := rect_one (certify (K:=498) (blocks:=282) (s:=810) (t:=57955) (by decide +kernel) s6949x0_3 p6949x0_9 (by decide +kernel))
private theorem g6949 : Mixed 6950 6959 := from_sparse (skip_interval (n:=9) (w:=0x2048100a02088200602) (by decide +kernel))
private theorem s6959x0_1 : Sum (candidate 6959) 1 192 (-1904) := checked (by decide +kernel)
private theorem s6959x1_2 : Sum (candidate 6959) 193 192 4331 := checked (by decide +kernel)
private theorem s6959x2_3 : Sum (candidate 6959) 385 115 (-1565) := checked (by decide +kernel)
private theorem s6959x1_3 : Sum (candidate 6959) 193 307 2766 := join (a:=193) (n:=192) (m:=115) (z:=4331) (w:=(-1565)) s6959x1_2 s6959x2_3
private theorem s6959x0_3 : Sum (candidate 6959) 1 499 862 := join (a:=1) (n:=192) (m:=307) (z:=(-1904)) (w:=2766) s6959x0_1 s6959x1_3
private theorem p6959x0_1 : Sum (page 6959) 0 32 132376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6959x1_2 : Sum (page 6959) 32 32 (-106680) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6959x0_2 : Sum (page 6959) 0 64 25696 := join (a:=0) (n:=32) (m:=32) (z:=132376) (w:=(-106680)) p6959x0_1 p6959x1_2
private theorem p6959x2_3 : Sum (page 6959) 64 32 (-136243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6959x3_4 : Sum (page 6959) 96 32 96700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6959x2_4 : Sum (page 6959) 64 64 (-39543) := join (a:=64) (n:=32) (m:=32) (z:=(-136243)) (w:=96700) p6959x2_3 p6959x3_4
private theorem p6959x0_4 : Sum (page 6959) 0 128 (-13847) := join (a:=0) (n:=64) (m:=64) (z:=25696) (w:=(-39543)) p6959x0_2 p6959x2_4
private theorem p6959x4_5 : Sum (page 6959) 128 32 14366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6959x5_6 : Sum (page 6959) 160 32 4670 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6959x4_6 : Sum (page 6959) 128 64 19036 := join (a:=128) (n:=32) (m:=32) (z:=14366) (w:=4670) p6959x4_5 p6959x5_6
private theorem p6959x6_7 : Sum (page 6959) 192 32 (-62938) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6959x7_8 : Sum (page 6959) 224 32 69480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6959x8_9 : Sum (page 6959) 256 25 33316 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6959x7_9 : Sum (page 6959) 224 57 102796 := join (a:=224) (n:=32) (m:=25) (z:=69480) (w:=33316) p6959x7_8 p6959x8_9
private theorem p6959x6_9 : Sum (page 6959) 192 89 39858 := join (a:=192) (n:=32) (m:=57) (z:=(-62938)) (w:=102796) p6959x6_7 p6959x7_9
private theorem p6959x4_9 : Sum (page 6959) 128 153 58894 := join (a:=128) (n:=64) (m:=89) (z:=19036) (w:=39858) p6959x4_6 p6959x6_9
private theorem p6959x0_9 : Sum (page 6959) 0 281 45047 := join (a:=0) (n:=128) (m:=153) (z:=(-13847)) (w:=58894) p6959x0_4 p6959x4_9
private theorem r6959 : Mixed 6959 6960 := rect_one (certify (K:=499) (blocks:=281) (s:=862) (t:=45047) (by decide +kernel) s6959x0_3 p6959x0_9 (by decide +kernel))
private theorem g6959 : Mixed 6960 6961 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s6961x0_1 : Sum (candidate 6961) 1 192 (-1816) := checked (by decide +kernel)
private theorem s6961x1_2 : Sum (candidate 6961) 193 192 4473 := checked (by decide +kernel)
private theorem s6961x2_3 : Sum (candidate 6961) 385 115 (-1580) := checked (by decide +kernel)
private theorem s6961x1_3 : Sum (candidate 6961) 193 307 2893 := join (a:=193) (n:=192) (m:=115) (z:=4473) (w:=(-1580)) s6961x1_2 s6961x2_3
private theorem s6961x0_3 : Sum (candidate 6961) 1 499 1077 := join (a:=1) (n:=192) (m:=307) (z:=(-1816)) (w:=2893) s6961x0_1 s6961x1_3
private theorem p6961x0_1 : Sum (page 6961) 0 32 132261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6961x1_2 : Sum (page 6961) 32 32 (-106643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6961x0_2 : Sum (page 6961) 0 64 25618 := join (a:=0) (n:=32) (m:=32) (z:=132261) (w:=(-106643)) p6961x0_1 p6961x1_2
private theorem p6961x2_3 : Sum (page 6961) 64 32 (-136233) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6961x3_4 : Sum (page 6961) 96 32 96603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6961x2_4 : Sum (page 6961) 64 64 (-39630) := join (a:=64) (n:=32) (m:=32) (z:=(-136233)) (w:=96603) p6961x2_3 p6961x3_4
private theorem p6961x0_4 : Sum (page 6961) 0 128 (-14012) := join (a:=0) (n:=64) (m:=64) (z:=25618) (w:=(-39630)) p6961x0_2 p6961x2_4
private theorem p6961x4_5 : Sum (page 6961) 128 32 14355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6961x5_6 : Sum (page 6961) 160 32 4731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6961x4_6 : Sum (page 6961) 128 64 19086 := join (a:=128) (n:=32) (m:=32) (z:=14355) (w:=4731) p6961x4_5 p6961x5_6
private theorem p6961x6_7 : Sum (page 6961) 192 32 (-62928) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6961x7_8 : Sum (page 6961) 224 32 69379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6961x8_9 : Sum (page 6961) 256 25 33307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6961x7_9 : Sum (page 6961) 224 57 102686 := join (a:=224) (n:=32) (m:=25) (z:=69379) (w:=33307) p6961x7_8 p6961x8_9
private theorem p6961x6_9 : Sum (page 6961) 192 89 39758 := join (a:=192) (n:=32) (m:=57) (z:=(-62928)) (w:=102686) p6961x6_7 p6961x7_9
private theorem p6961x4_9 : Sum (page 6961) 128 153 58844 := join (a:=128) (n:=64) (m:=89) (z:=19086) (w:=39758) p6961x4_6 p6961x6_9
private theorem p6961x0_9 : Sum (page 6961) 0 281 44832 := join (a:=0) (n:=128) (m:=153) (z:=(-14012)) (w:=58844) p6961x0_4 p6961x4_9
private theorem r6961 : Mixed 6961 6962 := rect_one (certify (K:=499) (blocks:=281) (s:=1077) (t:=44832) (by decide +kernel) s6961x0_3 p6961x0_9 (by decide +kernel))
private theorem g6961 : Mixed 6962 6967 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s6967x0_1 : Sum (candidate 6967) 1 192 (-1823) := checked (by decide +kernel)
private theorem s6967x1_2 : Sum (candidate 6967) 193 192 4266 := checked (by decide +kernel)
private theorem s6967x2_3 : Sum (candidate 6967) 385 114 (-1447) := checked (by decide +kernel)
private theorem s6967x1_3 : Sum (candidate 6967) 193 306 2819 := join (a:=193) (n:=192) (m:=114) (z:=4266) (w:=(-1447)) s6967x1_2 s6967x2_3
private theorem s6967x0_3 : Sum (candidate 6967) 1 498 996 := join (a:=1) (n:=192) (m:=306) (z:=(-1823)) (w:=2819) s6967x0_1 s6967x1_3
private theorem p6967x0_1 : Sum (page 6967) 0 32 132182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6967x1_2 : Sum (page 6967) 32 32 (-106475) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6967x0_2 : Sum (page 6967) 0 64 25707 := join (a:=0) (n:=32) (m:=32) (z:=132182) (w:=(-106475)) p6967x0_1 p6967x1_2
private theorem p6967x2_3 : Sum (page 6967) 64 32 (-136049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6967x3_4 : Sum (page 6967) 96 32 96437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6967x2_4 : Sum (page 6967) 64 64 (-39612) := join (a:=64) (n:=32) (m:=32) (z:=(-136049)) (w:=96437) p6967x2_3 p6967x3_4
private theorem p6967x0_4 : Sum (page 6967) 0 128 (-13905) := join (a:=0) (n:=64) (m:=64) (z:=25707) (w:=(-39612)) p6967x0_2 p6967x2_4
private theorem p6967x4_5 : Sum (page 6967) 128 32 14309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6967x5_6 : Sum (page 6967) 160 32 4598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6967x4_6 : Sum (page 6967) 128 64 18907 := join (a:=128) (n:=32) (m:=32) (z:=14309) (w:=4598) p6967x4_5 p6967x5_6
private theorem p6967x6_7 : Sum (page 6967) 192 32 (-62801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6967x7_8 : Sum (page 6967) 224 32 69393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6967x8_9 : Sum (page 6967) 256 25 33227 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6967x7_9 : Sum (page 6967) 224 57 102620 := join (a:=224) (n:=32) (m:=25) (z:=69393) (w:=33227) p6967x7_8 p6967x8_9
private theorem p6967x6_9 : Sum (page 6967) 192 89 39819 := join (a:=192) (n:=32) (m:=57) (z:=(-62801)) (w:=102620) p6967x6_7 p6967x7_9
private theorem p6967x4_9 : Sum (page 6967) 128 153 58726 := join (a:=128) (n:=64) (m:=89) (z:=18907) (w:=39819) p6967x4_6 p6967x6_9
private theorem p6967x0_9 : Sum (page 6967) 0 281 44821 := join (a:=0) (n:=128) (m:=153) (z:=(-13905)) (w:=58726) p6967x0_4 p6967x4_9
private theorem r6967 : Mixed 6967 6968 := rect_one (certify (K:=498) (blocks:=281) (s:=996) (t:=44821) (by decide +kernel) s6967x0_3 p6967x0_9 (by decide +kernel))
private theorem g6967 : Mixed 6968 6971 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s6971x0_1 : Sum (candidate 6971) 1 192 (-1931) := checked (by decide +kernel)
private theorem s6971x1_2 : Sum (candidate 6971) 193 192 4196 := checked (by decide +kernel)
private theorem s6971x2_3 : Sum (candidate 6971) 385 114 (-1450) := checked (by decide +kernel)
private theorem s6971x1_3 : Sum (candidate 6971) 193 306 2746 := join (a:=193) (n:=192) (m:=114) (z:=4196) (w:=(-1450)) s6971x1_2 s6971x2_3
private theorem s6971x0_3 : Sum (candidate 6971) 1 498 815 := join (a:=1) (n:=192) (m:=306) (z:=(-1931)) (w:=2746) s6971x0_1 s6971x1_3
private theorem p6971x0_1 : Sum (page 6971) 0 32 132096 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6971x1_2 : Sum (page 6971) 32 32 (-106477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6971x0_2 : Sum (page 6971) 0 64 25619 := join (a:=0) (n:=32) (m:=32) (z:=132096) (w:=(-106477)) p6971x0_1 p6971x1_2
private theorem p6971x2_3 : Sum (page 6971) 64 32 (-135974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6971x3_4 : Sum (page 6971) 96 32 96504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6971x2_4 : Sum (page 6971) 64 64 (-39470) := join (a:=64) (n:=32) (m:=32) (z:=(-135974)) (w:=96504) p6971x2_3 p6971x3_4
private theorem p6971x0_4 : Sum (page 6971) 0 128 (-13851) := join (a:=0) (n:=64) (m:=64) (z:=25619) (w:=(-39470)) p6971x0_2 p6971x2_4
private theorem p6971x4_5 : Sum (page 6971) 128 32 14386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6971x5_6 : Sum (page 6971) 160 32 4729 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6971x4_6 : Sum (page 6971) 128 64 19115 := join (a:=128) (n:=32) (m:=32) (z:=14386) (w:=4729) p6971x4_5 p6971x5_6
private theorem p6971x6_7 : Sum (page 6971) 192 32 (-62826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6971x7_8 : Sum (page 6971) 224 32 69369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6971x8_9 : Sum (page 6971) 256 25 33195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6971x7_9 : Sum (page 6971) 224 57 102564 := join (a:=224) (n:=32) (m:=25) (z:=69369) (w:=33195) p6971x7_8 p6971x8_9
private theorem p6971x6_9 : Sum (page 6971) 192 89 39738 := join (a:=192) (n:=32) (m:=57) (z:=(-62826)) (w:=102564) p6971x6_7 p6971x7_9
private theorem p6971x4_9 : Sum (page 6971) 128 153 58853 := join (a:=128) (n:=64) (m:=89) (z:=19115) (w:=39738) p6971x4_6 p6971x6_9
private theorem p6971x0_9 : Sum (page 6971) 0 281 45002 := join (a:=0) (n:=128) (m:=153) (z:=(-13851)) (w:=58853) p6971x0_4 p6971x4_9
private theorem r6971 : Mixed 6971 6972 := rect_one (certify (K:=498) (blocks:=281) (s:=815) (t:=45002) (by decide +kernel) s6971x0_3 p6971x0_9 (by decide +kernel))
private theorem g6971 : Mixed 6972 6977 := from_sparse (skip_interval (n:=5) (w:=0x40048082604) (by decide +kernel))
private theorem s6977x0_1 : Sum (candidate 6977) 1 192 (-1810) := checked (by decide +kernel)
private theorem s6977x1_2 : Sum (candidate 6977) 193 192 4311 := checked (by decide +kernel)
private theorem s6977x2_3 : Sum (candidate 6977) 385 114 (-1463) := checked (by decide +kernel)
private theorem s6977x1_3 : Sum (candidate 6977) 193 306 2848 := join (a:=193) (n:=192) (m:=114) (z:=4311) (w:=(-1463)) s6977x1_2 s6977x2_3
private theorem s6977x0_3 : Sum (candidate 6977) 1 498 1038 := join (a:=1) (n:=192) (m:=306) (z:=(-1810)) (w:=2848) s6977x0_1 s6977x1_3
private theorem p6977x0_1 : Sum (page 6977) 0 32 132026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6977x1_2 : Sum (page 6977) 32 32 (-106375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6977x0_2 : Sum (page 6977) 0 64 25651 := join (a:=0) (n:=32) (m:=32) (z:=132026) (w:=(-106375)) p6977x0_1 p6977x1_2
private theorem p6977x2_3 : Sum (page 6977) 64 32 (-135931) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6977x3_4 : Sum (page 6977) 96 32 96319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6977x2_4 : Sum (page 6977) 64 64 (-39612) := join (a:=64) (n:=32) (m:=32) (z:=(-135931)) (w:=96319) p6977x2_3 p6977x3_4
private theorem p6977x0_4 : Sum (page 6977) 0 128 (-13961) := join (a:=0) (n:=64) (m:=64) (z:=25651) (w:=(-39612)) p6977x0_2 p6977x2_4
private theorem p6977x4_5 : Sum (page 6977) 128 32 14264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6977x5_6 : Sum (page 6977) 160 32 4665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6977x4_6 : Sum (page 6977) 128 64 18929 := join (a:=128) (n:=32) (m:=32) (z:=14264) (w:=4665) p6977x4_5 p6977x5_6
private theorem p6977x6_7 : Sum (page 6977) 192 32 (-62719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6977x7_8 : Sum (page 6977) 224 32 69300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6977x8_9 : Sum (page 6977) 256 25 33230 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6977x7_9 : Sum (page 6977) 224 57 102530 := join (a:=224) (n:=32) (m:=25) (z:=69300) (w:=33230) p6977x7_8 p6977x8_9
private theorem p6977x6_9 : Sum (page 6977) 192 89 39811 := join (a:=192) (n:=32) (m:=57) (z:=(-62719)) (w:=102530) p6977x6_7 p6977x7_9
private theorem p6977x4_9 : Sum (page 6977) 128 153 58740 := join (a:=128) (n:=64) (m:=89) (z:=18929) (w:=39811) p6977x4_6 p6977x6_9
private theorem p6977x0_9 : Sum (page 6977) 0 281 44779 := join (a:=0) (n:=128) (m:=153) (z:=(-13961)) (w:=58740) p6977x0_4 p6977x4_9
private theorem r6977 : Mixed 6977 6978 := rect_one (certify (K:=498) (blocks:=281) (s:=1038) (t:=44779) (by decide +kernel) s6977x0_3 p6977x0_9 (by decide +kernel))
private theorem g6977 : Mixed 6978 6983 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s6983x0_1 : Sum (candidate 6983) 1 192 (-1615) := checked (by decide +kernel)
private theorem s6983x1_2 : Sum (candidate 6983) 193 192 4180 := checked (by decide +kernel)
private theorem s6983x2_3 : Sum (candidate 6983) 385 113 (-1423) := checked (by decide +kernel)
private theorem s6983x1_3 : Sum (candidate 6983) 193 305 2757 := join (a:=193) (n:=192) (m:=113) (z:=4180) (w:=(-1423)) s6983x1_2 s6983x2_3
private theorem s6983x0_3 : Sum (candidate 6983) 1 497 1142 := join (a:=1) (n:=192) (m:=305) (z:=(-1615)) (w:=2757) s6983x0_1 s6983x1_3
private theorem p6983x0_1 : Sum (page 6983) 0 32 131901 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6983x1_2 : Sum (page 6983) 32 32 (-106328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6983x0_2 : Sum (page 6983) 0 64 25573 := join (a:=0) (n:=32) (m:=32) (z:=131901) (w:=(-106328)) p6983x0_1 p6983x1_2
private theorem p6983x2_3 : Sum (page 6983) 64 32 (-135861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6983x3_4 : Sum (page 6983) 96 32 96293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6983x2_4 : Sum (page 6983) 64 64 (-39568) := join (a:=64) (n:=32) (m:=32) (z:=(-135861)) (w:=96293) p6983x2_3 p6983x3_4
private theorem p6983x0_4 : Sum (page 6983) 0 128 (-13995) := join (a:=0) (n:=64) (m:=64) (z:=25573) (w:=(-39568)) p6983x0_2 p6983x2_4
private theorem p6983x4_5 : Sum (page 6983) 128 32 14296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6983x5_6 : Sum (page 6983) 160 32 4588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6983x4_6 : Sum (page 6983) 128 64 18884 := join (a:=128) (n:=32) (m:=32) (z:=14296) (w:=4588) p6983x4_5 p6983x5_6
private theorem p6983x6_7 : Sum (page 6983) 192 32 (-62731) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6983x7_8 : Sum (page 6983) 224 32 69212 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6983x8_9 : Sum (page 6983) 256 25 33213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6983x7_9 : Sum (page 6983) 224 57 102425 := join (a:=224) (n:=32) (m:=25) (z:=69212) (w:=33213) p6983x7_8 p6983x8_9
private theorem p6983x6_9 : Sum (page 6983) 192 89 39694 := join (a:=192) (n:=32) (m:=57) (z:=(-62731)) (w:=102425) p6983x6_7 p6983x7_9
private theorem p6983x4_9 : Sum (page 6983) 128 153 58578 := join (a:=128) (n:=64) (m:=89) (z:=18884) (w:=39694) p6983x4_6 p6983x6_9
private theorem p6983x0_9 : Sum (page 6983) 0 281 44583 := join (a:=0) (n:=128) (m:=153) (z:=(-13995)) (w:=58578) p6983x0_4 p6983x4_9
private theorem r6983 : Mixed 6983 6984 := rect_one (certify (K:=497) (blocks:=281) (s:=1142) (t:=44583) (by decide +kernel) s6983x0_3 p6983x0_9 (by decide +kernel))
private theorem g6983 : Mixed 6984 6991 := from_sparse (skip_interval (n:=7) (w:=0x83a04018080a08) (by decide +kernel))
private theorem s6991x0_1 : Sum (candidate 6991) 1 192 (-1995) := checked (by decide +kernel)
private theorem s6991x1_2 : Sum (candidate 6991) 193 192 4570 := checked (by decide +kernel)
private theorem s6991x2_3 : Sum (candidate 6991) 385 113 (-1414) := checked (by decide +kernel)
private theorem s6991x1_3 : Sum (candidate 6991) 193 305 3156 := join (a:=193) (n:=192) (m:=113) (z:=4570) (w:=(-1414)) s6991x1_2 s6991x2_3
private theorem s6991x0_3 : Sum (candidate 6991) 1 497 1161 := join (a:=1) (n:=192) (m:=305) (z:=(-1995)) (w:=3156) s6991x0_1 s6991x1_3
private theorem p6991x0_1 : Sum (page 6991) 0 32 131844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6991x1_2 : Sum (page 6991) 32 32 (-106221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6991x0_2 : Sum (page 6991) 0 64 25623 := join (a:=0) (n:=32) (m:=32) (z:=131844) (w:=(-106221)) p6991x0_1 p6991x1_2
private theorem p6991x2_3 : Sum (page 6991) 64 32 (-135729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6991x3_4 : Sum (page 6991) 96 32 96165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6991x2_4 : Sum (page 6991) 64 64 (-39564) := join (a:=64) (n:=32) (m:=32) (z:=(-135729)) (w:=96165) p6991x2_3 p6991x3_4
private theorem p6991x0_4 : Sum (page 6991) 0 128 (-13941) := join (a:=0) (n:=64) (m:=64) (z:=25623) (w:=(-39564)) p6991x0_2 p6991x2_4
private theorem p6991x4_5 : Sum (page 6991) 128 32 14210 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6991x5_6 : Sum (page 6991) 160 32 4606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6991x4_6 : Sum (page 6991) 128 64 18816 := join (a:=128) (n:=32) (m:=32) (z:=14210) (w:=4606) p6991x4_5 p6991x5_6
private theorem p6991x6_7 : Sum (page 6991) 192 32 (-62681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6991x7_8 : Sum (page 6991) 224 32 69183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6991x8_9 : Sum (page 6991) 256 25 33187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6991x7_9 : Sum (page 6991) 224 57 102370 := join (a:=224) (n:=32) (m:=25) (z:=69183) (w:=33187) p6991x7_8 p6991x8_9
private theorem p6991x6_9 : Sum (page 6991) 192 89 39689 := join (a:=192) (n:=32) (m:=57) (z:=(-62681)) (w:=102370) p6991x6_7 p6991x7_9
private theorem p6991x4_9 : Sum (page 6991) 128 153 58505 := join (a:=128) (n:=64) (m:=89) (z:=18816) (w:=39689) p6991x4_6 p6991x6_9
private theorem p6991x0_9 : Sum (page 6991) 0 281 44564 := join (a:=0) (n:=128) (m:=153) (z:=(-13941)) (w:=58505) p6991x0_4 p6991x4_9
private theorem r6991 : Mixed 6991 6992 := rect_one (certify (K:=497) (blocks:=281) (s:=1161) (t:=44564) (by decide +kernel) s6991x0_3 p6991x0_9 (by decide +kernel))
private theorem g6991 : Mixed 6992 6997 := from_sparse (skip_interval (n:=5) (w:=0x4028083610) (by decide +kernel))
private theorem s6997x0_1 : Sum (candidate 6997) 1 192 (-1679) := checked (by decide +kernel)
private theorem s6997x1_2 : Sum (candidate 6997) 193 192 4190 := checked (by decide +kernel)
private theorem s6997x2_3 : Sum (candidate 6997) 385 112 (-1466) := checked (by decide +kernel)
private theorem s6997x1_3 : Sum (candidate 6997) 193 304 2724 := join (a:=193) (n:=192) (m:=112) (z:=4190) (w:=(-1466)) s6997x1_2 s6997x2_3
private theorem s6997x0_3 : Sum (candidate 6997) 1 496 1045 := join (a:=1) (n:=192) (m:=304) (z:=(-1679)) (w:=2724) s6997x0_1 s6997x1_3
private theorem p6997x0_1 : Sum (page 6997) 0 32 131654 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6997x1_2 : Sum (page 6997) 32 32 (-106128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6997x0_2 : Sum (page 6997) 0 64 25526 := join (a:=0) (n:=32) (m:=32) (z:=131654) (w:=(-106128)) p6997x0_1 p6997x1_2
private theorem p6997x2_3 : Sum (page 6997) 64 32 (-135520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6997x3_4 : Sum (page 6997) 96 32 96065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6997x2_4 : Sum (page 6997) 64 64 (-39455) := join (a:=64) (n:=32) (m:=32) (z:=(-135520)) (w:=96065) p6997x2_3 p6997x3_4
private theorem p6997x0_4 : Sum (page 6997) 0 128 (-13929) := join (a:=0) (n:=64) (m:=64) (z:=25526) (w:=(-39455)) p6997x0_2 p6997x2_4
private theorem p6997x4_5 : Sum (page 6997) 128 32 14290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6997x5_6 : Sum (page 6997) 160 32 4643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6997x4_6 : Sum (page 6997) 128 64 18933 := join (a:=128) (n:=32) (m:=32) (z:=14290) (w:=4643) p6997x4_5 p6997x5_6
private theorem p6997x6_7 : Sum (page 6997) 192 32 (-62576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6997x7_8 : Sum (page 6997) 224 32 69044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6997x8_9 : Sum (page 6997) 256 25 33116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p6997x7_9 : Sum (page 6997) 224 57 102160 := join (a:=224) (n:=32) (m:=25) (z:=69044) (w:=33116) p6997x7_8 p6997x8_9
private theorem p6997x6_9 : Sum (page 6997) 192 89 39584 := join (a:=192) (n:=32) (m:=57) (z:=(-62576)) (w:=102160) p6997x6_7 p6997x7_9
private theorem p6997x4_9 : Sum (page 6997) 128 153 58517 := join (a:=128) (n:=64) (m:=89) (z:=18933) (w:=39584) p6997x4_6 p6997x6_9
private theorem p6997x0_9 : Sum (page 6997) 0 281 44588 := join (a:=0) (n:=128) (m:=153) (z:=(-13929)) (w:=58517) p6997x0_4 p6997x4_9
private theorem r6997 : Mixed 6997 6998 := rect_one (certify (K:=496) (blocks:=281) (s:=1045) (t:=44588) (by decide +kernel) s6997x0_3 p6997x0_9 (by decide +kernel))
private theorem g6997 : Mixed 6998 7001 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s7001x0_1 : Sum (candidate 7001) 1 192 (-1791) := checked (by decide +kernel)
private theorem s7001x1_2 : Sum (candidate 7001) 193 192 4299 := checked (by decide +kernel)
private theorem s7001x2_3 : Sum (candidate 7001) 385 112 (-1523) := checked (by decide +kernel)
private theorem s7001x1_3 : Sum (candidate 7001) 193 304 2776 := join (a:=193) (n:=192) (m:=112) (z:=4299) (w:=(-1523)) s7001x1_2 s7001x2_3
private theorem s7001x0_3 : Sum (candidate 7001) 1 496 985 := join (a:=1) (n:=192) (m:=304) (z:=(-1791)) (w:=2776) s7001x0_1 s7001x1_3
private theorem p7001x0_1 : Sum (page 7001) 0 32 131592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7001x1_2 : Sum (page 7001) 32 32 (-106025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7001x0_2 : Sum (page 7001) 0 64 25567 := join (a:=0) (n:=32) (m:=32) (z:=131592) (w:=(-106025)) p7001x0_1 p7001x1_2
private theorem p7001x2_3 : Sum (page 7001) 64 32 (-135482) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7001x3_4 : Sum (page 7001) 96 32 96082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7001x2_4 : Sum (page 7001) 64 64 (-39400) := join (a:=64) (n:=32) (m:=32) (z:=(-135482)) (w:=96082) p7001x2_3 p7001x3_4
private theorem p7001x0_4 : Sum (page 7001) 0 128 (-13833) := join (a:=0) (n:=64) (m:=64) (z:=25567) (w:=(-39400)) p7001x0_2 p7001x2_4
private theorem p7001x4_5 : Sum (page 7001) 128 32 14278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7001x5_6 : Sum (page 7001) 160 32 4573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7001x4_6 : Sum (page 7001) 128 64 18851 := join (a:=128) (n:=32) (m:=32) (z:=14278) (w:=4573) p7001x4_5 p7001x5_6
private theorem p7001x6_7 : Sum (page 7001) 192 32 (-62554) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7001x7_8 : Sum (page 7001) 224 32 69048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7001x8_9 : Sum (page 7001) 256 25 33136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7001x7_9 : Sum (page 7001) 224 57 102184 := join (a:=224) (n:=32) (m:=25) (z:=69048) (w:=33136) p7001x7_8 p7001x8_9
private theorem p7001x6_9 : Sum (page 7001) 192 89 39630 := join (a:=192) (n:=32) (m:=57) (z:=(-62554)) (w:=102184) p7001x6_7 p7001x7_9
private theorem p7001x4_9 : Sum (page 7001) 128 153 58481 := join (a:=128) (n:=64) (m:=89) (z:=18851) (w:=39630) p7001x4_6 p7001x6_9
private theorem p7001x0_9 : Sum (page 7001) 0 281 44648 := join (a:=0) (n:=128) (m:=153) (z:=(-13833)) (w:=58481) p7001x0_4 p7001x4_9
private theorem r7001 : Mixed 7001 7002 := rect_one (certify (K:=496) (blocks:=281) (s:=985) (t:=44648) (by decide +kernel) s7001x0_3 p7001x0_9 (by decide +kernel))
private theorem g7001 : Mixed 7002 7013 := from_sparse (skip_interval (n:=11) (w:=0x101202158806202018105e02) (by decide +kernel))
private theorem s7013x0_1 : Sum (candidate 7013) 1 192 (-1863) := checked (by decide +kernel)
private theorem s7013x1_2 : Sum (candidate 7013) 193 192 4214 := checked (by decide +kernel)
private theorem s7013x2_3 : Sum (candidate 7013) 385 113 (-1251) := checked (by decide +kernel)
private theorem s7013x1_3 : Sum (candidate 7013) 193 305 2963 := join (a:=193) (n:=192) (m:=113) (z:=4214) (w:=(-1251)) s7013x1_2 s7013x2_3
private theorem s7013x0_3 : Sum (candidate 7013) 1 497 1100 := join (a:=1) (n:=192) (m:=305) (z:=(-1863)) (w:=2963) s7013x0_1 s7013x1_3
private theorem p7013x0_1 : Sum (page 7013) 0 32 131336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7013x1_2 : Sum (page 7013) 32 32 (-105813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7013x0_2 : Sum (page 7013) 0 64 25523 := join (a:=0) (n:=32) (m:=32) (z:=131336) (w:=(-105813)) p7013x0_1 p7013x1_2
private theorem p7013x2_3 : Sum (page 7013) 64 32 (-135211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7013x3_4 : Sum (page 7013) 96 32 95920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7013x2_4 : Sum (page 7013) 64 64 (-39291) := join (a:=64) (n:=32) (m:=32) (z:=(-135211)) (w:=95920) p7013x2_3 p7013x3_4
private theorem p7013x0_4 : Sum (page 7013) 0 128 (-13768) := join (a:=0) (n:=64) (m:=64) (z:=25523) (w:=(-39291)) p7013x0_2 p7013x2_4
private theorem p7013x4_5 : Sum (page 7013) 128 32 14179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7013x5_6 : Sum (page 7013) 160 32 4700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7013x4_6 : Sum (page 7013) 128 64 18879 := join (a:=128) (n:=32) (m:=32) (z:=14179) (w:=4700) p7013x4_5 p7013x5_6
private theorem p7013x6_7 : Sum (page 7013) 192 32 (-62527) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7013x7_8 : Sum (page 7013) 224 32 68962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7013x8_9 : Sum (page 7013) 256 24 29600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7013x7_9 : Sum (page 7013) 224 56 98562 := join (a:=224) (n:=32) (m:=24) (z:=68962) (w:=29600) p7013x7_8 p7013x8_9
private theorem p7013x6_9 : Sum (page 7013) 192 88 36035 := join (a:=192) (n:=32) (m:=56) (z:=(-62527)) (w:=98562) p7013x6_7 p7013x7_9
private theorem p7013x4_9 : Sum (page 7013) 128 152 54914 := join (a:=128) (n:=64) (m:=88) (z:=18879) (w:=36035) p7013x4_6 p7013x6_9
private theorem p7013x0_9 : Sum (page 7013) 0 280 41146 := join (a:=0) (n:=128) (m:=152) (z:=(-13768)) (w:=54914) p7013x0_4 p7013x4_9
private theorem r7013 : Mixed 7013 7014 := rect_one (certify (K:=497) (blocks:=280) (s:=1100) (t:=41146) (by decide +kernel) s7013x0_3 p7013x0_9 (by decide +kernel))
private theorem g7013 : Mixed 7014 7019 := from_sparse (skip_interval (n:=5) (w:=0x2018200a02) (by decide +kernel))
private theorem s7019x0_1 : Sum (candidate 7019) 1 192 (-1888) := checked (by decide +kernel)
private theorem s7019x1_2 : Sum (candidate 7019) 193 192 4214 := checked (by decide +kernel)
private theorem s7019x2_3 : Sum (candidate 7019) 385 112 (-1330) := checked (by decide +kernel)
private theorem s7019x1_3 : Sum (candidate 7019) 193 304 2884 := join (a:=193) (n:=192) (m:=112) (z:=4214) (w:=(-1330)) s7019x1_2 s7019x2_3
private theorem s7019x0_3 : Sum (candidate 7019) 1 496 996 := join (a:=1) (n:=192) (m:=304) (z:=(-1888)) (w:=2884) s7019x0_1 s7019x1_3
private theorem p7019x0_1 : Sum (page 7019) 0 32 131266 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7019x1_2 : Sum (page 7019) 32 32 (-105755) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7019x0_2 : Sum (page 7019) 0 64 25511 := join (a:=0) (n:=32) (m:=32) (z:=131266) (w:=(-105755)) p7019x0_1 p7019x1_2
private theorem p7019x2_3 : Sum (page 7019) 64 32 (-135030) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7019x3_4 : Sum (page 7019) 96 32 95816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7019x2_4 : Sum (page 7019) 64 64 (-39214) := join (a:=64) (n:=32) (m:=32) (z:=(-135030)) (w:=95816) p7019x2_3 p7019x3_4
private theorem p7019x0_4 : Sum (page 7019) 0 128 (-13703) := join (a:=0) (n:=64) (m:=64) (z:=25511) (w:=(-39214)) p7019x0_2 p7019x2_4
private theorem p7019x4_5 : Sum (page 7019) 128 32 14224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7019x5_6 : Sum (page 7019) 160 32 4583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7019x4_6 : Sum (page 7019) 128 64 18807 := join (a:=128) (n:=32) (m:=32) (z:=14224) (w:=4583) p7019x4_5 p7019x5_6
private theorem p7019x6_7 : Sum (page 7019) 192 32 (-62374) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7019x7_8 : Sum (page 7019) 224 32 68890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7019x8_9 : Sum (page 7019) 256 24 29545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7019x7_9 : Sum (page 7019) 224 56 98435 := join (a:=224) (n:=32) (m:=24) (z:=68890) (w:=29545) p7019x7_8 p7019x8_9
private theorem p7019x6_9 : Sum (page 7019) 192 88 36061 := join (a:=192) (n:=32) (m:=56) (z:=(-62374)) (w:=98435) p7019x6_7 p7019x7_9
private theorem p7019x4_9 : Sum (page 7019) 128 152 54868 := join (a:=128) (n:=64) (m:=88) (z:=18807) (w:=36061) p7019x4_6 p7019x6_9
private theorem p7019x0_9 : Sum (page 7019) 0 280 41165 := join (a:=0) (n:=128) (m:=152) (z:=(-13703)) (w:=54868) p7019x0_4 p7019x4_9
private theorem r7019 : Mixed 7019 7020 := rect_one (certify (K:=496) (blocks:=280) (s:=996) (t:=41165) (by decide +kernel) s7019x0_3 p7019x0_9 (by decide +kernel))
private theorem g7019 : Mixed 7020 7027 := from_sparse (skip_interval (n:=7) (w:=0x83210018080e04) (by decide +kernel))
private theorem s7027x0_1 : Sum (candidate 7027) 1 192 (-1749) := checked (by decide +kernel)
private theorem s7027x1_2 : Sum (candidate 7027) 193 192 4108 := checked (by decide +kernel)
private theorem s7027x2_3 : Sum (candidate 7027) 385 112 (-1117) := checked (by decide +kernel)
private theorem s7027x1_3 : Sum (candidate 7027) 193 304 2991 := join (a:=193) (n:=192) (m:=112) (z:=4108) (w:=(-1117)) s7027x1_2 s7027x2_3
private theorem s7027x0_3 : Sum (candidate 7027) 1 496 1242 := join (a:=1) (n:=192) (m:=304) (z:=(-1749)) (w:=2991) s7027x0_1 s7027x1_3
private theorem p7027x0_1 : Sum (page 7027) 0 32 131134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7027x1_2 : Sum (page 7027) 32 32 (-105687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7027x0_2 : Sum (page 7027) 0 64 25447 := join (a:=0) (n:=32) (m:=32) (z:=131134) (w:=(-105687)) p7027x0_1 p7027x1_2
private theorem p7027x2_3 : Sum (page 7027) 64 32 (-134942) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7027x3_4 : Sum (page 7027) 96 32 95623 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7027x2_4 : Sum (page 7027) 64 64 (-39319) := join (a:=64) (n:=32) (m:=32) (z:=(-134942)) (w:=95623) p7027x2_3 p7027x3_4
private theorem p7027x0_4 : Sum (page 7027) 0 128 (-13872) := join (a:=0) (n:=64) (m:=64) (z:=25447) (w:=(-39319)) p7027x0_2 p7027x2_4
private theorem p7027x4_5 : Sum (page 7027) 128 32 14159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7027x5_6 : Sum (page 7027) 160 32 4620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7027x4_6 : Sum (page 7027) 128 64 18779 := join (a:=128) (n:=32) (m:=32) (z:=14159) (w:=4620) p7027x4_5 p7027x5_6
private theorem p7027x6_7 : Sum (page 7027) 192 32 (-62304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7027x7_8 : Sum (page 7027) 224 32 68779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7027x8_9 : Sum (page 7027) 256 24 29537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7027x7_9 : Sum (page 7027) 224 56 98316 := join (a:=224) (n:=32) (m:=24) (z:=68779) (w:=29537) p7027x7_8 p7027x8_9
private theorem p7027x6_9 : Sum (page 7027) 192 88 36012 := join (a:=192) (n:=32) (m:=56) (z:=(-62304)) (w:=98316) p7027x6_7 p7027x7_9
private theorem p7027x4_9 : Sum (page 7027) 128 152 54791 := join (a:=128) (n:=64) (m:=88) (z:=18779) (w:=36012) p7027x4_6 p7027x6_9
private theorem p7027x0_9 : Sum (page 7027) 0 280 40919 := join (a:=0) (n:=128) (m:=152) (z:=(-13872)) (w:=54791) p7027x0_4 p7027x4_9
private theorem r7027 : Mixed 7027 7028 := rect_one (certify (K:=496) (blocks:=280) (s:=1242) (t:=40919) (by decide +kernel) s7027x0_3 p7027x0_9 (by decide +kernel))
private theorem g7027 : Mixed 7028 7039 := from_sparse (skip_interval (n:=11) (w:=0x83e04018081a08278081204) (by decide +kernel))
private theorem s7039x0_1 : Sum (candidate 7039) 1 192 (-1851) := checked (by decide +kernel)
private theorem s7039x1_2 : Sum (candidate 7039) 193 192 3994 := checked (by decide +kernel)
private theorem s7039x2_3 : Sum (candidate 7039) 385 111 (-1175) := checked (by decide +kernel)
private theorem s7039x1_3 : Sum (candidate 7039) 193 303 2819 := join (a:=193) (n:=192) (m:=111) (z:=3994) (w:=(-1175)) s7039x1_2 s7039x2_3
private theorem s7039x0_3 : Sum (candidate 7039) 1 495 968 := join (a:=1) (n:=192) (m:=303) (z:=(-1851)) (w:=2819) s7039x0_1 s7039x1_3
private theorem p7039x0_1 : Sum (page 7039) 0 32 130909 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7039x1_2 : Sum (page 7039) 32 32 (-105447) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7039x0_2 : Sum (page 7039) 0 64 25462 := join (a:=0) (n:=32) (m:=32) (z:=130909) (w:=(-105447)) p7039x0_1 p7039x1_2
private theorem p7039x2_3 : Sum (page 7039) 64 32 (-134774) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7039x3_4 : Sum (page 7039) 96 32 95573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7039x2_4 : Sum (page 7039) 64 64 (-39201) := join (a:=64) (n:=32) (m:=32) (z:=(-134774)) (w:=95573) p7039x2_3 p7039x3_4
private theorem p7039x0_4 : Sum (page 7039) 0 128 (-13739) := join (a:=0) (n:=64) (m:=64) (z:=25462) (w:=(-39201)) p7039x0_2 p7039x2_4
private theorem p7039x4_5 : Sum (page 7039) 128 32 14232 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7039x5_6 : Sum (page 7039) 160 32 4678 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7039x4_6 : Sum (page 7039) 128 64 18910 := join (a:=128) (n:=32) (m:=32) (z:=14232) (w:=4678) p7039x4_5 p7039x5_6
private theorem p7039x6_7 : Sum (page 7039) 192 32 (-62186) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7039x7_8 : Sum (page 7039) 224 32 68643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7039x8_9 : Sum (page 7039) 256 24 29480 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7039x7_9 : Sum (page 7039) 224 56 98123 := join (a:=224) (n:=32) (m:=24) (z:=68643) (w:=29480) p7039x7_8 p7039x8_9
private theorem p7039x6_9 : Sum (page 7039) 192 88 35937 := join (a:=192) (n:=32) (m:=56) (z:=(-62186)) (w:=98123) p7039x6_7 p7039x7_9
private theorem p7039x4_9 : Sum (page 7039) 128 152 54847 := join (a:=128) (n:=64) (m:=88) (z:=18910) (w:=35937) p7039x4_6 p7039x6_9
private theorem p7039x0_9 : Sum (page 7039) 0 280 41108 := join (a:=0) (n:=128) (m:=152) (z:=(-13739)) (w:=54847) p7039x0_4 p7039x4_9
private theorem r7039 : Mixed 7039 7040 := rect_one (certify (K:=495) (blocks:=280) (s:=968) (t:=41108) (by decide +kernel) s7039x0_3 p7039x0_9 (by decide +kernel))
private theorem g7039 : Mixed 7040 7043 := from_sparse (skip_interval (n:=3) (w:=0x80637) (by decide +kernel))
private theorem s7043x0_1 : Sum (candidate 7043) 1 192 (-1719) := checked (by decide +kernel)
private theorem s7043x1_2 : Sum (candidate 7043) 193 192 4024 := checked (by decide +kernel)
private theorem s7043x2_3 : Sum (candidate 7043) 385 111 (-1081) := checked (by decide +kernel)
private theorem s7043x1_3 : Sum (candidate 7043) 193 303 2943 := join (a:=193) (n:=192) (m:=111) (z:=4024) (w:=(-1081)) s7043x1_2 s7043x2_3
private theorem s7043x0_3 : Sum (candidate 7043) 1 495 1224 := join (a:=1) (n:=192) (m:=303) (z:=(-1719)) (w:=2943) s7043x0_1 s7043x1_3
private theorem p7043x0_1 : Sum (page 7043) 0 32 130850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7043x1_2 : Sum (page 7043) 32 32 (-105414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7043x0_2 : Sum (page 7043) 0 64 25436 := join (a:=0) (n:=32) (m:=32) (z:=130850) (w:=(-105414)) p7043x0_1 p7043x1_2
private theorem p7043x2_3 : Sum (page 7043) 64 32 (-134697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7043x3_4 : Sum (page 7043) 96 32 95448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7043x2_4 : Sum (page 7043) 64 64 (-39249) := join (a:=64) (n:=32) (m:=32) (z:=(-134697)) (w:=95448) p7043x2_3 p7043x3_4
private theorem p7043x0_4 : Sum (page 7043) 0 128 (-13813) := join (a:=0) (n:=64) (m:=64) (z:=25436) (w:=(-39249)) p7043x0_2 p7043x2_4
private theorem p7043x4_5 : Sum (page 7043) 128 32 14153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7043x5_6 : Sum (page 7043) 160 32 4589 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7043x4_6 : Sum (page 7043) 128 64 18742 := join (a:=128) (n:=32) (m:=32) (z:=14153) (w:=4589) p7043x4_5 p7043x5_6
private theorem p7043x6_7 : Sum (page 7043) 192 32 (-62202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7043x7_8 : Sum (page 7043) 224 32 68640 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7043x8_9 : Sum (page 7043) 256 24 29485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7043x7_9 : Sum (page 7043) 224 56 98125 := join (a:=224) (n:=32) (m:=24) (z:=68640) (w:=29485) p7043x7_8 p7043x8_9
private theorem p7043x6_9 : Sum (page 7043) 192 88 35923 := join (a:=192) (n:=32) (m:=56) (z:=(-62202)) (w:=98125) p7043x6_7 p7043x7_9
private theorem p7043x4_9 : Sum (page 7043) 128 152 54665 := join (a:=128) (n:=64) (m:=88) (z:=18742) (w:=35923) p7043x4_6 p7043x6_9
private theorem p7043x0_9 : Sum (page 7043) 0 280 40852 := join (a:=0) (n:=128) (m:=152) (z:=(-13813)) (w:=54665) p7043x0_4 p7043x4_9
private theorem r7043 : Mixed 7043 7044 := rect_one (certify (K:=495) (blocks:=280) (s:=1224) (t:=40852) (by decide +kernel) s7043x0_3 p7043x0_9 (by decide +kernel))
private theorem g7043 : Mixed 7044 7057 := from_sparse (skip_interval (n:=13) (w:=0x10028080604058080e080e8080a04) (by decide +kernel))
private theorem s7057x0_1 : Sum (candidate 7057) 1 192 (-1963) := checked (by decide +kernel)
private theorem s7057x1_2 : Sum (candidate 7057) 193 192 3972 := checked (by decide +kernel)
private theorem s7057x2_3 : Sum (candidate 7057) 385 111 (-831) := checked (by decide +kernel)
private theorem s7057x1_3 : Sum (candidate 7057) 193 303 3141 := join (a:=193) (n:=192) (m:=111) (z:=3972) (w:=(-831)) s7057x1_2 s7057x2_3
private theorem s7057x0_3 : Sum (candidate 7057) 1 495 1178 := join (a:=1) (n:=192) (m:=303) (z:=(-1963)) (w:=3141) s7057x0_1 s7057x1_3
private theorem p7057x0_1 : Sum (page 7057) 0 32 130542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7057x1_2 : Sum (page 7057) 32 32 (-105131) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7057x0_2 : Sum (page 7057) 0 64 25411 := join (a:=0) (n:=32) (m:=32) (z:=130542) (w:=(-105131)) p7057x0_1 p7057x1_2
private theorem p7057x2_3 : Sum (page 7057) 64 32 (-134404) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7057x3_4 : Sum (page 7057) 96 32 95321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7057x2_4 : Sum (page 7057) 64 64 (-39083) := join (a:=64) (n:=32) (m:=32) (z:=(-134404)) (w:=95321) p7057x2_3 p7057x3_4
private theorem p7057x0_4 : Sum (page 7057) 0 128 (-13672) := join (a:=0) (n:=64) (m:=64) (z:=25411) (w:=(-39083)) p7057x0_2 p7057x2_4
private theorem p7057x4_5 : Sum (page 7057) 128 32 14065 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7057x5_6 : Sum (page 7057) 160 32 4581 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7057x4_6 : Sum (page 7057) 128 64 18646 := join (a:=128) (n:=32) (m:=32) (z:=14065) (w:=4581) p7057x4_5 p7057x5_6
private theorem p7057x6_7 : Sum (page 7057) 192 32 (-62053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7057x7_8 : Sum (page 7057) 224 32 68527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7057x8_9 : Sum (page 7057) 256 23 26975 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7057x7_9 : Sum (page 7057) 224 55 95502 := join (a:=224) (n:=32) (m:=23) (z:=68527) (w:=26975) p7057x7_8 p7057x8_9
private theorem p7057x6_9 : Sum (page 7057) 192 87 33449 := join (a:=192) (n:=32) (m:=55) (z:=(-62053)) (w:=95502) p7057x6_7 p7057x7_9
private theorem p7057x4_9 : Sum (page 7057) 128 151 52095 := join (a:=128) (n:=64) (m:=87) (z:=18646) (w:=33449) p7057x4_6 p7057x6_9
private theorem p7057x0_9 : Sum (page 7057) 0 279 38423 := join (a:=0) (n:=128) (m:=151) (z:=(-13672)) (w:=52095) p7057x0_4 p7057x4_9
private theorem r7057 : Mixed 7057 7058 := rect_one (certify (K:=495) (blocks:=279) (s:=1178) (t:=38423) (by decide +kernel) s7057x0_3 p7057x0_9 (by decide +kernel))
private theorem g7057 : Mixed 7058 7069 := from_sparse (skip_interval (n:=11) (w:=0x104a02048200e020b8100602) (by decide +kernel))
private theorem s7069x0_1 : Sum (candidate 7069) 1 192 (-1844) := checked (by decide +kernel)
private theorem s7069x1_2 : Sum (candidate 7069) 193 192 3735 := checked (by decide +kernel)
private theorem s7069x2_3 : Sum (candidate 7069) 385 111 (-854) := checked (by decide +kernel)
private theorem s7069x1_3 : Sum (candidate 7069) 193 303 2881 := join (a:=193) (n:=192) (m:=111) (z:=3735) (w:=(-854)) s7069x1_2 s7069x2_3
private theorem s7069x0_3 : Sum (candidate 7069) 1 495 1037 := join (a:=1) (n:=192) (m:=303) (z:=(-1844)) (w:=2881) s7069x0_1 s7069x1_3
private theorem p7069x0_1 : Sum (page 7069) 0 32 130358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7069x1_2 : Sum (page 7069) 32 32 (-104991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7069x0_2 : Sum (page 7069) 0 64 25367 := join (a:=0) (n:=32) (m:=32) (z:=130358) (w:=(-104991)) p7069x0_1 p7069x1_2
private theorem p7069x2_3 : Sum (page 7069) 64 32 (-134178) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7069x3_4 : Sum (page 7069) 96 32 95148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7069x2_4 : Sum (page 7069) 64 64 (-39030) := join (a:=64) (n:=32) (m:=32) (z:=(-134178)) (w:=95148) p7069x2_3 p7069x3_4
private theorem p7069x0_4 : Sum (page 7069) 0 128 (-13663) := join (a:=0) (n:=64) (m:=64) (z:=25367) (w:=(-39030)) p7069x0_2 p7069x2_4
private theorem p7069x4_5 : Sum (page 7069) 128 32 14135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7069x5_6 : Sum (page 7069) 160 32 4662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7069x4_6 : Sum (page 7069) 128 64 18797 := join (a:=128) (n:=32) (m:=32) (z:=14135) (w:=4662) p7069x4_5 p7069x5_6
private theorem p7069x6_7 : Sum (page 7069) 192 32 (-61863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7069x7_8 : Sum (page 7069) 224 32 68416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7069x8_9 : Sum (page 7069) 256 23 26877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7069x7_9 : Sum (page 7069) 224 55 95293 := join (a:=224) (n:=32) (m:=23) (z:=68416) (w:=26877) p7069x7_8 p7069x8_9
private theorem p7069x6_9 : Sum (page 7069) 192 87 33430 := join (a:=192) (n:=32) (m:=55) (z:=(-61863)) (w:=95293) p7069x6_7 p7069x7_9
private theorem p7069x4_9 : Sum (page 7069) 128 151 52227 := join (a:=128) (n:=64) (m:=87) (z:=18797) (w:=33430) p7069x4_6 p7069x6_9
private theorem p7069x0_9 : Sum (page 7069) 0 279 38564 := join (a:=0) (n:=128) (m:=151) (z:=(-13663)) (w:=52227) p7069x0_4 p7069x4_9
private theorem r7069 : Mixed 7069 7070 := rect_one (certify (K:=495) (blocks:=279) (s:=1037) (t:=38564) (by decide +kernel) s7069x0_3 p7069x0_9 (by decide +kernel))
private theorem g7069 : Mixed 7070 7079 := from_sparse (skip_interval (n:=9) (w:=0x2018103202058800602) (by decide +kernel))
private theorem s7079x0_1 : Sum (candidate 7079) 1 192 (-1564) := checked (by decide +kernel)
private theorem s7079x1_2 : Sum (candidate 7079) 193 192 3436 := checked (by decide +kernel)
private theorem s7079x2_3 : Sum (candidate 7079) 385 110 (-747) := checked (by decide +kernel)
private theorem s7079x1_3 : Sum (candidate 7079) 193 302 2689 := join (a:=193) (n:=192) (m:=110) (z:=3436) (w:=(-747)) s7079x1_2 s7079x2_3
private theorem s7079x0_3 : Sum (candidate 7079) 1 494 1125 := join (a:=1) (n:=192) (m:=302) (z:=(-1564)) (w:=2689) s7079x0_1 s7079x1_3
private theorem p7079x0_1 : Sum (page 7079) 0 32 130112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7079x1_2 : Sum (page 7079) 32 32 (-104857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7079x0_2 : Sum (page 7079) 0 64 25255 := join (a:=0) (n:=32) (m:=32) (z:=130112) (w:=(-104857)) p7079x0_1 p7079x1_2
private theorem p7079x2_3 : Sum (page 7079) 64 32 (-133893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7079x3_4 : Sum (page 7079) 96 32 95020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7079x2_4 : Sum (page 7079) 64 64 (-38873) := join (a:=64) (n:=32) (m:=32) (z:=(-133893)) (w:=95020) p7079x2_3 p7079x3_4
private theorem p7079x0_4 : Sum (page 7079) 0 128 (-13618) := join (a:=0) (n:=64) (m:=64) (z:=25255) (w:=(-38873)) p7079x0_2 p7079x2_4
private theorem p7079x4_5 : Sum (page 7079) 128 32 14036 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7079x5_6 : Sum (page 7079) 160 32 4602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7079x4_6 : Sum (page 7079) 128 64 18638 := join (a:=128) (n:=32) (m:=32) (z:=14036) (w:=4602) p7079x4_5 p7079x5_6
private theorem p7079x6_7 : Sum (page 7079) 192 32 (-61787) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7079x7_8 : Sum (page 7079) 224 32 68294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7079x8_9 : Sum (page 7079) 256 23 26869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7079x7_9 : Sum (page 7079) 224 55 95163 := join (a:=224) (n:=32) (m:=23) (z:=68294) (w:=26869) p7079x7_8 p7079x8_9
private theorem p7079x6_9 : Sum (page 7079) 192 87 33376 := join (a:=192) (n:=32) (m:=55) (z:=(-61787)) (w:=95163) p7079x6_7 p7079x7_9
private theorem p7079x4_9 : Sum (page 7079) 128 151 52014 := join (a:=128) (n:=64) (m:=87) (z:=18638) (w:=33376) p7079x4_6 p7079x6_9
private theorem p7079x0_9 : Sum (page 7079) 0 279 38396 := join (a:=0) (n:=128) (m:=151) (z:=(-13618)) (w:=52014) p7079x0_4 p7079x4_9
private theorem r7079 : Mixed 7079 7080 := rect_one (certify (K:=494) (blocks:=279) (s:=1125) (t:=38396) (by decide +kernel) s7079x0_3 p7079x0_9 (by decide +kernel))
private theorem g7079 : Mixed 7080 7103 := from_sparse (skip_interval (n:=23) (w:=0x836040f8085e08018085204038080610098080a04048089208) (by decide +kernel))
private theorem s7103x0_1 : Sum (candidate 7103) 1 192 (-1850) := checked (by decide +kernel)
private theorem s7103x1_2 : Sum (candidate 7103) 193 192 3626 := checked (by decide +kernel)
private theorem s7103x2_3 : Sum (candidate 7103) 385 108 (-603) := checked (by decide +kernel)
private theorem s7103x1_3 : Sum (candidate 7103) 193 300 3023 := join (a:=193) (n:=192) (m:=108) (z:=3626) (w:=(-603)) s7103x1_2 s7103x2_3
private theorem s7103x0_3 : Sum (candidate 7103) 1 492 1173 := join (a:=1) (n:=192) (m:=300) (z:=(-1850)) (w:=3023) s7103x0_1 s7103x1_3
private theorem p7103x0_1 : Sum (page 7103) 0 32 129677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7103x1_2 : Sum (page 7103) 32 32 (-104552) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7103x0_2 : Sum (page 7103) 0 64 25125 := join (a:=0) (n:=32) (m:=32) (z:=129677) (w:=(-104552)) p7103x0_1 p7103x1_2
private theorem p7103x2_3 : Sum (page 7103) 64 32 (-133486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7103x3_4 : Sum (page 7103) 96 32 94714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7103x2_4 : Sum (page 7103) 64 64 (-38772) := join (a:=64) (n:=32) (m:=32) (z:=(-133486)) (w:=94714) p7103x2_3 p7103x3_4
private theorem p7103x0_4 : Sum (page 7103) 0 128 (-13647) := join (a:=0) (n:=64) (m:=64) (z:=25125) (w:=(-38772)) p7103x0_2 p7103x2_4
private theorem p7103x4_5 : Sum (page 7103) 128 32 14108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7103x5_6 : Sum (page 7103) 160 32 4562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7103x4_6 : Sum (page 7103) 128 64 18670 := join (a:=128) (n:=32) (m:=32) (z:=14108) (w:=4562) p7103x4_5 p7103x5_6
private theorem p7103x6_7 : Sum (page 7103) 192 32 (-61624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7103x7_8 : Sum (page 7103) 224 32 68062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7103x8_9 : Sum (page 7103) 256 23 26727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7103x7_9 : Sum (page 7103) 224 55 94789 := join (a:=224) (n:=32) (m:=23) (z:=68062) (w:=26727) p7103x7_8 p7103x8_9
private theorem p7103x6_9 : Sum (page 7103) 192 87 33165 := join (a:=192) (n:=32) (m:=55) (z:=(-61624)) (w:=94789) p7103x6_7 p7103x7_9
private theorem p7103x4_9 : Sum (page 7103) 128 151 51835 := join (a:=128) (n:=64) (m:=87) (z:=18670) (w:=33165) p7103x4_6 p7103x6_9
private theorem p7103x0_9 : Sum (page 7103) 0 279 38188 := join (a:=0) (n:=128) (m:=151) (z:=(-13647)) (w:=51835) p7103x0_4 p7103x4_9
private theorem r7103 : Mixed 7103 7104 := rect_one (certify (K:=492) (blocks:=279) (s:=1173) (t:=38188) (by decide +kernel) s7103x0_3 p7103x0_9 (by decide +kernel))
private theorem g7103 : Mixed 7104 7109 := from_sparse (skip_interval (n:=5) (w:=0x4018080a40) (by decide +kernel))
private theorem s7109x0_1 : Sum (candidate 7109) 1 192 (-1573) := checked (by decide +kernel)
private theorem s7109x1_2 : Sum (candidate 7109) 193 192 3393 := checked (by decide +kernel)
private theorem s7109x2_3 : Sum (candidate 7109) 385 110 (-356) := checked (by decide +kernel)
private theorem s7109x1_3 : Sum (candidate 7109) 193 302 3037 := join (a:=193) (n:=192) (m:=110) (z:=3393) (w:=(-356)) s7109x1_2 s7109x2_3
private theorem s7109x0_3 : Sum (candidate 7109) 1 494 1464 := join (a:=1) (n:=192) (m:=302) (z:=(-1573)) (w:=3037) s7109x0_1 s7109x1_3
private theorem p7109x0_1 : Sum (page 7109) 0 32 129561 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7109x1_2 : Sum (page 7109) 32 32 (-104407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7109x0_2 : Sum (page 7109) 0 64 25154 := join (a:=0) (n:=32) (m:=32) (z:=129561) (w:=(-104407)) p7109x0_1 p7109x1_2
private theorem p7109x2_3 : Sum (page 7109) 64 32 (-133471) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7109x3_4 : Sum (page 7109) 96 32 94624 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7109x2_4 : Sum (page 7109) 64 64 (-38847) := join (a:=64) (n:=32) (m:=32) (z:=(-133471)) (w:=94624) p7109x2_3 p7109x3_4
private theorem p7109x0_4 : Sum (page 7109) 0 128 (-13693) := join (a:=0) (n:=64) (m:=64) (z:=25154) (w:=(-38847)) p7109x0_2 p7109x2_4
private theorem p7109x4_5 : Sum (page 7109) 128 32 14069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7109x5_6 : Sum (page 7109) 160 32 4586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7109x4_6 : Sum (page 7109) 128 64 18655 := join (a:=128) (n:=32) (m:=32) (z:=14069) (w:=4586) p7109x4_5 p7109x5_6
private theorem p7109x6_7 : Sum (page 7109) 192 32 (-61579) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7109x7_8 : Sum (page 7109) 224 32 67981 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7109x8_9 : Sum (page 7109) 256 22 25211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7109x7_9 : Sum (page 7109) 224 54 93192 := join (a:=224) (n:=32) (m:=22) (z:=67981) (w:=25211) p7109x7_8 p7109x8_9
private theorem p7109x6_9 : Sum (page 7109) 192 86 31613 := join (a:=192) (n:=32) (m:=54) (z:=(-61579)) (w:=93192) p7109x6_7 p7109x7_9
private theorem p7109x4_9 : Sum (page 7109) 128 150 50268 := join (a:=128) (n:=64) (m:=86) (z:=18655) (w:=31613) p7109x4_6 p7109x6_9
private theorem p7109x0_9 : Sum (page 7109) 0 278 36575 := join (a:=0) (n:=128) (m:=150) (z:=(-13693)) (w:=50268) p7109x0_4 p7109x4_9
private theorem r7109 : Mixed 7109 7110 := rect_one (certify (K:=494) (blocks:=278) (s:=1464) (t:=36575) (by decide +kernel) s7109x0_3 p7109x0_9 (by decide +kernel))
private theorem g7109 : Mixed 7110 7121 := from_sparse (skip_interval (n:=11) (w:=0x401202058100a02018201a02) (by decide +kernel))
private theorem s7121x0_1 : Sum (candidate 7121) 1 192 (-1691) := checked (by decide +kernel)
private theorem s7121x1_2 : Sum (candidate 7121) 193 192 3384 := checked (by decide +kernel)
private theorem s7121x2_3 : Sum (candidate 7121) 385 109 (-219) := checked (by decide +kernel)
private theorem s7121x1_3 : Sum (candidate 7121) 193 301 3165 := join (a:=193) (n:=192) (m:=109) (z:=3384) (w:=(-219)) s7121x1_2 s7121x2_3
private theorem s7121x0_3 : Sum (candidate 7121) 1 493 1474 := join (a:=1) (n:=192) (m:=301) (z:=(-1691)) (w:=3165) s7121x0_1 s7121x1_3
private theorem p7121x0_1 : Sum (page 7121) 0 32 129361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7121x1_2 : Sum (page 7121) 32 32 (-104256) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7121x0_2 : Sum (page 7121) 0 64 25105 := join (a:=0) (n:=32) (m:=32) (z:=129361) (w:=(-104256)) p7121x0_1 p7121x1_2
private theorem p7121x2_3 : Sum (page 7121) 64 32 (-133177) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7121x3_4 : Sum (page 7121) 96 32 94427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7121x2_4 : Sum (page 7121) 64 64 (-38750) := join (a:=64) (n:=32) (m:=32) (z:=(-133177)) (w:=94427) p7121x2_3 p7121x3_4
private theorem p7121x0_4 : Sum (page 7121) 0 128 (-13645) := join (a:=0) (n:=64) (m:=64) (z:=25105) (w:=(-38750)) p7121x0_2 p7121x2_4
private theorem p7121x4_5 : Sum (page 7121) 128 32 13967 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7121x5_6 : Sum (page 7121) 160 32 4490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7121x4_6 : Sum (page 7121) 128 64 18457 := join (a:=128) (n:=32) (m:=32) (z:=13967) (w:=4490) p7121x4_5 p7121x5_6
private theorem p7121x6_7 : Sum (page 7121) 192 32 (-61420) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7121x7_8 : Sum (page 7121) 224 32 67876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7121x8_9 : Sum (page 7121) 256 22 25220 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7121x7_9 : Sum (page 7121) 224 54 93096 := join (a:=224) (n:=32) (m:=22) (z:=67876) (w:=25220) p7121x7_8 p7121x8_9
private theorem p7121x6_9 : Sum (page 7121) 192 86 31676 := join (a:=192) (n:=32) (m:=54) (z:=(-61420)) (w:=93096) p7121x6_7 p7121x7_9
private theorem p7121x4_9 : Sum (page 7121) 128 150 50133 := join (a:=128) (n:=64) (m:=86) (z:=18457) (w:=31676) p7121x4_6 p7121x6_9
private theorem p7121x0_9 : Sum (page 7121) 0 278 36488 := join (a:=0) (n:=128) (m:=150) (z:=(-13645)) (w:=50133) p7121x0_4 p7121x4_9
private theorem r7121 : Mixed 7121 7122 := rect_one (certify (K:=493) (blocks:=278) (s:=1474) (t:=36488) (by decide +kernel) s7121x0_3 p7121x0_9 (by decide +kernel))
private theorem g7121 : Mixed 7122 7127 := from_sparse (skip_interval (n:=5) (w:=0x2018102202) (by decide +kernel))
private theorem h0_1 : Mixed 6719 6720 := r6719
private theorem h1_2 : Mixed 6720 6733 := g6719
private theorem h2_3 : Mixed 6733 6734 := r6733
private theorem h1_3 : Mixed 6720 6734 := mixed_join (b:=6733) h1_2 h2_3
private theorem h0_3 : Mixed 6719 6734 := mixed_join (b:=6720) h0_1 h1_3
private theorem h3_4 : Mixed 6734 6737 := g6733
private theorem h4_5 : Mixed 6737 6738 := r6737
private theorem h5_6 : Mixed 6738 6761 := g6737
private theorem h4_6 : Mixed 6737 6761 := mixed_join (b:=6738) h4_5 h5_6
private theorem h3_6 : Mixed 6734 6761 := mixed_join (b:=6737) h3_4 h4_6
private theorem h0_6 : Mixed 6719 6761 := mixed_join (b:=6734) h0_3 h3_6
private theorem h6_7 : Mixed 6761 6762 := r6761
private theorem h7_8 : Mixed 6762 6763 := g6761
private theorem h8_9 : Mixed 6763 6764 := r6763
private theorem h7_9 : Mixed 6762 6764 := mixed_join (b:=6763) h7_8 h8_9
private theorem h6_9 : Mixed 6761 6764 := mixed_join (b:=6762) h6_7 h7_9
private theorem h9_10 : Mixed 6764 6779 := g6763
private theorem h10_11 : Mixed 6779 6780 := r6779
private theorem h11_12 : Mixed 6780 6781 := g6779
private theorem h10_12 : Mixed 6779 6781 := mixed_join (b:=6780) h10_11 h11_12
private theorem h9_12 : Mixed 6764 6781 := mixed_join (b:=6779) h9_10 h10_12
private theorem h6_12 : Mixed 6761 6781 := mixed_join (b:=6764) h6_9 h9_12
private theorem h0_12 : Mixed 6719 6781 := mixed_join (b:=6761) h0_6 h6_12
private theorem h12_13 : Mixed 6781 6782 := r6781
private theorem h13_14 : Mixed 6782 6791 := g6781
private theorem h14_15 : Mixed 6791 6792 := r6791
private theorem h13_15 : Mixed 6782 6792 := mixed_join (b:=6791) h13_14 h14_15
private theorem h12_15 : Mixed 6781 6792 := mixed_join (b:=6782) h12_13 h13_15
private theorem h15_16 : Mixed 6792 6793 := g6791
private theorem h16_17 : Mixed 6793 6794 := r6793
private theorem h17_18 : Mixed 6794 6803 := g6793
private theorem h16_18 : Mixed 6793 6803 := mixed_join (b:=6794) h16_17 h17_18
private theorem h15_18 : Mixed 6792 6803 := mixed_join (b:=6793) h15_16 h16_18
private theorem h12_18 : Mixed 6781 6803 := mixed_join (b:=6792) h12_15 h15_18
private theorem h18_19 : Mixed 6803 6804 := r6803
private theorem h19_20 : Mixed 6804 6823 := g6803
private theorem h20_21 : Mixed 6823 6824 := r6823
private theorem h19_21 : Mixed 6804 6824 := mixed_join (b:=6823) h19_20 h20_21
private theorem h18_21 : Mixed 6803 6824 := mixed_join (b:=6804) h18_19 h19_21
private theorem h21_22 : Mixed 6824 6827 := g6823
private theorem h22_23 : Mixed 6827 6828 := r6827
private theorem h23_24 : Mixed 6828 6829 := g6827
private theorem h22_24 : Mixed 6827 6829 := mixed_join (b:=6828) h22_23 h23_24
private theorem h21_24 : Mixed 6824 6829 := mixed_join (b:=6827) h21_22 h22_24
private theorem h18_24 : Mixed 6803 6829 := mixed_join (b:=6824) h18_21 h21_24
private theorem h12_24 : Mixed 6781 6829 := mixed_join (b:=6803) h12_18 h18_24
private theorem h0_24 : Mixed 6719 6829 := mixed_join (b:=6781) h0_12 h12_24
private theorem h24_25 : Mixed 6829 6830 := r6829
private theorem h25_26 : Mixed 6830 6833 := g6829
private theorem h26_27 : Mixed 6833 6834 := r6833
private theorem h25_27 : Mixed 6830 6834 := mixed_join (b:=6833) h25_26 h26_27
private theorem h24_27 : Mixed 6829 6834 := mixed_join (b:=6830) h24_25 h25_27
private theorem h27_28 : Mixed 6834 6841 := g6833
private theorem h28_29 : Mixed 6841 6842 := r6841
private theorem h29_30 : Mixed 6842 6857 := g6841
private theorem h28_30 : Mixed 6841 6857 := mixed_join (b:=6842) h28_29 h29_30
private theorem h27_30 : Mixed 6834 6857 := mixed_join (b:=6841) h27_28 h28_30
private theorem h24_30 : Mixed 6829 6857 := mixed_join (b:=6834) h24_27 h27_30
private theorem h30_31 : Mixed 6857 6858 := r6857
private theorem h31_32 : Mixed 6858 6859 := g6857
private theorem h32_33 : Mixed 6859 6860 := r6859
private theorem h31_33 : Mixed 6858 6860 := mixed_join (b:=6859) h31_32 h32_33
private theorem h30_33 : Mixed 6857 6860 := mixed_join (b:=6858) h30_31 h31_33
private theorem h33_34 : Mixed 6860 6863 := g6859
private theorem h34_35 : Mixed 6863 6864 := r6863
private theorem h35_36 : Mixed 6864 6869 := g6863
private theorem h34_36 : Mixed 6863 6869 := mixed_join (b:=6864) h34_35 h35_36
private theorem h33_36 : Mixed 6860 6869 := mixed_join (b:=6863) h33_34 h34_36
private theorem h30_36 : Mixed 6857 6869 := mixed_join (b:=6860) h30_33 h33_36
private theorem h24_36 : Mixed 6829 6869 := mixed_join (b:=6857) h24_30 h30_36
private theorem h36_37 : Mixed 6869 6870 := r6869
private theorem h37_38 : Mixed 6870 6871 := g6869
private theorem h38_39 : Mixed 6871 6872 := r6871
private theorem h37_39 : Mixed 6870 6872 := mixed_join (b:=6871) h37_38 h38_39
private theorem h36_39 : Mixed 6869 6872 := mixed_join (b:=6870) h36_37 h37_39
private theorem h39_40 : Mixed 6872 6883 := g6871
private theorem h40_41 : Mixed 6883 6884 := r6883
private theorem h41_42 : Mixed 6884 6889 := g6883
private theorem h40_42 : Mixed 6883 6889 := mixed_join (b:=6884) h40_41 h41_42
private theorem h39_42 : Mixed 6872 6889 := mixed_join (b:=6883) h39_40 h40_42
private theorem h36_42 : Mixed 6869 6889 := mixed_join (b:=6872) h36_39 h39_42
private theorem h42_43 : Mixed 6889 6890 := r6889
private theorem h43_44 : Mixed 6890 6899 := g6889
private theorem h44_45 : Mixed 6899 6900 := r6899
private theorem h43_45 : Mixed 6890 6900 := mixed_join (b:=6899) h43_44 h44_45
private theorem h42_45 : Mixed 6889 6900 := mixed_join (b:=6890) h42_43 h43_45
private theorem h45_46 : Mixed 6900 6907 := g6899
private theorem h46_47 : Mixed 6907 6908 := r6907
private theorem h47_48 : Mixed 6908 6911 := g6907
private theorem h46_48 : Mixed 6907 6911 := mixed_join (b:=6908) h46_47 h47_48
private theorem h45_48 : Mixed 6900 6911 := mixed_join (b:=6907) h45_46 h46_48
private theorem h42_48 : Mixed 6889 6911 := mixed_join (b:=6900) h42_45 h45_48
private theorem h36_48 : Mixed 6869 6911 := mixed_join (b:=6889) h36_42 h42_48
private theorem h24_48 : Mixed 6829 6911 := mixed_join (b:=6869) h24_36 h36_48
private theorem h0_48 : Mixed 6719 6911 := mixed_join (b:=6829) h0_24 h24_48
private theorem h48_49 : Mixed 6911 6912 := r6911
private theorem h49_50 : Mixed 6912 6917 := g6911
private theorem h50_51 : Mixed 6917 6918 := r6917
private theorem h49_51 : Mixed 6912 6918 := mixed_join (b:=6917) h49_50 h50_51
private theorem h48_51 : Mixed 6911 6918 := mixed_join (b:=6912) h48_49 h49_51
private theorem h51_52 : Mixed 6918 6947 := g6917
private theorem h52_53 : Mixed 6947 6948 := r6947
private theorem h53_54 : Mixed 6948 6949 := g6947
private theorem h52_54 : Mixed 6947 6949 := mixed_join (b:=6948) h52_53 h53_54
private theorem h51_54 : Mixed 6918 6949 := mixed_join (b:=6947) h51_52 h52_54
private theorem h48_54 : Mixed 6911 6949 := mixed_join (b:=6918) h48_51 h51_54
private theorem h54_55 : Mixed 6949 6950 := r6949
private theorem h55_56 : Mixed 6950 6959 := g6949
private theorem h56_57 : Mixed 6959 6960 := r6959
private theorem h55_57 : Mixed 6950 6960 := mixed_join (b:=6959) h55_56 h56_57
private theorem h54_57 : Mixed 6949 6960 := mixed_join (b:=6950) h54_55 h55_57
private theorem h57_58 : Mixed 6960 6961 := g6959
private theorem h58_59 : Mixed 6961 6962 := r6961
private theorem h59_60 : Mixed 6962 6967 := g6961
private theorem h58_60 : Mixed 6961 6967 := mixed_join (b:=6962) h58_59 h59_60
private theorem h57_60 : Mixed 6960 6967 := mixed_join (b:=6961) h57_58 h58_60
private theorem h54_60 : Mixed 6949 6967 := mixed_join (b:=6960) h54_57 h57_60
private theorem h48_60 : Mixed 6911 6967 := mixed_join (b:=6949) h48_54 h54_60
private theorem h60_61 : Mixed 6967 6968 := r6967
private theorem h61_62 : Mixed 6968 6971 := g6967
private theorem h62_63 : Mixed 6971 6972 := r6971
private theorem h61_63 : Mixed 6968 6972 := mixed_join (b:=6971) h61_62 h62_63
private theorem h60_63 : Mixed 6967 6972 := mixed_join (b:=6968) h60_61 h61_63
private theorem h63_64 : Mixed 6972 6977 := g6971
private theorem h64_65 : Mixed 6977 6978 := r6977
private theorem h65_66 : Mixed 6978 6983 := g6977
private theorem h64_66 : Mixed 6977 6983 := mixed_join (b:=6978) h64_65 h65_66
private theorem h63_66 : Mixed 6972 6983 := mixed_join (b:=6977) h63_64 h64_66
private theorem h60_66 : Mixed 6967 6983 := mixed_join (b:=6972) h60_63 h63_66
private theorem h66_67 : Mixed 6983 6984 := r6983
private theorem h67_68 : Mixed 6984 6991 := g6983
private theorem h68_69 : Mixed 6991 6992 := r6991
private theorem h67_69 : Mixed 6984 6992 := mixed_join (b:=6991) h67_68 h68_69
private theorem h66_69 : Mixed 6983 6992 := mixed_join (b:=6984) h66_67 h67_69
private theorem h69_70 : Mixed 6992 6997 := g6991
private theorem h70_71 : Mixed 6997 6998 := r6997
private theorem h71_72 : Mixed 6998 7001 := g6997
private theorem h70_72 : Mixed 6997 7001 := mixed_join (b:=6998) h70_71 h71_72
private theorem h69_72 : Mixed 6992 7001 := mixed_join (b:=6997) h69_70 h70_72
private theorem h66_72 : Mixed 6983 7001 := mixed_join (b:=6992) h66_69 h69_72
private theorem h60_72 : Mixed 6967 7001 := mixed_join (b:=6983) h60_66 h66_72
private theorem h48_72 : Mixed 6911 7001 := mixed_join (b:=6967) h48_60 h60_72
private theorem h72_73 : Mixed 7001 7002 := r7001
private theorem h73_74 : Mixed 7002 7013 := g7001
private theorem h74_75 : Mixed 7013 7014 := r7013
private theorem h73_75 : Mixed 7002 7014 := mixed_join (b:=7013) h73_74 h74_75
private theorem h72_75 : Mixed 7001 7014 := mixed_join (b:=7002) h72_73 h73_75
private theorem h75_76 : Mixed 7014 7019 := g7013
private theorem h76_77 : Mixed 7019 7020 := r7019
private theorem h77_78 : Mixed 7020 7027 := g7019
private theorem h76_78 : Mixed 7019 7027 := mixed_join (b:=7020) h76_77 h77_78
private theorem h75_78 : Mixed 7014 7027 := mixed_join (b:=7019) h75_76 h76_78
private theorem h72_78 : Mixed 7001 7027 := mixed_join (b:=7014) h72_75 h75_78
private theorem h78_79 : Mixed 7027 7028 := r7027
private theorem h79_80 : Mixed 7028 7039 := g7027
private theorem h80_81 : Mixed 7039 7040 := r7039
private theorem h79_81 : Mixed 7028 7040 := mixed_join (b:=7039) h79_80 h80_81
private theorem h78_81 : Mixed 7027 7040 := mixed_join (b:=7028) h78_79 h79_81
private theorem h81_82 : Mixed 7040 7043 := g7039
private theorem h82_83 : Mixed 7043 7044 := r7043
private theorem h83_84 : Mixed 7044 7057 := g7043
private theorem h82_84 : Mixed 7043 7057 := mixed_join (b:=7044) h82_83 h83_84
private theorem h81_84 : Mixed 7040 7057 := mixed_join (b:=7043) h81_82 h82_84
private theorem h78_84 : Mixed 7027 7057 := mixed_join (b:=7040) h78_81 h81_84
private theorem h72_84 : Mixed 7001 7057 := mixed_join (b:=7027) h72_78 h78_84
private theorem h84_85 : Mixed 7057 7058 := r7057
private theorem h85_86 : Mixed 7058 7069 := g7057
private theorem h86_87 : Mixed 7069 7070 := r7069
private theorem h85_87 : Mixed 7058 7070 := mixed_join (b:=7069) h85_86 h86_87
private theorem h84_87 : Mixed 7057 7070 := mixed_join (b:=7058) h84_85 h85_87
private theorem h87_88 : Mixed 7070 7079 := g7069
private theorem h88_89 : Mixed 7079 7080 := r7079
private theorem h89_90 : Mixed 7080 7103 := g7079
private theorem h88_90 : Mixed 7079 7103 := mixed_join (b:=7080) h88_89 h89_90
private theorem h87_90 : Mixed 7070 7103 := mixed_join (b:=7079) h87_88 h88_90
private theorem h84_90 : Mixed 7057 7103 := mixed_join (b:=7070) h84_87 h87_90
private theorem h90_91 : Mixed 7103 7104 := r7103
private theorem h91_92 : Mixed 7104 7109 := g7103
private theorem h92_93 : Mixed 7109 7110 := r7109
private theorem h91_93 : Mixed 7104 7110 := mixed_join (b:=7109) h91_92 h92_93
private theorem h90_93 : Mixed 7103 7110 := mixed_join (b:=7104) h90_91 h91_93
private theorem h93_94 : Mixed 7110 7121 := g7109
private theorem h94_95 : Mixed 7121 7122 := r7121
private theorem h95_96 : Mixed 7122 7127 := g7121
private theorem h94_96 : Mixed 7121 7127 := mixed_join (b:=7122) h94_95 h95_96
private theorem h93_96 : Mixed 7110 7127 := mixed_join (b:=7121) h93_94 h94_96
private theorem h90_96 : Mixed 7103 7127 := mixed_join (b:=7110) h90_93 h93_96
private theorem h84_96 : Mixed 7057 7127 := mixed_join (b:=7103) h84_90 h90_96
private theorem h72_96 : Mixed 7001 7127 := mixed_join (b:=7057) h72_84 h84_96
private theorem h48_96 : Mixed 6911 7127 := mixed_join (b:=7001) h48_72 h72_96
private theorem h0_96 : Mixed 6719 7127 := mixed_join (b:=6911) h0_48 h48_96
public theorem rows : Mixed 6719 7127 := h0_96
end ButheNumeric.Rect.RectGroup019
