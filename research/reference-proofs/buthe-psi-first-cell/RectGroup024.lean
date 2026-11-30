module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup024
private theorem s8849x0_1 : Sum (candidate 8849) 1 192 (-263) := checked (by decide +kernel)
private theorem s8849x1_2 : Sum (candidate 8849) 193 192 40 := checked (by decide +kernel)
private theorem s8849x2_3 : Sum (candidate 8849) 385 57 1010 := checked (by decide +kernel)
private theorem s8849x1_3 : Sum (candidate 8849) 193 249 1050 := join (a:=193) (n:=192) (m:=57) (z:=40) (w:=1010) s8849x1_2 s8849x2_3
private theorem s8849x0_3 : Sum (candidate 8849) 1 441 787 := join (a:=1) (n:=192) (m:=249) (z:=(-263)) (w:=1050) s8849x0_1 s8849x1_3
private theorem p8849x0_1 : Sum (page 8849) 0 32 104124 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8849x1_2 : Sum (page 8849) 32 32 (-83890) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8849x0_2 : Sum (page 8849) 0 64 20234 := join (a:=0) (n:=32) (m:=32) (z:=104124) (w:=(-83890)) p8849x0_1 p8849x1_2
private theorem p8849x2_3 : Sum (page 8849) 64 32 (-107145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8849x3_4 : Sum (page 8849) 96 32 76113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8849x2_4 : Sum (page 8849) 64 64 (-31032) := join (a:=64) (n:=32) (m:=32) (z:=(-107145)) (w:=76113) p8849x2_3 p8849x3_4
private theorem p8849x0_4 : Sum (page 8849) 0 128 (-10798) := join (a:=0) (n:=64) (m:=64) (z:=20234) (w:=(-31032)) p8849x0_2 p8849x2_4
private theorem p8849x4_5 : Sum (page 8849) 128 32 11362 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8849x5_6 : Sum (page 8849) 160 32 3635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8849x4_6 : Sum (page 8849) 128 64 14997 := join (a:=128) (n:=32) (m:=32) (z:=11362) (w:=3635) p8849x4_5 p8849x5_6
private theorem p8849x6_7 : Sum (page 8849) 192 32 (-49471) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8849x7_8 : Sum (page 8849) 224 26 10970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8849x6_8 : Sum (page 8849) 192 58 (-38501) := join (a:=192) (n:=32) (m:=26) (z:=(-49471)) (w:=10970) p8849x6_7 p8849x7_8
private theorem p8849x4_8 : Sum (page 8849) 128 122 (-23504) := join (a:=128) (n:=64) (m:=58) (z:=14997) (w:=(-38501)) p8849x4_6 p8849x6_8
private theorem p8849x0_8 : Sum (page 8849) 0 250 (-34302) := join (a:=0) (n:=128) (m:=122) (z:=(-10798)) (w:=(-23504)) p8849x0_4 p8849x4_8
private theorem r8849 : Mixed 8849 8850 := rect_one (certify (K:=441) (blocks:=250) (s:=787) (t:=(-34302)) (by decide +kernel) s8849x0_3 p8849x0_8 (by decide +kernel))
private theorem g8849 : Mixed 8850 8861 := from_sparse (skip_interval (n:=11) (w:=0x100602088200a02018106a02) (by decide +kernel))
private theorem s8861x0_1 : Sum (candidate 8861) 1 192 (-485) := checked (by decide +kernel)
private theorem s8861x1_2 : Sum (candidate 8861) 193 192 516 := checked (by decide +kernel)
private theorem s8861x2_3 : Sum (candidate 8861) 385 58 859 := checked (by decide +kernel)
private theorem s8861x1_3 : Sum (candidate 8861) 193 250 1375 := join (a:=193) (n:=192) (m:=58) (z:=516) (w:=859) s8861x1_2 s8861x2_3
private theorem s8861x0_3 : Sum (candidate 8861) 1 442 890 := join (a:=1) (n:=192) (m:=250) (z:=(-485)) (w:=1375) s8861x0_1 s8861x1_3
private theorem p8861x0_1 : Sum (page 8861) 0 32 103964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8861x1_2 : Sum (page 8861) 32 32 (-83826) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8861x0_2 : Sum (page 8861) 0 64 20138 := join (a:=0) (n:=32) (m:=32) (z:=103964) (w:=(-83826)) p8861x0_1 p8861x1_2
private theorem p8861x2_3 : Sum (page 8861) 64 32 (-106982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8861x3_4 : Sum (page 8861) 96 32 75865 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8861x2_4 : Sum (page 8861) 64 64 (-31117) := join (a:=64) (n:=32) (m:=32) (z:=(-106982)) (w:=75865) p8861x2_3 p8861x3_4
private theorem p8861x0_4 : Sum (page 8861) 0 128 (-10979) := join (a:=0) (n:=64) (m:=64) (z:=20138) (w:=(-31117)) p8861x0_2 p8861x2_4
private theorem p8861x4_5 : Sum (page 8861) 128 32 11338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8861x5_6 : Sum (page 8861) 160 32 3643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8861x4_6 : Sum (page 8861) 128 64 14981 := join (a:=128) (n:=32) (m:=32) (z:=11338) (w:=3643) p8861x4_5 p8861x5_6
private theorem p8861x6_7 : Sum (page 8861) 192 32 (-49461) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8861x7_8 : Sum (page 8861) 224 25 23354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8861x6_8 : Sum (page 8861) 192 57 (-26107) := join (a:=192) (n:=32) (m:=25) (z:=(-49461)) (w:=23354) p8861x6_7 p8861x7_8
private theorem p8861x4_8 : Sum (page 8861) 128 121 (-11126) := join (a:=128) (n:=64) (m:=57) (z:=14981) (w:=(-26107)) p8861x4_6 p8861x6_8
private theorem p8861x0_8 : Sum (page 8861) 0 249 (-22105) := join (a:=0) (n:=128) (m:=121) (z:=(-10979)) (w:=(-11126)) p8861x0_4 p8861x4_8
private theorem r8861 : Mixed 8861 8862 := rect_one (certify (K:=442) (blocks:=249) (s:=890) (t:=(-22105)) (by decide +kernel) s8861x0_3 p8861x0_8 (by decide +kernel))
private theorem g8861 : Mixed 8862 8863 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s8863x0_1 : Sum (candidate 8863) 1 192 (-503) := checked (by decide +kernel)
private theorem s8863x1_2 : Sum (candidate 8863) 193 192 621 := checked (by decide +kernel)
private theorem s8863x2_3 : Sum (candidate 8863) 385 58 858 := checked (by decide +kernel)
private theorem s8863x1_3 : Sum (candidate 8863) 193 250 1479 := join (a:=193) (n:=192) (m:=58) (z:=621) (w:=858) s8863x1_2 s8863x2_3
private theorem s8863x0_3 : Sum (candidate 8863) 1 442 976 := join (a:=1) (n:=192) (m:=250) (z:=(-503)) (w:=1479) s8863x0_1 s8863x1_3
private theorem p8863x0_1 : Sum (page 8863) 0 32 103966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8863x1_2 : Sum (page 8863) 32 32 (-83694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8863x0_2 : Sum (page 8863) 0 64 20272 := join (a:=0) (n:=32) (m:=32) (z:=103966) (w:=(-83694)) p8863x0_1 p8863x1_2
private theorem p8863x2_3 : Sum (page 8863) 64 32 (-107035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8863x3_4 : Sum (page 8863) 96 32 75815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8863x2_4 : Sum (page 8863) 64 64 (-31220) := join (a:=64) (n:=32) (m:=32) (z:=(-107035)) (w:=75815) p8863x2_3 p8863x3_4
private theorem p8863x0_4 : Sum (page 8863) 0 128 (-10948) := join (a:=0) (n:=64) (m:=64) (z:=20272) (w:=(-31220)) p8863x0_2 p8863x2_4
private theorem p8863x4_5 : Sum (page 8863) 128 32 11261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8863x5_6 : Sum (page 8863) 160 32 3630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8863x4_6 : Sum (page 8863) 128 64 14891 := join (a:=128) (n:=32) (m:=32) (z:=11261) (w:=3630) p8863x4_5 p8863x5_6
private theorem p8863x6_7 : Sum (page 8863) 192 32 (-49461) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8863x7_8 : Sum (page 8863) 224 25 23327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8863x6_8 : Sum (page 8863) 192 57 (-26134) := join (a:=192) (n:=32) (m:=25) (z:=(-49461)) (w:=23327) p8863x6_7 p8863x7_8
private theorem p8863x4_8 : Sum (page 8863) 128 121 (-11243) := join (a:=128) (n:=64) (m:=57) (z:=14891) (w:=(-26134)) p8863x4_6 p8863x6_8
private theorem p8863x0_8 : Sum (page 8863) 0 249 (-22191) := join (a:=0) (n:=128) (m:=121) (z:=(-10948)) (w:=(-11243)) p8863x0_4 p8863x4_8
private theorem r8863 : Mixed 8863 8864 := rect_one (certify (K:=442) (blocks:=249) (s:=976) (t:=(-22191)) (by decide +kernel) s8863x0_3 p8863x0_8 (by decide +kernel))
private theorem g8863 : Mixed 8864 8867 := from_sparse (skip_interval (n:=3) (w:=0x81220) (by decide +kernel))
private theorem s8867x0_1 : Sum (candidate 8867) 1 192 (-796) := checked (by decide +kernel)
private theorem s8867x1_2 : Sum (candidate 8867) 193 192 708 := checked (by decide +kernel)
private theorem s8867x2_3 : Sum (candidate 8867) 385 58 792 := checked (by decide +kernel)
private theorem s8867x1_3 : Sum (candidate 8867) 193 250 1500 := join (a:=193) (n:=192) (m:=58) (z:=708) (w:=792) s8867x1_2 s8867x2_3
private theorem s8867x0_3 : Sum (candidate 8867) 1 442 704 := join (a:=1) (n:=192) (m:=250) (z:=(-796)) (w:=1500) s8867x0_1 s8867x1_3
private theorem p8867x0_1 : Sum (page 8867) 0 32 103916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8867x1_2 : Sum (page 8867) 32 32 (-83742) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8867x0_2 : Sum (page 8867) 0 64 20174 := join (a:=0) (n:=32) (m:=32) (z:=103916) (w:=(-83742)) p8867x0_1 p8867x1_2
private theorem p8867x2_3 : Sum (page 8867) 64 32 (-106890) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8867x3_4 : Sum (page 8867) 96 32 75912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8867x2_4 : Sum (page 8867) 64 64 (-30978) := join (a:=64) (n:=32) (m:=32) (z:=(-106890)) (w:=75912) p8867x2_3 p8867x3_4
private theorem p8867x0_4 : Sum (page 8867) 0 128 (-10804) := join (a:=0) (n:=64) (m:=64) (z:=20174) (w:=(-30978)) p8867x0_2 p8867x2_4
private theorem p8867x4_5 : Sum (page 8867) 128 32 11207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8867x5_6 : Sum (page 8867) 160 32 3672 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8867x4_6 : Sum (page 8867) 128 64 14879 := join (a:=128) (n:=32) (m:=32) (z:=11207) (w:=3672) p8867x4_5 p8867x5_6
private theorem p8867x6_7 : Sum (page 8867) 192 32 (-49328) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8867x7_8 : Sum (page 8867) 224 25 23334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8867x6_8 : Sum (page 8867) 192 57 (-25994) := join (a:=192) (n:=32) (m:=25) (z:=(-49328)) (w:=23334) p8867x6_7 p8867x7_8
private theorem p8867x4_8 : Sum (page 8867) 128 121 (-11115) := join (a:=128) (n:=64) (m:=57) (z:=14879) (w:=(-25994)) p8867x4_6 p8867x6_8
private theorem p8867x0_8 : Sum (page 8867) 0 249 (-21919) := join (a:=0) (n:=128) (m:=121) (z:=(-10804)) (w:=(-11115)) p8867x0_4 p8867x4_8
private theorem r8867 : Mixed 8867 8868 := rect_one (certify (K:=442) (blocks:=249) (s:=704) (t:=(-21919)) (by decide +kernel) s8867x0_3 p8867x0_8 (by decide +kernel))
private theorem g8867 : Mixed 8868 8887 := from_sparse (skip_interval (n:=19) (w:=0x80a040d808a610068080604238082608018086204) (by decide +kernel))
private theorem s8887x0_1 : Sum (candidate 8887) 1 192 (-399) := checked (by decide +kernel)
private theorem s8887x1_2 : Sum (candidate 8887) 193 192 477 := checked (by decide +kernel)
private theorem s8887x2_3 : Sum (candidate 8887) 385 57 705 := checked (by decide +kernel)
private theorem s8887x1_3 : Sum (candidate 8887) 193 249 1182 := join (a:=193) (n:=192) (m:=57) (z:=477) (w:=705) s8887x1_2 s8887x2_3
private theorem s8887x0_3 : Sum (candidate 8887) 1 441 783 := join (a:=1) (n:=192) (m:=249) (z:=(-399)) (w:=1182) s8887x0_1 s8887x1_3
private theorem p8887x0_1 : Sum (page 8887) 0 32 103637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8887x1_2 : Sum (page 8887) 32 32 (-83541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8887x0_2 : Sum (page 8887) 0 64 20096 := join (a:=0) (n:=32) (m:=32) (z:=103637) (w:=(-83541)) p8887x0_1 p8887x1_2
private theorem p8887x2_3 : Sum (page 8887) 64 32 (-106739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8887x3_4 : Sum (page 8887) 96 32 75692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8887x2_4 : Sum (page 8887) 64 64 (-31047) := join (a:=64) (n:=32) (m:=32) (z:=(-106739)) (w:=75692) p8887x2_3 p8887x3_4
private theorem p8887x0_4 : Sum (page 8887) 0 128 (-10951) := join (a:=0) (n:=64) (m:=64) (z:=20096) (w:=(-31047)) p8887x0_2 p8887x2_4
private theorem p8887x4_5 : Sum (page 8887) 128 32 11309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8887x5_6 : Sum (page 8887) 160 32 3686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8887x4_6 : Sum (page 8887) 128 64 14995 := join (a:=128) (n:=32) (m:=32) (z:=11309) (w:=3686) p8887x4_5 p8887x5_6
private theorem p8887x6_7 : Sum (page 8887) 192 32 (-49271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8887x7_8 : Sum (page 8887) 224 25 23277 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8887x6_8 : Sum (page 8887) 192 57 (-25994) := join (a:=192) (n:=32) (m:=25) (z:=(-49271)) (w:=23277) p8887x6_7 p8887x7_8
private theorem p8887x4_8 : Sum (page 8887) 128 121 (-10999) := join (a:=128) (n:=64) (m:=57) (z:=14995) (w:=(-25994)) p8887x4_6 p8887x6_8
private theorem p8887x0_8 : Sum (page 8887) 0 249 (-21950) := join (a:=0) (n:=128) (m:=121) (z:=(-10951)) (w:=(-10999)) p8887x0_4 p8887x4_8
private theorem r8887 : Mixed 8887 8888 := rect_one (certify (K:=441) (blocks:=249) (s:=783) (t:=(-21950)) (by decide +kernel) s8887x0_3 p8887x0_8 (by decide +kernel))
private theorem g8887 : Mixed 8888 8893 := from_sparse (skip_interval (n:=5) (w:=0x4088080608) (by decide +kernel))
private theorem s8893x0_1 : Sum (candidate 8893) 1 192 (-361) := checked (by decide +kernel)
private theorem s8893x1_2 : Sum (candidate 8893) 193 192 468 := checked (by decide +kernel)
private theorem s8893x2_3 : Sum (candidate 8893) 385 57 657 := checked (by decide +kernel)
private theorem s8893x1_3 : Sum (candidate 8893) 193 249 1125 := join (a:=193) (n:=192) (m:=57) (z:=468) (w:=657) s8893x1_2 s8893x2_3
private theorem s8893x0_3 : Sum (candidate 8893) 1 441 764 := join (a:=1) (n:=192) (m:=249) (z:=(-361)) (w:=1125) s8893x0_1 s8893x1_3
private theorem p8893x0_1 : Sum (page 8893) 0 32 103629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8893x1_2 : Sum (page 8893) 32 32 (-83454) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8893x0_2 : Sum (page 8893) 0 64 20175 := join (a:=0) (n:=32) (m:=32) (z:=103629) (w:=(-83454)) p8893x0_1 p8893x1_2
private theorem p8893x2_3 : Sum (page 8893) 64 32 (-106627) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8893x3_4 : Sum (page 8893) 96 32 75690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8893x2_4 : Sum (page 8893) 64 64 (-30937) := join (a:=64) (n:=32) (m:=32) (z:=(-106627)) (w:=75690) p8893x2_3 p8893x3_4
private theorem p8893x0_4 : Sum (page 8893) 0 128 (-10762) := join (a:=0) (n:=64) (m:=64) (z:=20175) (w:=(-30937)) p8893x0_2 p8893x2_4
private theorem p8893x4_5 : Sum (page 8893) 128 32 11160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8893x5_6 : Sum (page 8893) 160 32 3635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8893x4_6 : Sum (page 8893) 128 64 14795 := join (a:=128) (n:=32) (m:=32) (z:=11160) (w:=3635) p8893x4_5 p8893x5_6
private theorem p8893x6_7 : Sum (page 8893) 192 32 (-49324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8893x7_8 : Sum (page 8893) 224 25 23360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8893x6_8 : Sum (page 8893) 192 57 (-25964) := join (a:=192) (n:=32) (m:=25) (z:=(-49324)) (w:=23360) p8893x6_7 p8893x7_8
private theorem p8893x4_8 : Sum (page 8893) 128 121 (-11169) := join (a:=128) (n:=64) (m:=57) (z:=14795) (w:=(-25964)) p8893x4_6 p8893x6_8
private theorem p8893x0_8 : Sum (page 8893) 0 249 (-21931) := join (a:=0) (n:=128) (m:=121) (z:=(-10762)) (w:=(-11169)) p8893x0_4 p8893x4_8
private theorem r8893 : Mixed 8893 8894 := rect_one (certify (K:=441) (blocks:=249) (s:=764) (t:=(-21931)) (by decide +kernel) s8893x0_3 p8893x0_8 (by decide +kernel))
private theorem g8893 : Mixed 8894 8923 := from_sparse (skip_interval (n:=29) (w:=0x2058201202128100a02018400e021d8100602028203a02048101602039000602) (by decide +kernel))
private theorem s8923x0_1 : Sum (candidate 8923) 1 192 (-467) := checked (by decide +kernel)
private theorem s8923x1_2 : Sum (candidate 8923) 193 192 717 := checked (by decide +kernel)
private theorem s8923x2_3 : Sum (candidate 8923) 385 55 635 := checked (by decide +kernel)
private theorem s8923x1_3 : Sum (candidate 8923) 193 247 1352 := join (a:=193) (n:=192) (m:=55) (z:=717) (w:=635) s8923x1_2 s8923x2_3
private theorem s8923x0_3 : Sum (candidate 8923) 1 439 885 := join (a:=1) (n:=192) (m:=247) (z:=(-467)) (w:=1352) s8923x0_1 s8923x1_3
private theorem p8923x0_1 : Sum (page 8923) 0 32 103219 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8923x1_2 : Sum (page 8923) 32 32 (-83107) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8923x0_2 : Sum (page 8923) 0 64 20112 := join (a:=0) (n:=32) (m:=32) (z:=103219) (w:=(-83107)) p8923x0_1 p8923x1_2
private theorem p8923x2_3 : Sum (page 8923) 64 32 (-106304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8923x3_4 : Sum (page 8923) 96 32 75395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8923x2_4 : Sum (page 8923) 64 64 (-30909) := join (a:=64) (n:=32) (m:=32) (z:=(-106304)) (w:=75395) p8923x2_3 p8923x3_4
private theorem p8923x0_4 : Sum (page 8923) 0 128 (-10797) := join (a:=0) (n:=64) (m:=64) (z:=20112) (w:=(-30909)) p8923x0_2 p8923x2_4
private theorem p8923x4_5 : Sum (page 8923) 128 32 11187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8923x5_6 : Sum (page 8923) 160 32 3591 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8923x4_6 : Sum (page 8923) 128 64 14778 := join (a:=128) (n:=32) (m:=32) (z:=11187) (w:=3591) p8923x4_5 p8923x5_6
private theorem p8923x6_7 : Sum (page 8923) 192 32 (-49068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8923x7_8 : Sum (page 8923) 224 25 23131 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8923x6_8 : Sum (page 8923) 192 57 (-25937) := join (a:=192) (n:=32) (m:=25) (z:=(-49068)) (w:=23131) p8923x6_7 p8923x7_8
private theorem p8923x4_8 : Sum (page 8923) 128 121 (-11159) := join (a:=128) (n:=64) (m:=57) (z:=14778) (w:=(-25937)) p8923x4_6 p8923x6_8
private theorem p8923x0_8 : Sum (page 8923) 0 249 (-21956) := join (a:=0) (n:=128) (m:=121) (z:=(-10797)) (w:=(-11159)) p8923x0_4 p8923x4_8
private theorem r8923 : Mixed 8923 8924 := rect_one (certify (K:=439) (blocks:=249) (s:=885) (t:=(-21956)) (by decide +kernel) s8923x0_3 p8923x0_8 (by decide +kernel))
private theorem g8923 : Mixed 8924 8929 := from_sparse (skip_interval (n:=5) (w:=0x20278080604) (by decide +kernel))
private theorem s8929x0_1 : Sum (candidate 8929) 1 192 (-451) := checked (by decide +kernel)
private theorem s8929x1_2 : Sum (candidate 8929) 193 192 744 := checked (by decide +kernel)
private theorem s8929x2_3 : Sum (candidate 8929) 385 55 532 := checked (by decide +kernel)
private theorem s8929x1_3 : Sum (candidate 8929) 193 247 1276 := join (a:=193) (n:=192) (m:=55) (z:=744) (w:=532) s8929x1_2 s8929x2_3
private theorem s8929x0_3 : Sum (candidate 8929) 1 439 825 := join (a:=1) (n:=192) (m:=247) (z:=(-451)) (w:=1276) s8929x0_1 s8929x1_3
private theorem p8929x0_1 : Sum (page 8929) 0 32 103177 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8929x1_2 : Sum (page 8929) 32 32 (-83160) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8929x0_2 : Sum (page 8929) 0 64 20017 := join (a:=0) (n:=32) (m:=32) (z:=103177) (w:=(-83160)) p8929x0_1 p8929x1_2
private theorem p8929x2_3 : Sum (page 8929) 64 32 (-106214) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8929x3_4 : Sum (page 8929) 96 32 75340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8929x2_4 : Sum (page 8929) 64 64 (-30874) := join (a:=64) (n:=32) (m:=32) (z:=(-106214)) (w:=75340) p8929x2_3 p8929x3_4
private theorem p8929x0_4 : Sum (page 8929) 0 128 (-10857) := join (a:=0) (n:=64) (m:=64) (z:=20017) (w:=(-30874)) p8929x0_2 p8929x2_4
private theorem p8929x4_5 : Sum (page 8929) 128 32 11183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8929x5_6 : Sum (page 8929) 160 32 3617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8929x4_6 : Sum (page 8929) 128 64 14800 := join (a:=128) (n:=32) (m:=32) (z:=11183) (w:=3617) p8929x4_5 p8929x5_6
private theorem p8929x6_7 : Sum (page 8929) 192 32 (-49053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8929x7_8 : Sum (page 8929) 224 25 23214 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8929x6_8 : Sum (page 8929) 192 57 (-25839) := join (a:=192) (n:=32) (m:=25) (z:=(-49053)) (w:=23214) p8929x6_7 p8929x7_8
private theorem p8929x4_8 : Sum (page 8929) 128 121 (-11039) := join (a:=128) (n:=64) (m:=57) (z:=14800) (w:=(-25839)) p8929x4_6 p8929x6_8
private theorem p8929x0_8 : Sum (page 8929) 0 249 (-21896) := join (a:=0) (n:=128) (m:=121) (z:=(-10857)) (w:=(-11039)) p8929x0_4 p8929x4_8
private theorem r8929 : Mixed 8929 8930 := rect_one (certify (K:=439) (blocks:=249) (s:=825) (t:=(-21896)) (by decide +kernel) s8929x0_3 p8929x0_8 (by decide +kernel))
private theorem g8929 : Mixed 8930 8933 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s8933x0_1 : Sum (candidate 8933) 1 192 (-578) := checked (by decide +kernel)
private theorem s8933x1_2 : Sum (candidate 8933) 193 192 894 := checked (by decide +kernel)
private theorem s8933x2_3 : Sum (candidate 8933) 385 56 403 := checked (by decide +kernel)
private theorem s8933x1_3 : Sum (candidate 8933) 193 248 1297 := join (a:=193) (n:=192) (m:=56) (z:=894) (w:=403) s8933x1_2 s8933x2_3
private theorem s8933x0_3 : Sum (candidate 8933) 1 440 719 := join (a:=1) (n:=192) (m:=248) (z:=(-578)) (w:=1297) s8933x0_1 s8933x1_3
private theorem p8933x0_1 : Sum (page 8933) 0 32 103113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8933x1_2 : Sum (page 8933) 32 32 (-83094) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8933x0_2 : Sum (page 8933) 0 64 20019 := join (a:=0) (n:=32) (m:=32) (z:=103113) (w:=(-83094)) p8933x0_1 p8933x1_2
private theorem p8933x2_3 : Sum (page 8933) 64 32 (-106159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8933x3_4 : Sum (page 8933) 96 32 75224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8933x2_4 : Sum (page 8933) 64 64 (-30935) := join (a:=64) (n:=32) (m:=32) (z:=(-106159)) (w:=75224) p8933x2_3 p8933x3_4
private theorem p8933x0_4 : Sum (page 8933) 0 128 (-10916) := join (a:=0) (n:=64) (m:=64) (z:=20019) (w:=(-30935)) p8933x0_2 p8933x2_4
private theorem p8933x4_5 : Sum (page 8933) 128 32 11116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8933x5_6 : Sum (page 8933) 160 32 3679 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8933x4_6 : Sum (page 8933) 128 64 14795 := join (a:=128) (n:=32) (m:=32) (z:=11116) (w:=3679) p8933x4_5 p8933x5_6
private theorem p8933x6_7 : Sum (page 8933) 192 32 (-48958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8933x7_8 : Sum (page 8933) 224 24 35121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8933x6_8 : Sum (page 8933) 192 56 (-13837) := join (a:=192) (n:=32) (m:=24) (z:=(-48958)) (w:=35121) p8933x6_7 p8933x7_8
private theorem p8933x4_8 : Sum (page 8933) 128 120 958 := join (a:=128) (n:=64) (m:=56) (z:=14795) (w:=(-13837)) p8933x4_6 p8933x6_8
private theorem p8933x0_8 : Sum (page 8933) 0 248 (-9958) := join (a:=0) (n:=128) (m:=120) (z:=(-10916)) (w:=958) p8933x0_4 p8933x4_8
private theorem r8933 : Mixed 8933 8934 := rect_one (certify (K:=440) (blocks:=248) (s:=719) (t:=(-9958)) (by decide +kernel) s8933x0_3 p8933x0_8 (by decide +kernel))
private theorem g8933 : Mixed 8934 8941 := from_sparse (skip_interval (n:=7) (w:=0x100e020d8200a02) (by decide +kernel))
private theorem s8941x0_1 : Sum (candidate 8941) 1 192 (-706) := checked (by decide +kernel)
private theorem s8941x1_2 : Sum (candidate 8941) 193 192 1094 := checked (by decide +kernel)
private theorem s8941x2_3 : Sum (candidate 8941) 385 56 417 := checked (by decide +kernel)
private theorem s8941x1_3 : Sum (candidate 8941) 193 248 1511 := join (a:=193) (n:=192) (m:=56) (z:=1094) (w:=417) s8941x1_2 s8941x2_3
private theorem s8941x0_3 : Sum (candidate 8941) 1 440 805 := join (a:=1) (n:=192) (m:=248) (z:=(-706)) (w:=1511) s8941x0_1 s8941x1_3
private theorem p8941x0_1 : Sum (page 8941) 0 32 103072 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8941x1_2 : Sum (page 8941) 32 32 (-82990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8941x0_2 : Sum (page 8941) 0 64 20082 := join (a:=0) (n:=32) (m:=32) (z:=103072) (w:=(-82990)) p8941x0_1 p8941x1_2
private theorem p8941x2_3 : Sum (page 8941) 64 32 (-106069) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8941x3_4 : Sum (page 8941) 96 32 75195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8941x2_4 : Sum (page 8941) 64 64 (-30874) := join (a:=64) (n:=32) (m:=32) (z:=(-106069)) (w:=75195) p8941x2_3 p8941x3_4
private theorem p8941x0_4 : Sum (page 8941) 0 128 (-10792) := join (a:=0) (n:=64) (m:=64) (z:=20082) (w:=(-30874)) p8941x0_2 p8941x2_4
private theorem p8941x4_5 : Sum (page 8941) 128 32 11167 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8941x5_6 : Sum (page 8941) 160 32 3564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8941x4_6 : Sum (page 8941) 128 64 14731 := join (a:=128) (n:=32) (m:=32) (z:=11167) (w:=3564) p8941x4_5 p8941x5_6
private theorem p8941x6_7 : Sum (page 8941) 192 32 (-48978) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8941x7_8 : Sum (page 8941) 224 24 34995 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8941x6_8 : Sum (page 8941) 192 56 (-13983) := join (a:=192) (n:=32) (m:=24) (z:=(-48978)) (w:=34995) p8941x6_7 p8941x7_8
private theorem p8941x4_8 : Sum (page 8941) 128 120 748 := join (a:=128) (n:=64) (m:=56) (z:=14731) (w:=(-13983)) p8941x4_6 p8941x6_8
private theorem p8941x0_8 : Sum (page 8941) 0 248 (-10044) := join (a:=0) (n:=128) (m:=120) (z:=(-10792)) (w:=748) p8941x0_4 p8941x4_8
private theorem r8941 : Mixed 8941 8942 := rect_one (certify (K:=440) (blocks:=248) (s:=805) (t:=(-10044)) (by decide +kernel) s8941x0_3 p8941x0_8 (by decide +kernel))
private theorem g8941 : Mixed 8942 8951 := from_sparse (skip_interval (n:=9) (w:=0x2018102e02028400602) (by decide +kernel))
private theorem s8951x0_1 : Sum (candidate 8951) 1 192 (-595) := checked (by decide +kernel)
private theorem s8951x1_2 : Sum (candidate 8951) 193 192 776 := checked (by decide +kernel)
private theorem s8951x2_3 : Sum (candidate 8951) 385 55 373 := checked (by decide +kernel)
private theorem s8951x1_3 : Sum (candidate 8951) 193 247 1149 := join (a:=193) (n:=192) (m:=55) (z:=776) (w:=373) s8951x1_2 s8951x2_3
private theorem s8951x0_3 : Sum (candidate 8951) 1 439 554 := join (a:=1) (n:=192) (m:=247) (z:=(-595)) (w:=1149) s8951x0_1 s8951x1_3
private theorem p8951x0_1 : Sum (page 8951) 0 32 102888 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8951x1_2 : Sum (page 8951) 32 32 (-82882) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8951x0_2 : Sum (page 8951) 0 64 20006 := join (a:=0) (n:=32) (m:=32) (z:=102888) (w:=(-82882)) p8951x0_1 p8951x1_2
private theorem p8951x2_3 : Sum (page 8951) 64 32 (-105904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8951x3_4 : Sum (page 8951) 96 32 75127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8951x2_4 : Sum (page 8951) 64 64 (-30777) := join (a:=64) (n:=32) (m:=32) (z:=(-105904)) (w:=75127) p8951x2_3 p8951x3_4
private theorem p8951x0_4 : Sum (page 8951) 0 128 (-10771) := join (a:=0) (n:=64) (m:=64) (z:=20006) (w:=(-30777)) p8951x0_2 p8951x2_4
private theorem p8951x4_5 : Sum (page 8951) 128 32 11247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8951x5_6 : Sum (page 8951) 160 32 3593 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8951x4_6 : Sum (page 8951) 128 64 14840 := join (a:=128) (n:=32) (m:=32) (z:=11247) (w:=3593) p8951x4_5 p8951x5_6
private theorem p8951x6_7 : Sum (page 8951) 192 32 (-48900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8951x7_8 : Sum (page 8951) 224 24 35059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8951x6_8 : Sum (page 8951) 192 56 (-13841) := join (a:=192) (n:=32) (m:=24) (z:=(-48900)) (w:=35059) p8951x6_7 p8951x7_8
private theorem p8951x4_8 : Sum (page 8951) 128 120 999 := join (a:=128) (n:=64) (m:=56) (z:=14840) (w:=(-13841)) p8951x4_6 p8951x6_8
private theorem p8951x0_8 : Sum (page 8951) 0 248 (-9772) := join (a:=0) (n:=128) (m:=120) (z:=(-10771)) (w:=999) p8951x0_4 p8951x4_8
private theorem r8951 : Mixed 8951 8952 := rect_one (certify (K:=439) (blocks:=248) (s:=554) (t:=(-9772)) (by decide +kernel) s8951x0_3 p8951x0_8 (by decide +kernel))
private theorem g8951 : Mixed 8952 8963 := from_sparse (skip_interval (n:=11) (w:=0x806230f8086a04048080e08) (by decide +kernel))
private theorem s8963x0_1 : Sum (candidate 8963) 1 192 (-700) := checked (by decide +kernel)
private theorem s8963x1_2 : Sum (candidate 8963) 193 192 1060 := checked (by decide +kernel)
private theorem s8963x2_3 : Sum (candidate 8963) 385 55 301 := checked (by decide +kernel)
private theorem s8963x1_3 : Sum (candidate 8963) 193 247 1361 := join (a:=193) (n:=192) (m:=55) (z:=1060) (w:=301) s8963x1_2 s8963x2_3
private theorem s8963x0_3 : Sum (candidate 8963) 1 439 661 := join (a:=1) (n:=192) (m:=247) (z:=(-700)) (w:=1361) s8963x0_1 s8963x1_3
private theorem p8963x0_1 : Sum (page 8963) 0 32 102787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8963x1_2 : Sum (page 8963) 32 32 (-82802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8963x0_2 : Sum (page 8963) 0 64 19985 := join (a:=0) (n:=32) (m:=32) (z:=102787) (w:=(-82802)) p8963x0_1 p8963x1_2
private theorem p8963x2_3 : Sum (page 8963) 64 32 (-105851) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8963x3_4 : Sum (page 8963) 96 32 74963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8963x2_4 : Sum (page 8963) 64 64 (-30888) := join (a:=64) (n:=32) (m:=32) (z:=(-105851)) (w:=74963) p8963x2_3 p8963x3_4
private theorem p8963x0_4 : Sum (page 8963) 0 128 (-10903) := join (a:=0) (n:=64) (m:=64) (z:=19985) (w:=(-30888)) p8963x0_2 p8963x2_4
private theorem p8963x4_5 : Sum (page 8963) 128 32 11218 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8963x5_6 : Sum (page 8963) 160 32 3749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8963x4_6 : Sum (page 8963) 128 64 14967 := join (a:=128) (n:=32) (m:=32) (z:=11218) (w:=3749) p8963x4_5 p8963x5_6
private theorem p8963x6_7 : Sum (page 8963) 192 32 (-48849) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8963x7_8 : Sum (page 8963) 224 24 34906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8963x6_8 : Sum (page 8963) 192 56 (-13943) := join (a:=192) (n:=32) (m:=24) (z:=(-48849)) (w:=34906) p8963x6_7 p8963x7_8
private theorem p8963x4_8 : Sum (page 8963) 128 120 1024 := join (a:=128) (n:=64) (m:=56) (z:=14967) (w:=(-13943)) p8963x4_6 p8963x6_8
private theorem p8963x0_8 : Sum (page 8963) 0 248 (-9879) := join (a:=0) (n:=128) (m:=120) (z:=(-10903)) (w:=1024) p8963x0_4 p8963x4_8
private theorem r8963 : Mixed 8963 8964 := rect_one (certify (K:=439) (blocks:=248) (s:=661) (t:=(-9879)) (by decide +kernel) s8963x0_3 p8963x0_8 (by decide +kernel))
private theorem g8963 : Mixed 8964 8969 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s8969x0_1 : Sum (candidate 8969) 1 192 (-625) := checked (by decide +kernel)
private theorem s8969x1_2 : Sum (candidate 8969) 193 192 989 := checked (by decide +kernel)
private theorem s8969x2_3 : Sum (candidate 8969) 385 55 385 := checked (by decide +kernel)
private theorem s8969x1_3 : Sum (candidate 8969) 193 247 1374 := join (a:=193) (n:=192) (m:=55) (z:=989) (w:=385) s8969x1_2 s8969x2_3
private theorem s8969x0_3 : Sum (candidate 8969) 1 439 749 := join (a:=1) (n:=192) (m:=247) (z:=(-625)) (w:=1374) s8969x0_1 s8969x1_3
private theorem p8969x0_1 : Sum (page 8969) 0 32 102685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8969x1_2 : Sum (page 8969) 32 32 (-82715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8969x0_2 : Sum (page 8969) 0 64 19970 := join (a:=0) (n:=32) (m:=32) (z:=102685) (w:=(-82715)) p8969x0_1 p8969x1_2
private theorem p8969x2_3 : Sum (page 8969) 64 32 (-105816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8969x3_4 : Sum (page 8969) 96 32 75023 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8969x2_4 : Sum (page 8969) 64 64 (-30793) := join (a:=64) (n:=32) (m:=32) (z:=(-105816)) (w:=75023) p8969x2_3 p8969x3_4
private theorem p8969x0_4 : Sum (page 8969) 0 128 (-10823) := join (a:=0) (n:=64) (m:=64) (z:=19970) (w:=(-30793)) p8969x0_2 p8969x2_4
private theorem p8969x4_5 : Sum (page 8969) 128 32 11127 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8969x5_6 : Sum (page 8969) 160 32 3565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8969x4_6 : Sum (page 8969) 128 64 14692 := join (a:=128) (n:=32) (m:=32) (z:=11127) (w:=3565) p8969x4_5 p8969x5_6
private theorem p8969x6_7 : Sum (page 8969) 192 32 (-48806) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8969x7_8 : Sum (page 8969) 224 24 34970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8969x6_8 : Sum (page 8969) 192 56 (-13836) := join (a:=192) (n:=32) (m:=24) (z:=(-48806)) (w:=34970) p8969x6_7 p8969x7_8
private theorem p8969x4_8 : Sum (page 8969) 128 120 856 := join (a:=128) (n:=64) (m:=56) (z:=14692) (w:=(-13836)) p8969x4_6 p8969x6_8
private theorem p8969x0_8 : Sum (page 8969) 0 248 (-9967) := join (a:=0) (n:=128) (m:=120) (z:=(-10823)) (w:=856) p8969x0_4 p8969x4_8
private theorem r8969 : Mixed 8969 8970 := rect_one (certify (K:=439) (blocks:=248) (s:=749) (t:=(-9967)) (by decide +kernel) s8969x0_3 p8969x0_8 (by decide +kernel))
private theorem g8969 : Mixed 8970 8971 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s8971x0_1 : Sum (candidate 8971) 1 192 (-558) := checked (by decide +kernel)
private theorem s8971x1_2 : Sum (candidate 8971) 193 192 1136 := checked (by decide +kernel)
private theorem s8971x2_3 : Sum (candidate 8971) 385 54 392 := checked (by decide +kernel)
private theorem s8971x1_3 : Sum (candidate 8971) 193 246 1528 := join (a:=193) (n:=192) (m:=54) (z:=1136) (w:=392) s8971x1_2 s8971x2_3
private theorem s8971x0_3 : Sum (candidate 8971) 1 438 970 := join (a:=1) (n:=192) (m:=246) (z:=(-558)) (w:=1528) s8971x0_1 s8971x1_3
private theorem p8971x0_1 : Sum (page 8971) 0 32 102694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8971x1_2 : Sum (page 8971) 32 32 (-82822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8971x0_2 : Sum (page 8971) 0 64 19872 := join (a:=0) (n:=32) (m:=32) (z:=102694) (w:=(-82822)) p8971x0_1 p8971x1_2
private theorem p8971x2_3 : Sum (page 8971) 64 32 (-105722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8971x3_4 : Sum (page 8971) 96 32 74980 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8971x2_4 : Sum (page 8971) 64 64 (-30742) := join (a:=64) (n:=32) (m:=32) (z:=(-105722)) (w:=74980) p8971x2_3 p8971x3_4
private theorem p8971x0_4 : Sum (page 8971) 0 128 (-10870) := join (a:=0) (n:=64) (m:=64) (z:=19872) (w:=(-30742)) p8971x0_2 p8971x2_4
private theorem p8971x4_5 : Sum (page 8971) 128 32 11052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8971x5_6 : Sum (page 8971) 160 32 3504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8971x4_6 : Sum (page 8971) 128 64 14556 := join (a:=128) (n:=32) (m:=32) (z:=11052) (w:=3504) p8971x4_5 p8971x5_6
private theorem p8971x6_7 : Sum (page 8971) 192 32 (-48813) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8971x7_8 : Sum (page 8971) 224 24 34960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8971x6_8 : Sum (page 8971) 192 56 (-13853) := join (a:=192) (n:=32) (m:=24) (z:=(-48813)) (w:=34960) p8971x6_7 p8971x7_8
private theorem p8971x4_8 : Sum (page 8971) 128 120 703 := join (a:=128) (n:=64) (m:=56) (z:=14556) (w:=(-13853)) p8971x4_6 p8971x6_8
private theorem p8971x0_8 : Sum (page 8971) 0 248 (-10167) := join (a:=0) (n:=128) (m:=120) (z:=(-10870)) (w:=703) p8971x0_4 p8971x4_8
private theorem r8971 : Mixed 8971 8972 := rect_one (certify (K:=438) (blocks:=248) (s:=970) (t:=(-10167)) (by decide +kernel) s8971x0_3 p8971x0_8 (by decide +kernel))
private theorem g8971 : Mixed 8972 8999 := from_sparse (skip_interval (n:=27) (w:=0x8060402808222012808b204058080608068080e04018085e100c8081204) (by decide +kernel))
private theorem s8999x0_1 : Sum (candidate 8999) 1 192 (-674) := checked (by decide +kernel)
private theorem s8999x1_2 : Sum (candidate 8999) 193 192 1396 := checked (by decide +kernel)
private theorem s8999x2_3 : Sum (candidate 8999) 385 53 154 := checked (by decide +kernel)
private theorem s8999x1_3 : Sum (candidate 8999) 193 245 1550 := join (a:=193) (n:=192) (m:=53) (z:=1396) (w:=154) s8999x1_2 s8999x2_3
private theorem s8999x0_3 : Sum (candidate 8999) 1 437 876 := join (a:=1) (n:=192) (m:=245) (z:=(-674)) (w:=1550) s8999x0_1 s8999x1_3
private theorem p8999x0_1 : Sum (page 8999) 0 32 102347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8999x1_2 : Sum (page 8999) 32 32 (-82493) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8999x0_2 : Sum (page 8999) 0 64 19854 := join (a:=0) (n:=32) (m:=32) (z:=102347) (w:=(-82493)) p8999x0_1 p8999x1_2
private theorem p8999x2_3 : Sum (page 8999) 64 32 (-105442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8999x3_4 : Sum (page 8999) 96 32 74766 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8999x2_4 : Sum (page 8999) 64 64 (-30676) := join (a:=64) (n:=32) (m:=32) (z:=(-105442)) (w:=74766) p8999x2_3 p8999x3_4
private theorem p8999x0_4 : Sum (page 8999) 0 128 (-10822) := join (a:=0) (n:=64) (m:=64) (z:=19854) (w:=(-30676)) p8999x0_2 p8999x2_4
private theorem p8999x4_5 : Sum (page 8999) 128 32 11141 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8999x5_6 : Sum (page 8999) 160 32 3526 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8999x4_6 : Sum (page 8999) 128 64 14667 := join (a:=128) (n:=32) (m:=32) (z:=11141) (w:=3526) p8999x4_5 p8999x5_6
private theorem p8999x6_7 : Sum (page 8999) 192 32 (-48656) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8999x7_8 : Sum (page 8999) 224 24 34759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p8999x6_8 : Sum (page 8999) 192 56 (-13897) := join (a:=192) (n:=32) (m:=24) (z:=(-48656)) (w:=34759) p8999x6_7 p8999x7_8
private theorem p8999x4_8 : Sum (page 8999) 128 120 770 := join (a:=128) (n:=64) (m:=56) (z:=14667) (w:=(-13897)) p8999x4_6 p8999x6_8
private theorem p8999x0_8 : Sum (page 8999) 0 248 (-10052) := join (a:=0) (n:=128) (m:=120) (z:=(-10822)) (w:=770) p8999x0_4 p8999x4_8
private theorem r8999 : Mixed 8999 9000 := rect_one (certify (K:=437) (blocks:=248) (s:=876) (t:=(-10052)) (by decide +kernel) s8999x0_3 p8999x0_8 (by decide +kernel))
private theorem g8999 : Mixed 9000 9001 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s9001x0_1 : Sum (candidate 9001) 1 192 (-730) := checked (by decide +kernel)
private theorem s9001x1_2 : Sum (candidate 9001) 193 192 1384 := checked (by decide +kernel)
private theorem s9001x2_3 : Sum (candidate 9001) 385 53 182 := checked (by decide +kernel)
private theorem s9001x1_3 : Sum (candidate 9001) 193 245 1566 := join (a:=193) (n:=192) (m:=53) (z:=1384) (w:=182) s9001x1_2 s9001x2_3
private theorem s9001x0_3 : Sum (candidate 9001) 1 437 836 := join (a:=1) (n:=192) (m:=245) (z:=(-730)) (w:=1566) s9001x0_1 s9001x1_3
private theorem p9001x0_1 : Sum (page 9001) 0 32 102353 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9001x1_2 : Sum (page 9001) 32 32 (-82399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9001x0_2 : Sum (page 9001) 0 64 19954 := join (a:=0) (n:=32) (m:=32) (z:=102353) (w:=(-82399)) p9001x0_1 p9001x1_2
private theorem p9001x2_3 : Sum (page 9001) 64 32 (-105420) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9001x3_4 : Sum (page 9001) 96 32 74734 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9001x2_4 : Sum (page 9001) 64 64 (-30686) := join (a:=64) (n:=32) (m:=32) (z:=(-105420)) (w:=74734) p9001x2_3 p9001x3_4
private theorem p9001x0_4 : Sum (page 9001) 0 128 (-10732) := join (a:=0) (n:=64) (m:=64) (z:=19954) (w:=(-30686)) p9001x0_2 p9001x2_4
private theorem p9001x4_5 : Sum (page 9001) 128 32 11131 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9001x5_6 : Sum (page 9001) 160 32 3537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9001x4_6 : Sum (page 9001) 128 64 14668 := join (a:=128) (n:=32) (m:=32) (z:=11131) (w:=3537) p9001x4_5 p9001x5_6
private theorem p9001x6_7 : Sum (page 9001) 192 32 (-48698) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9001x7_8 : Sum (page 9001) 224 24 34750 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9001x6_8 : Sum (page 9001) 192 56 (-13948) := join (a:=192) (n:=32) (m:=24) (z:=(-48698)) (w:=34750) p9001x6_7 p9001x7_8
private theorem p9001x4_8 : Sum (page 9001) 128 120 720 := join (a:=128) (n:=64) (m:=56) (z:=14668) (w:=(-13948)) p9001x4_6 p9001x6_8
private theorem p9001x0_8 : Sum (page 9001) 0 248 (-10012) := join (a:=0) (n:=128) (m:=120) (z:=(-10732)) (w:=720) p9001x0_4 p9001x4_8
private theorem r9001 : Mixed 9001 9002 := rect_one (certify (K:=437) (blocks:=248) (s:=836) (t:=(-10012)) (by decide +kernel) s9001x0_3 p9001x0_8 (by decide +kernel))
private theorem g9001 : Mixed 9002 9007 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s9007x0_1 : Sum (candidate 9007) 1 192 (-626) := checked (by decide +kernel)
private theorem s9007x1_2 : Sum (candidate 9007) 193 192 1202 := checked (by decide +kernel)
private theorem s9007x2_3 : Sum (candidate 9007) 385 54 51 := checked (by decide +kernel)
private theorem s9007x1_3 : Sum (candidate 9007) 193 246 1253 := join (a:=193) (n:=192) (m:=54) (z:=1202) (w:=51) s9007x1_2 s9007x2_3
private theorem s9007x0_3 : Sum (candidate 9007) 1 438 627 := join (a:=1) (n:=192) (m:=246) (z:=(-626)) (w:=1253) s9007x0_1 s9007x1_3
private theorem p9007x0_1 : Sum (page 9007) 0 32 102314 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9007x1_2 : Sum (page 9007) 32 32 (-82524) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9007x0_2 : Sum (page 9007) 0 64 19790 := join (a:=0) (n:=32) (m:=32) (z:=102314) (w:=(-82524)) p9007x0_1 p9007x1_2
private theorem p9007x2_3 : Sum (page 9007) 64 32 (-105282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9007x3_4 : Sum (page 9007) 96 32 74746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9007x2_4 : Sum (page 9007) 64 64 (-30536) := join (a:=64) (n:=32) (m:=32) (z:=(-105282)) (w:=74746) p9007x2_3 p9007x3_4
private theorem p9007x0_4 : Sum (page 9007) 0 128 (-10746) := join (a:=0) (n:=64) (m:=64) (z:=19790) (w:=(-30536)) p9007x0_2 p9007x2_4
private theorem p9007x4_5 : Sum (page 9007) 128 32 11078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9007x5_6 : Sum (page 9007) 160 32 3726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9007x4_6 : Sum (page 9007) 128 64 14804 := join (a:=128) (n:=32) (m:=32) (z:=11078) (w:=3726) p9007x4_5 p9007x5_6
private theorem p9007x6_7 : Sum (page 9007) 192 32 (-48650) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9007x7_8 : Sum (page 9007) 224 23 31264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9007x6_8 : Sum (page 9007) 192 55 (-17386) := join (a:=192) (n:=32) (m:=23) (z:=(-48650)) (w:=31264) p9007x6_7 p9007x7_8
private theorem p9007x4_8 : Sum (page 9007) 128 119 (-2582) := join (a:=128) (n:=64) (m:=55) (z:=14804) (w:=(-17386)) p9007x4_6 p9007x6_8
private theorem p9007x0_8 : Sum (page 9007) 0 247 (-13328) := join (a:=0) (n:=128) (m:=119) (z:=(-10746)) (w:=(-2582)) p9007x0_4 p9007x4_8
private theorem r9007 : Mixed 9007 9008 := rect_one (certify (K:=438) (blocks:=247) (s:=627) (t:=(-13328)) (by decide +kernel) s9007x0_3 p9007x0_8 (by decide +kernel))
private theorem g9007 : Mixed 9008 9011 := from_sparse (skip_interval (n:=3) (w:=0x81210) (by decide +kernel))
private theorem s9011x0_1 : Sum (candidate 9011) 1 192 (-791) := checked (by decide +kernel)
private theorem s9011x1_2 : Sum (candidate 9011) 193 192 1416 := checked (by decide +kernel)
private theorem s9011x2_3 : Sum (candidate 9011) 385 54 108 := checked (by decide +kernel)
private theorem s9011x1_3 : Sum (candidate 9011) 193 246 1524 := join (a:=193) (n:=192) (m:=54) (z:=1416) (w:=108) s9011x1_2 s9011x2_3
private theorem s9011x0_3 : Sum (candidate 9011) 1 438 733 := join (a:=1) (n:=192) (m:=246) (z:=(-791)) (w:=1524) s9011x0_1 s9011x1_3
private theorem p9011x0_1 : Sum (page 9011) 0 32 102245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9011x1_2 : Sum (page 9011) 32 32 (-82334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9011x0_2 : Sum (page 9011) 0 64 19911 := join (a:=0) (n:=32) (m:=32) (z:=102245) (w:=(-82334)) p9011x0_1 p9011x1_2
private theorem p9011x2_3 : Sum (page 9011) 64 32 (-105247) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9011x3_4 : Sum (page 9011) 96 32 74570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9011x2_4 : Sum (page 9011) 64 64 (-30677) := join (a:=64) (n:=32) (m:=32) (z:=(-105247)) (w:=74570) p9011x2_3 p9011x3_4
private theorem p9011x0_4 : Sum (page 9011) 0 128 (-10766) := join (a:=0) (n:=64) (m:=64) (z:=19911) (w:=(-30677)) p9011x0_2 p9011x2_4
private theorem p9011x4_5 : Sum (page 9011) 128 32 11052 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9011x5_6 : Sum (page 9011) 160 32 3548 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9011x4_6 : Sum (page 9011) 128 64 14600 := join (a:=128) (n:=32) (m:=32) (z:=11052) (w:=3548) p9011x4_5 p9011x5_6
private theorem p9011x6_7 : Sum (page 9011) 192 32 (-48544) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9011x7_8 : Sum (page 9011) 224 23 31276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9011x6_8 : Sum (page 9011) 192 55 (-17268) := join (a:=192) (n:=32) (m:=23) (z:=(-48544)) (w:=31276) p9011x6_7 p9011x7_8
private theorem p9011x4_8 : Sum (page 9011) 128 119 (-2668) := join (a:=128) (n:=64) (m:=55) (z:=14600) (w:=(-17268)) p9011x4_6 p9011x6_8
private theorem p9011x0_8 : Sum (page 9011) 0 247 (-13434) := join (a:=0) (n:=128) (m:=119) (z:=(-10766)) (w:=(-2668)) p9011x0_4 p9011x4_8
private theorem r9011 : Mixed 9011 9012 := rect_one (certify (K:=438) (blocks:=247) (s:=733) (t:=(-13434)) (by decide +kernel) s9011x0_3 p9011x0_8 (by decide +kernel))
private theorem g9011 : Mixed 9012 9013 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s9013x0_1 : Sum (candidate 9013) 1 192 (-729) := checked (by decide +kernel)
private theorem s9013x1_2 : Sum (candidate 9013) 193 192 1389 := checked (by decide +kernel)
private theorem s9013x2_3 : Sum (candidate 9013) 385 54 139 := checked (by decide +kernel)
private theorem s9013x1_3 : Sum (candidate 9013) 193 246 1528 := join (a:=193) (n:=192) (m:=54) (z:=1389) (w:=139) s9013x1_2 s9013x2_3
private theorem s9013x0_3 : Sum (candidate 9013) 1 438 799 := join (a:=1) (n:=192) (m:=246) (z:=(-729)) (w:=1528) s9013x0_1 s9013x1_3
private theorem p9013x0_1 : Sum (page 9013) 0 32 102236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9013x1_2 : Sum (page 9013) 32 32 (-82338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9013x0_2 : Sum (page 9013) 0 64 19898 := join (a:=0) (n:=32) (m:=32) (z:=102236) (w:=(-82338)) p9013x0_1 p9013x1_2
private theorem p9013x2_3 : Sum (page 9013) 64 32 (-105257) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9013x3_4 : Sum (page 9013) 96 32 74554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9013x2_4 : Sum (page 9013) 64 64 (-30703) := join (a:=64) (n:=32) (m:=32) (z:=(-105257)) (w:=74554) p9013x2_3 p9013x3_4
private theorem p9013x0_4 : Sum (page 9013) 0 128 (-10805) := join (a:=0) (n:=64) (m:=64) (z:=19898) (w:=(-30703)) p9013x0_2 p9013x2_4
private theorem p9013x4_5 : Sum (page 9013) 128 32 11105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9013x5_6 : Sum (page 9013) 160 32 3487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9013x4_6 : Sum (page 9013) 128 64 14592 := join (a:=128) (n:=32) (m:=32) (z:=11105) (w:=3487) p9013x4_5 p9013x5_6
private theorem p9013x6_7 : Sum (page 9013) 192 32 (-48533) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9013x7_8 : Sum (page 9013) 224 23 31246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9013x6_8 : Sum (page 9013) 192 55 (-17287) := join (a:=192) (n:=32) (m:=23) (z:=(-48533)) (w:=31246) p9013x6_7 p9013x7_8
private theorem p9013x4_8 : Sum (page 9013) 128 119 (-2695) := join (a:=128) (n:=64) (m:=55) (z:=14592) (w:=(-17287)) p9013x4_6 p9013x6_8
private theorem p9013x0_8 : Sum (page 9013) 0 247 (-13500) := join (a:=0) (n:=128) (m:=119) (z:=(-10805)) (w:=(-2695)) p9013x0_4 p9013x4_8
private theorem r9013 : Mixed 9013 9014 := rect_one (certify (K:=438) (blocks:=247) (s:=799) (t:=(-13500)) (by decide +kernel) s9013x0_3 p9013x0_8 (by decide +kernel))
private theorem g9013 : Mixed 9014 9029 := from_sparse (skip_interval (n:=15) (w:=0x1012020c9000e02018103a02238200602) (by decide +kernel))
private theorem s9029x0_1 : Sum (candidate 9029) 1 192 (-722) := checked (by decide +kernel)
private theorem s9029x1_2 : Sum (candidate 9029) 193 192 1307 := checked (by decide +kernel)
private theorem s9029x2_3 : Sum (candidate 9029) 385 53 9 := checked (by decide +kernel)
private theorem s9029x1_3 : Sum (candidate 9029) 193 245 1316 := join (a:=193) (n:=192) (m:=53) (z:=1307) (w:=9) s9029x1_2 s9029x2_3
private theorem s9029x0_3 : Sum (candidate 9029) 1 437 594 := join (a:=1) (n:=192) (m:=245) (z:=(-722)) (w:=1316) s9029x0_1 s9029x1_3
private theorem p9029x0_1 : Sum (page 9029) 0 32 101981 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9029x1_2 : Sum (page 9029) 32 32 (-82143) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9029x0_2 : Sum (page 9029) 0 64 19838 := join (a:=0) (n:=32) (m:=32) (z:=101981) (w:=(-82143)) p9029x0_1 p9029x1_2
private theorem p9029x2_3 : Sum (page 9029) 64 32 (-104981) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9029x3_4 : Sum (page 9029) 96 32 74467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9029x2_4 : Sum (page 9029) 64 64 (-30514) := join (a:=64) (n:=32) (m:=32) (z:=(-104981)) (w:=74467) p9029x2_3 p9029x3_4
private theorem p9029x0_4 : Sum (page 9029) 0 128 (-10676) := join (a:=0) (n:=64) (m:=64) (z:=19838) (w:=(-30514)) p9029x0_2 p9029x2_4
private theorem p9029x4_5 : Sum (page 9029) 128 32 11134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9029x5_6 : Sum (page 9029) 160 32 3490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9029x4_6 : Sum (page 9029) 128 64 14624 := join (a:=128) (n:=32) (m:=32) (z:=11134) (w:=3490) p9029x4_5 p9029x5_6
private theorem p9029x6_7 : Sum (page 9029) 192 32 (-48413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9029x7_8 : Sum (page 9029) 224 23 31199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9029x6_8 : Sum (page 9029) 192 55 (-17214) := join (a:=192) (n:=32) (m:=23) (z:=(-48413)) (w:=31199) p9029x6_7 p9029x7_8
private theorem p9029x4_8 : Sum (page 9029) 128 119 (-2590) := join (a:=128) (n:=64) (m:=55) (z:=14624) (w:=(-17214)) p9029x4_6 p9029x6_8
private theorem p9029x0_8 : Sum (page 9029) 0 247 (-13266) := join (a:=0) (n:=128) (m:=119) (z:=(-10676)) (w:=(-2590)) p9029x0_4 p9029x4_8
private theorem r9029 : Mixed 9029 9030 := rect_one (certify (K:=437) (blocks:=247) (s:=594) (t:=(-13266)) (by decide +kernel) s9029x0_3 p9029x0_8 (by decide +kernel))
private theorem g9029 : Mixed 9030 9041 := from_sparse (skip_interval (n:=11) (w:=0x400602038100a02018201602) (by decide +kernel))
private theorem s9041x0_1 : Sum (candidate 9041) 1 192 (-668) := checked (by decide +kernel)
private theorem s9041x1_2 : Sum (candidate 9041) 193 192 1450 := checked (by decide +kernel)
private theorem s9041x2_3 : Sum (candidate 9041) 385 53 (-90) := checked (by decide +kernel)
private theorem s9041x1_3 : Sum (candidate 9041) 193 245 1360 := join (a:=193) (n:=192) (m:=53) (z:=1450) (w:=(-90)) s9041x1_2 s9041x2_3
private theorem s9041x0_3 : Sum (candidate 9041) 1 437 692 := join (a:=1) (n:=192) (m:=245) (z:=(-668)) (w:=1360) s9041x0_1 s9041x1_3
private theorem p9041x0_1 : Sum (page 9041) 0 32 101839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9041x1_2 : Sum (page 9041) 32 32 (-82144) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9041x0_2 : Sum (page 9041) 0 64 19695 := join (a:=0) (n:=32) (m:=32) (z:=101839) (w:=(-82144)) p9041x0_1 p9041x1_2
private theorem p9041x2_3 : Sum (page 9041) 64 32 (-104868) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9041x3_4 : Sum (page 9041) 96 32 74389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9041x2_4 : Sum (page 9041) 64 64 (-30479) := join (a:=64) (n:=32) (m:=32) (z:=(-104868)) (w:=74389) p9041x2_3 p9041x3_4
private theorem p9041x0_4 : Sum (page 9041) 0 128 (-10784) := join (a:=0) (n:=64) (m:=64) (z:=19695) (w:=(-30479)) p9041x0_2 p9041x2_4
private theorem p9041x4_5 : Sum (page 9041) 128 32 11207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9041x5_6 : Sum (page 9041) 160 32 3521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9041x4_6 : Sum (page 9041) 128 64 14728 := join (a:=128) (n:=32) (m:=32) (z:=11207) (w:=3521) p9041x4_5 p9041x5_6
private theorem p9041x6_7 : Sum (page 9041) 192 32 (-48424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9041x7_8 : Sum (page 9041) 224 23 31116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9041x6_8 : Sum (page 9041) 192 55 (-17308) := join (a:=192) (n:=32) (m:=23) (z:=(-48424)) (w:=31116) p9041x6_7 p9041x7_8
private theorem p9041x4_8 : Sum (page 9041) 128 119 (-2580) := join (a:=128) (n:=64) (m:=55) (z:=14728) (w:=(-17308)) p9041x4_6 p9041x6_8
private theorem p9041x0_8 : Sum (page 9041) 0 247 (-13364) := join (a:=0) (n:=128) (m:=119) (z:=(-10784)) (w:=(-2580)) p9041x0_4 p9041x4_8
private theorem r9041 : Mixed 9041 9042 := rect_one (certify (K:=437) (blocks:=247) (s:=692) (t:=(-13364)) (by decide +kernel) s9041x0_3 p9041x0_8 (by decide +kernel))
private theorem g9041 : Mixed 9042 9043 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s9043x0_1 : Sum (candidate 9043) 1 192 (-643) := checked (by decide +kernel)
private theorem s9043x1_2 : Sum (candidate 9043) 193 192 1523 := checked (by decide +kernel)
private theorem s9043x2_3 : Sum (candidate 9043) 385 53 (-40) := checked (by decide +kernel)
private theorem s9043x1_3 : Sum (candidate 9043) 193 245 1483 := join (a:=193) (n:=192) (m:=53) (z:=1523) (w:=(-40)) s9043x1_2 s9043x2_3
private theorem s9043x0_3 : Sum (candidate 9043) 1 437 840 := join (a:=1) (n:=192) (m:=245) (z:=(-643)) (w:=1483) s9043x0_1 s9043x1_3
private theorem p9043x0_1 : Sum (page 9043) 0 32 101874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9043x1_2 : Sum (page 9043) 32 32 (-82138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9043x0_2 : Sum (page 9043) 0 64 19736 := join (a:=0) (n:=32) (m:=32) (z:=101874) (w:=(-82138)) p9043x0_1 p9043x1_2
private theorem p9043x2_3 : Sum (page 9043) 64 32 (-104814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9043x3_4 : Sum (page 9043) 96 32 74409 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9043x2_4 : Sum (page 9043) 64 64 (-30405) := join (a:=64) (n:=32) (m:=32) (z:=(-104814)) (w:=74409) p9043x2_3 p9043x3_4
private theorem p9043x0_4 : Sum (page 9043) 0 128 (-10669) := join (a:=0) (n:=64) (m:=64) (z:=19736) (w:=(-30405)) p9043x0_2 p9043x2_4
private theorem p9043x4_5 : Sum (page 9043) 128 32 11009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9043x5_6 : Sum (page 9043) 160 32 3492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9043x4_6 : Sum (page 9043) 128 64 14501 := join (a:=128) (n:=32) (m:=32) (z:=11009) (w:=3492) p9043x4_5 p9043x5_6
private theorem p9043x6_7 : Sum (page 9043) 192 32 (-48413) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9043x7_8 : Sum (page 9043) 224 23 31069 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9043x6_8 : Sum (page 9043) 192 55 (-17344) := join (a:=192) (n:=32) (m:=23) (z:=(-48413)) (w:=31069) p9043x6_7 p9043x7_8
private theorem p9043x4_8 : Sum (page 9043) 128 119 (-2843) := join (a:=128) (n:=64) (m:=55) (z:=14501) (w:=(-17344)) p9043x4_6 p9043x6_8
private theorem p9043x0_8 : Sum (page 9043) 0 247 (-13512) := join (a:=0) (n:=128) (m:=119) (z:=(-10669)) (w:=(-2843)) p9043x0_4 p9043x4_8
private theorem r9043 : Mixed 9043 9044 := rect_one (certify (K:=437) (blocks:=247) (s:=840) (t:=(-13512)) (by decide +kernel) s9043x0_3 p9043x0_8 (by decide +kernel))
private theorem g9043 : Mixed 9044 9049 := from_sparse (skip_interval (n:=5) (w:=0x8298083604) (by decide +kernel))
private theorem s9049x0_1 : Sum (candidate 9049) 1 192 (-917) := checked (by decide +kernel)
private theorem s9049x1_2 : Sum (candidate 9049) 193 192 1597 := checked (by decide +kernel)
private theorem s9049x2_3 : Sum (candidate 9049) 385 52 (-71) := checked (by decide +kernel)
private theorem s9049x1_3 : Sum (candidate 9049) 193 244 1526 := join (a:=193) (n:=192) (m:=52) (z:=1597) (w:=(-71)) s9049x1_2 s9049x2_3
private theorem s9049x0_3 : Sum (candidate 9049) 1 436 609 := join (a:=1) (n:=192) (m:=244) (z:=(-917)) (w:=1526) s9049x0_1 s9049x1_3
private theorem p9049x0_1 : Sum (page 9049) 0 32 101788 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9049x1_2 : Sum (page 9049) 32 32 (-81998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9049x0_2 : Sum (page 9049) 0 64 19790 := join (a:=0) (n:=32) (m:=32) (z:=101788) (w:=(-81998)) p9049x0_1 p9049x1_2
private theorem p9049x2_3 : Sum (page 9049) 64 32 (-104795) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9049x3_4 : Sum (page 9049) 96 32 74358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9049x2_4 : Sum (page 9049) 64 64 (-30437) := join (a:=64) (n:=32) (m:=32) (z:=(-104795)) (w:=74358) p9049x2_3 p9049x3_4
private theorem p9049x0_4 : Sum (page 9049) 0 128 (-10647) := join (a:=0) (n:=64) (m:=64) (z:=19790) (w:=(-30437)) p9049x0_2 p9049x2_4
private theorem p9049x4_5 : Sum (page 9049) 128 32 10990 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9049x5_6 : Sum (page 9049) 160 32 3639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9049x4_6 : Sum (page 9049) 128 64 14629 := join (a:=128) (n:=32) (m:=32) (z:=10990) (w:=3639) p9049x4_5 p9049x5_6
private theorem p9049x6_7 : Sum (page 9049) 192 32 (-48371) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9049x7_8 : Sum (page 9049) 224 23 31137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9049x6_8 : Sum (page 9049) 192 55 (-17234) := join (a:=192) (n:=32) (m:=23) (z:=(-48371)) (w:=31137) p9049x6_7 p9049x7_8
private theorem p9049x4_8 : Sum (page 9049) 128 119 (-2605) := join (a:=128) (n:=64) (m:=55) (z:=14629) (w:=(-17234)) p9049x4_6 p9049x6_8
private theorem p9049x0_8 : Sum (page 9049) 0 247 (-13252) := join (a:=0) (n:=128) (m:=119) (z:=(-10647)) (w:=(-2605)) p9049x0_4 p9049x4_8
private theorem r9049 : Mixed 9049 9050 := rect_one (certify (K:=436) (blocks:=247) (s:=609) (t:=(-13252)) (by decide +kernel) s9049x0_3 p9049x0_8 (by decide +kernel))
private theorem g9049 : Mixed 9050 9059 := from_sparse (skip_interval (n:=9) (w:=0x2018800a02058100602) (by decide +kernel))
private theorem s9059x0_1 : Sum (candidate 9059) 1 192 (-537) := checked (by decide +kernel)
private theorem s9059x1_2 : Sum (candidate 9059) 193 192 1454 := checked (by decide +kernel)
private theorem s9059x2_3 : Sum (candidate 9059) 385 52 (-30) := checked (by decide +kernel)
private theorem s9059x1_3 : Sum (candidate 9059) 193 244 1424 := join (a:=193) (n:=192) (m:=52) (z:=1454) (w:=(-30)) s9059x1_2 s9059x2_3
private theorem s9059x0_3 : Sum (candidate 9059) 1 436 887 := join (a:=1) (n:=192) (m:=244) (z:=(-537)) (w:=1424) s9059x0_1 s9059x1_3
private theorem p9059x0_1 : Sum (page 9059) 0 32 101703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9059x1_2 : Sum (page 9059) 32 32 (-81993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9059x0_2 : Sum (page 9059) 0 64 19710 := join (a:=0) (n:=32) (m:=32) (z:=101703) (w:=(-81993)) p9059x0_1 p9059x1_2
private theorem p9059x2_3 : Sum (page 9059) 64 32 (-104666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9059x3_4 : Sum (page 9059) 96 32 74283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9059x2_4 : Sum (page 9059) 64 64 (-30383) := join (a:=64) (n:=32) (m:=32) (z:=(-104666)) (w:=74283) p9059x2_3 p9059x3_4
private theorem p9059x0_4 : Sum (page 9059) 0 128 (-10673) := join (a:=0) (n:=64) (m:=64) (z:=19710) (w:=(-30383)) p9059x0_2 p9059x2_4
private theorem p9059x4_5 : Sum (page 9059) 128 32 10923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9059x5_6 : Sum (page 9059) 160 32 3523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9059x4_6 : Sum (page 9059) 128 64 14446 := join (a:=128) (n:=32) (m:=32) (z:=10923) (w:=3523) p9059x4_5 p9059x5_6
private theorem p9059x6_7 : Sum (page 9059) 192 32 (-48319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9059x7_8 : Sum (page 9059) 224 23 31016 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9059x6_8 : Sum (page 9059) 192 55 (-17303) := join (a:=192) (n:=32) (m:=23) (z:=(-48319)) (w:=31016) p9059x6_7 p9059x7_8
private theorem p9059x4_8 : Sum (page 9059) 128 119 (-2857) := join (a:=128) (n:=64) (m:=55) (z:=14446) (w:=(-17303)) p9059x4_6 p9059x6_8
private theorem p9059x0_8 : Sum (page 9059) 0 247 (-13530) := join (a:=0) (n:=128) (m:=119) (z:=(-10673)) (w:=(-2857)) p9059x0_4 p9059x4_8
private theorem r9059 : Mixed 9059 9060 := rect_one (certify (K:=436) (blocks:=247) (s:=887) (t:=(-13530)) (by decide +kernel) s9059x0_3 p9059x0_8 (by decide +kernel))
private theorem g9059 : Mixed 9060 9067 := from_sparse (skip_interval (n:=7) (w:=0x80a08048081a04) (by decide +kernel))
private theorem s9067x0_1 : Sum (candidate 9067) 1 192 (-844) := checked (by decide +kernel)
private theorem s9067x1_2 : Sum (candidate 9067) 193 192 1519 := checked (by decide +kernel)
private theorem s9067x2_3 : Sum (candidate 9067) 385 52 (-169) := checked (by decide +kernel)
private theorem s9067x1_3 : Sum (candidate 9067) 193 244 1350 := join (a:=193) (n:=192) (m:=52) (z:=1519) (w:=(-169)) s9067x1_2 s9067x2_3
private theorem s9067x0_3 : Sum (candidate 9067) 1 436 506 := join (a:=1) (n:=192) (m:=244) (z:=(-844)) (w:=1350) s9067x0_1 s9067x1_3
private theorem p9067x0_1 : Sum (page 9067) 0 32 101627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9067x1_2 : Sum (page 9067) 32 32 (-81866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9067x0_2 : Sum (page 9067) 0 64 19761 := join (a:=0) (n:=32) (m:=32) (z:=101627) (w:=(-81866)) p9067x0_1 p9067x1_2
private theorem p9067x2_3 : Sum (page 9067) 64 32 (-104538) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9067x3_4 : Sum (page 9067) 96 32 74171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9067x2_4 : Sum (page 9067) 64 64 (-30367) := join (a:=64) (n:=32) (m:=32) (z:=(-104538)) (w:=74171) p9067x2_3 p9067x3_4
private theorem p9067x0_4 : Sum (page 9067) 0 128 (-10606) := join (a:=0) (n:=64) (m:=64) (z:=19761) (w:=(-30367)) p9067x0_2 p9067x2_4
private theorem p9067x4_5 : Sum (page 9067) 128 32 11080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9067x5_6 : Sum (page 9067) 160 32 3610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9067x4_6 : Sum (page 9067) 128 64 14690 := join (a:=128) (n:=32) (m:=32) (z:=11080) (w:=3610) p9067x4_5 p9067x5_6
private theorem p9067x6_7 : Sum (page 9067) 192 32 (-48288) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9067x7_8 : Sum (page 9067) 224 23 31055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9067x6_8 : Sum (page 9067) 192 55 (-17233) := join (a:=192) (n:=32) (m:=23) (z:=(-48288)) (w:=31055) p9067x6_7 p9067x7_8
private theorem p9067x4_8 : Sum (page 9067) 128 119 (-2543) := join (a:=128) (n:=64) (m:=55) (z:=14690) (w:=(-17233)) p9067x4_6 p9067x6_8
private theorem p9067x0_8 : Sum (page 9067) 0 247 (-13149) := join (a:=0) (n:=128) (m:=119) (z:=(-10606)) (w:=(-2543)) p9067x0_4 p9067x4_8
private theorem r9067 : Mixed 9067 9068 := rect_one (certify (K:=436) (blocks:=247) (s:=506) (t:=(-13149)) (by decide +kernel) s9067x0_3 p9067x0_8 (by decide +kernel))
private theorem g9067 : Mixed 9068 9091 := from_sparse (skip_interval (n:=23) (w:=0x87a47018080a040f8081208038083a04018085610178080604) (by decide +kernel))
private theorem s9091x0_1 : Sum (candidate 9091) 1 192 (-614) := checked (by decide +kernel)
private theorem s9091x1_2 : Sum (candidate 9091) 193 192 1544 := checked (by decide +kernel)
private theorem s9091x2_3 : Sum (candidate 9091) 385 52 (-288) := checked (by decide +kernel)
private theorem s9091x1_3 : Sum (candidate 9091) 193 244 1256 := join (a:=193) (n:=192) (m:=52) (z:=1544) (w:=(-288)) s9091x1_2 s9091x2_3
private theorem s9091x0_3 : Sum (candidate 9091) 1 436 642 := join (a:=1) (n:=192) (m:=244) (z:=(-614)) (w:=1256) s9091x0_1 s9091x1_3
private theorem p9091x0_1 : Sum (page 9091) 0 32 101282 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9091x1_2 : Sum (page 9091) 32 32 (-81626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9091x0_2 : Sum (page 9091) 0 64 19656 := join (a:=0) (n:=32) (m:=32) (z:=101282) (w:=(-81626)) p9091x0_1 p9091x1_2
private theorem p9091x2_3 : Sum (page 9091) 64 32 (-104302) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9091x3_4 : Sum (page 9091) 96 32 73986 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9091x2_4 : Sum (page 9091) 64 64 (-30316) := join (a:=64) (n:=32) (m:=32) (z:=(-104302)) (w:=73986) p9091x2_3 p9091x3_4
private theorem p9091x0_4 : Sum (page 9091) 0 128 (-10660) := join (a:=0) (n:=64) (m:=64) (z:=19656) (w:=(-30316)) p9091x0_2 p9091x2_4
private theorem p9091x4_5 : Sum (page 9091) 128 32 11080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9091x5_6 : Sum (page 9091) 160 32 3545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9091x4_6 : Sum (page 9091) 128 64 14625 := join (a:=128) (n:=32) (m:=32) (z:=11080) (w:=3545) p9091x4_5 p9091x5_6
private theorem p9091x6_7 : Sum (page 9091) 192 32 (-48194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9091x7_8 : Sum (page 9091) 224 22 33996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9091x6_8 : Sum (page 9091) 192 54 (-14198) := join (a:=192) (n:=32) (m:=22) (z:=(-48194)) (w:=33996) p9091x6_7 p9091x7_8
private theorem p9091x4_8 : Sum (page 9091) 128 118 427 := join (a:=128) (n:=64) (m:=54) (z:=14625) (w:=(-14198)) p9091x4_6 p9091x6_8
private theorem p9091x0_8 : Sum (page 9091) 0 246 (-10233) := join (a:=0) (n:=128) (m:=118) (z:=(-10660)) (w:=427) p9091x0_4 p9091x4_8
private theorem r9091 : Mixed 9091 9092 := rect_one (certify (K:=436) (blocks:=246) (s:=642) (t:=(-10233)) (by decide +kernel) s9091x0_3 p9091x0_8 (by decide +kernel))
private theorem g9091 : Mixed 9092 9103 := from_sparse (skip_interval (n:=11) (w:=0x826040d8081608028080604) (by decide +kernel))
private theorem s9103x0_1 : Sum (candidate 9103) 1 192 (-761) := checked (by decide +kernel)
private theorem s9103x1_2 : Sum (candidate 9103) 193 192 1727 := checked (by decide +kernel)
private theorem s9103x2_3 : Sum (candidate 9103) 385 52 (-300) := checked (by decide +kernel)
private theorem s9103x1_3 : Sum (candidate 9103) 193 244 1427 := join (a:=193) (n:=192) (m:=52) (z:=1727) (w:=(-300)) s9103x1_2 s9103x2_3
private theorem s9103x0_3 : Sum (candidate 9103) 1 436 666 := join (a:=1) (n:=192) (m:=244) (z:=(-761)) (w:=1427) s9103x0_1 s9103x1_3
private theorem p9103x0_1 : Sum (page 9103) 0 32 101198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9103x1_2 : Sum (page 9103) 32 32 (-81544) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9103x0_2 : Sum (page 9103) 0 64 19654 := join (a:=0) (n:=32) (m:=32) (z:=101198) (w:=(-81544)) p9103x0_1 p9103x1_2
private theorem p9103x2_3 : Sum (page 9103) 64 32 (-104174) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9103x3_4 : Sum (page 9103) 96 32 73868 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9103x2_4 : Sum (page 9103) 64 64 (-30306) := join (a:=64) (n:=32) (m:=32) (z:=(-104174)) (w:=73868) p9103x2_3 p9103x3_4
private theorem p9103x0_4 : Sum (page 9103) 0 128 (-10652) := join (a:=0) (n:=64) (m:=64) (z:=19654) (w:=(-30306)) p9103x0_2 p9103x2_4
private theorem p9103x4_5 : Sum (page 9103) 128 32 11034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9103x5_6 : Sum (page 9103) 160 32 3494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9103x4_6 : Sum (page 9103) 128 64 14528 := join (a:=128) (n:=32) (m:=32) (z:=11034) (w:=3494) p9103x4_5 p9103x5_6
private theorem p9103x6_7 : Sum (page 9103) 192 32 (-48095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9103x7_8 : Sum (page 9103) 224 22 33962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9103x6_8 : Sum (page 9103) 192 54 (-14133) := join (a:=192) (n:=32) (m:=22) (z:=(-48095)) (w:=33962) p9103x6_7 p9103x7_8
private theorem p9103x4_8 : Sum (page 9103) 128 118 395 := join (a:=128) (n:=64) (m:=54) (z:=14528) (w:=(-14133)) p9103x4_6 p9103x6_8
private theorem p9103x0_8 : Sum (page 9103) 0 246 (-10257) := join (a:=0) (n:=128) (m:=118) (z:=(-10652)) (w:=395) p9103x0_4 p9103x4_8
private theorem r9103 : Mixed 9103 9104 := rect_one (certify (K:=436) (blocks:=246) (s:=666) (t:=(-10257)) (by decide +kernel) s9103x0_3 p9103x0_8 (by decide +kernel))
private theorem g9103 : Mixed 9104 9109 := from_sparse (skip_interval (n:=5) (w:=0x4038080610) (by decide +kernel))
private theorem s9109x0_1 : Sum (candidate 9109) 1 192 (-762) := checked (by decide +kernel)
private theorem s9109x1_2 : Sum (candidate 9109) 193 192 1835 := checked (by decide +kernel)
private theorem s9109x2_3 : Sum (candidate 9109) 385 51 (-283) := checked (by decide +kernel)
private theorem s9109x1_3 : Sum (candidate 9109) 193 243 1552 := join (a:=193) (n:=192) (m:=51) (z:=1835) (w:=(-283)) s9109x1_2 s9109x2_3
private theorem s9109x0_3 : Sum (candidate 9109) 1 435 790 := join (a:=1) (n:=192) (m:=243) (z:=(-762)) (w:=1552) s9109x0_1 s9109x1_3
private theorem p9109x0_1 : Sum (page 9109) 0 32 101125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9109x1_2 : Sum (page 9109) 32 32 (-81522) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9109x0_2 : Sum (page 9109) 0 64 19603 := join (a:=0) (n:=32) (m:=32) (z:=101125) (w:=(-81522)) p9109x0_1 p9109x1_2
private theorem p9109x2_3 : Sum (page 9109) 64 32 (-104113) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9109x3_4 : Sum (page 9109) 96 32 73837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9109x2_4 : Sum (page 9109) 64 64 (-30276) := join (a:=64) (n:=32) (m:=32) (z:=(-104113)) (w:=73837) p9109x2_3 p9109x3_4
private theorem p9109x0_4 : Sum (page 9109) 0 128 (-10673) := join (a:=0) (n:=64) (m:=64) (z:=19603) (w:=(-30276)) p9109x0_2 p9109x2_4
private theorem p9109x4_5 : Sum (page 9109) 128 32 10886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9109x5_6 : Sum (page 9109) 160 32 3566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9109x4_6 : Sum (page 9109) 128 64 14452 := join (a:=128) (n:=32) (m:=32) (z:=10886) (w:=3566) p9109x4_5 p9109x5_6
private theorem p9109x6_7 : Sum (page 9109) 192 32 (-48110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9109x7_8 : Sum (page 9109) 224 22 33972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9109x6_8 : Sum (page 9109) 192 54 (-14138) := join (a:=192) (n:=32) (m:=22) (z:=(-48110)) (w:=33972) p9109x6_7 p9109x7_8
private theorem p9109x4_8 : Sum (page 9109) 128 118 314 := join (a:=128) (n:=64) (m:=54) (z:=14452) (w:=(-14138)) p9109x4_6 p9109x6_8
private theorem p9109x0_8 : Sum (page 9109) 0 246 (-10359) := join (a:=0) (n:=128) (m:=118) (z:=(-10673)) (w:=314) p9109x0_4 p9109x4_8
private theorem r9109 : Mixed 9109 9110 := rect_one (certify (K:=435) (blocks:=246) (s:=790) (t:=(-10359)) (by decide +kernel) s9109x0_3 p9109x0_8 (by decide +kernel))
private theorem g9109 : Mixed 9110 9127 := from_sparse (skip_interval (n:=17) (w:=0x2248100602038801602048100a02068200602) (by decide +kernel))
private theorem s9127x0_1 : Sum (candidate 9127) 1 192 (-699) := checked (by decide +kernel)
private theorem s9127x1_2 : Sum (candidate 9127) 193 192 1772 := checked (by decide +kernel)
private theorem s9127x2_3 : Sum (candidate 9127) 385 50 (-381) := checked (by decide +kernel)
private theorem s9127x1_3 : Sum (candidate 9127) 193 242 1391 := join (a:=193) (n:=192) (m:=50) (z:=1772) (w:=(-381)) s9127x1_2 s9127x2_3
private theorem s9127x0_3 : Sum (candidate 9127) 1 434 692 := join (a:=1) (n:=192) (m:=242) (z:=(-699)) (w:=1391) s9127x0_1 s9127x1_3
private theorem p9127x0_1 : Sum (page 9127) 0 32 100927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9127x1_2 : Sum (page 9127) 32 32 (-81399) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9127x0_2 : Sum (page 9127) 0 64 19528 := join (a:=0) (n:=32) (m:=32) (z:=100927) (w:=(-81399)) p9127x0_1 p9127x1_2
private theorem p9127x2_3 : Sum (page 9127) 64 32 (-103900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9127x3_4 : Sum (page 9127) 96 32 73699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9127x2_4 : Sum (page 9127) 64 64 (-30201) := join (a:=64) (n:=32) (m:=32) (z:=(-103900)) (w:=73699) p9127x2_3 p9127x3_4
private theorem p9127x0_4 : Sum (page 9127) 0 128 (-10673) := join (a:=0) (n:=64) (m:=64) (z:=19528) (w:=(-30201)) p9127x0_2 p9127x2_4
private theorem p9127x4_5 : Sum (page 9127) 128 32 10990 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9127x5_6 : Sum (page 9127) 160 32 3610 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9127x4_6 : Sum (page 9127) 128 64 14600 := join (a:=128) (n:=32) (m:=32) (z:=10990) (w:=3610) p9127x4_5 p9127x5_6
private theorem p9127x6_7 : Sum (page 9127) 192 32 (-48074) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9127x7_8 : Sum (page 9127) 224 22 33908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9127x6_8 : Sum (page 9127) 192 54 (-14166) := join (a:=192) (n:=32) (m:=22) (z:=(-48074)) (w:=33908) p9127x6_7 p9127x7_8
private theorem p9127x4_8 : Sum (page 9127) 128 118 434 := join (a:=128) (n:=64) (m:=54) (z:=14600) (w:=(-14166)) p9127x4_6 p9127x6_8
private theorem p9127x0_8 : Sum (page 9127) 0 246 (-10239) := join (a:=0) (n:=128) (m:=118) (z:=(-10673)) (w:=434) p9127x0_4 p9127x4_8
private theorem r9127 : Mixed 9127 9128 := rect_one (certify (K:=434) (blocks:=246) (s:=692) (t:=(-10239)) (by decide +kernel) s9127x0_3 p9127x0_8 (by decide +kernel))
private theorem g9127 : Mixed 9128 9133 := from_sparse (skip_interval (n:=5) (w:=0x40b8080608) (by decide +kernel))
private theorem s9133x0_1 : Sum (candidate 9133) 1 192 (-690) := checked (by decide +kernel)
private theorem s9133x1_2 : Sum (candidate 9133) 193 192 1811 := checked (by decide +kernel)
private theorem s9133x2_3 : Sum (candidate 9133) 385 50 (-363) := checked (by decide +kernel)
private theorem s9133x1_3 : Sum (candidate 9133) 193 242 1448 := join (a:=193) (n:=192) (m:=50) (z:=1811) (w:=(-363)) s9133x1_2 s9133x2_3
private theorem s9133x0_3 : Sum (candidate 9133) 1 434 758 := join (a:=1) (n:=192) (m:=242) (z:=(-690)) (w:=1448) s9133x0_1 s9133x1_3
private theorem p9133x0_1 : Sum (page 9133) 0 32 100872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9133x1_2 : Sum (page 9133) 32 32 (-81258) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9133x0_2 : Sum (page 9133) 0 64 19614 := join (a:=0) (n:=32) (m:=32) (z:=100872) (w:=(-81258)) p9133x0_1 p9133x1_2
private theorem p9133x2_3 : Sum (page 9133) 64 32 (-103914) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9133x3_4 : Sum (page 9133) 96 32 73662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9133x2_4 : Sum (page 9133) 64 64 (-30252) := join (a:=64) (n:=32) (m:=32) (z:=(-103914)) (w:=73662) p9133x2_3 p9133x3_4
private theorem p9133x0_4 : Sum (page 9133) 0 128 (-10638) := join (a:=0) (n:=64) (m:=64) (z:=19614) (w:=(-30252)) p9133x0_2 p9133x2_4
private theorem p9133x4_5 : Sum (page 9133) 128 32 10906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9133x5_6 : Sum (page 9133) 160 32 3508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9133x4_6 : Sum (page 9133) 128 64 14414 := join (a:=128) (n:=32) (m:=32) (z:=10906) (w:=3508) p9133x4_5 p9133x5_6
private theorem p9133x6_7 : Sum (page 9133) 192 32 (-47889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9133x7_8 : Sum (page 9133) 224 22 33808 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9133x6_8 : Sum (page 9133) 192 54 (-14081) := join (a:=192) (n:=32) (m:=22) (z:=(-47889)) (w:=33808) p9133x6_7 p9133x7_8
private theorem p9133x4_8 : Sum (page 9133) 128 118 333 := join (a:=128) (n:=64) (m:=54) (z:=14414) (w:=(-14081)) p9133x4_6 p9133x6_8
private theorem p9133x0_8 : Sum (page 9133) 0 246 (-10305) := join (a:=0) (n:=128) (m:=118) (z:=(-10638)) (w:=333) p9133x0_4 p9133x4_8
private theorem r9133 : Mixed 9133 9134 := rect_one (certify (K:=434) (blocks:=246) (s:=758) (t:=(-10305)) (by decide +kernel) s9133x0_3 p9133x0_8 (by decide +kernel))
private theorem g9133 : Mixed 9134 9137 := from_sparse (skip_interval (n:=3) (w:=0x401202) (by decide +kernel))
private theorem s9137x0_1 : Sum (candidate 9137) 1 192 (-782) := checked (by decide +kernel)
private theorem s9137x1_2 : Sum (candidate 9137) 193 192 1833 := checked (by decide +kernel)
private theorem s9137x2_3 : Sum (candidate 9137) 385 50 (-396) := checked (by decide +kernel)
private theorem s9137x1_3 : Sum (candidate 9137) 193 242 1437 := join (a:=193) (n:=192) (m:=50) (z:=1833) (w:=(-396)) s9137x1_2 s9137x2_3
private theorem s9137x0_3 : Sum (candidate 9137) 1 434 655 := join (a:=1) (n:=192) (m:=242) (z:=(-782)) (w:=1437) s9137x0_1 s9137x1_3
private theorem p9137x0_1 : Sum (page 9137) 0 32 100848 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9137x1_2 : Sum (page 9137) 32 32 (-81250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9137x0_2 : Sum (page 9137) 0 64 19598 := join (a:=0) (n:=32) (m:=32) (z:=100848) (w:=(-81250)) p9137x0_1 p9137x1_2
private theorem p9137x2_3 : Sum (page 9137) 64 32 (-103709) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9137x3_4 : Sum (page 9137) 96 32 73537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9137x2_4 : Sum (page 9137) 64 64 (-30172) := join (a:=64) (n:=32) (m:=32) (z:=(-103709)) (w:=73537) p9137x2_3 p9137x3_4
private theorem p9137x0_4 : Sum (page 9137) 0 128 (-10574) := join (a:=0) (n:=64) (m:=64) (z:=19598) (w:=(-30172)) p9137x0_2 p9137x2_4
private theorem p9137x4_5 : Sum (page 9137) 128 32 10941 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9137x5_6 : Sum (page 9137) 160 32 3535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9137x4_6 : Sum (page 9137) 128 64 14476 := join (a:=128) (n:=32) (m:=32) (z:=10941) (w:=3535) p9137x4_5 p9137x5_6
private theorem p9137x6_7 : Sum (page 9137) 192 32 (-47866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9137x7_8 : Sum (page 9137) 224 22 33762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9137x6_8 : Sum (page 9137) 192 54 (-14104) := join (a:=192) (n:=32) (m:=22) (z:=(-47866)) (w:=33762) p9137x6_7 p9137x7_8
private theorem p9137x4_8 : Sum (page 9137) 128 118 372 := join (a:=128) (n:=64) (m:=54) (z:=14476) (w:=(-14104)) p9137x4_6 p9137x6_8
private theorem p9137x0_8 : Sum (page 9137) 0 246 (-10202) := join (a:=0) (n:=128) (m:=118) (z:=(-10574)) (w:=372) p9137x0_4 p9137x4_8
private theorem r9137 : Mixed 9137 9138 := rect_one (certify (K:=434) (blocks:=246) (s:=655) (t:=(-10202)) (by decide +kernel) s9137x0_3 p9137x0_8 (by decide +kernel))
private theorem g9137 : Mixed 9138 9151 := from_sparse (skip_interval (n:=13) (w:=0x2038100602028205202018101a02) (by decide +kernel))
private theorem s9151x0_1 : Sum (candidate 9151) 1 192 (-834) := checked (by decide +kernel)
private theorem s9151x1_2 : Sum (candidate 9151) 193 192 1930 := checked (by decide +kernel)
private theorem s9151x2_3 : Sum (candidate 9151) 385 51 (-526) := checked (by decide +kernel)
private theorem s9151x1_3 : Sum (candidate 9151) 193 243 1404 := join (a:=193) (n:=192) (m:=51) (z:=1930) (w:=(-526)) s9151x1_2 s9151x2_3
private theorem s9151x0_3 : Sum (candidate 9151) 1 435 570 := join (a:=1) (n:=192) (m:=243) (z:=(-834)) (w:=1404) s9151x0_1 s9151x1_3
private theorem p9151x0_1 : Sum (page 9151) 0 32 100714 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9151x1_2 : Sum (page 9151) 32 32 (-81121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9151x0_2 : Sum (page 9151) 0 64 19593 := join (a:=0) (n:=32) (m:=32) (z:=100714) (w:=(-81121)) p9151x0_1 p9151x1_2
private theorem p9151x2_3 : Sum (page 9151) 64 32 (-103613) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9151x3_4 : Sum (page 9151) 96 32 73554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9151x2_4 : Sum (page 9151) 64 64 (-30059) := join (a:=64) (n:=32) (m:=32) (z:=(-103613)) (w:=73554) p9151x2_3 p9151x3_4
private theorem p9151x0_4 : Sum (page 9151) 0 128 (-10466) := join (a:=0) (n:=64) (m:=64) (z:=19593) (w:=(-30059)) p9151x0_2 p9151x2_4
private theorem p9151x4_5 : Sum (page 9151) 128 32 10945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9151x5_6 : Sum (page 9151) 160 32 3486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9151x4_6 : Sum (page 9151) 128 64 14431 := join (a:=128) (n:=32) (m:=32) (z:=10945) (w:=3486) p9151x4_5 p9151x5_6
private theorem p9151x6_7 : Sum (page 9151) 192 32 (-47860) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9151x7_8 : Sum (page 9151) 224 21 42021 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9151x6_8 : Sum (page 9151) 192 53 (-5839) := join (a:=192) (n:=32) (m:=21) (z:=(-47860)) (w:=42021) p9151x6_7 p9151x7_8
private theorem p9151x4_8 : Sum (page 9151) 128 117 8592 := join (a:=128) (n:=64) (m:=53) (z:=14431) (w:=(-5839)) p9151x4_6 p9151x6_8
private theorem p9151x0_8 : Sum (page 9151) 0 245 (-1874) := join (a:=0) (n:=128) (m:=117) (z:=(-10466)) (w:=8592) p9151x0_4 p9151x4_8
private theorem r9151 : Mixed 9151 9152 := rect_one (certify (K:=435) (blocks:=245) (s:=570) (t:=(-1874)) (by decide +kernel) s9151x0_3 p9151x0_8 (by decide +kernel))
private theorem g9151 : Mixed 9152 9157 := from_sparse (skip_interval (n:=5) (w:=0x402808a240) (by decide +kernel))
private theorem s9157x0_1 : Sum (candidate 9157) 1 192 (-765) := checked (by decide +kernel)
private theorem s9157x1_2 : Sum (candidate 9157) 193 192 1915 := checked (by decide +kernel)
private theorem s9157x2_3 : Sum (candidate 9157) 385 51 (-560) := checked (by decide +kernel)
private theorem s9157x1_3 : Sum (candidate 9157) 193 243 1355 := join (a:=193) (n:=192) (m:=51) (z:=1915) (w:=(-560)) s9157x1_2 s9157x2_3
private theorem s9157x0_3 : Sum (candidate 9157) 1 435 590 := join (a:=1) (n:=192) (m:=243) (z:=(-765)) (w:=1355) s9157x0_1 s9157x1_3
private theorem p9157x0_1 : Sum (page 9157) 0 32 100626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9157x1_2 : Sum (page 9157) 32 32 (-81076) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9157x0_2 : Sum (page 9157) 0 64 19550 := join (a:=0) (n:=32) (m:=32) (z:=100626) (w:=(-81076)) p9157x0_1 p9157x1_2
private theorem p9157x2_3 : Sum (page 9157) 64 32 (-103556) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9157x3_4 : Sum (page 9157) 96 32 73467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9157x2_4 : Sum (page 9157) 64 64 (-30089) := join (a:=64) (n:=32) (m:=32) (z:=(-103556)) (w:=73467) p9157x2_3 p9157x3_4
private theorem p9157x0_4 : Sum (page 9157) 0 128 (-10539) := join (a:=0) (n:=64) (m:=64) (z:=19550) (w:=(-30089)) p9157x0_2 p9157x2_4
private theorem p9157x4_5 : Sum (page 9157) 128 32 10873 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9157x5_6 : Sum (page 9157) 160 32 3579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9157x4_6 : Sum (page 9157) 128 64 14452 := join (a:=128) (n:=32) (m:=32) (z:=10873) (w:=3579) p9157x4_5 p9157x5_6
private theorem p9157x6_7 : Sum (page 9157) 192 32 (-47745) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9157x7_8 : Sum (page 9157) 224 21 41938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9157x6_8 : Sum (page 9157) 192 53 (-5807) := join (a:=192) (n:=32) (m:=21) (z:=(-47745)) (w:=41938) p9157x6_7 p9157x7_8
private theorem p9157x4_8 : Sum (page 9157) 128 117 8645 := join (a:=128) (n:=64) (m:=53) (z:=14452) (w:=(-5807)) p9157x4_6 p9157x6_8
private theorem p9157x0_8 : Sum (page 9157) 0 245 (-1894) := join (a:=0) (n:=128) (m:=117) (z:=(-10539)) (w:=8645) p9157x0_4 p9157x4_8
private theorem r9157 : Mixed 9157 9158 := rect_one (certify (K:=435) (blocks:=245) (s:=590) (t:=(-1894)) (by decide +kernel) s9157x0_3 p9157x0_8 (by decide +kernel))
private theorem g9157 : Mixed 9158 9161 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s9161x0_1 : Sum (candidate 9161) 1 192 (-714) := checked (by decide +kernel)
private theorem s9161x1_2 : Sum (candidate 9161) 193 192 1887 := checked (by decide +kernel)
private theorem s9161x2_3 : Sum (candidate 9161) 385 51 (-502) := checked (by decide +kernel)
private theorem s9161x1_3 : Sum (candidate 9161) 193 243 1385 := join (a:=193) (n:=192) (m:=51) (z:=1887) (w:=(-502)) s9161x1_2 s9161x2_3
private theorem s9161x0_3 : Sum (candidate 9161) 1 435 671 := join (a:=1) (n:=192) (m:=243) (z:=(-714)) (w:=1385) s9161x0_1 s9161x1_3
private theorem p9161x0_1 : Sum (page 9161) 0 32 100521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9161x1_2 : Sum (page 9161) 32 32 (-81021) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9161x0_2 : Sum (page 9161) 0 64 19500 := join (a:=0) (n:=32) (m:=32) (z:=100521) (w:=(-81021)) p9161x0_1 p9161x1_2
private theorem p9161x2_3 : Sum (page 9161) 64 32 (-103445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9161x3_4 : Sum (page 9161) 96 32 73475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9161x2_4 : Sum (page 9161) 64 64 (-29970) := join (a:=64) (n:=32) (m:=32) (z:=(-103445)) (w:=73475) p9161x2_3 p9161x3_4
private theorem p9161x0_4 : Sum (page 9161) 0 128 (-10470) := join (a:=0) (n:=64) (m:=64) (z:=19500) (w:=(-29970)) p9161x0_2 p9161x2_4
private theorem p9161x4_5 : Sum (page 9161) 128 32 10898 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9161x5_6 : Sum (page 9161) 160 32 3487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9161x4_6 : Sum (page 9161) 128 64 14385 := join (a:=128) (n:=32) (m:=32) (z:=10898) (w:=3487) p9161x4_5 p9161x5_6
private theorem p9161x6_7 : Sum (page 9161) 192 32 (-47844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9161x7_8 : Sum (page 9161) 224 21 41954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9161x6_8 : Sum (page 9161) 192 53 (-5890) := join (a:=192) (n:=32) (m:=21) (z:=(-47844)) (w:=41954) p9161x6_7 p9161x7_8
private theorem p9161x4_8 : Sum (page 9161) 128 117 8495 := join (a:=128) (n:=64) (m:=53) (z:=14385) (w:=(-5890)) p9161x4_6 p9161x6_8
private theorem p9161x0_8 : Sum (page 9161) 0 245 (-1975) := join (a:=0) (n:=128) (m:=117) (z:=(-10470)) (w:=8495) p9161x0_4 p9161x4_8
private theorem r9161 : Mixed 9161 9162 := rect_one (certify (K:=435) (blocks:=245) (s:=671) (t:=(-1975)) (by decide +kernel) s9161x0_3 p9161x0_8 (by decide +kernel))
private theorem g9161 : Mixed 9162 9173 := from_sparse (skip_interval (n:=11) (w:=0x1012021a840b202018106202) (by decide +kernel))
private theorem s9173x0_1 : Sum (candidate 9173) 1 192 (-679) := checked (by decide +kernel)
private theorem s9173x1_2 : Sum (candidate 9173) 193 192 1892 := checked (by decide +kernel)
private theorem s9173x2_3 : Sum (candidate 9173) 385 50 (-611) := checked (by decide +kernel)
private theorem s9173x1_3 : Sum (candidate 9173) 193 242 1281 := join (a:=193) (n:=192) (m:=50) (z:=1892) (w:=(-611)) s9173x1_2 s9173x2_3
private theorem s9173x0_3 : Sum (candidate 9173) 1 434 602 := join (a:=1) (n:=192) (m:=242) (z:=(-679)) (w:=1281) s9173x0_1 s9173x1_3
private theorem p9173x0_1 : Sum (page 9173) 0 32 100420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9173x1_2 : Sum (page 9173) 32 32 (-80888) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9173x0_2 : Sum (page 9173) 0 64 19532 := join (a:=0) (n:=32) (m:=32) (z:=100420) (w:=(-80888)) p9173x0_1 p9173x1_2
private theorem p9173x2_3 : Sum (page 9173) 64 32 (-103379) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9173x3_4 : Sum (page 9173) 96 32 73348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9173x2_4 : Sum (page 9173) 64 64 (-30031) := join (a:=64) (n:=32) (m:=32) (z:=(-103379)) (w:=73348) p9173x2_3 p9173x3_4
private theorem p9173x0_4 : Sum (page 9173) 0 128 (-10499) := join (a:=0) (n:=64) (m:=64) (z:=19532) (w:=(-30031)) p9173x0_2 p9173x2_4
private theorem p9173x4_5 : Sum (page 9173) 128 32 10902 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9173x5_6 : Sum (page 9173) 160 32 3517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9173x4_6 : Sum (page 9173) 128 64 14419 := join (a:=128) (n:=32) (m:=32) (z:=10902) (w:=3517) p9173x4_5 p9173x5_6
private theorem p9173x6_7 : Sum (page 9173) 192 32 (-47720) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9173x7_8 : Sum (page 9173) 224 21 41897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9173x6_8 : Sum (page 9173) 192 53 (-5823) := join (a:=192) (n:=32) (m:=21) (z:=(-47720)) (w:=41897) p9173x6_7 p9173x7_8
private theorem p9173x4_8 : Sum (page 9173) 128 117 8596 := join (a:=128) (n:=64) (m:=53) (z:=14419) (w:=(-5823)) p9173x4_6 p9173x6_8
private theorem p9173x0_8 : Sum (page 9173) 0 245 (-1903) := join (a:=0) (n:=128) (m:=117) (z:=(-10499)) (w:=8596) p9173x0_4 p9173x4_8
private theorem r9173 : Mixed 9173 9174 := rect_one (certify (K:=434) (blocks:=245) (s:=602) (t:=(-1903)) (by decide +kernel) s9173x0_3 p9173x0_8 (by decide +kernel))
private theorem g9173 : Mixed 9174 9181 := from_sparse (skip_interval (n:=7) (w:=0x108602018203202) (by decide +kernel))
private theorem s9181x0_1 : Sum (candidate 9181) 1 192 (-776) := checked (by decide +kernel)
private theorem s9181x1_2 : Sum (candidate 9181) 193 192 2094 := checked (by decide +kernel)
private theorem s9181x2_3 : Sum (candidate 9181) 385 50 (-638) := checked (by decide +kernel)
private theorem s9181x1_3 : Sum (candidate 9181) 193 242 1456 := join (a:=193) (n:=192) (m:=50) (z:=2094) (w:=(-638)) s9181x1_2 s9181x2_3
private theorem s9181x0_3 : Sum (candidate 9181) 1 434 680 := join (a:=1) (n:=192) (m:=242) (z:=(-776)) (w:=1456) s9181x0_1 s9181x1_3
private theorem p9181x0_1 : Sum (page 9181) 0 32 100350 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9181x1_2 : Sum (page 9181) 32 32 (-80846) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9181x0_2 : Sum (page 9181) 0 64 19504 := join (a:=0) (n:=32) (m:=32) (z:=100350) (w:=(-80846)) p9181x0_1 p9181x1_2
private theorem p9181x2_3 : Sum (page 9181) 64 32 (-103251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9181x3_4 : Sum (page 9181) 96 32 73323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9181x2_4 : Sum (page 9181) 64 64 (-29928) := join (a:=64) (n:=32) (m:=32) (z:=(-103251)) (w:=73323) p9181x2_3 p9181x3_4
private theorem p9181x0_4 : Sum (page 9181) 0 128 (-10424) := join (a:=0) (n:=64) (m:=64) (z:=19504) (w:=(-29928)) p9181x0_2 p9181x2_4
private theorem p9181x4_5 : Sum (page 9181) 128 32 10855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9181x5_6 : Sum (page 9181) 160 32 3440 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9181x4_6 : Sum (page 9181) 128 64 14295 := join (a:=128) (n:=32) (m:=32) (z:=10855) (w:=3440) p9181x4_5 p9181x5_6
private theorem p9181x6_7 : Sum (page 9181) 192 32 (-47716) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9181x7_8 : Sum (page 9181) 224 21 41864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9181x6_8 : Sum (page 9181) 192 53 (-5852) := join (a:=192) (n:=32) (m:=21) (z:=(-47716)) (w:=41864) p9181x6_7 p9181x7_8
private theorem p9181x4_8 : Sum (page 9181) 128 117 8443 := join (a:=128) (n:=64) (m:=53) (z:=14295) (w:=(-5852)) p9181x4_6 p9181x6_8
private theorem p9181x0_8 : Sum (page 9181) 0 245 (-1981) := join (a:=0) (n:=128) (m:=117) (z:=(-10424)) (w:=8443) p9181x0_4 p9181x4_8
private theorem r9181 : Mixed 9181 9182 := rect_one (certify (K:=434) (blocks:=245) (s:=680) (t:=(-1981)) (by decide +kernel) s9181x0_3 p9181x0_8 (by decide +kernel))
private theorem g9181 : Mixed 9182 9187 := from_sparse (skip_interval (n:=5) (w:=0x2028800602) (by decide +kernel))
private theorem s9187x0_1 : Sum (candidate 9187) 1 192 (-965) := checked (by decide +kernel)
private theorem s9187x1_2 : Sum (candidate 9187) 193 192 2198 := checked (by decide +kernel)
private theorem s9187x2_3 : Sum (candidate 9187) 385 49 (-545) := checked (by decide +kernel)
private theorem s9187x1_3 : Sum (candidate 9187) 193 241 1653 := join (a:=193) (n:=192) (m:=49) (z:=2198) (w:=(-545)) s9187x1_2 s9187x2_3
private theorem s9187x0_3 : Sum (candidate 9187) 1 433 688 := join (a:=1) (n:=192) (m:=241) (z:=(-965)) (w:=1653) s9187x0_1 s9187x1_3
private theorem p9187x0_1 : Sum (page 9187) 0 32 100274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9187x1_2 : Sum (page 9187) 32 32 (-80891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9187x0_2 : Sum (page 9187) 0 64 19383 := join (a:=0) (n:=32) (m:=32) (z:=100274) (w:=(-80891)) p9187x0_1 p9187x1_2
private theorem p9187x2_3 : Sum (page 9187) 64 32 (-103194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9187x3_4 : Sum (page 9187) 96 32 73176 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9187x2_4 : Sum (page 9187) 64 64 (-30018) := join (a:=64) (n:=32) (m:=32) (z:=(-103194)) (w:=73176) p9187x2_3 p9187x3_4
private theorem p9187x0_4 : Sum (page 9187) 0 128 (-10635) := join (a:=0) (n:=64) (m:=64) (z:=19383) (w:=(-30018)) p9187x0_2 p9187x2_4
private theorem p9187x4_5 : Sum (page 9187) 128 32 10869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9187x5_6 : Sum (page 9187) 160 32 3537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9187x4_6 : Sum (page 9187) 128 64 14406 := join (a:=128) (n:=32) (m:=32) (z:=10869) (w:=3537) p9187x4_5 p9187x5_6
private theorem p9187x6_7 : Sum (page 9187) 192 32 (-47654) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9187x7_8 : Sum (page 9187) 224 21 41897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9187x6_8 : Sum (page 9187) 192 53 (-5757) := join (a:=192) (n:=32) (m:=21) (z:=(-47654)) (w:=41897) p9187x6_7 p9187x7_8
private theorem p9187x4_8 : Sum (page 9187) 128 117 8649 := join (a:=128) (n:=64) (m:=53) (z:=14406) (w:=(-5757)) p9187x4_6 p9187x6_8
private theorem p9187x0_8 : Sum (page 9187) 0 245 (-1986) := join (a:=0) (n:=128) (m:=117) (z:=(-10635)) (w:=8649) p9187x0_4 p9187x4_8
private theorem r9187 : Mixed 9187 9188 := rect_one (certify (K:=433) (blocks:=245) (s:=688) (t:=(-1986)) (by decide +kernel) s9187x0_3 p9187x0_8 (by decide +kernel))
private theorem g9187 : Mixed 9188 9199 := from_sparse (skip_interval (n:=11) (w:=0x82204018083a08038081204) (by decide +kernel))
private theorem s9199x0_1 : Sum (candidate 9199) 1 192 (-595) := checked (by decide +kernel)
private theorem s9199x1_2 : Sum (candidate 9199) 193 192 1939 := checked (by decide +kernel)
private theorem s9199x2_3 : Sum (candidate 9199) 385 49 (-628) := checked (by decide +kernel)
private theorem s9199x1_3 : Sum (candidate 9199) 193 241 1311 := join (a:=193) (n:=192) (m:=49) (z:=1939) (w:=(-628)) s9199x1_2 s9199x2_3
private theorem s9199x0_3 : Sum (candidate 9199) 1 433 716 := join (a:=1) (n:=192) (m:=241) (z:=(-595)) (w:=1311) s9199x0_1 s9199x1_3
private theorem p9199x0_1 : Sum (page 9199) 0 32 100155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9199x1_2 : Sum (page 9199) 32 32 (-80727) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9199x0_2 : Sum (page 9199) 0 64 19428 := join (a:=0) (n:=32) (m:=32) (z:=100155) (w:=(-80727)) p9199x0_1 p9199x1_2
private theorem p9199x2_3 : Sum (page 9199) 64 32 (-103069) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9199x3_4 : Sum (page 9199) 96 32 73090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9199x2_4 : Sum (page 9199) 64 64 (-29979) := join (a:=64) (n:=32) (m:=32) (z:=(-103069)) (w:=73090) p9199x2_3 p9199x3_4
private theorem p9199x0_4 : Sum (page 9199) 0 128 (-10551) := join (a:=0) (n:=64) (m:=64) (z:=19428) (w:=(-29979)) p9199x0_2 p9199x2_4
private theorem p9199x4_5 : Sum (page 9199) 128 32 10788 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9199x5_6 : Sum (page 9199) 160 32 3565 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9199x4_6 : Sum (page 9199) 128 64 14353 := join (a:=128) (n:=32) (m:=32) (z:=10788) (w:=3565) p9199x4_5 p9199x5_6
private theorem p9199x6_7 : Sum (page 9199) 192 32 (-47626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9199x7_8 : Sum (page 9199) 224 21 41810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9199x6_8 : Sum (page 9199) 192 53 (-5816) := join (a:=192) (n:=32) (m:=21) (z:=(-47626)) (w:=41810) p9199x6_7 p9199x7_8
private theorem p9199x4_8 : Sum (page 9199) 128 117 8537 := join (a:=128) (n:=64) (m:=53) (z:=14353) (w:=(-5816)) p9199x4_6 p9199x6_8
private theorem p9199x0_8 : Sum (page 9199) 0 245 (-2014) := join (a:=0) (n:=128) (m:=117) (z:=(-10551)) (w:=8537) p9199x0_4 p9199x4_8
private theorem r9199 : Mixed 9199 9200 := rect_one (certify (K:=433) (blocks:=245) (s:=716) (t:=(-2014)) (by decide +kernel) s9199x0_3 p9199x0_8 (by decide +kernel))
private theorem g9199 : Mixed 9200 9203 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s9203x0_1 : Sum (candidate 9203) 1 192 (-633) := checked (by decide +kernel)
private theorem s9203x1_2 : Sum (candidate 9203) 193 192 1994 := checked (by decide +kernel)
private theorem s9203x2_3 : Sum (candidate 9203) 385 49 (-646) := checked (by decide +kernel)
private theorem s9203x1_3 : Sum (candidate 9203) 193 241 1348 := join (a:=193) (n:=192) (m:=49) (z:=1994) (w:=(-646)) s9203x1_2 s9203x2_3
private theorem s9203x0_3 : Sum (candidate 9203) 1 433 715 := join (a:=1) (n:=192) (m:=241) (z:=(-633)) (w:=1348) s9203x0_1 s9203x1_3
private theorem p9203x0_1 : Sum (page 9203) 0 32 100082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9203x1_2 : Sum (page 9203) 32 32 (-80700) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9203x0_2 : Sum (page 9203) 0 64 19382 := join (a:=0) (n:=32) (m:=32) (z:=100082) (w:=(-80700)) p9203x0_1 p9203x1_2
private theorem p9203x2_3 : Sum (page 9203) 64 32 (-103062) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9203x3_4 : Sum (page 9203) 96 32 73106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9203x2_4 : Sum (page 9203) 64 64 (-29956) := join (a:=64) (n:=32) (m:=32) (z:=(-103062)) (w:=73106) p9203x2_3 p9203x3_4
private theorem p9203x0_4 : Sum (page 9203) 0 128 (-10574) := join (a:=0) (n:=64) (m:=64) (z:=19382) (w:=(-29956)) p9203x0_2 p9203x2_4
private theorem p9203x4_5 : Sum (page 9203) 128 32 10918 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9203x5_6 : Sum (page 9203) 160 32 3507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9203x4_6 : Sum (page 9203) 128 64 14425 := join (a:=128) (n:=32) (m:=32) (z:=10918) (w:=3507) p9203x4_5 p9203x5_6
private theorem p9203x6_7 : Sum (page 9203) 192 32 (-47639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9203x7_8 : Sum (page 9203) 224 21 41775 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9203x6_8 : Sum (page 9203) 192 53 (-5864) := join (a:=192) (n:=32) (m:=21) (z:=(-47639)) (w:=41775) p9203x6_7 p9203x7_8
private theorem p9203x4_8 : Sum (page 9203) 128 117 8561 := join (a:=128) (n:=64) (m:=53) (z:=14425) (w:=(-5864)) p9203x4_6 p9203x6_8
private theorem p9203x0_8 : Sum (page 9203) 0 245 (-2013) := join (a:=0) (n:=128) (m:=117) (z:=(-10574)) (w:=8561) p9203x0_4 p9203x4_8
private theorem r9203 : Mixed 9203 9204 := rect_one (certify (K:=433) (blocks:=245) (s:=715) (t:=(-2013)) (by decide +kernel) s9203x0_3 p9203x0_8 (by decide +kernel))
private theorem g9203 : Mixed 9204 9209 := from_sparse (skip_interval (n:=5) (w:=0x80d8080a04) (by decide +kernel))
private theorem s9209x0_1 : Sum (candidate 9209) 1 192 (-737) := checked (by decide +kernel)
private theorem s9209x1_2 : Sum (candidate 9209) 193 192 1932 := checked (by decide +kernel)
private theorem s9209x2_3 : Sum (candidate 9209) 385 48 (-592) := checked (by decide +kernel)
private theorem s9209x1_3 : Sum (candidate 9209) 193 240 1340 := join (a:=193) (n:=192) (m:=48) (z:=1932) (w:=(-592)) s9209x1_2 s9209x2_3
private theorem s9209x0_3 : Sum (candidate 9209) 1 432 603 := join (a:=1) (n:=192) (m:=240) (z:=(-737)) (w:=1340) s9209x0_1 s9209x1_3
private theorem p9209x0_1 : Sum (page 9209) 0 32 100043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9209x1_2 : Sum (page 9209) 32 32 (-80576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9209x0_2 : Sum (page 9209) 0 64 19467 := join (a:=0) (n:=32) (m:=32) (z:=100043) (w:=(-80576)) p9209x0_1 p9209x1_2
private theorem p9209x2_3 : Sum (page 9209) 64 32 (-102990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9209x3_4 : Sum (page 9209) 96 32 73033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9209x2_4 : Sum (page 9209) 64 64 (-29957) := join (a:=64) (n:=32) (m:=32) (z:=(-102990)) (w:=73033) p9209x2_3 p9209x3_4
private theorem p9209x0_4 : Sum (page 9209) 0 128 (-10490) := join (a:=0) (n:=64) (m:=64) (z:=19467) (w:=(-29957)) p9209x0_2 p9209x2_4
private theorem p9209x4_5 : Sum (page 9209) 128 32 10841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9209x5_6 : Sum (page 9209) 160 32 3516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9209x4_6 : Sum (page 9209) 128 64 14357 := join (a:=128) (n:=32) (m:=32) (z:=10841) (w:=3516) p9209x4_5 p9209x5_6
private theorem p9209x6_7 : Sum (page 9209) 192 32 (-47532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9209x7_8 : Sum (page 9209) 224 21 41767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9209x6_8 : Sum (page 9209) 192 53 (-5765) := join (a:=192) (n:=32) (m:=21) (z:=(-47532)) (w:=41767) p9209x6_7 p9209x7_8
private theorem p9209x4_8 : Sum (page 9209) 128 117 8592 := join (a:=128) (n:=64) (m:=53) (z:=14357) (w:=(-5765)) p9209x4_6 p9209x6_8
private theorem p9209x0_8 : Sum (page 9209) 0 245 (-1898) := join (a:=0) (n:=128) (m:=117) (z:=(-10490)) (w:=8592) p9209x0_4 p9209x4_8
private theorem r9209 : Mixed 9209 9210 := rect_one (certify (K:=432) (blocks:=245) (s:=603) (t:=(-1898)) (by decide +kernel) s9209x0_3 p9209x0_8 (by decide +kernel))
private theorem g9209 : Mixed 9210 9221 := from_sparse (skip_interval (n:=11) (w:=0x100602068240a02018107a02) (by decide +kernel))
private theorem s9221x0_1 : Sum (candidate 9221) 1 192 (-575) := checked (by decide +kernel)
private theorem s9221x1_2 : Sum (candidate 9221) 193 192 1936 := checked (by decide +kernel)
private theorem s9221x2_3 : Sum (candidate 9221) 385 48 (-681) := checked (by decide +kernel)
private theorem s9221x1_3 : Sum (candidate 9221) 193 240 1255 := join (a:=193) (n:=192) (m:=48) (z:=1936) (w:=(-681)) s9221x1_2 s9221x2_3
private theorem s9221x0_3 : Sum (candidate 9221) 1 432 680 := join (a:=1) (n:=192) (m:=240) (z:=(-575)) (w:=1255) s9221x0_1 s9221x1_3
private theorem p9221x0_1 : Sum (page 9221) 0 32 99863 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9221x1_2 : Sum (page 9221) 32 32 (-80483) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9221x0_2 : Sum (page 9221) 0 64 19380 := join (a:=0) (n:=32) (m:=32) (z:=99863) (w:=(-80483)) p9221x0_1 p9221x1_2
private theorem p9221x2_3 : Sum (page 9221) 64 32 (-102863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9221x3_4 : Sum (page 9221) 96 32 72969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9221x2_4 : Sum (page 9221) 64 64 (-29894) := join (a:=64) (n:=32) (m:=32) (z:=(-102863)) (w:=72969) p9221x2_3 p9221x3_4
private theorem p9221x0_4 : Sum (page 9221) 0 128 (-10514) := join (a:=0) (n:=64) (m:=64) (z:=19380) (w:=(-29894)) p9221x0_2 p9221x2_4
private theorem p9221x4_5 : Sum (page 9221) 128 32 10895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9221x5_6 : Sum (page 9221) 160 32 3500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9221x4_6 : Sum (page 9221) 128 64 14395 := join (a:=128) (n:=32) (m:=32) (z:=10895) (w:=3500) p9221x4_5 p9221x5_6
private theorem p9221x6_7 : Sum (page 9221) 192 32 (-47523) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9221x7_8 : Sum (page 9221) 224 21 41667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9221x6_8 : Sum (page 9221) 192 53 (-5856) := join (a:=192) (n:=32) (m:=21) (z:=(-47523)) (w:=41667) p9221x6_7 p9221x7_8
private theorem p9221x4_8 : Sum (page 9221) 128 117 8539 := join (a:=128) (n:=64) (m:=53) (z:=14395) (w:=(-5856)) p9221x4_6 p9221x6_8
private theorem p9221x0_8 : Sum (page 9221) 0 245 (-1975) := join (a:=0) (n:=128) (m:=117) (z:=(-10514)) (w:=8539) p9221x0_4 p9221x4_8
private theorem r9221 : Mixed 9221 9222 := rect_one (certify (K:=432) (blocks:=245) (s:=680) (t:=(-1975)) (by decide +kernel) s9221x0_3 p9221x0_8 (by decide +kernel))
private theorem g9221 : Mixed 9222 9227 := from_sparse (skip_interval (n:=5) (w:=0x2048202e02) (by decide +kernel))
private theorem s9227x0_1 : Sum (candidate 9227) 1 192 (-722) := checked (by decide +kernel)
private theorem s9227x1_2 : Sum (candidate 9227) 193 192 2070 := checked (by decide +kernel)
private theorem s9227x2_3 : Sum (candidate 9227) 385 49 (-710) := checked (by decide +kernel)
private theorem s9227x1_3 : Sum (candidate 9227) 193 241 1360 := join (a:=193) (n:=192) (m:=49) (z:=2070) (w:=(-710)) s9227x1_2 s9227x2_3
private theorem s9227x0_3 : Sum (candidate 9227) 1 433 638 := join (a:=1) (n:=192) (m:=241) (z:=(-722)) (w:=1360) s9227x0_1 s9227x1_3
private theorem p9227x0_1 : Sum (page 9227) 0 32 99824 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9227x1_2 : Sum (page 9227) 32 32 (-80450) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9227x0_2 : Sum (page 9227) 0 64 19374 := join (a:=0) (n:=32) (m:=32) (z:=99824) (w:=(-80450)) p9227x0_1 p9227x1_2
private theorem p9227x2_3 : Sum (page 9227) 64 32 (-102847) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9227x3_4 : Sum (page 9227) 96 32 72894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9227x2_4 : Sum (page 9227) 64 64 (-29953) := join (a:=64) (n:=32) (m:=32) (z:=(-102847)) (w:=72894) p9227x2_3 p9227x3_4
private theorem p9227x0_4 : Sum (page 9227) 0 128 (-10579) := join (a:=0) (n:=64) (m:=64) (z:=19374) (w:=(-29953)) p9227x0_2 p9227x2_4
private theorem p9227x4_5 : Sum (page 9227) 128 32 10810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9227x5_6 : Sum (page 9227) 160 32 3523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9227x4_6 : Sum (page 9227) 128 64 14333 := join (a:=128) (n:=32) (m:=32) (z:=10810) (w:=3523) p9227x4_5 p9227x5_6
private theorem p9227x6_7 : Sum (page 9227) 192 32 (-47407) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9227x7_8 : Sum (page 9227) 224 20 29160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9227x6_8 : Sum (page 9227) 192 52 (-18247) := join (a:=192) (n:=32) (m:=20) (z:=(-47407)) (w:=29160) p9227x6_7 p9227x7_8
private theorem p9227x4_8 : Sum (page 9227) 128 116 (-3914) := join (a:=128) (n:=64) (m:=52) (z:=14333) (w:=(-18247)) p9227x4_6 p9227x6_8
private theorem p9227x0_8 : Sum (page 9227) 0 244 (-14493) := join (a:=0) (n:=128) (m:=116) (z:=(-10579)) (w:=(-3914)) p9227x0_4 p9227x4_8
private theorem r9227 : Mixed 9227 9228 := rect_one (certify (K:=433) (blocks:=244) (s:=638) (t:=(-14493)) (by decide +kernel) s9227x0_3 p9227x0_8 (by decide +kernel))
private theorem g9227 : Mixed 9228 9239 := from_sparse (skip_interval (n:=11) (w:=0x80604028080e10018081604) (by decide +kernel))
private theorem s9239x0_1 : Sum (candidate 9239) 1 192 (-540) := checked (by decide +kernel)
private theorem s9239x1_2 : Sum (candidate 9239) 193 192 2161 := checked (by decide +kernel)
private theorem s9239x2_3 : Sum (candidate 9239) 385 49 (-801) := checked (by decide +kernel)
private theorem s9239x1_3 : Sum (candidate 9239) 193 241 1360 := join (a:=193) (n:=192) (m:=49) (z:=2161) (w:=(-801)) s9239x1_2 s9239x2_3
private theorem s9239x0_3 : Sum (candidate 9239) 1 433 820 := join (a:=1) (n:=192) (m:=241) (z:=(-540)) (w:=1360) s9239x0_1 s9239x1_3
private theorem p9239x0_1 : Sum (page 9239) 0 32 99666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9239x1_2 : Sum (page 9239) 32 32 (-80306) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9239x0_2 : Sum (page 9239) 0 64 19360 := join (a:=0) (n:=32) (m:=32) (z:=99666) (w:=(-80306)) p9239x0_1 p9239x1_2
private theorem p9239x2_3 : Sum (page 9239) 64 32 (-102687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9239x3_4 : Sum (page 9239) 96 32 72754 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9239x2_4 : Sum (page 9239) 64 64 (-29933) := join (a:=64) (n:=32) (m:=32) (z:=(-102687)) (w:=72754) p9239x2_3 p9239x3_4
private theorem p9239x0_4 : Sum (page 9239) 0 128 (-10573) := join (a:=0) (n:=64) (m:=64) (z:=19360) (w:=(-29933)) p9239x0_2 p9239x2_4
private theorem p9239x4_5 : Sum (page 9239) 128 32 10739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9239x5_6 : Sum (page 9239) 160 32 3516 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9239x4_6 : Sum (page 9239) 128 64 14255 := join (a:=128) (n:=32) (m:=32) (z:=10739) (w:=3516) p9239x4_5 p9239x5_6
private theorem p9239x6_7 : Sum (page 9239) 192 32 (-47433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9239x7_8 : Sum (page 9239) 224 20 29076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9239x6_8 : Sum (page 9239) 192 52 (-18357) := join (a:=192) (n:=32) (m:=20) (z:=(-47433)) (w:=29076) p9239x6_7 p9239x7_8
private theorem p9239x4_8 : Sum (page 9239) 128 116 (-4102) := join (a:=128) (n:=64) (m:=52) (z:=14255) (w:=(-18357)) p9239x4_6 p9239x6_8
private theorem p9239x0_8 : Sum (page 9239) 0 244 (-14675) := join (a:=0) (n:=128) (m:=116) (z:=(-10573)) (w:=(-4102)) p9239x0_4 p9239x4_8
private theorem r9239 : Mixed 9239 9240 := rect_one (certify (K:=433) (blocks:=244) (s:=820) (t:=(-14675)) (by decide +kernel) s9239x0_3 p9239x0_8 (by decide +kernel))
private theorem g9239 : Mixed 9240 9241 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s9241x0_1 : Sum (candidate 9241) 1 192 (-700) := checked (by decide +kernel)
private theorem s9241x1_2 : Sum (candidate 9241) 193 192 2113 := checked (by decide +kernel)
private theorem s9241x2_3 : Sum (candidate 9241) 385 49 (-790) := checked (by decide +kernel)
private theorem s9241x1_3 : Sum (candidate 9241) 193 241 1323 := join (a:=193) (n:=192) (m:=49) (z:=2113) (w:=(-790)) s9241x1_2 s9241x2_3
private theorem s9241x0_3 : Sum (candidate 9241) 1 433 623 := join (a:=1) (n:=192) (m:=241) (z:=(-700)) (w:=1323) s9241x0_1 s9241x1_3
private theorem p9241x0_1 : Sum (page 9241) 0 32 99686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9241x1_2 : Sum (page 9241) 32 32 (-80322) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9241x0_2 : Sum (page 9241) 0 64 19364 := join (a:=0) (n:=32) (m:=32) (z:=99686) (w:=(-80322)) p9241x0_1 p9241x1_2
private theorem p9241x2_3 : Sum (page 9241) 64 32 (-102652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9241x3_4 : Sum (page 9241) 96 32 72821 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9241x2_4 : Sum (page 9241) 64 64 (-29831) := join (a:=64) (n:=32) (m:=32) (z:=(-102652)) (w:=72821) p9241x2_3 p9241x3_4
private theorem p9241x0_4 : Sum (page 9241) 0 128 (-10467) := join (a:=0) (n:=64) (m:=64) (z:=19364) (w:=(-29831)) p9241x0_2 p9241x2_4
private theorem p9241x4_5 : Sum (page 9241) 128 32 10831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9241x5_6 : Sum (page 9241) 160 32 3530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9241x4_6 : Sum (page 9241) 128 64 14361 := join (a:=128) (n:=32) (m:=32) (z:=10831) (w:=3530) p9241x4_5 p9241x5_6
private theorem p9241x6_7 : Sum (page 9241) 192 32 (-47436) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9241x7_8 : Sum (page 9241) 224 20 29064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9241x6_8 : Sum (page 9241) 192 52 (-18372) := join (a:=192) (n:=32) (m:=20) (z:=(-47436)) (w:=29064) p9241x6_7 p9241x7_8
private theorem p9241x4_8 : Sum (page 9241) 128 116 (-4011) := join (a:=128) (n:=64) (m:=52) (z:=14361) (w:=(-18372)) p9241x4_6 p9241x6_8
private theorem p9241x0_8 : Sum (page 9241) 0 244 (-14478) := join (a:=0) (n:=128) (m:=116) (z:=(-10467)) (w:=(-4011)) p9241x0_4 p9241x4_8
private theorem r9241 : Mixed 9241 9242 := rect_one (certify (K:=433) (blocks:=244) (s:=623) (t:=(-14478)) (by decide +kernel) s9241x0_3 p9241x0_8 (by decide +kernel))
private theorem g9241 : Mixed 9242 9257 := from_sparse (skip_interval (n:=15) (w:=0x200602098101602018800e02028101202) (by decide +kernel))
private theorem s9257x0_1 : Sum (candidate 9257) 1 192 (-392) := checked (by decide +kernel)
private theorem s9257x1_2 : Sum (candidate 9257) 193 192 1856 := checked (by decide +kernel)
private theorem s9257x2_3 : Sum (candidate 9257) 385 48 (-722) := checked (by decide +kernel)
private theorem s9257x1_3 : Sum (candidate 9257) 193 240 1134 := join (a:=193) (n:=192) (m:=48) (z:=1856) (w:=(-722)) s9257x1_2 s9257x2_3
private theorem s9257x0_3 : Sum (candidate 9257) 1 432 742 := join (a:=1) (n:=192) (m:=240) (z:=(-392)) (w:=1134) s9257x0_1 s9257x1_3
private theorem p9257x0_1 : Sum (page 9257) 0 32 99502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9257x1_2 : Sum (page 9257) 32 32 (-80199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9257x0_2 : Sum (page 9257) 0 64 19303 := join (a:=0) (n:=32) (m:=32) (z:=99502) (w:=(-80199)) p9257x0_1 p9257x1_2
private theorem p9257x2_3 : Sum (page 9257) 64 32 (-102481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9257x3_4 : Sum (page 9257) 96 32 72615 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9257x2_4 : Sum (page 9257) 64 64 (-29866) := join (a:=64) (n:=32) (m:=32) (z:=(-102481)) (w:=72615) p9257x2_3 p9257x3_4
private theorem p9257x0_4 : Sum (page 9257) 0 128 (-10563) := join (a:=0) (n:=64) (m:=64) (z:=19303) (w:=(-29866)) p9257x0_2 p9257x2_4
private theorem p9257x4_5 : Sum (page 9257) 128 32 10818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9257x5_6 : Sum (page 9257) 160 32 3486 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9257x4_6 : Sum (page 9257) 128 64 14304 := join (a:=128) (n:=32) (m:=32) (z:=10818) (w:=3486) p9257x4_5 p9257x5_6
private theorem p9257x6_7 : Sum (page 9257) 192 32 (-47346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9257x7_8 : Sum (page 9257) 224 20 29040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9257x6_8 : Sum (page 9257) 192 52 (-18306) := join (a:=192) (n:=32) (m:=20) (z:=(-47346)) (w:=29040) p9257x6_7 p9257x7_8
private theorem p9257x4_8 : Sum (page 9257) 128 116 (-4002) := join (a:=128) (n:=64) (m:=52) (z:=14304) (w:=(-18306)) p9257x4_6 p9257x6_8
private theorem p9257x0_8 : Sum (page 9257) 0 244 (-14565) := join (a:=0) (n:=128) (m:=116) (z:=(-10563)) (w:=(-4002)) p9257x0_4 p9257x4_8
private theorem r9257 : Mixed 9257 9258 := rect_one (certify (K:=432) (blocks:=244) (s:=742) (t:=(-14565)) (by decide +kernel) s9257x0_3 p9257x0_8 (by decide +kernel))
private theorem g9257 : Mixed 9258 9277 := from_sparse (skip_interval (n:=19) (w:=0x1032020182092020681006020284076020d8105e02) (by decide +kernel))
private theorem s9277x0_1 : Sum (candidate 9277) 1 192 (-814) := checked (by decide +kernel)
private theorem s9277x1_2 : Sum (candidate 9277) 193 192 2363 := checked (by decide +kernel)
private theorem s9277x2_3 : Sum (candidate 9277) 385 47 (-779) := checked (by decide +kernel)
private theorem s9277x1_3 : Sum (candidate 9277) 193 239 1584 := join (a:=193) (n:=192) (m:=47) (z:=2363) (w:=(-779)) s9277x1_2 s9277x2_3
private theorem s9277x0_3 : Sum (candidate 9277) 1 431 770 := join (a:=1) (n:=192) (m:=239) (z:=(-814)) (w:=1584) s9277x0_1 s9277x1_3
private theorem p9277x0_1 : Sum (page 9277) 0 32 99281 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9277x1_2 : Sum (page 9277) 32 32 (-80076) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9277x0_2 : Sum (page 9277) 0 64 19205 := join (a:=0) (n:=32) (m:=32) (z:=99281) (w:=(-80076)) p9277x0_1 p9277x1_2
private theorem p9277x2_3 : Sum (page 9277) 64 32 (-102269) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9277x3_4 : Sum (page 9277) 96 32 72533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9277x2_4 : Sum (page 9277) 64 64 (-29736) := join (a:=64) (n:=32) (m:=32) (z:=(-102269)) (w:=72533) p9277x2_3 p9277x3_4
private theorem p9277x0_4 : Sum (page 9277) 0 128 (-10531) := join (a:=0) (n:=64) (m:=64) (z:=19205) (w:=(-29736)) p9277x0_2 p9277x2_4
private theorem p9277x4_5 : Sum (page 9277) 128 32 10725 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9277x5_6 : Sum (page 9277) 160 32 3519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9277x4_6 : Sum (page 9277) 128 64 14244 := join (a:=128) (n:=32) (m:=32) (z:=10725) (w:=3519) p9277x4_5 p9277x5_6
private theorem p9277x6_7 : Sum (page 9277) 192 32 (-47243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9277x7_8 : Sum (page 9277) 224 20 28969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9277x6_8 : Sum (page 9277) 192 52 (-18274) := join (a:=192) (n:=32) (m:=20) (z:=(-47243)) (w:=28969) p9277x6_7 p9277x7_8
private theorem p9277x4_8 : Sum (page 9277) 128 116 (-4030) := join (a:=128) (n:=64) (m:=52) (z:=14244) (w:=(-18274)) p9277x4_6 p9277x6_8
private theorem p9277x0_8 : Sum (page 9277) 0 244 (-14561) := join (a:=0) (n:=128) (m:=116) (z:=(-10531)) (w:=(-4030)) p9277x0_4 p9277x4_8
private theorem r9277 : Mixed 9277 9278 := rect_one (certify (K:=431) (blocks:=244) (s:=770) (t:=(-14561)) (by decide +kernel) s9277x0_3 p9277x0_8 (by decide +kernel))
private theorem g9277 : Mixed 9278 9281 := from_sparse (skip_interval (n:=3) (w:=0x1001202) (by decide +kernel))
private theorem s9281x0_1 : Sum (candidate 9281) 1 192 (-782) := checked (by decide +kernel)
private theorem s9281x1_2 : Sum (candidate 9281) 193 192 2099 := checked (by decide +kernel)
private theorem s9281x2_3 : Sum (candidate 9281) 385 47 (-760) := checked (by decide +kernel)
private theorem s9281x1_3 : Sum (candidate 9281) 193 239 1339 := join (a:=193) (n:=192) (m:=47) (z:=2099) (w:=(-760)) s9281x1_2 s9281x2_3
private theorem s9281x0_3 : Sum (candidate 9281) 1 431 557 := join (a:=1) (n:=192) (m:=239) (z:=(-782)) (w:=1339) s9281x0_1 s9281x1_3
private theorem p9281x0_1 : Sum (page 9281) 0 32 99280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9281x1_2 : Sum (page 9281) 32 32 (-79996) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9281x0_2 : Sum (page 9281) 0 64 19284 := join (a:=0) (n:=32) (m:=32) (z:=99280) (w:=(-79996)) p9281x0_1 p9281x1_2
private theorem p9281x2_3 : Sum (page 9281) 64 32 (-102127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9281x3_4 : Sum (page 9281) 96 32 72487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9281x2_4 : Sum (page 9281) 64 64 (-29640) := join (a:=64) (n:=32) (m:=32) (z:=(-102127)) (w:=72487) p9281x2_3 p9281x3_4
private theorem p9281x0_4 : Sum (page 9281) 0 128 (-10356) := join (a:=0) (n:=64) (m:=64) (z:=19284) (w:=(-29640)) p9281x0_2 p9281x2_4
private theorem p9281x4_5 : Sum (page 9281) 128 32 10803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9281x5_6 : Sum (page 9281) 160 32 3465 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9281x4_6 : Sum (page 9281) 128 64 14268 := join (a:=128) (n:=32) (m:=32) (z:=10803) (w:=3465) p9281x4_5 p9281x5_6
private theorem p9281x6_7 : Sum (page 9281) 192 32 (-47199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9281x7_8 : Sum (page 9281) 224 20 28939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9281x6_8 : Sum (page 9281) 192 52 (-18260) := join (a:=192) (n:=32) (m:=20) (z:=(-47199)) (w:=28939) p9281x6_7 p9281x7_8
private theorem p9281x4_8 : Sum (page 9281) 128 116 (-3992) := join (a:=128) (n:=64) (m:=52) (z:=14268) (w:=(-18260)) p9281x4_6 p9281x6_8
private theorem p9281x0_8 : Sum (page 9281) 0 244 (-14348) := join (a:=0) (n:=128) (m:=116) (z:=(-10356)) (w:=(-3992)) p9281x0_4 p9281x4_8
private theorem r9281 : Mixed 9281 9282 := rect_one (certify (K:=431) (blocks:=244) (s:=557) (t:=(-14348)) (by decide +kernel) s9281x0_3 p9281x0_8 (by decide +kernel))
private theorem g9281 : Mixed 9282 9283 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s9283x0_1 : Sum (candidate 9283) 1 192 (-818) := checked (by decide +kernel)
private theorem s9283x1_2 : Sum (candidate 9283) 193 192 2193 := checked (by decide +kernel)
private theorem s9283x2_3 : Sum (candidate 9283) 385 47 (-837) := checked (by decide +kernel)
private theorem s9283x1_3 : Sum (candidate 9283) 193 239 1356 := join (a:=193) (n:=192) (m:=47) (z:=2193) (w:=(-837)) s9283x1_2 s9283x2_3
private theorem s9283x0_3 : Sum (candidate 9283) 1 431 538 := join (a:=1) (n:=192) (m:=239) (z:=(-818)) (w:=1356) s9283x0_1 s9283x1_3
private theorem p9283x0_1 : Sum (page 9283) 0 32 99235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9283x1_2 : Sum (page 9283) 32 32 (-79998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9283x0_2 : Sum (page 9283) 0 64 19237 := join (a:=0) (n:=32) (m:=32) (z:=99235) (w:=(-79998)) p9283x0_1 p9283x1_2
private theorem p9283x2_3 : Sum (page 9283) 64 32 (-102141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9283x3_4 : Sum (page 9283) 96 32 72472 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9283x2_4 : Sum (page 9283) 64 64 (-29669) := join (a:=64) (n:=32) (m:=32) (z:=(-102141)) (w:=72472) p9283x2_3 p9283x3_4
private theorem p9283x0_4 : Sum (page 9283) 0 128 (-10432) := join (a:=0) (n:=64) (m:=64) (z:=19237) (w:=(-29669)) p9283x0_2 p9283x2_4
private theorem p9283x4_5 : Sum (page 9283) 128 32 10781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9283x5_6 : Sum (page 9283) 160 32 3509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9283x4_6 : Sum (page 9283) 128 64 14290 := join (a:=128) (n:=32) (m:=32) (z:=10781) (w:=3509) p9283x4_5 p9283x5_6
private theorem p9283x6_7 : Sum (page 9283) 192 32 (-47129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9283x7_8 : Sum (page 9283) 224 20 28942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p9283x6_8 : Sum (page 9283) 192 52 (-18187) := join (a:=192) (n:=32) (m:=20) (z:=(-47129)) (w:=28942) p9283x6_7 p9283x7_8
private theorem p9283x4_8 : Sum (page 9283) 128 116 (-3897) := join (a:=128) (n:=64) (m:=52) (z:=14290) (w:=(-18187)) p9283x4_6 p9283x6_8
private theorem p9283x0_8 : Sum (page 9283) 0 244 (-14329) := join (a:=0) (n:=128) (m:=116) (z:=(-10432)) (w:=(-3897)) p9283x0_4 p9283x4_8
private theorem r9283 : Mixed 9283 9284 := rect_one (certify (K:=431) (blocks:=244) (s:=538) (t:=(-14329)) (by decide +kernel) s9283x0_3 p9283x0_8 (by decide +kernel))
private theorem g9283 : Mixed 9284 9293 := from_sparse (skip_interval (n:=9) (w:=0x4018080e08128080604) (by decide +kernel))
private theorem h0_1 : Mixed 8849 8850 := r8849
private theorem h1_2 : Mixed 8850 8861 := g8849
private theorem h2_3 : Mixed 8861 8862 := r8861
private theorem h1_3 : Mixed 8850 8862 := mixed_join (b:=8861) h1_2 h2_3
private theorem h0_3 : Mixed 8849 8862 := mixed_join (b:=8850) h0_1 h1_3
private theorem h3_4 : Mixed 8862 8863 := g8861
private theorem h4_5 : Mixed 8863 8864 := r8863
private theorem h5_6 : Mixed 8864 8867 := g8863
private theorem h4_6 : Mixed 8863 8867 := mixed_join (b:=8864) h4_5 h5_6
private theorem h3_6 : Mixed 8862 8867 := mixed_join (b:=8863) h3_4 h4_6
private theorem h0_6 : Mixed 8849 8867 := mixed_join (b:=8862) h0_3 h3_6
private theorem h6_7 : Mixed 8867 8868 := r8867
private theorem h7_8 : Mixed 8868 8887 := g8867
private theorem h8_9 : Mixed 8887 8888 := r8887
private theorem h7_9 : Mixed 8868 8888 := mixed_join (b:=8887) h7_8 h8_9
private theorem h6_9 : Mixed 8867 8888 := mixed_join (b:=8868) h6_7 h7_9
private theorem h9_10 : Mixed 8888 8893 := g8887
private theorem h10_11 : Mixed 8893 8894 := r8893
private theorem h11_12 : Mixed 8894 8923 := g8893
private theorem h10_12 : Mixed 8893 8923 := mixed_join (b:=8894) h10_11 h11_12
private theorem h9_12 : Mixed 8888 8923 := mixed_join (b:=8893) h9_10 h10_12
private theorem h6_12 : Mixed 8867 8923 := mixed_join (b:=8888) h6_9 h9_12
private theorem h0_12 : Mixed 8849 8923 := mixed_join (b:=8867) h0_6 h6_12
private theorem h12_13 : Mixed 8923 8924 := r8923
private theorem h13_14 : Mixed 8924 8929 := g8923
private theorem h14_15 : Mixed 8929 8930 := r8929
private theorem h13_15 : Mixed 8924 8930 := mixed_join (b:=8929) h13_14 h14_15
private theorem h12_15 : Mixed 8923 8930 := mixed_join (b:=8924) h12_13 h13_15
private theorem h15_16 : Mixed 8930 8933 := g8929
private theorem h16_17 : Mixed 8933 8934 := r8933
private theorem h17_18 : Mixed 8934 8941 := g8933
private theorem h16_18 : Mixed 8933 8941 := mixed_join (b:=8934) h16_17 h17_18
private theorem h15_18 : Mixed 8930 8941 := mixed_join (b:=8933) h15_16 h16_18
private theorem h12_18 : Mixed 8923 8941 := mixed_join (b:=8930) h12_15 h15_18
private theorem h18_19 : Mixed 8941 8942 := r8941
private theorem h19_20 : Mixed 8942 8951 := g8941
private theorem h20_21 : Mixed 8951 8952 := r8951
private theorem h19_21 : Mixed 8942 8952 := mixed_join (b:=8951) h19_20 h20_21
private theorem h18_21 : Mixed 8941 8952 := mixed_join (b:=8942) h18_19 h19_21
private theorem h21_22 : Mixed 8952 8963 := g8951
private theorem h22_23 : Mixed 8963 8964 := r8963
private theorem h23_24 : Mixed 8964 8969 := g8963
private theorem h22_24 : Mixed 8963 8969 := mixed_join (b:=8964) h22_23 h23_24
private theorem h21_24 : Mixed 8952 8969 := mixed_join (b:=8963) h21_22 h22_24
private theorem h18_24 : Mixed 8941 8969 := mixed_join (b:=8952) h18_21 h21_24
private theorem h12_24 : Mixed 8923 8969 := mixed_join (b:=8941) h12_18 h18_24
private theorem h0_24 : Mixed 8849 8969 := mixed_join (b:=8923) h0_12 h12_24
private theorem h24_25 : Mixed 8969 8970 := r8969
private theorem h25_26 : Mixed 8970 8971 := g8969
private theorem h26_27 : Mixed 8971 8972 := r8971
private theorem h25_27 : Mixed 8970 8972 := mixed_join (b:=8971) h25_26 h26_27
private theorem h24_27 : Mixed 8969 8972 := mixed_join (b:=8970) h24_25 h25_27
private theorem h27_28 : Mixed 8972 8999 := g8971
private theorem h28_29 : Mixed 8999 9000 := r8999
private theorem h29_30 : Mixed 9000 9001 := g8999
private theorem h28_30 : Mixed 8999 9001 := mixed_join (b:=9000) h28_29 h29_30
private theorem h27_30 : Mixed 8972 9001 := mixed_join (b:=8999) h27_28 h28_30
private theorem h24_30 : Mixed 8969 9001 := mixed_join (b:=8972) h24_27 h27_30
private theorem h30_31 : Mixed 9001 9002 := r9001
private theorem h31_32 : Mixed 9002 9007 := g9001
private theorem h32_33 : Mixed 9007 9008 := r9007
private theorem h31_33 : Mixed 9002 9008 := mixed_join (b:=9007) h31_32 h32_33
private theorem h30_33 : Mixed 9001 9008 := mixed_join (b:=9002) h30_31 h31_33
private theorem h33_34 : Mixed 9008 9011 := g9007
private theorem h34_35 : Mixed 9011 9012 := r9011
private theorem h35_36 : Mixed 9012 9013 := g9011
private theorem h34_36 : Mixed 9011 9013 := mixed_join (b:=9012) h34_35 h35_36
private theorem h33_36 : Mixed 9008 9013 := mixed_join (b:=9011) h33_34 h34_36
private theorem h30_36 : Mixed 9001 9013 := mixed_join (b:=9008) h30_33 h33_36
private theorem h24_36 : Mixed 8969 9013 := mixed_join (b:=9001) h24_30 h30_36
private theorem h36_37 : Mixed 9013 9014 := r9013
private theorem h37_38 : Mixed 9014 9029 := g9013
private theorem h38_39 : Mixed 9029 9030 := r9029
private theorem h37_39 : Mixed 9014 9030 := mixed_join (b:=9029) h37_38 h38_39
private theorem h36_39 : Mixed 9013 9030 := mixed_join (b:=9014) h36_37 h37_39
private theorem h39_40 : Mixed 9030 9041 := g9029
private theorem h40_41 : Mixed 9041 9042 := r9041
private theorem h41_42 : Mixed 9042 9043 := g9041
private theorem h40_42 : Mixed 9041 9043 := mixed_join (b:=9042) h40_41 h41_42
private theorem h39_42 : Mixed 9030 9043 := mixed_join (b:=9041) h39_40 h40_42
private theorem h36_42 : Mixed 9013 9043 := mixed_join (b:=9030) h36_39 h39_42
private theorem h42_43 : Mixed 9043 9044 := r9043
private theorem h43_44 : Mixed 9044 9049 := g9043
private theorem h44_45 : Mixed 9049 9050 := r9049
private theorem h43_45 : Mixed 9044 9050 := mixed_join (b:=9049) h43_44 h44_45
private theorem h42_45 : Mixed 9043 9050 := mixed_join (b:=9044) h42_43 h43_45
private theorem h45_46 : Mixed 9050 9059 := g9049
private theorem h46_47 : Mixed 9059 9060 := r9059
private theorem h47_48 : Mixed 9060 9067 := g9059
private theorem h46_48 : Mixed 9059 9067 := mixed_join (b:=9060) h46_47 h47_48
private theorem h45_48 : Mixed 9050 9067 := mixed_join (b:=9059) h45_46 h46_48
private theorem h42_48 : Mixed 9043 9067 := mixed_join (b:=9050) h42_45 h45_48
private theorem h36_48 : Mixed 9013 9067 := mixed_join (b:=9043) h36_42 h42_48
private theorem h24_48 : Mixed 8969 9067 := mixed_join (b:=9013) h24_36 h36_48
private theorem h0_48 : Mixed 8849 9067 := mixed_join (b:=8969) h0_24 h24_48
private theorem h48_49 : Mixed 9067 9068 := r9067
private theorem h49_50 : Mixed 9068 9091 := g9067
private theorem h50_51 : Mixed 9091 9092 := r9091
private theorem h49_51 : Mixed 9068 9092 := mixed_join (b:=9091) h49_50 h50_51
private theorem h48_51 : Mixed 9067 9092 := mixed_join (b:=9068) h48_49 h49_51
private theorem h51_52 : Mixed 9092 9103 := g9091
private theorem h52_53 : Mixed 9103 9104 := r9103
private theorem h53_54 : Mixed 9104 9109 := g9103
private theorem h52_54 : Mixed 9103 9109 := mixed_join (b:=9104) h52_53 h53_54
private theorem h51_54 : Mixed 9092 9109 := mixed_join (b:=9103) h51_52 h52_54
private theorem h48_54 : Mixed 9067 9109 := mixed_join (b:=9092) h48_51 h51_54
private theorem h54_55 : Mixed 9109 9110 := r9109
private theorem h55_56 : Mixed 9110 9127 := g9109
private theorem h56_57 : Mixed 9127 9128 := r9127
private theorem h55_57 : Mixed 9110 9128 := mixed_join (b:=9127) h55_56 h56_57
private theorem h54_57 : Mixed 9109 9128 := mixed_join (b:=9110) h54_55 h55_57
private theorem h57_58 : Mixed 9128 9133 := g9127
private theorem h58_59 : Mixed 9133 9134 := r9133
private theorem h59_60 : Mixed 9134 9137 := g9133
private theorem h58_60 : Mixed 9133 9137 := mixed_join (b:=9134) h58_59 h59_60
private theorem h57_60 : Mixed 9128 9137 := mixed_join (b:=9133) h57_58 h58_60
private theorem h54_60 : Mixed 9109 9137 := mixed_join (b:=9128) h54_57 h57_60
private theorem h48_60 : Mixed 9067 9137 := mixed_join (b:=9109) h48_54 h54_60
private theorem h60_61 : Mixed 9137 9138 := r9137
private theorem h61_62 : Mixed 9138 9151 := g9137
private theorem h62_63 : Mixed 9151 9152 := r9151
private theorem h61_63 : Mixed 9138 9152 := mixed_join (b:=9151) h61_62 h62_63
private theorem h60_63 : Mixed 9137 9152 := mixed_join (b:=9138) h60_61 h61_63
private theorem h63_64 : Mixed 9152 9157 := g9151
private theorem h64_65 : Mixed 9157 9158 := r9157
private theorem h65_66 : Mixed 9158 9161 := g9157
private theorem h64_66 : Mixed 9157 9161 := mixed_join (b:=9158) h64_65 h65_66
private theorem h63_66 : Mixed 9152 9161 := mixed_join (b:=9157) h63_64 h64_66
private theorem h60_66 : Mixed 9137 9161 := mixed_join (b:=9152) h60_63 h63_66
private theorem h66_67 : Mixed 9161 9162 := r9161
private theorem h67_68 : Mixed 9162 9173 := g9161
private theorem h68_69 : Mixed 9173 9174 := r9173
private theorem h67_69 : Mixed 9162 9174 := mixed_join (b:=9173) h67_68 h68_69
private theorem h66_69 : Mixed 9161 9174 := mixed_join (b:=9162) h66_67 h67_69
private theorem h69_70 : Mixed 9174 9181 := g9173
private theorem h70_71 : Mixed 9181 9182 := r9181
private theorem h71_72 : Mixed 9182 9187 := g9181
private theorem h70_72 : Mixed 9181 9187 := mixed_join (b:=9182) h70_71 h71_72
private theorem h69_72 : Mixed 9174 9187 := mixed_join (b:=9181) h69_70 h70_72
private theorem h66_72 : Mixed 9161 9187 := mixed_join (b:=9174) h66_69 h69_72
private theorem h60_72 : Mixed 9137 9187 := mixed_join (b:=9161) h60_66 h66_72
private theorem h48_72 : Mixed 9067 9187 := mixed_join (b:=9137) h48_60 h60_72
private theorem h72_73 : Mixed 9187 9188 := r9187
private theorem h73_74 : Mixed 9188 9199 := g9187
private theorem h74_75 : Mixed 9199 9200 := r9199
private theorem h73_75 : Mixed 9188 9200 := mixed_join (b:=9199) h73_74 h74_75
private theorem h72_75 : Mixed 9187 9200 := mixed_join (b:=9188) h72_73 h73_75
private theorem h75_76 : Mixed 9200 9203 := g9199
private theorem h76_77 : Mixed 9203 9204 := r9203
private theorem h77_78 : Mixed 9204 9209 := g9203
private theorem h76_78 : Mixed 9203 9209 := mixed_join (b:=9204) h76_77 h77_78
private theorem h75_78 : Mixed 9200 9209 := mixed_join (b:=9203) h75_76 h76_78
private theorem h72_78 : Mixed 9187 9209 := mixed_join (b:=9200) h72_75 h75_78
private theorem h78_79 : Mixed 9209 9210 := r9209
private theorem h79_80 : Mixed 9210 9221 := g9209
private theorem h80_81 : Mixed 9221 9222 := r9221
private theorem h79_81 : Mixed 9210 9222 := mixed_join (b:=9221) h79_80 h80_81
private theorem h78_81 : Mixed 9209 9222 := mixed_join (b:=9210) h78_79 h79_81
private theorem h81_82 : Mixed 9222 9227 := g9221
private theorem h82_83 : Mixed 9227 9228 := r9227
private theorem h83_84 : Mixed 9228 9239 := g9227
private theorem h82_84 : Mixed 9227 9239 := mixed_join (b:=9228) h82_83 h83_84
private theorem h81_84 : Mixed 9222 9239 := mixed_join (b:=9227) h81_82 h82_84
private theorem h78_84 : Mixed 9209 9239 := mixed_join (b:=9222) h78_81 h81_84
private theorem h72_84 : Mixed 9187 9239 := mixed_join (b:=9209) h72_78 h78_84
private theorem h84_85 : Mixed 9239 9240 := r9239
private theorem h85_86 : Mixed 9240 9241 := g9239
private theorem h86_87 : Mixed 9241 9242 := r9241
private theorem h85_87 : Mixed 9240 9242 := mixed_join (b:=9241) h85_86 h86_87
private theorem h84_87 : Mixed 9239 9242 := mixed_join (b:=9240) h84_85 h85_87
private theorem h87_88 : Mixed 9242 9257 := g9241
private theorem h88_89 : Mixed 9257 9258 := r9257
private theorem h89_90 : Mixed 9258 9277 := g9257
private theorem h88_90 : Mixed 9257 9277 := mixed_join (b:=9258) h88_89 h89_90
private theorem h87_90 : Mixed 9242 9277 := mixed_join (b:=9257) h87_88 h88_90
private theorem h84_90 : Mixed 9239 9277 := mixed_join (b:=9242) h84_87 h87_90
private theorem h90_91 : Mixed 9277 9278 := r9277
private theorem h91_92 : Mixed 9278 9281 := g9277
private theorem h92_93 : Mixed 9281 9282 := r9281
private theorem h91_93 : Mixed 9278 9282 := mixed_join (b:=9281) h91_92 h92_93
private theorem h90_93 : Mixed 9277 9282 := mixed_join (b:=9278) h90_91 h91_93
private theorem h93_94 : Mixed 9282 9283 := g9281
private theorem h94_95 : Mixed 9283 9284 := r9283
private theorem h95_96 : Mixed 9284 9293 := g9283
private theorem h94_96 : Mixed 9283 9293 := mixed_join (b:=9284) h94_95 h95_96
private theorem h93_96 : Mixed 9282 9293 := mixed_join (b:=9283) h93_94 h94_96
private theorem h90_96 : Mixed 9277 9293 := mixed_join (b:=9282) h90_93 h93_96
private theorem h84_96 : Mixed 9239 9293 := mixed_join (b:=9277) h84_90 h90_96
private theorem h72_96 : Mixed 9187 9293 := mixed_join (b:=9239) h72_84 h84_96
private theorem h48_96 : Mixed 9067 9293 := mixed_join (b:=9187) h48_72 h72_96
private theorem h0_96 : Mixed 8849 9293 := mixed_join (b:=9067) h0_48 h48_96
public theorem rows : Mixed 8849 9293 := h0_96
end ButheNumeric.Rect.RectGroup024
