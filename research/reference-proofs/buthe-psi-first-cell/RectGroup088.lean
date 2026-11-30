module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup088
private theorem s39367x0_1 : Sum (candidate 39367) 1 192 (-1515) := checked (by decide +kernel)
private theorem s39367x1_2 : Sum (candidate 39367) 193 16 419 := checked (by decide +kernel)
private theorem s39367x0_2 : Sum (candidate 39367) 1 208 (-1096) := join (a:=1) (n:=192) (m:=16) (z:=(-1515)) (w:=419) s39367x0_1 s39367x1_2
private theorem p39367x0_1 : Sum (page 39367) 0 32 23393 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39367x1_2 : Sum (page 39367) 32 32 (-18825) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39367x0_2 : Sum (page 39367) 0 64 4568 := join (a:=0) (n:=32) (m:=32) (z:=23393) (w:=(-18825)) p39367x0_1 p39367x1_2
private theorem p39367x2_3 : Sum (page 39367) 64 32 (-23966) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39367x3_4 : Sum (page 39367) 96 23 33599 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39367x2_4 : Sum (page 39367) 64 55 9633 := join (a:=64) (n:=32) (m:=23) (z:=(-23966)) (w:=33599) p39367x2_3 p39367x3_4
private theorem p39367x0_4 : Sum (page 39367) 0 119 14201 := join (a:=0) (n:=64) (m:=55) (z:=4568) (w:=9633) p39367x0_2 p39367x2_4
private theorem r39367 : Mixed 39367 39368 := rect_one (certify (K:=208) (blocks:=119) (s:=(-1096)) (t:=14201) (by decide +kernel) s39367x0_2 p39367x0_4 (by decide +kernel))
private theorem g39367 : Mixed 39368 39371 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s39371x0_1 : Sum (candidate 39371) 1 192 (-1550) := checked (by decide +kernel)
private theorem s39371x1_2 : Sum (candidate 39371) 193 16 430 := checked (by decide +kernel)
private theorem s39371x0_2 : Sum (candidate 39371) 1 208 (-1120) := join (a:=1) (n:=192) (m:=16) (z:=(-1550)) (w:=430) s39371x0_1 s39371x1_2
private theorem p39371x0_1 : Sum (page 39371) 0 32 23404 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39371x1_2 : Sum (page 39371) 32 32 (-18840) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39371x0_2 : Sum (page 39371) 0 64 4564 := join (a:=0) (n:=32) (m:=32) (z:=23404) (w:=(-18840)) p39371x0_1 p39371x1_2
private theorem p39371x2_3 : Sum (page 39371) 64 32 (-23943) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39371x3_4 : Sum (page 39371) 96 23 33604 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39371x2_4 : Sum (page 39371) 64 55 9661 := join (a:=64) (n:=32) (m:=23) (z:=(-23943)) (w:=33604) p39371x2_3 p39371x3_4
private theorem p39371x0_4 : Sum (page 39371) 0 119 14225 := join (a:=0) (n:=64) (m:=55) (z:=4564) (w:=9661) p39371x0_2 p39371x2_4
private theorem r39371 : Mixed 39371 39372 := rect_one (certify (K:=208) (blocks:=119) (s:=(-1120)) (t:=14225) (by decide +kernel) s39371x0_2 p39371x0_4 (by decide +kernel))
private theorem g39371 : Mixed 39372 39373 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s39373x0_1 : Sum (candidate 39373) 1 192 (-1546) := checked (by decide +kernel)
private theorem s39373x1_2 : Sum (candidate 39373) 193 16 437 := checked (by decide +kernel)
private theorem s39373x0_2 : Sum (candidate 39373) 1 208 (-1109) := join (a:=1) (n:=192) (m:=16) (z:=(-1546)) (w:=437) s39373x0_1 s39373x1_2
private theorem p39373x0_1 : Sum (page 39373) 0 32 23386 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39373x1_2 : Sum (page 39373) 32 32 (-18835) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39373x0_2 : Sum (page 39373) 0 64 4551 := join (a:=0) (n:=32) (m:=32) (z:=23386) (w:=(-18835)) p39373x0_1 p39373x1_2
private theorem p39373x2_3 : Sum (page 39373) 64 32 (-23931) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39373x3_4 : Sum (page 39373) 96 23 33594 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39373x2_4 : Sum (page 39373) 64 55 9663 := join (a:=64) (n:=32) (m:=23) (z:=(-23931)) (w:=33594) p39373x2_3 p39373x3_4
private theorem p39373x0_4 : Sum (page 39373) 0 119 14214 := join (a:=0) (n:=64) (m:=55) (z:=4551) (w:=9663) p39373x0_2 p39373x2_4
private theorem r39373 : Mixed 39373 39374 := rect_one (certify (K:=208) (blocks:=119) (s:=(-1109)) (t:=14214) (by decide +kernel) s39373x0_2 p39373x0_4 (by decide +kernel))
private theorem g39373 : Mixed 39374 39383 := from_sparse (skip_interval (n:=9) (w:=0x2018106a02548401202) (by decide +kernel))
private theorem s39383x0_1 : Sum (candidate 39383) 1 192 (-1516) := checked (by decide +kernel)
private theorem s39383x1_2 : Sum (candidate 39383) 193 16 433 := checked (by decide +kernel)
private theorem s39383x0_2 : Sum (candidate 39383) 1 208 (-1083) := join (a:=1) (n:=192) (m:=16) (z:=(-1516)) (w:=433) s39383x0_1 s39383x1_2
private theorem p39383x0_1 : Sum (page 39383) 0 32 23340 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39383x1_2 : Sum (page 39383) 32 32 (-18794) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39383x0_2 : Sum (page 39383) 0 64 4546 := join (a:=0) (n:=32) (m:=32) (z:=23340) (w:=(-18794)) p39383x0_1 p39383x1_2
private theorem p39383x2_3 : Sum (page 39383) 64 32 (-23932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39383x3_4 : Sum (page 39383) 96 23 33574 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39383x2_4 : Sum (page 39383) 64 55 9642 := join (a:=64) (n:=32) (m:=23) (z:=(-23932)) (w:=33574) p39383x2_3 p39383x3_4
private theorem p39383x0_4 : Sum (page 39383) 0 119 14188 := join (a:=0) (n:=64) (m:=55) (z:=4546) (w:=9642) p39383x0_2 p39383x2_4
private theorem r39383 : Mixed 39383 39384 := rect_one (certify (K:=208) (blocks:=119) (s:=(-1083)) (t:=14188) (by decide +kernel) s39383x0_2 p39383x0_4 (by decide +kernel))
private theorem g39383 : Mixed 39384 39397 := from_sparse (skip_interval (n:=13) (w:=0x4028083620058080e04018080a08) (by decide +kernel))
private theorem s39397x0_1 : Sum (candidate 39397) 1 192 (-1425) := checked (by decide +kernel)
private theorem s39397x1_2 : Sum (candidate 39397) 193 16 441 := checked (by decide +kernel)
private theorem s39397x0_2 : Sum (candidate 39397) 1 208 (-984) := join (a:=1) (n:=192) (m:=16) (z:=(-1425)) (w:=441) s39397x0_1 s39397x1_2
private theorem p39397x0_1 : Sum (page 39397) 0 32 23431 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39397x1_2 : Sum (page 39397) 32 32 (-18847) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39397x0_2 : Sum (page 39397) 0 64 4584 := join (a:=0) (n:=32) (m:=32) (z:=23431) (w:=(-18847)) p39397x0_1 p39397x1_2
private theorem p39397x2_3 : Sum (page 39397) 64 32 (-24026) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39397x3_4 : Sum (page 39397) 96 23 33531 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39397x2_4 : Sum (page 39397) 64 55 9505 := join (a:=64) (n:=32) (m:=23) (z:=(-24026)) (w:=33531) p39397x2_3 p39397x3_4
private theorem p39397x0_4 : Sum (page 39397) 0 119 14089 := join (a:=0) (n:=64) (m:=55) (z:=4584) (w:=9505) p39397x0_2 p39397x2_4
private theorem r39397 : Mixed 39397 39398 := rect_one (certify (K:=208) (blocks:=119) (s:=(-984)) (t:=14089) (by decide +kernel) s39397x0_2 p39397x0_4 (by decide +kernel))
private theorem g39397 : Mixed 39398 39409 := from_sparse (skip_interval (n:=11) (w:=0x413a02018100e02148200602) (by decide +kernel))
private theorem s39409x0_1 : Sum (candidate 39409) 1 192 (-1431) := checked (by decide +kernel)
private theorem s39409x1_2 : Sum (candidate 39409) 193 16 461 := checked (by decide +kernel)
private theorem s39409x0_2 : Sum (candidate 39409) 1 208 (-970) := join (a:=1) (n:=192) (m:=16) (z:=(-1431)) (w:=461) s39409x0_1 s39409x1_2
private theorem p39409x0_1 : Sum (page 39409) 0 32 23337 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39409x1_2 : Sum (page 39409) 32 32 (-18808) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39409x0_2 : Sum (page 39409) 0 64 4529 := join (a:=0) (n:=32) (m:=32) (z:=23337) (w:=(-18808)) p39409x0_1 p39409x1_2
private theorem p39409x2_3 : Sum (page 39409) 64 32 (-24035) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39409x3_4 : Sum (page 39409) 96 23 33581 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39409x2_4 : Sum (page 39409) 64 55 9546 := join (a:=64) (n:=32) (m:=23) (z:=(-24035)) (w:=33581) p39409x2_3 p39409x3_4
private theorem p39409x0_4 : Sum (page 39409) 0 119 14075 := join (a:=0) (n:=64) (m:=55) (z:=4529) (w:=9546) p39409x0_2 p39409x2_4
private theorem r39409 : Mixed 39409 39410 := rect_one (certify (K:=208) (blocks:=119) (s:=(-970)) (t:=14075) (by decide +kernel) s39409x0_2 p39409x0_4 (by decide +kernel))
private theorem g39409 : Mixed 39410 39419 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02058101202) (by decide +kernel))
private theorem s39419x0_1 : Sum (candidate 39419) 1 192 (-1384) := checked (by decide +kernel)
private theorem s39419x1_2 : Sum (candidate 39419) 193 16 458 := checked (by decide +kernel)
private theorem s39419x0_2 : Sum (candidate 39419) 1 208 (-926) := join (a:=1) (n:=192) (m:=16) (z:=(-1384)) (w:=458) s39419x0_1 s39419x1_2
private theorem p39419x0_1 : Sum (page 39419) 0 32 23373 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39419x1_2 : Sum (page 39419) 32 32 (-18806) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39419x0_2 : Sum (page 39419) 0 64 4567 := join (a:=0) (n:=32) (m:=32) (z:=23373) (w:=(-18806)) p39419x0_1 p39419x1_2
private theorem p39419x2_3 : Sum (page 39419) 64 32 (-24114) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39419x3_4 : Sum (page 39419) 96 23 33578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39419x2_4 : Sum (page 39419) 64 55 9464 := join (a:=64) (n:=32) (m:=23) (z:=(-24114)) (w:=33578) p39419x2_3 p39419x3_4
private theorem p39419x0_4 : Sum (page 39419) 0 119 14031 := join (a:=0) (n:=64) (m:=55) (z:=4567) (w:=9464) p39419x0_2 p39419x2_4
private theorem r39419 : Mixed 39419 39420 := rect_one (certify (K:=208) (blocks:=119) (s:=(-926)) (t:=14031) (by decide +kernel) s39419x0_2 p39419x0_4 (by decide +kernel))
private theorem g39419 : Mixed 39420 39439 := from_sparse (skip_interval (n:=19) (w:=0x8e204018085e080380812042c808324d018089e04) (by decide +kernel))
private theorem s39439x0_1 : Sum (candidate 39439) 1 192 (-1365) := checked (by decide +kernel)
private theorem s39439x1_2 : Sum (candidate 39439) 193 16 444 := checked (by decide +kernel)
private theorem s39439x0_2 : Sum (candidate 39439) 1 208 (-921) := join (a:=1) (n:=192) (m:=16) (z:=(-1365)) (w:=444) s39439x0_1 s39439x1_2
private theorem p39439x0_1 : Sum (page 39439) 0 32 23339 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39439x1_2 : Sum (page 39439) 32 32 (-18820) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39439x0_2 : Sum (page 39439) 0 64 4519 := join (a:=0) (n:=32) (m:=32) (z:=23339) (w:=(-18820)) p39439x0_1 p39439x1_2
private theorem p39439x2_3 : Sum (page 39439) 64 32 (-24103) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39439x3_4 : Sum (page 39439) 96 23 33610 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39439x2_4 : Sum (page 39439) 64 55 9507 := join (a:=64) (n:=32) (m:=23) (z:=(-24103)) (w:=33610) p39439x2_3 p39439x3_4
private theorem p39439x0_4 : Sum (page 39439) 0 119 14026 := join (a:=0) (n:=64) (m:=55) (z:=4519) (w:=9507) p39439x0_2 p39439x2_4
private theorem r39439 : Mixed 39439 39440 := rect_one (certify (K:=208) (blocks:=119) (s:=(-921)) (t:=14026) (by decide +kernel) s39439x0_2 p39439x0_4 (by decide +kernel))
private theorem g39439 : Mixed 39440 39443 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s39443x0_1 : Sum (candidate 39443) 1 192 (-1372) := checked (by decide +kernel)
private theorem s39443x1_2 : Sum (candidate 39443) 193 16 439 := checked (by decide +kernel)
private theorem s39443x0_2 : Sum (candidate 39443) 1 208 (-933) := join (a:=1) (n:=192) (m:=16) (z:=(-1372)) (w:=439) s39443x0_1 s39443x1_2
private theorem p39443x0_1 : Sum (page 39443) 0 32 23305 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39443x1_2 : Sum (page 39443) 32 32 (-18806) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39443x0_2 : Sum (page 39443) 0 64 4499 := join (a:=0) (n:=32) (m:=32) (z:=23305) (w:=(-18806)) p39443x0_1 p39443x1_2
private theorem p39443x2_3 : Sum (page 39443) 64 32 (-24061) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39443x3_4 : Sum (page 39443) 96 23 33600 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39443x2_4 : Sum (page 39443) 64 55 9539 := join (a:=64) (n:=32) (m:=23) (z:=(-24061)) (w:=33600) p39443x2_3 p39443x3_4
private theorem p39443x0_4 : Sum (page 39443) 0 119 14038 := join (a:=0) (n:=64) (m:=55) (z:=4499) (w:=9539) p39443x0_2 p39443x2_4
private theorem r39443 : Mixed 39443 39444 := rect_one (certify (K:=208) (blocks:=119) (s:=(-933)) (t:=14038) (by decide +kernel) s39443x0_2 p39443x0_4 (by decide +kernel))
private theorem g39443 : Mixed 39444 39451 := from_sparse (skip_interval (n:=7) (w:=0x8ce08288080a04) (by decide +kernel))
private theorem s39451x0_1 : Sum (candidate 39451) 1 192 (-1370) := checked (by decide +kernel)
private theorem s39451x1_2 : Sum (candidate 39451) 193 17 514 := checked (by decide +kernel)
private theorem s39451x0_2 : Sum (candidate 39451) 1 209 (-856) := join (a:=1) (n:=192) (m:=17) (z:=(-1370)) (w:=514) s39451x0_1 s39451x1_2
private theorem p39451x0_1 : Sum (page 39451) 0 32 23253 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39451x1_2 : Sum (page 39451) 32 32 (-18777) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39451x0_2 : Sum (page 39451) 0 64 4476 := join (a:=0) (n:=32) (m:=32) (z:=23253) (w:=(-18777)) p39451x0_1 p39451x1_2
private theorem p39451x2_3 : Sum (page 39451) 64 32 (-24045) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39451x3_4 : Sum (page 39451) 96 22 43834 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39451x2_4 : Sum (page 39451) 64 54 19789 := join (a:=64) (n:=32) (m:=22) (z:=(-24045)) (w:=43834) p39451x2_3 p39451x3_4
private theorem p39451x0_4 : Sum (page 39451) 0 118 24265 := join (a:=0) (n:=64) (m:=54) (z:=4476) (w:=19789) p39451x0_2 p39451x2_4
private theorem r39451 : Mixed 39451 39452 := rect_one (certify (K:=209) (blocks:=118) (s:=(-856)) (t:=24265) (by decide +kernel) s39451x0_2 p39451x0_4 (by decide +kernel))
private theorem g39451 : Mixed 39452 39461 := from_sparse (skip_interval (n:=9) (w:=0x4018081620028080604) (by decide +kernel))
private theorem s39461x0_1 : Sum (candidate 39461) 1 192 (-1459) := checked (by decide +kernel)
private theorem s39461x1_2 : Sum (candidate 39461) 193 17 500 := checked (by decide +kernel)
private theorem s39461x0_2 : Sum (candidate 39461) 1 209 (-959) := join (a:=1) (n:=192) (m:=17) (z:=(-1459)) (w:=500) s39461x0_1 s39461x1_2
private theorem p39461x0_1 : Sum (page 39461) 0 32 23365 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39461x1_2 : Sum (page 39461) 32 32 (-18808) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39461x0_2 : Sum (page 39461) 0 64 4557 := join (a:=0) (n:=32) (m:=32) (z:=23365) (w:=(-18808)) p39461x0_1 p39461x1_2
private theorem p39461x2_3 : Sum (page 39461) 64 32 (-24006) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39461x3_4 : Sum (page 39461) 96 22 43817 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39461x2_4 : Sum (page 39461) 64 54 19811 := join (a:=64) (n:=32) (m:=22) (z:=(-24006)) (w:=43817) p39461x2_3 p39461x3_4
private theorem p39461x0_4 : Sum (page 39461) 0 118 24368 := join (a:=0) (n:=64) (m:=54) (z:=4557) (w:=19811) p39461x0_2 p39461x2_4
private theorem r39461 : Mixed 39461 39462 := rect_one (certify (K:=209) (blocks:=118) (s:=(-959)) (t:=24368) (by decide +kernel) s39461x0_2 p39461x0_4 (by decide +kernel))
private theorem g39461 : Mixed 39462 39499 := from_sparse (skip_interval (n:=37) (w:=0x23f8200602248102202019000e020281012020682016020181032020384006020e8107a02048202602) (by decide +kernel))
private theorem s39499x0_1 : Sum (candidate 39499) 1 192 (-1391) := checked (by decide +kernel)
private theorem s39499x1_2 : Sum (candidate 39499) 193 17 500 := checked (by decide +kernel)
private theorem s39499x0_2 : Sum (candidate 39499) 1 209 (-891) := join (a:=1) (n:=192) (m:=17) (z:=(-1391)) (w:=500) s39499x0_1 s39499x1_2
private theorem p39499x0_1 : Sum (page 39499) 0 32 23298 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39499x1_2 : Sum (page 39499) 32 32 (-18783) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39499x0_2 : Sum (page 39499) 0 64 4515 := join (a:=0) (n:=32) (m:=32) (z:=23298) (w:=(-18783)) p39499x0_1 p39499x1_2
private theorem p39499x2_3 : Sum (page 39499) 64 32 (-23948) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39499x3_4 : Sum (page 39499) 96 22 43733 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39499x2_4 : Sum (page 39499) 64 54 19785 := join (a:=64) (n:=32) (m:=22) (z:=(-23948)) (w:=43733) p39499x2_3 p39499x3_4
private theorem p39499x0_4 : Sum (page 39499) 0 118 24300 := join (a:=0) (n:=64) (m:=54) (z:=4515) (w:=19785) p39499x0_2 p39499x2_4
private theorem r39499 : Mixed 39499 39500 := rect_one (certify (K:=209) (blocks:=118) (s:=(-891)) (t:=24300) (by decide +kernel) s39499x0_2 p39499x0_4 (by decide +kernel))
private theorem g39499 : Mixed 39500 39503 := from_sparse (skip_interval (n:=3) (w:=0x83604) (by decide +kernel))
private theorem s39503x0_1 : Sum (candidate 39503) 1 192 (-1431) := checked (by decide +kernel)
private theorem s39503x1_2 : Sum (candidate 39503) 193 17 507 := checked (by decide +kernel)
private theorem s39503x0_2 : Sum (candidate 39503) 1 209 (-924) := join (a:=1) (n:=192) (m:=17) (z:=(-1431)) (w:=507) s39503x0_1 s39503x1_2
private theorem p39503x0_1 : Sum (page 39503) 0 32 23322 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39503x1_2 : Sum (page 39503) 32 32 (-18793) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39503x0_2 : Sum (page 39503) 0 64 4529 := join (a:=0) (n:=32) (m:=32) (z:=23322) (w:=(-18793)) p39503x0_1 p39503x1_2
private theorem p39503x2_3 : Sum (page 39503) 64 32 (-23946) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39503x3_4 : Sum (page 39503) 96 22 43750 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39503x2_4 : Sum (page 39503) 64 54 19804 := join (a:=64) (n:=32) (m:=22) (z:=(-23946)) (w:=43750) p39503x2_3 p39503x3_4
private theorem p39503x0_4 : Sum (page 39503) 0 118 24333 := join (a:=0) (n:=64) (m:=54) (z:=4529) (w:=19804) p39503x0_2 p39503x2_4
private theorem r39503 : Mixed 39503 39504 := rect_one (certify (K:=209) (blocks:=118) (s:=(-924)) (t:=24333) (by decide +kernel) s39503x0_2 p39503x0_4 (by decide +kernel))
private theorem g39503 : Mixed 39504 39509 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s39509x0_1 : Sum (candidate 39509) 1 192 (-1423) := checked (by decide +kernel)
private theorem s39509x1_2 : Sum (candidate 39509) 193 17 516 := checked (by decide +kernel)
private theorem s39509x0_2 : Sum (candidate 39509) 1 209 (-907) := join (a:=1) (n:=192) (m:=17) (z:=(-1423)) (w:=516) s39509x0_1 s39509x1_2
private theorem p39509x0_1 : Sum (page 39509) 0 32 23288 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39509x1_2 : Sum (page 39509) 32 32 (-18752) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39509x0_2 : Sum (page 39509) 0 64 4536 := join (a:=0) (n:=32) (m:=32) (z:=23288) (w:=(-18752)) p39509x0_1 p39509x1_2
private theorem p39509x2_3 : Sum (page 39509) 64 32 (-23931) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39509x3_4 : Sum (page 39509) 96 22 43711 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39509x2_4 : Sum (page 39509) 64 54 19780 := join (a:=64) (n:=32) (m:=22) (z:=(-23931)) (w:=43711) p39509x2_3 p39509x3_4
private theorem p39509x0_4 : Sum (page 39509) 0 118 24316 := join (a:=0) (n:=64) (m:=54) (z:=4536) (w:=19780) p39509x0_2 p39509x2_4
private theorem r39509 : Mixed 39509 39510 := rect_one (certify (K:=209) (blocks:=118) (s:=(-907)) (t:=24316) (by decide +kernel) s39509x0_2 p39509x0_4 (by decide +kernel))
private theorem g39509 : Mixed 39510 39511 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s39511x0_1 : Sum (candidate 39511) 1 192 (-1433) := checked (by decide +kernel)
private theorem s39511x1_2 : Sum (candidate 39511) 193 17 512 := checked (by decide +kernel)
private theorem s39511x0_2 : Sum (candidate 39511) 1 209 (-921) := join (a:=1) (n:=192) (m:=17) (z:=(-1433)) (w:=512) s39511x0_1 s39511x1_2
private theorem p39511x0_1 : Sum (page 39511) 0 32 23284 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39511x1_2 : Sum (page 39511) 32 32 (-18716) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39511x0_2 : Sum (page 39511) 0 64 4568 := join (a:=0) (n:=32) (m:=32) (z:=23284) (w:=(-18716)) p39511x0_1 p39511x1_2
private theorem p39511x2_3 : Sum (page 39511) 64 32 (-23944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39511x3_4 : Sum (page 39511) 96 22 43706 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39511x2_4 : Sum (page 39511) 64 54 19762 := join (a:=64) (n:=32) (m:=22) (z:=(-23944)) (w:=43706) p39511x2_3 p39511x3_4
private theorem p39511x0_4 : Sum (page 39511) 0 118 24330 := join (a:=0) (n:=64) (m:=54) (z:=4568) (w:=19762) p39511x0_2 p39511x2_4
private theorem r39511 : Mixed 39511 39512 := rect_one (certify (K:=209) (blocks:=118) (s:=(-921)) (t:=24330) (by decide +kernel) s39511x0_2 p39511x0_4 (by decide +kernel))
private theorem g39511 : Mixed 39512 39521 := from_sparse (skip_interval (n:=9) (w:=0x20048085604028080608) (by decide +kernel))
private theorem s39521x0_1 : Sum (candidate 39521) 1 192 (-1429) := checked (by decide +kernel)
private theorem s39521x1_2 : Sum (candidate 39521) 193 17 526 := checked (by decide +kernel)
private theorem s39521x0_2 : Sum (candidate 39521) 1 209 (-903) := join (a:=1) (n:=192) (m:=17) (z:=(-1429)) (w:=526) s39521x0_1 s39521x1_2
private theorem p39521x0_1 : Sum (page 39521) 0 32 23357 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39521x1_2 : Sum (page 39521) 32 32 (-18828) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39521x0_2 : Sum (page 39521) 0 64 4529 := join (a:=0) (n:=32) (m:=32) (z:=23357) (w:=(-18828)) p39521x0_1 p39521x1_2
private theorem p39521x2_3 : Sum (page 39521) 64 32 (-23895) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39521x3_4 : Sum (page 39521) 96 22 43678 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39521x2_4 : Sum (page 39521) 64 54 19783 := join (a:=64) (n:=32) (m:=22) (z:=(-23895)) (w:=43678) p39521x2_3 p39521x3_4
private theorem p39521x0_4 : Sum (page 39521) 0 118 24312 := join (a:=0) (n:=64) (m:=54) (z:=4529) (w:=19783) p39521x0_2 p39521x2_4
private theorem r39521 : Mixed 39521 39522 := rect_one (certify (K:=209) (blocks:=118) (s:=(-903)) (t:=24312) (by decide +kernel) s39521x0_2 p39521x0_4 (by decide +kernel))
private theorem g39521 : Mixed 39522 39541 := from_sparse (skip_interval (n:=19) (w:=0x102602048400a02068100602038205e02018101602) (by decide +kernel))
private theorem s39541x0_1 : Sum (candidate 39541) 1 192 (-1274) := checked (by decide +kernel)
private theorem s39541x1_2 : Sum (candidate 39541) 193 17 544 := checked (by decide +kernel)
private theorem s39541x0_2 : Sum (candidate 39541) 1 209 (-730) := join (a:=1) (n:=192) (m:=17) (z:=(-1274)) (w:=544) s39541x0_1 s39541x1_2
private theorem p39541x0_1 : Sum (page 39541) 0 32 23247 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39541x1_2 : Sum (page 39541) 32 32 (-18805) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39541x0_2 : Sum (page 39541) 0 64 4442 := join (a:=0) (n:=32) (m:=32) (z:=23247) (w:=(-18805)) p39541x0_1 p39541x1_2
private theorem p39541x2_3 : Sum (page 39541) 64 32 (-23974) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39541x3_4 : Sum (page 39541) 96 22 43671 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39541x2_4 : Sum (page 39541) 64 54 19697 := join (a:=64) (n:=32) (m:=22) (z:=(-23974)) (w:=43671) p39541x2_3 p39541x3_4
private theorem p39541x0_4 : Sum (page 39541) 0 118 24139 := join (a:=0) (n:=64) (m:=54) (z:=4442) (w:=19697) p39541x0_2 p39541x2_4
private theorem r39541 : Mixed 39541 39542 := rect_one (certify (K:=209) (blocks:=118) (s:=(-730)) (t:=24139) (by decide +kernel) s39541x0_2 p39541x0_4 (by decide +kernel))
private theorem g39541 : Mixed 39542 39551 := from_sparse (skip_interval (n:=9) (w:=0x2018108e02028200602) (by decide +kernel))
private theorem s39551x0_1 : Sum (candidate 39551) 1 192 (-1318) := checked (by decide +kernel)
private theorem s39551x1_2 : Sum (candidate 39551) 193 17 569 := checked (by decide +kernel)
private theorem s39551x0_2 : Sum (candidate 39551) 1 209 (-749) := join (a:=1) (n:=192) (m:=17) (z:=(-1318)) (w:=569) s39551x0_1 s39551x1_2
private theorem p39551x0_1 : Sum (page 39551) 0 32 23259 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39551x1_2 : Sum (page 39551) 32 32 (-18741) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39551x0_2 : Sum (page 39551) 0 64 4518 := join (a:=0) (n:=32) (m:=32) (z:=23259) (w:=(-18741)) p39551x0_1 p39551x1_2
private theorem p39551x2_3 : Sum (page 39551) 64 32 (-23969) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39551x3_4 : Sum (page 39551) 96 22 43609 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39551x2_4 : Sum (page 39551) 64 54 19640 := join (a:=64) (n:=32) (m:=22) (z:=(-23969)) (w:=43609) p39551x2_3 p39551x3_4
private theorem p39551x0_4 : Sum (page 39551) 0 118 24158 := join (a:=0) (n:=64) (m:=54) (z:=4518) (w:=19640) p39551x0_2 p39551x2_4
private theorem r39551 : Mixed 39551 39552 := rect_one (certify (K:=209) (blocks:=118) (s:=(-749)) (t:=24158) (by decide +kernel) s39551x0_2 p39551x0_4 (by decide +kernel))
private theorem g39551 : Mixed 39552 39563 := from_sparse (skip_interval (n:=11) (w:=0x80608068080e040d8084a80) (by decide +kernel))
private theorem s39563x0_1 : Sum (candidate 39563) 1 192 (-1390) := checked (by decide +kernel)
private theorem s39563x1_2 : Sum (candidate 39563) 193 17 569 := checked (by decide +kernel)
private theorem s39563x0_2 : Sum (candidate 39563) 1 209 (-821) := join (a:=1) (n:=192) (m:=17) (z:=(-1390)) (w:=569) s39563x0_1 s39563x1_2
private theorem p39563x0_1 : Sum (page 39563) 0 32 23311 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39563x1_2 : Sum (page 39563) 32 32 (-18702) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39563x0_2 : Sum (page 39563) 0 64 4609 := join (a:=0) (n:=32) (m:=32) (z:=23311) (w:=(-18702)) p39563x0_1 p39563x1_2
private theorem p39563x2_3 : Sum (page 39563) 64 32 (-23965) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39563x3_4 : Sum (page 39563) 96 22 43586 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39563x2_4 : Sum (page 39563) 64 54 19621 := join (a:=64) (n:=32) (m:=22) (z:=(-23965)) (w:=43586) p39563x2_3 p39563x3_4
private theorem p39563x0_4 : Sum (page 39563) 0 118 24230 := join (a:=0) (n:=64) (m:=54) (z:=4609) (w:=19621) p39563x0_2 p39563x2_4
private theorem r39563 : Mixed 39563 39564 := rect_one (certify (K:=209) (blocks:=118) (s:=(-821)) (t:=24230) (by decide +kernel) s39563x0_2 p39563x0_4 (by decide +kernel))
private theorem g39563 : Mixed 39564 39569 := from_sparse (skip_interval (n:=5) (w:=0x10018080a04) (by decide +kernel))
private theorem s39569x0_1 : Sum (candidate 39569) 1 192 (-1377) := checked (by decide +kernel)
private theorem s39569x1_2 : Sum (candidate 39569) 193 17 589 := checked (by decide +kernel)
private theorem s39569x0_2 : Sum (candidate 39569) 1 209 (-788) := join (a:=1) (n:=192) (m:=17) (z:=(-1377)) (w:=589) s39569x0_1 s39569x1_2
private theorem p39569x0_1 : Sum (page 39569) 0 32 23281 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39569x1_2 : Sum (page 39569) 32 32 (-18732) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39569x0_2 : Sum (page 39569) 0 64 4549 := join (a:=0) (n:=32) (m:=32) (z:=23281) (w:=(-18732)) p39569x0_1 p39569x1_2
private theorem p39569x2_3 : Sum (page 39569) 64 32 (-23932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39569x3_4 : Sum (page 39569) 96 22 43580 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39569x2_4 : Sum (page 39569) 64 54 19648 := join (a:=64) (n:=32) (m:=22) (z:=(-23932)) (w:=43580) p39569x2_3 p39569x3_4
private theorem p39569x0_4 : Sum (page 39569) 0 118 24197 := join (a:=0) (n:=64) (m:=54) (z:=4549) (w:=19648) p39569x0_2 p39569x2_4
private theorem r39569 : Mixed 39569 39570 := rect_one (certify (K:=209) (blocks:=118) (s:=(-788)) (t:=24197) (by decide +kernel) s39569x0_2 p39569x0_4 (by decide +kernel))
private theorem g39569 : Mixed 39570 39581 := from_sparse (skip_interval (n:=11) (w:=0x100602098203202048100e02) (by decide +kernel))
private theorem s39581x0_1 : Sum (candidate 39581) 1 192 (-1450) := checked (by decide +kernel)
private theorem s39581x1_2 : Sum (candidate 39581) 193 17 618 := checked (by decide +kernel)
private theorem s39581x0_2 : Sum (candidate 39581) 1 209 (-832) := join (a:=1) (n:=192) (m:=17) (z:=(-1450)) (w:=618) s39581x0_1 s39581x1_2
private theorem p39581x0_1 : Sum (page 39581) 0 32 23221 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39581x1_2 : Sum (page 39581) 32 32 (-18711) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39581x0_2 : Sum (page 39581) 0 64 4510 := join (a:=0) (n:=32) (m:=32) (z:=23221) (w:=(-18711)) p39581x0_1 p39581x1_2
private theorem p39581x2_3 : Sum (page 39581) 64 32 (-23880) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39581x3_4 : Sum (page 39581) 96 22 43611 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39581x2_4 : Sum (page 39581) 64 54 19731 := join (a:=64) (n:=32) (m:=22) (z:=(-23880)) (w:=43611) p39581x2_3 p39581x3_4
private theorem p39581x0_4 : Sum (page 39581) 0 118 24241 := join (a:=0) (n:=64) (m:=54) (z:=4510) (w:=19731) p39581x0_2 p39581x2_4
private theorem r39581 : Mixed 39581 39582 := rect_one (certify (K:=209) (blocks:=118) (s:=(-832)) (t:=24241) (by decide +kernel) s39581x0_2 p39581x0_4 (by decide +kernel))
private theorem g39581 : Mixed 39582 39601 := from_sparse (skip_interval (n:=19) (w:=0x400e02018100a02448201202058103e02018802e02) (by decide +kernel))
private theorem s39601x0_1 : Sum (candidate 39601) 1 192 (-1433) := checked (by decide +kernel)
private theorem s39601x1_2 : Sum (candidate 39601) 193 16 539 := checked (by decide +kernel)
private theorem s39601x0_2 : Sum (candidate 39601) 1 208 (-894) := join (a:=1) (n:=192) (m:=16) (z:=(-1433)) (w:=539) s39601x0_1 s39601x1_2
private theorem p39601x0_1 : Sum (page 39601) 0 32 23220 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39601x1_2 : Sum (page 39601) 32 32 (-18703) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39601x0_2 : Sum (page 39601) 0 64 4517 := join (a:=0) (n:=32) (m:=32) (z:=23220) (w:=(-18703)) p39601x0_1 p39601x1_2
private theorem p39601x2_3 : Sum (page 39601) 64 32 (-23920) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39601x3_4 : Sum (page 39601) 96 22 43594 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39601x2_4 : Sum (page 39601) 64 54 19674 := join (a:=64) (n:=32) (m:=22) (z:=(-23920)) (w:=43594) p39601x2_3 p39601x3_4
private theorem p39601x0_4 : Sum (page 39601) 0 118 24191 := join (a:=0) (n:=64) (m:=54) (z:=4517) (w:=19674) p39601x0_2 p39601x2_4
private theorem r39601 : Mixed 39601 39602 := rect_one (certify (K:=208) (blocks:=118) (s:=(-894)) (t:=24191) (by decide +kernel) s39601x0_2 p39601x0_4 (by decide +kernel))
private theorem g39601 : Mixed 39602 39607 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s39607x0_1 : Sum (candidate 39607) 1 192 (-1435) := checked (by decide +kernel)
private theorem s39607x1_2 : Sum (candidate 39607) 193 16 513 := checked (by decide +kernel)
private theorem s39607x0_2 : Sum (candidate 39607) 1 208 (-922) := join (a:=1) (n:=192) (m:=16) (z:=(-1435)) (w:=513) s39607x0_1 s39607x1_2
private theorem p39607x0_1 : Sum (page 39607) 0 32 23272 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39607x1_2 : Sum (page 39607) 32 32 (-18762) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39607x0_2 : Sum (page 39607) 0 64 4510 := join (a:=0) (n:=32) (m:=32) (z:=23272) (w:=(-18762)) p39607x0_1 p39607x1_2
private theorem p39607x2_3 : Sum (page 39607) 64 32 (-23938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39607x3_4 : Sum (page 39607) 96 22 43647 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39607x2_4 : Sum (page 39607) 64 54 19709 := join (a:=64) (n:=32) (m:=22) (z:=(-23938)) (w:=43647) p39607x2_3 p39607x3_4
private theorem p39607x0_4 : Sum (page 39607) 0 118 24219 := join (a:=0) (n:=64) (m:=54) (z:=4510) (w:=19709) p39607x0_2 p39607x2_4
private theorem r39607 : Mixed 39607 39608 := rect_one (certify (K:=208) (blocks:=118) (s:=(-922)) (t:=24219) (by decide +kernel) s39607x0_2 p39607x0_4 (by decide +kernel))
private theorem g39607 : Mixed 39608 39619 := from_sparse (skip_interval (n:=11) (w:=0x95a40018080e04058094608) (by decide +kernel))
private theorem s39619x0_1 : Sum (candidate 39619) 1 192 (-1453) := checked (by decide +kernel)
private theorem s39619x1_2 : Sum (candidate 39619) 193 16 532 := checked (by decide +kernel)
private theorem s39619x0_2 : Sum (candidate 39619) 1 208 (-921) := join (a:=1) (n:=192) (m:=16) (z:=(-1453)) (w:=532) s39619x0_1 s39619x1_2
private theorem p39619x0_1 : Sum (page 39619) 0 32 23236 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39619x1_2 : Sum (page 39619) 32 32 (-18733) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39619x0_2 : Sum (page 39619) 0 64 4503 := join (a:=0) (n:=32) (m:=32) (z:=23236) (w:=(-18733)) p39619x0_1 p39619x1_2
private theorem p39619x2_3 : Sum (page 39619) 64 32 (-23938) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39619x3_4 : Sum (page 39619) 96 22 43653 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39619x2_4 : Sum (page 39619) 64 54 19715 := join (a:=64) (n:=32) (m:=22) (z:=(-23938)) (w:=43653) p39619x2_3 p39619x3_4
private theorem p39619x0_4 : Sum (page 39619) 0 118 24218 := join (a:=0) (n:=64) (m:=54) (z:=4503) (w:=19715) p39619x0_2 p39619x2_4
private theorem r39619 : Mixed 39619 39620 := rect_one (certify (K:=208) (blocks:=118) (s:=(-921)) (t:=24218) (by decide +kernel) s39619x0_2 p39619x0_4 (by decide +kernel))
private theorem g39619 : Mixed 39620 39623 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s39623x0_1 : Sum (candidate 39623) 1 192 (-1461) := checked (by decide +kernel)
private theorem s39623x1_2 : Sum (candidate 39623) 193 16 524 := checked (by decide +kernel)
private theorem s39623x0_2 : Sum (candidate 39623) 1 208 (-937) := join (a:=1) (n:=192) (m:=16) (z:=(-1461)) (w:=524) s39623x0_1 s39623x1_2
private theorem p39623x0_1 : Sum (page 39623) 0 32 23194 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39623x1_2 : Sum (page 39623) 32 32 (-18698) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39623x0_2 : Sum (page 39623) 0 64 4496 := join (a:=0) (n:=32) (m:=32) (z:=23194) (w:=(-18698)) p39623x0_1 p39623x1_2
private theorem p39623x2_3 : Sum (page 39623) 64 32 (-23916) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39623x3_4 : Sum (page 39623) 96 22 43654 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39623x2_4 : Sum (page 39623) 64 54 19738 := join (a:=64) (n:=32) (m:=22) (z:=(-23916)) (w:=43654) p39623x2_3 p39623x3_4
private theorem p39623x0_4 : Sum (page 39623) 0 118 24234 := join (a:=0) (n:=64) (m:=54) (z:=4496) (w:=19738) p39623x0_2 p39623x2_4
private theorem r39623 : Mixed 39623 39624 := rect_one (certify (K:=208) (blocks:=118) (s:=(-937)) (t:=24234) (by decide +kernel) s39623x0_2 p39623x0_4 (by decide +kernel))
private theorem g39623 : Mixed 39624 39631 := from_sparse (skip_interval (n:=7) (w:=0x82e0404808fa08) (by decide +kernel))
private theorem s39631x0_1 : Sum (candidate 39631) 1 192 (-1485) := checked (by decide +kernel)
private theorem s39631x1_2 : Sum (candidate 39631) 193 16 525 := checked (by decide +kernel)
private theorem s39631x0_2 : Sum (candidate 39631) 1 208 (-960) := join (a:=1) (n:=192) (m:=16) (z:=(-1485)) (w:=525) s39631x0_1 s39631x1_2
private theorem p39631x0_1 : Sum (page 39631) 0 32 23237 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39631x1_2 : Sum (page 39631) 32 32 (-18724) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39631x0_2 : Sum (page 39631) 0 64 4513 := join (a:=0) (n:=32) (m:=32) (z:=23237) (w:=(-18724)) p39631x0_1 p39631x1_2
private theorem p39631x2_3 : Sum (page 39631) 64 32 (-23893) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39631x3_4 : Sum (page 39631) 96 22 43637 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39631x2_4 : Sum (page 39631) 64 54 19744 := join (a:=64) (n:=32) (m:=22) (z:=(-23893)) (w:=43637) p39631x2_3 p39631x3_4
private theorem p39631x0_4 : Sum (page 39631) 0 118 24257 := join (a:=0) (n:=64) (m:=54) (z:=4513) (w:=19744) p39631x0_2 p39631x2_4
private theorem r39631 : Mixed 39631 39632 := rect_one (certify (K:=208) (blocks:=118) (s:=(-960)) (t:=24257) (by decide +kernel) s39631x0_2 p39631x0_4 (by decide +kernel))
private theorem g39631 : Mixed 39632 39659 := from_sparse (skip_interval (n:=27) (w:=0x80608028082604018083e201480812040e8086208018081a04028080610) (by decide +kernel))
private theorem s39659x0_1 : Sum (candidate 39659) 1 192 (-1450) := checked (by decide +kernel)
private theorem s39659x1_2 : Sum (candidate 39659) 193 16 485 := checked (by decide +kernel)
private theorem s39659x0_2 : Sum (candidate 39659) 1 208 (-965) := join (a:=1) (n:=192) (m:=16) (z:=(-1450)) (w:=485) s39659x0_1 s39659x1_2
private theorem p39659x0_1 : Sum (page 39659) 0 32 23254 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39659x1_2 : Sum (page 39659) 32 32 (-18738) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39659x0_2 : Sum (page 39659) 0 64 4516 := join (a:=0) (n:=32) (m:=32) (z:=23254) (w:=(-18738)) p39659x0_1 p39659x1_2
private theorem p39659x2_3 : Sum (page 39659) 64 32 (-23848) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39659x3_4 : Sum (page 39659) 96 22 43594 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39659x2_4 : Sum (page 39659) 64 54 19746 := join (a:=64) (n:=32) (m:=22) (z:=(-23848)) (w:=43594) p39659x2_3 p39659x3_4
private theorem p39659x0_4 : Sum (page 39659) 0 118 24262 := join (a:=0) (n:=64) (m:=54) (z:=4516) (w:=19746) p39659x0_2 p39659x2_4
private theorem r39659 : Mixed 39659 39660 := rect_one (certify (K:=208) (blocks:=118) (s:=(-965)) (t:=24262) (by decide +kernel) s39659x0_2 p39659x0_4 (by decide +kernel))
private theorem g39659 : Mixed 39660 39667 := from_sparse (skip_interval (n:=7) (w:=0x80a100d8082204) (by decide +kernel))
private theorem s39667x0_1 : Sum (candidate 39667) 1 192 (-1412) := checked (by decide +kernel)
private theorem s39667x1_2 : Sum (candidate 39667) 193 16 488 := checked (by decide +kernel)
private theorem s39667x0_2 : Sum (candidate 39667) 1 208 (-924) := join (a:=1) (n:=192) (m:=16) (z:=(-1412)) (w:=488) s39667x0_1 s39667x1_2
private theorem p39667x0_1 : Sum (page 39667) 0 32 23222 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39667x1_2 : Sum (page 39667) 32 32 (-18739) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39667x0_2 : Sum (page 39667) 0 64 4483 := join (a:=0) (n:=32) (m:=32) (z:=23222) (w:=(-18739)) p39667x0_1 p39667x1_2
private theorem p39667x2_3 : Sum (page 39667) 64 32 (-23831) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39667x3_4 : Sum (page 39667) 96 22 43569 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39667x2_4 : Sum (page 39667) 64 54 19738 := join (a:=64) (n:=32) (m:=22) (z:=(-23831)) (w:=43569) p39667x2_3 p39667x3_4
private theorem p39667x0_4 : Sum (page 39667) 0 118 24221 := join (a:=0) (n:=64) (m:=54) (z:=4483) (w:=19738) p39667x0_2 p39667x2_4
private theorem r39667 : Mixed 39667 39668 := rect_one (certify (K:=208) (blocks:=118) (s:=(-924)) (t:=24221) (by decide +kernel) s39667x0_2 p39667x0_4 (by decide +kernel))
private theorem g39667 : Mixed 39668 39671 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s39671x0_1 : Sum (candidate 39671) 1 192 (-1335) := checked (by decide +kernel)
private theorem s39671x1_2 : Sum (candidate 39671) 193 16 482 := checked (by decide +kernel)
private theorem s39671x0_2 : Sum (candidate 39671) 1 208 (-853) := join (a:=1) (n:=192) (m:=16) (z:=(-1335)) (w:=482) s39671x0_1 s39671x1_2
private theorem p39671x0_1 : Sum (page 39671) 0 32 23181 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39671x1_2 : Sum (page 39671) 32 32 (-18732) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39671x0_2 : Sum (page 39671) 0 64 4449 := join (a:=0) (n:=32) (m:=32) (z:=23181) (w:=(-18732)) p39671x0_1 p39671x1_2
private theorem p39671x2_3 : Sum (page 39671) 64 32 (-23843) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39671x3_4 : Sum (page 39671) 96 22 43544 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39671x2_4 : Sum (page 39671) 64 54 19701 := join (a:=64) (n:=32) (m:=22) (z:=(-23843)) (w:=43544) p39671x2_3 p39671x3_4
private theorem p39671x0_4 : Sum (page 39671) 0 118 24150 := join (a:=0) (n:=64) (m:=54) (z:=4449) (w:=19701) p39671x0_2 p39671x2_4
private theorem r39671 : Mixed 39671 39672 := rect_one (certify (K:=208) (blocks:=118) (s:=(-853)) (t:=24150) (by decide +kernel) s39671x0_2 p39671x0_4 (by decide +kernel))
private theorem g39671 : Mixed 39672 39679 := from_sparse (skip_interval (n:=7) (w:=0x8160401808c208) (by decide +kernel))
private theorem s39679x0_1 : Sum (candidate 39679) 1 192 (-1418) := checked (by decide +kernel)
private theorem s39679x1_2 : Sum (candidate 39679) 193 16 487 := checked (by decide +kernel)
private theorem s39679x0_2 : Sum (candidate 39679) 1 208 (-931) := join (a:=1) (n:=192) (m:=16) (z:=(-1418)) (w:=487) s39679x0_1 s39679x1_2
private theorem p39679x0_1 : Sum (page 39679) 0 32 23239 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39679x1_2 : Sum (page 39679) 32 32 (-18702) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39679x0_2 : Sum (page 39679) 0 64 4537 := join (a:=0) (n:=32) (m:=32) (z:=23239) (w:=(-18702)) p39679x0_1 p39679x1_2
private theorem p39679x2_3 : Sum (page 39679) 64 32 (-23837) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39679x3_4 : Sum (page 39679) 96 22 43528 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39679x2_4 : Sum (page 39679) 64 54 19691 := join (a:=64) (n:=32) (m:=22) (z:=(-23837)) (w:=43528) p39679x2_3 p39679x3_4
private theorem p39679x0_4 : Sum (page 39679) 0 118 24228 := join (a:=0) (n:=64) (m:=54) (z:=4537) (w:=19691) p39679x0_2 p39679x2_4
private theorem r39679 : Mixed 39679 39680 := rect_one (certify (K:=208) (blocks:=118) (s:=(-931)) (t:=24228) (by decide +kernel) s39679x0_2 p39679x0_4 (by decide +kernel))
private theorem g39679 : Mixed 39680 39703 := from_sparse (skip_interval (n:=23) (w:=0x83a04048080e10028080604098081a08018080a0403808129b) (by decide +kernel))
private theorem s39703x0_1 : Sum (candidate 39703) 1 192 (-1389) := checked (by decide +kernel)
private theorem s39703x1_2 : Sum (candidate 39703) 193 16 524 := checked (by decide +kernel)
private theorem s39703x0_2 : Sum (candidate 39703) 1 208 (-865) := join (a:=1) (n:=192) (m:=16) (z:=(-1389)) (w:=524) s39703x0_1 s39703x1_2
private theorem p39703x0_1 : Sum (page 39703) 0 32 23234 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39703x1_2 : Sum (page 39703) 32 32 (-18710) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39703x0_2 : Sum (page 39703) 0 64 4524 := join (a:=0) (n:=32) (m:=32) (z:=23234) (w:=(-18710)) p39703x0_1 p39703x1_2
private theorem p39703x2_3 : Sum (page 39703) 64 32 (-23855) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39703x3_4 : Sum (page 39703) 96 22 43493 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39703x2_4 : Sum (page 39703) 64 54 19638 := join (a:=64) (n:=32) (m:=22) (z:=(-23855)) (w:=43493) p39703x2_3 p39703x3_4
private theorem p39703x0_4 : Sum (page 39703) 0 118 24162 := join (a:=0) (n:=64) (m:=54) (z:=4524) (w:=19638) p39703x0_2 p39703x2_4
private theorem r39703 : Mixed 39703 39704 := rect_one (certify (K:=208) (blocks:=118) (s:=(-865)) (t:=24162) (by decide +kernel) s39703x0_2 p39703x0_4 (by decide +kernel))
private theorem g39703 : Mixed 39704 39709 := from_sparse (skip_interval (n:=5) (w:=0x41d8080608) (by decide +kernel))
private theorem s39709x0_1 : Sum (candidate 39709) 1 192 (-1295) := checked (by decide +kernel)
private theorem s39709x1_2 : Sum (candidate 39709) 193 16 540 := checked (by decide +kernel)
private theorem s39709x0_2 : Sum (candidate 39709) 1 208 (-755) := join (a:=1) (n:=192) (m:=16) (z:=(-1295)) (w:=540) s39709x0_1 s39709x1_2
private theorem p39709x0_1 : Sum (page 39709) 0 32 23187 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39709x1_2 : Sum (page 39709) 32 32 (-18716) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39709x0_2 : Sum (page 39709) 0 64 4471 := join (a:=0) (n:=32) (m:=32) (z:=23187) (w:=(-18716)) p39709x0_1 p39709x1_2
private theorem p39709x2_3 : Sum (page 39709) 64 32 (-23889) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39709x3_4 : Sum (page 39709) 96 22 43470 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39709x2_4 : Sum (page 39709) 64 54 19581 := join (a:=64) (n:=32) (m:=22) (z:=(-23889)) (w:=43470) p39709x2_3 p39709x3_4
private theorem p39709x0_4 : Sum (page 39709) 0 118 24052 := join (a:=0) (n:=64) (m:=54) (z:=4471) (w:=19581) p39709x0_2 p39709x2_4
private theorem r39709 : Mixed 39709 39710 := rect_one (certify (K:=208) (blocks:=118) (s:=(-755)) (t:=24052) (by decide +kernel) s39709x0_2 p39709x0_4 (by decide +kernel))
private theorem g39709 : Mixed 39710 39719 := from_sparse (skip_interval (n:=9) (w:=0x20d8100a024b8800602) (by decide +kernel))
private theorem s39719x0_1 : Sum (candidate 39719) 1 192 (-1255) := checked (by decide +kernel)
private theorem s39719x1_2 : Sum (candidate 39719) 193 16 540 := checked (by decide +kernel)
private theorem s39719x0_2 : Sum (candidate 39719) 1 208 (-715) := join (a:=1) (n:=192) (m:=16) (z:=(-1255)) (w:=540) s39719x0_1 s39719x1_2
private theorem p39719x0_1 : Sum (page 39719) 0 32 23176 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39719x1_2 : Sum (page 39719) 32 32 (-18686) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39719x0_2 : Sum (page 39719) 0 64 4490 := join (a:=0) (n:=32) (m:=32) (z:=23176) (w:=(-18686)) p39719x0_1 p39719x1_2
private theorem p39719x2_3 : Sum (page 39719) 64 32 (-23914) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39719x3_4 : Sum (page 39719) 96 22 43436 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39719x2_4 : Sum (page 39719) 64 54 19522 := join (a:=64) (n:=32) (m:=22) (z:=(-23914)) (w:=43436) p39719x2_3 p39719x3_4
private theorem p39719x0_4 : Sum (page 39719) 0 118 24012 := join (a:=0) (n:=64) (m:=54) (z:=4490) (w:=19522) p39719x0_2 p39719x2_4
private theorem r39719 : Mixed 39719 39720 := rect_one (certify (K:=208) (blocks:=118) (s:=(-715)) (t:=24012) (by decide +kernel) s39719x0_2 p39719x0_4 (by decide +kernel))
private theorem g39719 : Mixed 39720 39727 := from_sparse (skip_interval (n:=7) (w:=0x83204018081608) (by decide +kernel))
private theorem s39727x0_1 : Sum (candidate 39727) 1 192 (-1246) := checked (by decide +kernel)
private theorem s39727x1_2 : Sum (candidate 39727) 193 16 547 := checked (by decide +kernel)
private theorem s39727x0_2 : Sum (candidate 39727) 1 208 (-699) := join (a:=1) (n:=192) (m:=16) (z:=(-1246)) (w:=547) s39727x0_1 s39727x1_2
private theorem p39727x0_1 : Sum (page 39727) 0 32 23186 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39727x1_2 : Sum (page 39727) 32 32 (-18713) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39727x0_2 : Sum (page 39727) 0 64 4473 := join (a:=0) (n:=32) (m:=32) (z:=23186) (w:=(-18713)) p39727x0_1 p39727x1_2
private theorem p39727x2_3 : Sum (page 39727) 64 32 (-23883) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39727x3_4 : Sum (page 39727) 96 22 43406 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39727x2_4 : Sum (page 39727) 64 54 19523 := join (a:=64) (n:=32) (m:=22) (z:=(-23883)) (w:=43406) p39727x2_3 p39727x3_4
private theorem p39727x0_4 : Sum (page 39727) 0 118 23996 := join (a:=0) (n:=64) (m:=54) (z:=4473) (w:=19523) p39727x0_2 p39727x2_4
private theorem r39727 : Mixed 39727 39728 := rect_one (certify (K:=208) (blocks:=118) (s:=(-699)) (t:=23996) (by decide +kernel) s39727x0_2 p39727x0_4 (by decide +kernel))
private theorem g39727 : Mixed 39728 39733 := from_sparse (skip_interval (n:=5) (w:=0x4218080610) (by decide +kernel))
private theorem s39733x0_1 : Sum (candidate 39733) 1 192 (-1249) := checked (by decide +kernel)
private theorem s39733x1_2 : Sum (candidate 39733) 193 16 541 := checked (by decide +kernel)
private theorem s39733x0_2 : Sum (candidate 39733) 1 208 (-708) := join (a:=1) (n:=192) (m:=16) (z:=(-1249)) (w:=541) s39733x0_1 s39733x1_2
private theorem p39733x0_1 : Sum (page 39733) 0 32 23179 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39733x1_2 : Sum (page 39733) 32 32 (-18704) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39733x0_2 : Sum (page 39733) 0 64 4475 := join (a:=0) (n:=32) (m:=32) (z:=23179) (w:=(-18704)) p39733x0_1 p39733x1_2
private theorem p39733x2_3 : Sum (page 39733) 64 32 (-23873) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39733x3_4 : Sum (page 39733) 96 22 43403 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39733x2_4 : Sum (page 39733) 64 54 19530 := join (a:=64) (n:=32) (m:=22) (z:=(-23873)) (w:=43403) p39733x2_3 p39733x3_4
private theorem p39733x0_4 : Sum (page 39733) 0 118 24005 := join (a:=0) (n:=64) (m:=54) (z:=4475) (w:=19530) p39733x0_2 p39733x2_4
private theorem r39733 : Mixed 39733 39734 := rect_one (certify (K:=208) (blocks:=118) (s:=(-708)) (t:=24005) (by decide +kernel) s39733x0_2 p39733x0_4 (by decide +kernel))
private theorem g39733 : Mixed 39734 39749 := from_sparse (skip_interval (n:=15) (w:=0x100602029001602018106202278201202) (by decide +kernel))
private theorem s39749x0_1 : Sum (candidate 39749) 1 192 (-1318) := checked (by decide +kernel)
private theorem s39749x1_2 : Sum (candidate 39749) 193 16 576 := checked (by decide +kernel)
private theorem s39749x0_2 : Sum (candidate 39749) 1 208 (-742) := join (a:=1) (n:=192) (m:=16) (z:=(-1318)) (w:=576) s39749x0_1 s39749x1_2
private theorem p39749x0_1 : Sum (page 39749) 0 32 23170 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39749x1_2 : Sum (page 39749) 32 32 (-18663) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39749x0_2 : Sum (page 39749) 0 64 4507 := join (a:=0) (n:=32) (m:=32) (z:=23170) (w:=(-18663)) p39749x0_1 p39749x1_2
private theorem p39749x2_3 : Sum (page 39749) 64 32 (-23845) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39749x3_4 : Sum (page 39749) 96 22 43377 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39749x2_4 : Sum (page 39749) 64 54 19532 := join (a:=64) (n:=32) (m:=22) (z:=(-23845)) (w:=43377) p39749x2_3 p39749x3_4
private theorem p39749x0_4 : Sum (page 39749) 0 118 24039 := join (a:=0) (n:=64) (m:=54) (z:=4507) (w:=19532) p39749x0_2 p39749x2_4
private theorem r39749 : Mixed 39749 39750 := rect_one (certify (K:=208) (blocks:=118) (s:=(-742)) (t:=24039) (by decide +kernel) s39749x0_2 p39749x0_4 (by decide +kernel))
private theorem g39749 : Mixed 39750 39761 := from_sparse (skip_interval (n:=11) (w:=0x400602298100a0204820fe02) (by decide +kernel))
private theorem s39761x0_1 : Sum (candidate 39761) 1 192 (-1388) := checked (by decide +kernel)
private theorem s39761x1_2 : Sum (candidate 39761) 193 16 582 := checked (by decide +kernel)
private theorem s39761x0_2 : Sum (candidate 39761) 1 208 (-806) := join (a:=1) (n:=192) (m:=16) (z:=(-1388)) (w:=582) s39761x0_1 s39761x1_2
private theorem p39761x0_1 : Sum (page 39761) 0 32 23189 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39761x1_2 : Sum (page 39761) 32 32 (-18689) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39761x0_2 : Sum (page 39761) 0 64 4500 := join (a:=0) (n:=32) (m:=32) (z:=23189) (w:=(-18689)) p39761x0_1 p39761x1_2
private theorem p39761x2_3 : Sum (page 39761) 64 32 (-23810) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39761x3_4 : Sum (page 39761) 96 22 43413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39761x2_4 : Sum (page 39761) 64 54 19603 := join (a:=64) (n:=32) (m:=22) (z:=(-23810)) (w:=43413) p39761x2_3 p39761x3_4
private theorem p39761x0_4 : Sum (page 39761) 0 118 24103 := join (a:=0) (n:=64) (m:=54) (z:=4500) (w:=19603) p39761x0_2 p39761x2_4
private theorem r39761 : Mixed 39761 39762 := rect_one (certify (K:=208) (blocks:=118) (s:=(-806)) (t:=24103) (by decide +kernel) s39761x0_2 p39761x0_4 (by decide +kernel))
private theorem g39761 : Mixed 39762 39769 := from_sparse (skip_interval (n:=7) (w:=0x200e02018102202) (by decide +kernel))
private theorem s39769x0_1 : Sum (candidate 39769) 1 192 (-1405) := checked (by decide +kernel)
private theorem s39769x1_2 : Sum (candidate 39769) 193 16 600 := checked (by decide +kernel)
private theorem s39769x0_2 : Sum (candidate 39769) 1 208 (-805) := join (a:=1) (n:=192) (m:=16) (z:=(-1405)) (w:=600) s39769x0_1 s39769x1_2
private theorem p39769x0_1 : Sum (page 39769) 0 32 23115 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39769x1_2 : Sum (page 39769) 32 32 (-18643) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39769x0_2 : Sum (page 39769) 0 64 4472 := join (a:=0) (n:=32) (m:=32) (z:=23115) (w:=(-18643)) p39769x0_1 p39769x1_2
private theorem p39769x2_3 : Sum (page 39769) 64 32 (-23830) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39769x3_4 : Sum (page 39769) 96 22 43460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39769x2_4 : Sum (page 39769) 64 54 19630 := join (a:=64) (n:=32) (m:=22) (z:=(-23830)) (w:=43460) p39769x2_3 p39769x3_4
private theorem p39769x0_4 : Sum (page 39769) 0 118 24102 := join (a:=0) (n:=64) (m:=54) (z:=4472) (w:=19630) p39769x0_2 p39769x2_4
private theorem r39769 : Mixed 39769 39770 := rect_one (certify (K:=208) (blocks:=118) (s:=(-805)) (t:=24102) (by decide +kernel) s39769x0_2 p39769x0_4 (by decide +kernel))
private theorem g39769 : Mixed 39770 39779 := from_sparse (skip_interval (n:=9) (w:=0x20188032020f810a202) (by decide +kernel))
private theorem s39779x0_1 : Sum (candidate 39779) 1 192 (-1532) := checked (by decide +kernel)
private theorem s39779x1_2 : Sum (candidate 39779) 193 16 638 := checked (by decide +kernel)
private theorem s39779x0_2 : Sum (candidate 39779) 1 208 (-894) := join (a:=1) (n:=192) (m:=16) (z:=(-1532)) (w:=638) s39779x0_1 s39779x1_2
private theorem p39779x0_1 : Sum (page 39779) 0 32 23157 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39779x1_2 : Sum (page 39779) 32 32 (-18658) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39779x0_2 : Sum (page 39779) 0 64 4499 := join (a:=0) (n:=32) (m:=32) (z:=23157) (w:=(-18658)) p39779x0_1 p39779x1_2
private theorem p39779x2_3 : Sum (page 39779) 64 32 (-23771) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39779x3_4 : Sum (page 39779) 96 22 43463 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39779x2_4 : Sum (page 39779) 64 54 19692 := join (a:=64) (n:=32) (m:=22) (z:=(-23771)) (w:=43463) p39779x2_3 p39779x3_4
private theorem p39779x0_4 : Sum (page 39779) 0 118 24191 := join (a:=0) (n:=64) (m:=54) (z:=4499) (w:=19692) p39779x0_2 p39779x2_4
private theorem r39779 : Mixed 39779 39780 := rect_one (certify (K:=208) (blocks:=118) (s:=(-894)) (t:=24191) (by decide +kernel) s39779x0_2 p39779x0_4 (by decide +kernel))
private theorem g39779 : Mixed 39780 39791 := from_sparse (skip_interval (n:=11) (w:=0x81204058080a08018080e04) (by decide +kernel))
private theorem s39791x0_1 : Sum (candidate 39791) 1 192 (-1625) := checked (by decide +kernel)
private theorem s39791x1_2 : Sum (candidate 39791) 193 15 546 := checked (by decide +kernel)
private theorem s39791x0_2 : Sum (candidate 39791) 1 207 (-1079) := join (a:=1) (n:=192) (m:=15) (z:=(-1625)) (w:=546) s39791x0_1 s39791x1_2
private theorem p39791x0_1 : Sum (page 39791) 0 32 23142 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39791x1_2 : Sum (page 39791) 32 32 (-18660) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39791x0_2 : Sum (page 39791) 0 64 4482 := join (a:=0) (n:=32) (m:=32) (z:=23142) (w:=(-18660)) p39791x0_1 p39791x1_2
private theorem p39791x2_3 : Sum (page 39791) 64 32 (-23678) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39791x3_4 : Sum (page 39791) 96 22 43460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39791x2_4 : Sum (page 39791) 64 54 19782 := join (a:=64) (n:=32) (m:=22) (z:=(-23678)) (w:=43460) p39791x2_3 p39791x3_4
private theorem p39791x0_4 : Sum (page 39791) 0 118 24264 := join (a:=0) (n:=64) (m:=54) (z:=4482) (w:=19782) p39791x0_2 p39791x2_4
private theorem r39791 : Mixed 39791 39792 := rect_one (certify (K:=207) (blocks:=118) (s:=(-1079)) (t:=24264) (by decide +kernel) s39791x0_2 p39791x0_4 (by decide +kernel))
private theorem g39791 : Mixed 39792 39799 := from_sparse (skip_interval (n:=7) (w:=0x82204018081a10) (by decide +kernel))
private theorem s39799x0_1 : Sum (candidate 39799) 1 192 (-1582) := checked (by decide +kernel)
private theorem s39799x1_2 : Sum (candidate 39799) 193 15 549 := checked (by decide +kernel)
private theorem s39799x0_2 : Sum (candidate 39799) 1 207 (-1033) := join (a:=1) (n:=192) (m:=15) (z:=(-1582)) (w:=549) s39799x0_1 s39799x1_2
private theorem p39799x0_1 : Sum (page 39799) 0 32 23115 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39799x1_2 : Sum (page 39799) 32 32 (-18651) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39799x0_2 : Sum (page 39799) 0 64 4464 := join (a:=0) (n:=32) (m:=32) (z:=23115) (w:=(-18651)) p39799x0_1 p39799x1_2
private theorem p39799x2_3 : Sum (page 39799) 64 32 (-23714) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39799x3_4 : Sum (page 39799) 96 22 43468 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39799x2_4 : Sum (page 39799) 64 54 19754 := join (a:=64) (n:=32) (m:=22) (z:=(-23714)) (w:=43468) p39799x2_3 p39799x3_4
private theorem p39799x0_4 : Sum (page 39799) 0 118 24218 := join (a:=0) (n:=64) (m:=54) (z:=4464) (w:=19754) p39799x0_2 p39799x2_4
private theorem r39799 : Mixed 39799 39800 := rect_one (certify (K:=207) (blocks:=118) (s:=(-1033)) (t:=24218) (by decide +kernel) s39799x0_2 p39799x0_4 (by decide +kernel))
private theorem g39799 : Mixed 39800 39821 := from_sparse (skip_interval (n:=21) (w:=0x4018083a08028080604148080e80048080a041a8080608) (by decide +kernel))
private theorem s39821x0_1 : Sum (candidate 39821) 1 192 (-1573) := checked (by decide +kernel)
private theorem s39821x1_2 : Sum (candidate 39821) 193 15 540 := checked (by decide +kernel)
private theorem s39821x0_2 : Sum (candidate 39821) 1 207 (-1033) := join (a:=1) (n:=192) (m:=15) (z:=(-1573)) (w:=540) s39821x0_1 s39821x1_2
private theorem p39821x0_1 : Sum (page 39821) 0 32 23186 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39821x1_2 : Sum (page 39821) 32 32 (-18657) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39821x0_2 : Sum (page 39821) 0 64 4529 := join (a:=0) (n:=32) (m:=32) (z:=23186) (w:=(-18657)) p39821x0_1 p39821x1_2
private theorem p39821x2_3 : Sum (page 39821) 64 32 (-23788) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39821x3_4 : Sum (page 39821) 96 22 43477 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39821x2_4 : Sum (page 39821) 64 54 19689 := join (a:=64) (n:=32) (m:=22) (z:=(-23788)) (w:=43477) p39821x2_3 p39821x3_4
private theorem p39821x0_4 : Sum (page 39821) 0 118 24218 := join (a:=0) (n:=64) (m:=54) (z:=4529) (w:=19689) p39821x0_2 p39821x2_4
private theorem r39821 : Mixed 39821 39822 := rect_one (certify (K:=207) (blocks:=118) (s:=(-1033)) (t:=24218) (by decide +kernel) s39821x0_2 p39821x0_4 (by decide +kernel))
private theorem g39821 : Mixed 39822 39827 := from_sparse (skip_interval (n:=5) (w:=0x20d8400e02) (by decide +kernel))
private theorem s39827x0_1 : Sum (candidate 39827) 1 192 (-1506) := checked (by decide +kernel)
private theorem s39827x1_2 : Sum (candidate 39827) 193 15 533 := checked (by decide +kernel)
private theorem s39827x0_2 : Sum (candidate 39827) 1 207 (-973) := join (a:=1) (n:=192) (m:=15) (z:=(-1506)) (w:=533) s39827x0_1 s39827x1_2
private theorem p39827x0_1 : Sum (page 39827) 0 32 23133 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39827x1_2 : Sum (page 39827) 32 32 (-18603) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39827x0_2 : Sum (page 39827) 0 64 4530 := join (a:=0) (n:=32) (m:=32) (z:=23133) (w:=(-18603)) p39827x0_1 p39827x1_2
private theorem p39827x2_3 : Sum (page 39827) 64 32 (-23795) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39827x3_4 : Sum (page 39827) 96 22 43423 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39827x2_4 : Sum (page 39827) 64 54 19628 := join (a:=64) (n:=32) (m:=22) (z:=(-23795)) (w:=43423) p39827x2_3 p39827x3_4
private theorem p39827x0_4 : Sum (page 39827) 0 118 24158 := join (a:=0) (n:=64) (m:=54) (z:=4530) (w:=19628) p39827x0_2 p39827x2_4
private theorem r39827 : Mixed 39827 39828 := rect_one (certify (K:=207) (blocks:=118) (s:=(-973)) (t:=24158) (by decide +kernel) s39827x0_2 p39827x0_4 (by decide +kernel))
private theorem g39827 : Mixed 39828 39829 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s39829x0_1 : Sum (candidate 39829) 1 192 (-1493) := checked (by decide +kernel)
private theorem s39829x1_2 : Sum (candidate 39829) 193 15 533 := checked (by decide +kernel)
private theorem s39829x0_2 : Sum (candidate 39829) 1 207 (-960) := join (a:=1) (n:=192) (m:=15) (z:=(-1493)) (w:=533) s39829x0_1 s39829x1_2
private theorem p39829x0_1 : Sum (page 39829) 0 32 23140 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39829x1_2 : Sum (page 39829) 32 32 (-18615) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39829x0_2 : Sum (page 39829) 0 64 4525 := join (a:=0) (n:=32) (m:=32) (z:=23140) (w:=(-18615)) p39829x0_1 p39829x1_2
private theorem p39829x2_3 : Sum (page 39829) 64 32 (-23803) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39829x3_4 : Sum (page 39829) 96 22 43423 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39829x2_4 : Sum (page 39829) 64 54 19620 := join (a:=64) (n:=32) (m:=22) (z:=(-23803)) (w:=43423) p39829x2_3 p39829x3_4
private theorem p39829x0_4 : Sum (page 39829) 0 118 24145 := join (a:=0) (n:=64) (m:=54) (z:=4525) (w:=19620) p39829x0_2 p39829x2_4
private theorem r39829 : Mixed 39829 39830 := rect_one (certify (K:=207) (blocks:=118) (s:=(-960)) (t:=24145) (by decide +kernel) s39829x0_2 p39829x0_4 (by decide +kernel))
private theorem g39829 : Mixed 39830 39839 := from_sparse (skip_interval (n:=9) (w:=0x2018100a021e8200602) (by decide +kernel))
private theorem s39839x0_1 : Sum (candidate 39839) 1 192 (-1335) := checked (by decide +kernel)
private theorem s39839x1_2 : Sum (candidate 39839) 193 15 527 := checked (by decide +kernel)
private theorem s39839x0_2 : Sum (candidate 39839) 1 207 (-808) := join (a:=1) (n:=192) (m:=15) (z:=(-1335)) (w:=527) s39839x0_1 s39839x1_2
private theorem p39839x0_1 : Sum (page 39839) 0 32 23042 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39839x1_2 : Sum (page 39839) 32 32 (-18629) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39839x0_2 : Sum (page 39839) 0 64 4413 := join (a:=0) (n:=32) (m:=32) (z:=23042) (w:=(-18629)) p39839x0_1 p39839x1_2
private theorem p39839x2_3 : Sum (page 39839) 64 32 (-23797) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39839x3_4 : Sum (page 39839) 96 22 43377 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39839x2_4 : Sum (page 39839) 64 54 19580 := join (a:=64) (n:=32) (m:=22) (z:=(-23797)) (w:=43377) p39839x2_3 p39839x3_4
private theorem p39839x0_4 : Sum (page 39839) 0 118 23993 := join (a:=0) (n:=64) (m:=54) (z:=4413) (w:=19580) p39839x0_2 p39839x2_4
private theorem r39839 : Mixed 39839 39840 := rect_one (certify (K:=207) (blocks:=118) (s:=(-808)) (t:=23993) (by decide +kernel) s39839x0_2 p39839x0_4 (by decide +kernel))
private theorem g39839 : Mixed 39840 39841 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s39841x0_1 : Sum (candidate 39841) 1 192 (-1319) := checked (by decide +kernel)
private theorem s39841x1_2 : Sum (candidate 39841) 193 15 517 := checked (by decide +kernel)
private theorem s39841x0_2 : Sum (candidate 39841) 1 207 (-802) := join (a:=1) (n:=192) (m:=15) (z:=(-1319)) (w:=517) s39841x0_1 s39841x1_2
private theorem p39841x0_1 : Sum (page 39841) 0 32 23049 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39841x1_2 : Sum (page 39841) 32 32 (-18628) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39841x0_2 : Sum (page 39841) 0 64 4421 := join (a:=0) (n:=32) (m:=32) (z:=23049) (w:=(-18628)) p39841x0_1 p39841x1_2
private theorem p39841x2_3 : Sum (page 39841) 64 32 (-23801) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39841x3_4 : Sum (page 39841) 96 22 43367 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39841x2_4 : Sum (page 39841) 64 54 19566 := join (a:=64) (n:=32) (m:=22) (z:=(-23801)) (w:=43367) p39841x2_3 p39841x3_4
private theorem p39841x0_4 : Sum (page 39841) 0 118 23987 := join (a:=0) (n:=64) (m:=54) (z:=4421) (w:=19566) p39841x0_2 p39841x2_4
private theorem r39841 : Mixed 39841 39842 := rect_one (certify (K:=207) (blocks:=118) (s:=(-802)) (t:=23987) (by decide +kernel) s39841x0_2 p39841x0_4 (by decide +kernel))
private theorem g39841 : Mixed 39842 39847 := from_sparse (skip_interval (n:=5) (w:=0x2028101202) (by decide +kernel))
private theorem s39847x0_1 : Sum (candidate 39847) 1 192 (-1338) := checked (by decide +kernel)
private theorem s39847x1_2 : Sum (candidate 39847) 193 15 522 := checked (by decide +kernel)
private theorem s39847x0_2 : Sum (candidate 39847) 1 207 (-816) := join (a:=1) (n:=192) (m:=15) (z:=(-1338)) (w:=522) s39847x0_1 s39847x1_2
private theorem p39847x0_1 : Sum (page 39847) 0 32 23118 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39847x1_2 : Sum (page 39847) 32 32 (-18620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39847x0_2 : Sum (page 39847) 0 64 4498 := join (a:=0) (n:=32) (m:=32) (z:=23118) (w:=(-18620)) p39847x0_1 p39847x1_2
private theorem p39847x2_3 : Sum (page 39847) 64 32 (-23822) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39847x3_4 : Sum (page 39847) 96 22 43325 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39847x2_4 : Sum (page 39847) 64 54 19503 := join (a:=64) (n:=32) (m:=22) (z:=(-23822)) (w:=43325) p39847x2_3 p39847x3_4
private theorem p39847x0_4 : Sum (page 39847) 0 118 24001 := join (a:=0) (n:=64) (m:=54) (z:=4498) (w:=19503) p39847x0_2 p39847x2_4
private theorem r39847 : Mixed 39847 39848 := rect_one (certify (K:=207) (blocks:=118) (s:=(-816)) (t:=24001) (by decide +kernel) s39847x0_2 p39847x0_4 (by decide +kernel))
private theorem g39847 : Mixed 39848 39857 := from_sparse (skip_interval (n:=9) (w:=0x10018081604038080608) (by decide +kernel))
private theorem s39857x0_1 : Sum (candidate 39857) 1 192 (-1320) := checked (by decide +kernel)
private theorem s39857x1_2 : Sum (candidate 39857) 193 15 528 := checked (by decide +kernel)
private theorem s39857x0_2 : Sum (candidate 39857) 1 207 (-792) := join (a:=1) (n:=192) (m:=15) (z:=(-1320)) (w:=528) s39857x0_1 s39857x1_2
private theorem p39857x0_1 : Sum (page 39857) 0 32 23138 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39857x1_2 : Sum (page 39857) 32 32 (-18685) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39857x0_2 : Sum (page 39857) 0 64 4453 := join (a:=0) (n:=32) (m:=32) (z:=23138) (w:=(-18685)) p39857x0_1 p39857x1_2
private theorem p39857x2_3 : Sum (page 39857) 64 32 (-23822) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39857x3_4 : Sum (page 39857) 96 22 43346 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39857x2_4 : Sum (page 39857) 64 54 19524 := join (a:=64) (n:=32) (m:=22) (z:=(-23822)) (w:=43346) p39857x2_3 p39857x3_4
private theorem p39857x0_4 : Sum (page 39857) 0 118 23977 := join (a:=0) (n:=64) (m:=54) (z:=4453) (w:=19524) p39857x0_2 p39857x2_4
private theorem r39857 : Mixed 39857 39858 := rect_one (certify (K:=207) (blocks:=118) (s:=(-792)) (t:=23977) (by decide +kernel) s39857x0_2 p39857x0_4 (by decide +kernel))
private theorem g39857 : Mixed 39858 39863 := from_sparse (skip_interval (n:=5) (w:=0x2048102e02) (by decide +kernel))
private theorem h0_1 : Mixed 39367 39368 := r39367
private theorem h1_2 : Mixed 39368 39371 := g39367
private theorem h2_3 : Mixed 39371 39372 := r39371
private theorem h1_3 : Mixed 39368 39372 := mixed_join (b:=39371) h1_2 h2_3
private theorem h0_3 : Mixed 39367 39372 := mixed_join (b:=39368) h0_1 h1_3
private theorem h3_4 : Mixed 39372 39373 := g39371
private theorem h4_5 : Mixed 39373 39374 := r39373
private theorem h5_6 : Mixed 39374 39383 := g39373
private theorem h4_6 : Mixed 39373 39383 := mixed_join (b:=39374) h4_5 h5_6
private theorem h3_6 : Mixed 39372 39383 := mixed_join (b:=39373) h3_4 h4_6
private theorem h0_6 : Mixed 39367 39383 := mixed_join (b:=39372) h0_3 h3_6
private theorem h6_7 : Mixed 39383 39384 := r39383
private theorem h7_8 : Mixed 39384 39397 := g39383
private theorem h8_9 : Mixed 39397 39398 := r39397
private theorem h7_9 : Mixed 39384 39398 := mixed_join (b:=39397) h7_8 h8_9
private theorem h6_9 : Mixed 39383 39398 := mixed_join (b:=39384) h6_7 h7_9
private theorem h9_10 : Mixed 39398 39409 := g39397
private theorem h10_11 : Mixed 39409 39410 := r39409
private theorem h11_12 : Mixed 39410 39419 := g39409
private theorem h10_12 : Mixed 39409 39419 := mixed_join (b:=39410) h10_11 h11_12
private theorem h9_12 : Mixed 39398 39419 := mixed_join (b:=39409) h9_10 h10_12
private theorem h6_12 : Mixed 39383 39419 := mixed_join (b:=39398) h6_9 h9_12
private theorem h0_12 : Mixed 39367 39419 := mixed_join (b:=39383) h0_6 h6_12
private theorem h12_13 : Mixed 39419 39420 := r39419
private theorem h13_14 : Mixed 39420 39439 := g39419
private theorem h14_15 : Mixed 39439 39440 := r39439
private theorem h13_15 : Mixed 39420 39440 := mixed_join (b:=39439) h13_14 h14_15
private theorem h12_15 : Mixed 39419 39440 := mixed_join (b:=39420) h12_13 h13_15
private theorem h15_16 : Mixed 39440 39443 := g39439
private theorem h16_17 : Mixed 39443 39444 := r39443
private theorem h17_18 : Mixed 39444 39451 := g39443
private theorem h16_18 : Mixed 39443 39451 := mixed_join (b:=39444) h16_17 h17_18
private theorem h15_18 : Mixed 39440 39451 := mixed_join (b:=39443) h15_16 h16_18
private theorem h12_18 : Mixed 39419 39451 := mixed_join (b:=39440) h12_15 h15_18
private theorem h18_19 : Mixed 39451 39452 := r39451
private theorem h19_20 : Mixed 39452 39461 := g39451
private theorem h20_21 : Mixed 39461 39462 := r39461
private theorem h19_21 : Mixed 39452 39462 := mixed_join (b:=39461) h19_20 h20_21
private theorem h18_21 : Mixed 39451 39462 := mixed_join (b:=39452) h18_19 h19_21
private theorem h21_22 : Mixed 39462 39499 := g39461
private theorem h22_23 : Mixed 39499 39500 := r39499
private theorem h23_24 : Mixed 39500 39503 := g39499
private theorem h22_24 : Mixed 39499 39503 := mixed_join (b:=39500) h22_23 h23_24
private theorem h21_24 : Mixed 39462 39503 := mixed_join (b:=39499) h21_22 h22_24
private theorem h18_24 : Mixed 39451 39503 := mixed_join (b:=39462) h18_21 h21_24
private theorem h12_24 : Mixed 39419 39503 := mixed_join (b:=39451) h12_18 h18_24
private theorem h0_24 : Mixed 39367 39503 := mixed_join (b:=39419) h0_12 h12_24
private theorem h24_25 : Mixed 39503 39504 := r39503
private theorem h25_26 : Mixed 39504 39509 := g39503
private theorem h26_27 : Mixed 39509 39510 := r39509
private theorem h25_27 : Mixed 39504 39510 := mixed_join (b:=39509) h25_26 h26_27
private theorem h24_27 : Mixed 39503 39510 := mixed_join (b:=39504) h24_25 h25_27
private theorem h27_28 : Mixed 39510 39511 := g39509
private theorem h28_29 : Mixed 39511 39512 := r39511
private theorem h29_30 : Mixed 39512 39521 := g39511
private theorem h28_30 : Mixed 39511 39521 := mixed_join (b:=39512) h28_29 h29_30
private theorem h27_30 : Mixed 39510 39521 := mixed_join (b:=39511) h27_28 h28_30
private theorem h24_30 : Mixed 39503 39521 := mixed_join (b:=39510) h24_27 h27_30
private theorem h30_31 : Mixed 39521 39522 := r39521
private theorem h31_32 : Mixed 39522 39541 := g39521
private theorem h32_33 : Mixed 39541 39542 := r39541
private theorem h31_33 : Mixed 39522 39542 := mixed_join (b:=39541) h31_32 h32_33
private theorem h30_33 : Mixed 39521 39542 := mixed_join (b:=39522) h30_31 h31_33
private theorem h33_34 : Mixed 39542 39551 := g39541
private theorem h34_35 : Mixed 39551 39552 := r39551
private theorem h35_36 : Mixed 39552 39563 := g39551
private theorem h34_36 : Mixed 39551 39563 := mixed_join (b:=39552) h34_35 h35_36
private theorem h33_36 : Mixed 39542 39563 := mixed_join (b:=39551) h33_34 h34_36
private theorem h30_36 : Mixed 39521 39563 := mixed_join (b:=39542) h30_33 h33_36
private theorem h24_36 : Mixed 39503 39563 := mixed_join (b:=39521) h24_30 h30_36
private theorem h36_37 : Mixed 39563 39564 := r39563
private theorem h37_38 : Mixed 39564 39569 := g39563
private theorem h38_39 : Mixed 39569 39570 := r39569
private theorem h37_39 : Mixed 39564 39570 := mixed_join (b:=39569) h37_38 h38_39
private theorem h36_39 : Mixed 39563 39570 := mixed_join (b:=39564) h36_37 h37_39
private theorem h39_40 : Mixed 39570 39581 := g39569
private theorem h40_41 : Mixed 39581 39582 := r39581
private theorem h41_42 : Mixed 39582 39601 := g39581
private theorem h40_42 : Mixed 39581 39601 := mixed_join (b:=39582) h40_41 h41_42
private theorem h39_42 : Mixed 39570 39601 := mixed_join (b:=39581) h39_40 h40_42
private theorem h36_42 : Mixed 39563 39601 := mixed_join (b:=39570) h36_39 h39_42
private theorem h42_43 : Mixed 39601 39602 := r39601
private theorem h43_44 : Mixed 39602 39607 := g39601
private theorem h44_45 : Mixed 39607 39608 := r39607
private theorem h43_45 : Mixed 39602 39608 := mixed_join (b:=39607) h43_44 h44_45
private theorem h42_45 : Mixed 39601 39608 := mixed_join (b:=39602) h42_43 h43_45
private theorem h45_46 : Mixed 39608 39619 := g39607
private theorem h46_47 : Mixed 39619 39620 := r39619
private theorem h47_48 : Mixed 39620 39623 := g39619
private theorem h46_48 : Mixed 39619 39623 := mixed_join (b:=39620) h46_47 h47_48
private theorem h45_48 : Mixed 39608 39623 := mixed_join (b:=39619) h45_46 h46_48
private theorem h42_48 : Mixed 39601 39623 := mixed_join (b:=39608) h42_45 h45_48
private theorem h36_48 : Mixed 39563 39623 := mixed_join (b:=39601) h36_42 h42_48
private theorem h24_48 : Mixed 39503 39623 := mixed_join (b:=39563) h24_36 h36_48
private theorem h0_48 : Mixed 39367 39623 := mixed_join (b:=39503) h0_24 h24_48
private theorem h48_49 : Mixed 39623 39624 := r39623
private theorem h49_50 : Mixed 39624 39631 := g39623
private theorem h50_51 : Mixed 39631 39632 := r39631
private theorem h49_51 : Mixed 39624 39632 := mixed_join (b:=39631) h49_50 h50_51
private theorem h48_51 : Mixed 39623 39632 := mixed_join (b:=39624) h48_49 h49_51
private theorem h51_52 : Mixed 39632 39659 := g39631
private theorem h52_53 : Mixed 39659 39660 := r39659
private theorem h53_54 : Mixed 39660 39667 := g39659
private theorem h52_54 : Mixed 39659 39667 := mixed_join (b:=39660) h52_53 h53_54
private theorem h51_54 : Mixed 39632 39667 := mixed_join (b:=39659) h51_52 h52_54
private theorem h48_54 : Mixed 39623 39667 := mixed_join (b:=39632) h48_51 h51_54
private theorem h54_55 : Mixed 39667 39668 := r39667
private theorem h55_56 : Mixed 39668 39671 := g39667
private theorem h56_57 : Mixed 39671 39672 := r39671
private theorem h55_57 : Mixed 39668 39672 := mixed_join (b:=39671) h55_56 h56_57
private theorem h54_57 : Mixed 39667 39672 := mixed_join (b:=39668) h54_55 h55_57
private theorem h57_58 : Mixed 39672 39679 := g39671
private theorem h58_59 : Mixed 39679 39680 := r39679
private theorem h59_60 : Mixed 39680 39703 := g39679
private theorem h58_60 : Mixed 39679 39703 := mixed_join (b:=39680) h58_59 h59_60
private theorem h57_60 : Mixed 39672 39703 := mixed_join (b:=39679) h57_58 h58_60
private theorem h54_60 : Mixed 39667 39703 := mixed_join (b:=39672) h54_57 h57_60
private theorem h48_60 : Mixed 39623 39703 := mixed_join (b:=39667) h48_54 h54_60
private theorem h60_61 : Mixed 39703 39704 := r39703
private theorem h61_62 : Mixed 39704 39709 := g39703
private theorem h62_63 : Mixed 39709 39710 := r39709
private theorem h61_63 : Mixed 39704 39710 := mixed_join (b:=39709) h61_62 h62_63
private theorem h60_63 : Mixed 39703 39710 := mixed_join (b:=39704) h60_61 h61_63
private theorem h63_64 : Mixed 39710 39719 := g39709
private theorem h64_65 : Mixed 39719 39720 := r39719
private theorem h65_66 : Mixed 39720 39727 := g39719
private theorem h64_66 : Mixed 39719 39727 := mixed_join (b:=39720) h64_65 h65_66
private theorem h63_66 : Mixed 39710 39727 := mixed_join (b:=39719) h63_64 h64_66
private theorem h60_66 : Mixed 39703 39727 := mixed_join (b:=39710) h60_63 h63_66
private theorem h66_67 : Mixed 39727 39728 := r39727
private theorem h67_68 : Mixed 39728 39733 := g39727
private theorem h68_69 : Mixed 39733 39734 := r39733
private theorem h67_69 : Mixed 39728 39734 := mixed_join (b:=39733) h67_68 h68_69
private theorem h66_69 : Mixed 39727 39734 := mixed_join (b:=39728) h66_67 h67_69
private theorem h69_70 : Mixed 39734 39749 := g39733
private theorem h70_71 : Mixed 39749 39750 := r39749
private theorem h71_72 : Mixed 39750 39761 := g39749
private theorem h70_72 : Mixed 39749 39761 := mixed_join (b:=39750) h70_71 h71_72
private theorem h69_72 : Mixed 39734 39761 := mixed_join (b:=39749) h69_70 h70_72
private theorem h66_72 : Mixed 39727 39761 := mixed_join (b:=39734) h66_69 h69_72
private theorem h60_72 : Mixed 39703 39761 := mixed_join (b:=39727) h60_66 h66_72
private theorem h48_72 : Mixed 39623 39761 := mixed_join (b:=39703) h48_60 h60_72
private theorem h72_73 : Mixed 39761 39762 := r39761
private theorem h73_74 : Mixed 39762 39769 := g39761
private theorem h74_75 : Mixed 39769 39770 := r39769
private theorem h73_75 : Mixed 39762 39770 := mixed_join (b:=39769) h73_74 h74_75
private theorem h72_75 : Mixed 39761 39770 := mixed_join (b:=39762) h72_73 h73_75
private theorem h75_76 : Mixed 39770 39779 := g39769
private theorem h76_77 : Mixed 39779 39780 := r39779
private theorem h77_78 : Mixed 39780 39791 := g39779
private theorem h76_78 : Mixed 39779 39791 := mixed_join (b:=39780) h76_77 h77_78
private theorem h75_78 : Mixed 39770 39791 := mixed_join (b:=39779) h75_76 h76_78
private theorem h72_78 : Mixed 39761 39791 := mixed_join (b:=39770) h72_75 h75_78
private theorem h78_79 : Mixed 39791 39792 := r39791
private theorem h79_80 : Mixed 39792 39799 := g39791
private theorem h80_81 : Mixed 39799 39800 := r39799
private theorem h79_81 : Mixed 39792 39800 := mixed_join (b:=39799) h79_80 h80_81
private theorem h78_81 : Mixed 39791 39800 := mixed_join (b:=39792) h78_79 h79_81
private theorem h81_82 : Mixed 39800 39821 := g39799
private theorem h82_83 : Mixed 39821 39822 := r39821
private theorem h83_84 : Mixed 39822 39827 := g39821
private theorem h82_84 : Mixed 39821 39827 := mixed_join (b:=39822) h82_83 h83_84
private theorem h81_84 : Mixed 39800 39827 := mixed_join (b:=39821) h81_82 h82_84
private theorem h78_84 : Mixed 39791 39827 := mixed_join (b:=39800) h78_81 h81_84
private theorem h72_84 : Mixed 39761 39827 := mixed_join (b:=39791) h72_78 h78_84
private theorem h84_85 : Mixed 39827 39828 := r39827
private theorem h85_86 : Mixed 39828 39829 := g39827
private theorem h86_87 : Mixed 39829 39830 := r39829
private theorem h85_87 : Mixed 39828 39830 := mixed_join (b:=39829) h85_86 h86_87
private theorem h84_87 : Mixed 39827 39830 := mixed_join (b:=39828) h84_85 h85_87
private theorem h87_88 : Mixed 39830 39839 := g39829
private theorem h88_89 : Mixed 39839 39840 := r39839
private theorem h89_90 : Mixed 39840 39841 := g39839
private theorem h88_90 : Mixed 39839 39841 := mixed_join (b:=39840) h88_89 h89_90
private theorem h87_90 : Mixed 39830 39841 := mixed_join (b:=39839) h87_88 h88_90
private theorem h84_90 : Mixed 39827 39841 := mixed_join (b:=39830) h84_87 h87_90
private theorem h90_91 : Mixed 39841 39842 := r39841
private theorem h91_92 : Mixed 39842 39847 := g39841
private theorem h92_93 : Mixed 39847 39848 := r39847
private theorem h91_93 : Mixed 39842 39848 := mixed_join (b:=39847) h91_92 h92_93
private theorem h90_93 : Mixed 39841 39848 := mixed_join (b:=39842) h90_91 h91_93
private theorem h93_94 : Mixed 39848 39857 := g39847
private theorem h94_95 : Mixed 39857 39858 := r39857
private theorem h95_96 : Mixed 39858 39863 := g39857
private theorem h94_96 : Mixed 39857 39863 := mixed_join (b:=39858) h94_95 h95_96
private theorem h93_96 : Mixed 39848 39863 := mixed_join (b:=39857) h93_94 h94_96
private theorem h90_96 : Mixed 39841 39863 := mixed_join (b:=39848) h90_93 h93_96
private theorem h84_96 : Mixed 39827 39863 := mixed_join (b:=39841) h84_90 h90_96
private theorem h72_96 : Mixed 39761 39863 := mixed_join (b:=39827) h72_84 h84_96
private theorem h48_96 : Mixed 39623 39863 := mixed_join (b:=39761) h48_72 h72_96
private theorem h0_96 : Mixed 39367 39863 := mixed_join (b:=39623) h0_48 h48_96
public theorem rows : Mixed 39367 39863 := h0_96
end ButheNumeric.Rect.RectGroup088
