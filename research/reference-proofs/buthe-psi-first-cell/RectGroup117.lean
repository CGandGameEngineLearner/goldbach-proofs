module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup117
private theorem s54361x0_1 : Sum (candidate 54361) 1 177 414 := checked (by decide +kernel)
private theorem p54361x0_1 : Sum (page 54361) 0 32 16898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54361x1_2 : Sum (page 54361) 32 32 (-13700) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54361x0_2 : Sum (page 54361) 0 64 3198 := join (a:=0) (n:=32) (m:=32) (z:=16898) (w:=(-13700)) p54361x0_1 p54361x1_2
private theorem p54361x2_3 : Sum (page 54361) 64 32 (-17345) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54361x3_4 : Sum (page 54361) 96 5 10548 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54361x2_4 : Sum (page 54361) 64 37 (-6797) := join (a:=64) (n:=32) (m:=5) (z:=(-17345)) (w:=10548) p54361x2_3 p54361x3_4
private theorem p54361x0_4 : Sum (page 54361) 0 101 (-3599) := join (a:=0) (n:=64) (m:=37) (z:=3198) (w:=(-6797)) p54361x0_2 p54361x2_4
private theorem r54361 : Mixed 54361 54362 := rect_one (certify (K:=177) (blocks:=101) (s:=414) (t:=(-3599)) (by decide +kernel) s54361x0_1 p54361x0_4 (by decide +kernel))
private theorem g54361 : Mixed 54362 54367 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s54367x0_1 : Sum (candidate 54367) 1 177 356 := checked (by decide +kernel)
private theorem p54367x0_1 : Sum (page 54367) 0 32 16884 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54367x1_2 : Sum (page 54367) 32 32 (-13647) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54367x0_2 : Sum (page 54367) 0 64 3237 := join (a:=0) (n:=32) (m:=32) (z:=16884) (w:=(-13647)) p54367x0_1 p54367x1_2
private theorem p54367x2_3 : Sum (page 54367) 64 32 (-17335) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54367x3_4 : Sum (page 54367) 96 5 10557 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54367x2_4 : Sum (page 54367) 64 37 (-6778) := join (a:=64) (n:=32) (m:=5) (z:=(-17335)) (w:=10557) p54367x2_3 p54367x3_4
private theorem p54367x0_4 : Sum (page 54367) 0 101 (-3541) := join (a:=0) (n:=64) (m:=37) (z:=3237) (w:=(-6778)) p54367x0_2 p54367x2_4
private theorem r54367 : Mixed 54367 54368 := rect_one (certify (K:=177) (blocks:=101) (s:=356) (t:=(-3541)) (by decide +kernel) s54367x0_1 p54367x0_4 (by decide +kernel))
private theorem g54367 : Mixed 54368 54371 := from_sparse (skip_interval (n:=3) (w:=0x81220) (by decide +kernel))
private theorem s54371x0_1 : Sum (candidate 54371) 1 177 387 := checked (by decide +kernel)
private theorem p54371x0_1 : Sum (page 54371) 0 32 16877 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54371x1_2 : Sum (page 54371) 32 32 (-13617) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54371x0_2 : Sum (page 54371) 0 64 3260 := join (a:=0) (n:=32) (m:=32) (z:=16877) (w:=(-13617)) p54371x0_1 p54371x1_2
private theorem p54371x2_3 : Sum (page 54371) 64 32 (-17379) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54371x3_4 : Sum (page 54371) 96 5 10547 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54371x2_4 : Sum (page 54371) 64 37 (-6832) := join (a:=64) (n:=32) (m:=5) (z:=(-17379)) (w:=10547) p54371x2_3 p54371x3_4
private theorem p54371x0_4 : Sum (page 54371) 0 101 (-3572) := join (a:=0) (n:=64) (m:=37) (z:=3260) (w:=(-6832)) p54371x0_2 p54371x2_4
private theorem r54371 : Mixed 54371 54372 := rect_one (certify (K:=177) (blocks:=101) (s:=387) (t:=(-3572)) (by decide +kernel) s54371x0_1 p54371x0_4 (by decide +kernel))
private theorem g54371 : Mixed 54372 54377 := from_sparse (skip_interval (n:=5) (w:=0x8018081604) (by decide +kernel))
private theorem s54377x0_1 : Sum (candidate 54377) 1 177 374 := checked (by decide +kernel)
private theorem p54377x0_1 : Sum (page 54377) 0 32 16918 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54377x1_2 : Sum (page 54377) 32 32 (-13656) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54377x0_2 : Sum (page 54377) 0 64 3262 := join (a:=0) (n:=32) (m:=32) (z:=16918) (w:=(-13656)) p54377x0_1 p54377x1_2
private theorem p54377x2_3 : Sum (page 54377) 64 32 (-17374) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54377x3_4 : Sum (page 54377) 96 5 10553 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54377x2_4 : Sum (page 54377) 64 37 (-6821) := join (a:=64) (n:=32) (m:=5) (z:=(-17374)) (w:=10553) p54377x2_3 p54377x3_4
private theorem p54377x0_4 : Sum (page 54377) 0 101 (-3559) := join (a:=0) (n:=64) (m:=37) (z:=3262) (w:=(-6821)) p54377x0_2 p54377x2_4
private theorem r54377 : Mixed 54377 54378 := rect_one (certify (K:=177) (blocks:=101) (s:=374) (t:=(-3559)) (by decide +kernel) s54377x0_1 p54377x0_4 (by decide +kernel))
private theorem g54377 : Mixed 54378 54401 := from_sparse (skip_interval (n:=23) (w:=0x2000602038100a0201820da02448101202028400e02018101a02) (by decide +kernel))
private theorem s54401x0_1 : Sum (candidate 54401) 1 177 258 := checked (by decide +kernel)
private theorem p54401x0_1 : Sum (page 54401) 0 32 16935 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54401x1_2 : Sum (page 54401) 32 32 (-13604) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54401x0_2 : Sum (page 54401) 0 64 3331 := join (a:=0) (n:=32) (m:=32) (z:=16935) (w:=(-13604)) p54401x0_1 p54401x1_2
private theorem p54401x2_3 : Sum (page 54401) 64 32 (-17344) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54401x3_4 : Sum (page 54401) 96 5 10570 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54401x2_4 : Sum (page 54401) 64 37 (-6774) := join (a:=64) (n:=32) (m:=5) (z:=(-17344)) (w:=10570) p54401x2_3 p54401x3_4
private theorem p54401x0_4 : Sum (page 54401) 0 101 (-3443) := join (a:=0) (n:=64) (m:=37) (z:=3331) (w:=(-6774)) p54401x0_2 p54401x2_4
private theorem r54401 : Mixed 54401 54402 := rect_one (certify (K:=177) (blocks:=101) (s:=258) (t:=(-3443)) (by decide +kernel) s54401x0_1 p54401x0_4 (by decide +kernel))
private theorem g54401 : Mixed 54402 54403 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s54403x0_1 : Sum (candidate 54403) 1 177 257 := checked (by decide +kernel)
private theorem p54403x0_1 : Sum (page 54403) 0 32 16909 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54403x1_2 : Sum (page 54403) 32 32 (-13596) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54403x0_2 : Sum (page 54403) 0 64 3313 := join (a:=0) (n:=32) (m:=32) (z:=16909) (w:=(-13596)) p54403x0_1 p54403x1_2
private theorem p54403x2_3 : Sum (page 54403) 64 32 (-17321) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54403x3_4 : Sum (page 54403) 96 5 10566 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54403x2_4 : Sum (page 54403) 64 37 (-6755) := join (a:=64) (n:=32) (m:=5) (z:=(-17321)) (w:=10566) p54403x2_3 p54403x3_4
private theorem p54403x0_4 : Sum (page 54403) 0 101 (-3442) := join (a:=0) (n:=64) (m:=37) (z:=3313) (w:=(-6755)) p54403x0_2 p54403x2_4
private theorem r54403 : Mixed 54403 54404 := rect_one (certify (K:=177) (blocks:=101) (s:=257) (t:=(-3442)) (by decide +kernel) s54403x0_1 p54403x0_4 (by decide +kernel))
private theorem g54403 : Mixed 54404 54409 := from_sparse (skip_interval (n:=5) (w:=0x8148083604) (by decide +kernel))
private theorem s54409x0_1 : Sum (candidate 54409) 1 177 302 := checked (by decide +kernel)
private theorem p54409x0_1 : Sum (page 54409) 0 32 16898 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54409x1_2 : Sum (page 54409) 32 32 (-13619) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54409x0_2 : Sum (page 54409) 0 64 3279 := join (a:=0) (n:=32) (m:=32) (z:=16898) (w:=(-13619)) p54409x0_1 p54409x1_2
private theorem p54409x2_3 : Sum (page 54409) 64 32 (-17321) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54409x3_4 : Sum (page 54409) 96 5 10555 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54409x2_4 : Sum (page 54409) 64 37 (-6766) := join (a:=64) (n:=32) (m:=5) (z:=(-17321)) (w:=10555) p54409x2_3 p54409x3_4
private theorem p54409x0_4 : Sum (page 54409) 0 101 (-3487) := join (a:=0) (n:=64) (m:=37) (z:=3279) (w:=(-6766)) p54409x0_2 p54409x2_4
private theorem r54409 : Mixed 54409 54410 := rect_one (certify (K:=177) (blocks:=101) (s:=302) (t:=(-3487)) (by decide +kernel) s54409x0_1 p54409x0_4 (by decide +kernel))
private theorem g54409 : Mixed 54410 54413 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s54413x0_1 : Sum (candidate 54413) 1 177 306 := checked (by decide +kernel)
private theorem p54413x0_1 : Sum (page 54413) 0 32 16907 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54413x1_2 : Sum (page 54413) 32 32 (-13624) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54413x0_2 : Sum (page 54413) 0 64 3283 := join (a:=0) (n:=32) (m:=32) (z:=16907) (w:=(-13624)) p54413x0_1 p54413x1_2
private theorem p54413x2_3 : Sum (page 54413) 64 32 (-17337) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54413x3_4 : Sum (page 54413) 96 5 10563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54413x2_4 : Sum (page 54413) 64 37 (-6774) := join (a:=64) (n:=32) (m:=5) (z:=(-17337)) (w:=10563) p54413x2_3 p54413x3_4
private theorem p54413x0_4 : Sum (page 54413) 0 101 (-3491) := join (a:=0) (n:=64) (m:=37) (z:=3283) (w:=(-6774)) p54413x0_2 p54413x2_4
private theorem r54413 : Mixed 54413 54414 := rect_one (certify (K:=177) (blocks:=101) (s:=306) (t:=(-3491)) (by decide +kernel) s54413x0_1 p54413x0_4 (by decide +kernel))
private theorem g54413 : Mixed 54414 54419 := from_sparse (skip_interval (n:=5) (w:=0x2018400a02) (by decide +kernel))
private theorem s54419x0_1 : Sum (candidate 54419) 1 177 281 := checked (by decide +kernel)
private theorem p54419x0_1 : Sum (page 54419) 0 32 16893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54419x1_2 : Sum (page 54419) 32 32 (-13584) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54419x0_2 : Sum (page 54419) 0 64 3309 := join (a:=0) (n:=32) (m:=32) (z:=16893) (w:=(-13584)) p54419x0_1 p54419x1_2
private theorem p54419x2_3 : Sum (page 54419) 64 32 (-17334) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54419x3_4 : Sum (page 54419) 96 5 10559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54419x2_4 : Sum (page 54419) 64 37 (-6775) := join (a:=64) (n:=32) (m:=5) (z:=(-17334)) (w:=10559) p54419x2_3 p54419x3_4
private theorem p54419x0_4 : Sum (page 54419) 0 101 (-3466) := join (a:=0) (n:=64) (m:=37) (z:=3309) (w:=(-6775)) p54419x0_2 p54419x2_4
private theorem r54419 : Mixed 54419 54420 := rect_one (certify (K:=177) (blocks:=101) (s:=281) (t:=(-3466)) (by decide +kernel) s54419x0_1 p54419x0_4 (by decide +kernel))
private theorem g54419 : Mixed 54420 54421 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s54421x0_1 : Sum (candidate 54421) 1 177 296 := checked (by decide +kernel)
private theorem p54421x0_1 : Sum (page 54421) 0 32 16914 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54421x1_2 : Sum (page 54421) 32 32 (-13615) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54421x0_2 : Sum (page 54421) 0 64 3299 := join (a:=0) (n:=32) (m:=32) (z:=16914) (w:=(-13615)) p54421x0_1 p54421x1_2
private theorem p54421x2_3 : Sum (page 54421) 64 32 (-17339) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54421x3_4 : Sum (page 54421) 96 5 10559 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54421x2_4 : Sum (page 54421) 64 37 (-6780) := join (a:=64) (n:=32) (m:=5) (z:=(-17339)) (w:=10559) p54421x2_3 p54421x3_4
private theorem p54421x0_4 : Sum (page 54421) 0 101 (-3481) := join (a:=0) (n:=64) (m:=37) (z:=3299) (w:=(-6780)) p54421x0_2 p54421x2_4
private theorem r54421 : Mixed 54421 54422 := rect_one (certify (K:=177) (blocks:=101) (s:=296) (t:=(-3481)) (by decide +kernel) s54421x0_1 p54421x0_4 (by decide +kernel))
private theorem g54421 : Mixed 54422 54437 := from_sparse (skip_interval (n:=15) (w:=0x1006020e8801a02018104a020c8201202) (by decide +kernel))
private theorem s54437x0_1 : Sum (candidate 54437) 1 177 282 := checked (by decide +kernel)
private theorem p54437x0_1 : Sum (page 54437) 0 32 16938 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54437x1_2 : Sum (page 54437) 32 32 (-13642) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54437x0_2 : Sum (page 54437) 0 64 3296 := join (a:=0) (n:=32) (m:=32) (z:=16938) (w:=(-13642)) p54437x0_1 p54437x1_2
private theorem p54437x2_3 : Sum (page 54437) 64 32 (-17334) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54437x3_4 : Sum (page 54437) 96 5 10571 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54437x2_4 : Sum (page 54437) 64 37 (-6763) := join (a:=64) (n:=32) (m:=5) (z:=(-17334)) (w:=10571) p54437x2_3 p54437x3_4
private theorem p54437x0_4 : Sum (page 54437) 0 101 (-3467) := join (a:=0) (n:=64) (m:=37) (z:=3296) (w:=(-6763)) p54437x0_2 p54437x2_4
private theorem r54437 : Mixed 54437 54438 := rect_one (certify (K:=177) (blocks:=101) (s:=282) (t:=(-3467)) (by decide +kernel) s54437x0_1 p54437x0_4 (by decide +kernel))
private theorem g54437 : Mixed 54438 54443 := from_sparse (skip_interval (n:=5) (w:=0x2048206202) (by decide +kernel))
private theorem s54443x0_1 : Sum (candidate 54443) 1 177 312 := checked (by decide +kernel)
private theorem p54443x0_1 : Sum (page 54443) 0 32 16903 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54443x1_2 : Sum (page 54443) 32 32 (-13620) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54443x0_2 : Sum (page 54443) 0 64 3283 := join (a:=0) (n:=32) (m:=32) (z:=16903) (w:=(-13620)) p54443x0_1 p54443x1_2
private theorem p54443x2_3 : Sum (page 54443) 64 32 (-17355) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54443x3_4 : Sum (page 54443) 96 5 10575 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54443x2_4 : Sum (page 54443) 64 37 (-6780) := join (a:=64) (n:=32) (m:=5) (z:=(-17355)) (w:=10575) p54443x2_3 p54443x3_4
private theorem p54443x0_4 : Sum (page 54443) 0 101 (-3497) := join (a:=0) (n:=64) (m:=37) (z:=3283) (w:=(-6780)) p54443x0_2 p54443x2_4
private theorem r54443 : Mixed 54443 54444 := rect_one (certify (K:=177) (blocks:=101) (s:=312) (t:=(-3497)) (by decide +kernel) s54443x0_1 p54443x0_4 (by decide +kernel))
private theorem g54443 : Mixed 54444 54449 := from_sparse (skip_interval (n:=5) (w:=0x10018080a04) (by decide +kernel))
private theorem s54449x0_1 : Sum (candidate 54449) 1 177 341 := checked (by decide +kernel)
private theorem p54449x0_1 : Sum (page 54449) 0 32 16863 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54449x1_2 : Sum (page 54449) 32 32 (-13607) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54449x0_2 : Sum (page 54449) 0 64 3256 := join (a:=0) (n:=32) (m:=32) (z:=16863) (w:=(-13607)) p54449x0_1 p54449x1_2
private theorem p54449x2_3 : Sum (page 54449) 64 32 (-17353) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54449x3_4 : Sum (page 54449) 96 5 10571 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54449x2_4 : Sum (page 54449) 64 37 (-6782) := join (a:=64) (n:=32) (m:=5) (z:=(-17353)) (w:=10571) p54449x2_3 p54449x3_4
private theorem p54449x0_4 : Sum (page 54449) 0 101 (-3526) := join (a:=0) (n:=64) (m:=37) (z:=3256) (w:=(-6782)) p54449x0_2 p54449x2_4
private theorem r54449 : Mixed 54449 54450 := rect_one (certify (K:=177) (blocks:=101) (s:=341) (t:=(-3526)) (by decide +kernel) s54449x0_1 p54449x0_4 (by decide +kernel))
private theorem g54449 : Mixed 54450 54469 := from_sparse (skip_interval (n:=19) (w:=0x100e0201900d602058103602068200a02018102202) (by decide +kernel))
private theorem s54469x0_1 : Sum (candidate 54469) 1 177 336 := checked (by decide +kernel)
private theorem p54469x0_1 : Sum (page 54469) 0 32 16878 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54469x1_2 : Sum (page 54469) 32 32 (-13635) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54469x0_2 : Sum (page 54469) 0 64 3243 := join (a:=0) (n:=32) (m:=32) (z:=16878) (w:=(-13635)) p54469x0_1 p54469x1_2
private theorem p54469x2_3 : Sum (page 54469) 64 32 (-17356) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54469x3_4 : Sum (page 54469) 96 5 10592 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54469x2_4 : Sum (page 54469) 64 37 (-6764) := join (a:=64) (n:=32) (m:=5) (z:=(-17356)) (w:=10592) p54469x2_3 p54469x3_4
private theorem p54469x0_4 : Sum (page 54469) 0 101 (-3521) := join (a:=0) (n:=64) (m:=37) (z:=3243) (w:=(-6764)) p54469x0_2 p54469x2_4
private theorem r54469 : Mixed 54469 54470 := rect_one (certify (K:=177) (blocks:=101) (s:=336) (t:=(-3521)) (by decide +kernel) s54469x0_1 p54469x0_4 (by decide +kernel))
private theorem g54469 : Mixed 54470 54493 := from_sparse (skip_interval (n:=23) (w:=0x103a0201820ce02028100602038413a02048103202098200602) (by decide +kernel))
private theorem s54493x0_1 : Sum (candidate 54493) 1 177 360 := checked (by decide +kernel)
private theorem p54493x0_1 : Sum (page 54493) 0 32 16897 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54493x1_2 : Sum (page 54493) 32 32 (-13647) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54493x0_2 : Sum (page 54493) 0 64 3250 := join (a:=0) (n:=32) (m:=32) (z:=16897) (w:=(-13647)) p54493x0_1 p54493x1_2
private theorem p54493x2_3 : Sum (page 54493) 64 32 (-17370) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54493x3_4 : Sum (page 54493) 96 5 10575 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54493x2_4 : Sum (page 54493) 64 37 (-6795) := join (a:=64) (n:=32) (m:=5) (z:=(-17370)) (w:=10575) p54493x2_3 p54493x3_4
private theorem p54493x0_4 : Sum (page 54493) 0 101 (-3545) := join (a:=0) (n:=64) (m:=37) (z:=3250) (w:=(-6795)) p54493x0_2 p54493x2_4
private theorem r54493 : Mixed 54493 54494 := rect_one (certify (K:=177) (blocks:=101) (s:=360) (t:=(-3545)) (by decide +kernel) s54493x0_1 p54493x0_4 (by decide +kernel))
private theorem g54493 : Mixed 54494 54497 := from_sparse (skip_interval (n:=3) (w:=0x801202) (by decide +kernel))
private theorem s54497x0_1 : Sum (candidate 54497) 1 177 327 := checked (by decide +kernel)
private theorem p54497x0_1 : Sum (page 54497) 0 32 16889 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54497x1_2 : Sum (page 54497) 32 32 (-13608) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54497x0_2 : Sum (page 54497) 0 64 3281 := join (a:=0) (n:=32) (m:=32) (z:=16889) (w:=(-13608)) p54497x0_1 p54497x1_2
private theorem p54497x2_3 : Sum (page 54497) 64 32 (-17371) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54497x3_4 : Sum (page 54497) 96 5 10578 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54497x2_4 : Sum (page 54497) 64 37 (-6793) := join (a:=64) (n:=32) (m:=5) (z:=(-17371)) (w:=10578) p54497x2_3 p54497x3_4
private theorem p54497x0_4 : Sum (page 54497) 0 101 (-3512) := join (a:=0) (n:=64) (m:=37) (z:=3281) (w:=(-6793)) p54497x0_2 p54497x2_4
private theorem r54497 : Mixed 54497 54498 := rect_one (certify (K:=177) (blocks:=101) (s:=327) (t:=(-3512)) (by decide +kernel) s54497x0_1 p54497x0_4 (by decide +kernel))
private theorem g54497 : Mixed 54498 54499 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s54499x0_1 : Sum (candidate 54499) 1 177 314 := checked (by decide +kernel)
private theorem p54499x0_1 : Sum (page 54499) 0 32 16893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54499x1_2 : Sum (page 54499) 32 32 (-13619) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54499x0_2 : Sum (page 54499) 0 64 3274 := join (a:=0) (n:=32) (m:=32) (z:=16893) (w:=(-13619)) p54499x0_1 p54499x1_2
private theorem p54499x2_3 : Sum (page 54499) 64 32 (-17353) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54499x3_4 : Sum (page 54499) 96 5 10580 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54499x2_4 : Sum (page 54499) 64 37 (-6773) := join (a:=64) (n:=32) (m:=5) (z:=(-17353)) (w:=10580) p54499x2_3 p54499x3_4
private theorem p54499x0_4 : Sum (page 54499) 0 101 (-3499) := join (a:=0) (n:=64) (m:=37) (z:=3274) (w:=(-6773)) p54499x0_2 p54499x2_4
private theorem r54499 : Mixed 54499 54500 := rect_one (certify (K:=177) (blocks:=101) (s:=314) (t:=(-3499)) (by decide +kernel) s54499x0_1 p54499x0_4 (by decide +kernel))
private theorem g54499 : Mixed 54500 54503 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s54503x0_1 : Sum (candidate 54503) 1 177 329 := checked (by decide +kernel)
private theorem p54503x0_1 : Sum (page 54503) 0 32 16869 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54503x1_2 : Sum (page 54503) 32 32 (-13602) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54503x0_2 : Sum (page 54503) 0 64 3267 := join (a:=0) (n:=32) (m:=32) (z:=16869) (w:=(-13602)) p54503x0_1 p54503x1_2
private theorem p54503x2_3 : Sum (page 54503) 64 32 (-17363) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54503x3_4 : Sum (page 54503) 96 5 10582 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54503x2_4 : Sum (page 54503) 64 37 (-6781) := join (a:=64) (n:=32) (m:=5) (z:=(-17363)) (w:=10582) p54503x2_3 p54503x3_4
private theorem p54503x0_4 : Sum (page 54503) 0 101 (-3514) := join (a:=0) (n:=64) (m:=37) (z:=3267) (w:=(-6781)) p54503x0_2 p54503x2_4
private theorem r54503 : Mixed 54503 54504 := rect_one (certify (K:=177) (blocks:=101) (s:=329) (t:=(-3514)) (by decide +kernel) s54503x0_1 p54503x0_4 (by decide +kernel))
private theorem g54503 : Mixed 54504 54517 := from_sparse (skip_interval (n:=13) (w:=0x402808a2104b8080e04018080a08) (by decide +kernel))
private theorem s54517x0_1 : Sum (candidate 54517) 1 177 327 := checked (by decide +kernel)
private theorem p54517x0_1 : Sum (page 54517) 0 32 16852 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54517x1_2 : Sum (page 54517) 32 32 (-13569) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54517x0_2 : Sum (page 54517) 0 64 3283 := join (a:=0) (n:=32) (m:=32) (z:=16852) (w:=(-13569)) p54517x0_1 p54517x1_2
private theorem p54517x2_3 : Sum (page 54517) 64 32 (-17365) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54517x3_4 : Sum (page 54517) 96 5 10570 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54517x2_4 : Sum (page 54517) 64 37 (-6795) := join (a:=64) (n:=32) (m:=5) (z:=(-17365)) (w:=10570) p54517x2_3 p54517x3_4
private theorem p54517x0_4 : Sum (page 54517) 0 101 (-3512) := join (a:=0) (n:=64) (m:=37) (z:=3283) (w:=(-6795)) p54517x0_2 p54517x2_4
private theorem r54517 : Mixed 54517 54518 := rect_one (certify (K:=177) (blocks:=101) (s:=327) (t:=(-3512)) (by decide +kernel) s54517x0_1 p54517x0_4 (by decide +kernel))
private theorem g54517 : Mixed 54518 54521 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s54521x0_1 : Sum (candidate 54521) 1 177 315 := checked (by decide +kernel)
private theorem p54521x0_1 : Sum (page 54521) 0 32 16824 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54521x1_2 : Sum (page 54521) 32 32 (-13560) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54521x0_2 : Sum (page 54521) 0 64 3264 := join (a:=0) (n:=32) (m:=32) (z:=16824) (w:=(-13560)) p54521x0_1 p54521x1_2
private theorem p54521x2_3 : Sum (page 54521) 64 32 (-17333) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54521x3_4 : Sum (page 54521) 96 5 10569 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54521x2_4 : Sum (page 54521) 64 37 (-6764) := join (a:=64) (n:=32) (m:=5) (z:=(-17333)) (w:=10569) p54521x2_3 p54521x3_4
private theorem p54521x0_4 : Sum (page 54521) 0 101 (-3500) := join (a:=0) (n:=64) (m:=37) (z:=3264) (w:=(-6764)) p54521x0_2 p54521x2_4
private theorem r54521 : Mixed 54521 54522 := rect_one (certify (K:=177) (blocks:=101) (s:=315) (t:=(-3500)) (by decide +kernel) s54521x0_1 p54521x0_4 (by decide +kernel))
private theorem g54521 : Mixed 54522 54539 := from_sparse (skip_interval (n:=17) (w:=0x2018200a020b81012020fb541602018100e02) (by decide +kernel))
private theorem s54539x0_1 : Sum (candidate 54539) 1 177 357 := checked (by decide +kernel)
private theorem p54539x0_1 : Sum (page 54539) 0 32 16852 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54539x1_2 : Sum (page 54539) 32 32 (-13604) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54539x0_2 : Sum (page 54539) 0 64 3248 := join (a:=0) (n:=32) (m:=32) (z:=16852) (w:=(-13604)) p54539x0_1 p54539x1_2
private theorem p54539x2_3 : Sum (page 54539) 64 32 (-17367) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54539x3_4 : Sum (page 54539) 96 5 10577 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54539x2_4 : Sum (page 54539) 64 37 (-6790) := join (a:=64) (n:=32) (m:=5) (z:=(-17367)) (w:=10577) p54539x2_3 p54539x3_4
private theorem p54539x0_4 : Sum (page 54539) 0 101 (-3542) := join (a:=0) (n:=64) (m:=37) (z:=3248) (w:=(-6790)) p54539x0_2 p54539x2_4
private theorem r54539 : Mixed 54539 54540 := rect_one (certify (K:=177) (blocks:=101) (s:=357) (t:=(-3542)) (by decide +kernel) s54539x0_1 p54539x0_4 (by decide +kernel))
private theorem g54539 : Mixed 54540 54541 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s54541x0_1 : Sum (candidate 54541) 1 177 370 := checked (by decide +kernel)
private theorem p54541x0_1 : Sum (page 54541) 0 32 16866 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54541x1_2 : Sum (page 54541) 32 32 (-13616) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54541x0_2 : Sum (page 54541) 0 64 3250 := join (a:=0) (n:=32) (m:=32) (z:=16866) (w:=(-13616)) p54541x0_1 p54541x1_2
private theorem p54541x2_3 : Sum (page 54541) 64 32 (-17382) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54541x3_4 : Sum (page 54541) 96 5 10577 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54541x2_4 : Sum (page 54541) 64 37 (-6805) := join (a:=64) (n:=32) (m:=5) (z:=(-17382)) (w:=10577) p54541x2_3 p54541x3_4
private theorem p54541x0_4 : Sum (page 54541) 0 101 (-3555) := join (a:=0) (n:=64) (m:=37) (z:=3250) (w:=(-6805)) p54541x0_2 p54541x2_4
private theorem r54541 : Mixed 54541 54542 := rect_one (certify (K:=177) (blocks:=101) (s:=370) (t:=(-3555)) (by decide +kernel) s54541x0_1 p54541x0_4 (by decide +kernel))
private theorem g54541 : Mixed 54542 54547 := from_sparse (skip_interval (n:=5) (w:=0x2028400602) (by decide +kernel))
private theorem s54547x0_1 : Sum (candidate 54547) 1 177 375 := checked (by decide +kernel)
private theorem p54547x0_1 : Sum (page 54547) 0 32 16881 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54547x1_2 : Sum (page 54547) 32 32 (-13612) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54547x0_2 : Sum (page 54547) 0 64 3269 := join (a:=0) (n:=32) (m:=32) (z:=16881) (w:=(-13612)) p54547x0_1 p54547x1_2
private theorem p54547x2_3 : Sum (page 54547) 64 32 (-17400) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54547x3_4 : Sum (page 54547) 96 5 10571 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54547x2_4 : Sum (page 54547) 64 37 (-6829) := join (a:=64) (n:=32) (m:=5) (z:=(-17400)) (w:=10571) p54547x2_3 p54547x3_4
private theorem p54547x0_4 : Sum (page 54547) 0 101 (-3560) := join (a:=0) (n:=64) (m:=37) (z:=3269) (w:=(-6829)) p54547x0_2 p54547x2_4
private theorem r54547 : Mixed 54547 54548 := rect_one (certify (K:=177) (blocks:=101) (s:=375) (t:=(-3560)) (by decide +kernel) s54547x0_1 p54547x0_4 (by decide +kernel))
private theorem g54547 : Mixed 54548 54559 := from_sparse (skip_interval (n:=11) (w:=0x8b204018082208038081204) (by decide +kernel))
private theorem s54559x0_1 : Sum (candidate 54559) 1 177 307 := checked (by decide +kernel)
private theorem p54559x0_1 : Sum (page 54559) 0 32 16881 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54559x1_2 : Sum (page 54559) 32 32 (-13568) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54559x0_2 : Sum (page 54559) 0 64 3313 := join (a:=0) (n:=32) (m:=32) (z:=16881) (w:=(-13568)) p54559x0_1 p54559x1_2
private theorem p54559x2_3 : Sum (page 54559) 64 32 (-17378) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54559x3_4 : Sum (page 54559) 96 5 10573 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54559x2_4 : Sum (page 54559) 64 37 (-6805) := join (a:=64) (n:=32) (m:=5) (z:=(-17378)) (w:=10573) p54559x2_3 p54559x3_4
private theorem p54559x0_4 : Sum (page 54559) 0 101 (-3492) := join (a:=0) (n:=64) (m:=37) (z:=3313) (w:=(-6805)) p54559x0_2 p54559x2_4
private theorem r54559 : Mixed 54559 54560 := rect_one (certify (K:=177) (blocks:=101) (s:=307) (t:=(-3492)) (by decide +kernel) s54559x0_1 p54559x0_4 (by decide +kernel))
private theorem g54559 : Mixed 54560 54563 := from_sparse (skip_interval (n:=3) (w:=0x80620) (by decide +kernel))
private theorem s54563x0_1 : Sum (candidate 54563) 1 177 299 := checked (by decide +kernel)
private theorem p54563x0_1 : Sum (page 54563) 0 32 16879 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54563x1_2 : Sum (page 54563) 32 32 (-13567) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54563x0_2 : Sum (page 54563) 0 64 3312 := join (a:=0) (n:=32) (m:=32) (z:=16879) (w:=(-13567)) p54563x0_1 p54563x1_2
private theorem p54563x2_3 : Sum (page 54563) 64 32 (-17359) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54563x3_4 : Sum (page 54563) 96 5 10563 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54563x2_4 : Sum (page 54563) 64 37 (-6796) := join (a:=64) (n:=32) (m:=5) (z:=(-17359)) (w:=10563) p54563x2_3 p54563x3_4
private theorem p54563x0_4 : Sum (page 54563) 0 101 (-3484) := join (a:=0) (n:=64) (m:=37) (z:=3312) (w:=(-6796)) p54563x0_2 p54563x2_4
private theorem r54563 : Mixed 54563 54564 := rect_one (certify (K:=177) (blocks:=101) (s:=299) (t:=(-3484)) (by decide +kernel) s54563x0_1 p54563x0_4 (by decide +kernel))
private theorem g54563 : Mixed 54564 54577 := from_sparse (skip_interval (n:=13) (w:=0x100c8080604148098a080d8080a04) (by decide +kernel))
private theorem s54577x0_1 : Sum (candidate 54577) 1 177 370 := checked (by decide +kernel)
private theorem p54577x0_1 : Sum (page 54577) 0 32 16858 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54577x1_2 : Sum (page 54577) 32 32 (-13607) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54577x0_2 : Sum (page 54577) 0 64 3251 := join (a:=0) (n:=32) (m:=32) (z:=16858) (w:=(-13607)) p54577x0_1 p54577x1_2
private theorem p54577x2_3 : Sum (page 54577) 64 32 (-17330) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54577x3_4 : Sum (page 54577) 96 5 10524 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54577x2_4 : Sum (page 54577) 64 37 (-6806) := join (a:=64) (n:=32) (m:=5) (z:=(-17330)) (w:=10524) p54577x2_3 p54577x3_4
private theorem p54577x0_4 : Sum (page 54577) 0 101 (-3555) := join (a:=0) (n:=64) (m:=37) (z:=3251) (w:=(-6806)) p54577x0_2 p54577x2_4
private theorem r54577 : Mixed 54577 54578 := rect_one (certify (K:=177) (blocks:=101) (s:=370) (t:=(-3555)) (by decide +kernel) s54577x0_1 p54577x0_4 (by decide +kernel))
private theorem g54577 : Mixed 54578 54581 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s54581x0_1 : Sum (candidate 54581) 1 177 379 := checked (by decide +kernel)
private theorem p54581x0_1 : Sum (page 54581) 0 32 16867 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54581x1_2 : Sum (page 54581) 32 32 (-13617) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54581x0_2 : Sum (page 54581) 0 64 3250 := join (a:=0) (n:=32) (m:=32) (z:=16867) (w:=(-13617)) p54581x0_1 p54581x1_2
private theorem p54581x2_3 : Sum (page 54581) 64 32 (-17342) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54581x3_4 : Sum (page 54581) 96 5 10528 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54581x2_4 : Sum (page 54581) 64 37 (-6814) := join (a:=64) (n:=32) (m:=5) (z:=(-17342)) (w:=10528) p54581x2_3 p54581x3_4
private theorem p54581x0_4 : Sum (page 54581) 0 101 (-3564) := join (a:=0) (n:=64) (m:=37) (z:=3250) (w:=(-6814)) p54581x0_2 p54581x2_4
private theorem r54581 : Mixed 54581 54582 := rect_one (certify (K:=177) (blocks:=101) (s:=379) (t:=(-3564)) (by decide +kernel) s54581x0_1 p54581x0_4 (by decide +kernel))
private theorem g54581 : Mixed 54582 54583 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s54583x0_1 : Sum (candidate 54583) 1 177 427 := checked (by decide +kernel)
private theorem p54583x0_1 : Sum (page 54583) 0 32 16865 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54583x1_2 : Sum (page 54583) 32 32 (-13651) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54583x0_2 : Sum (page 54583) 0 64 3214 := join (a:=0) (n:=32) (m:=32) (z:=16865) (w:=(-13651)) p54583x0_1 p54583x1_2
private theorem p54583x2_3 : Sum (page 54583) 64 32 (-17353) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54583x3_4 : Sum (page 54583) 96 5 10527 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54583x2_4 : Sum (page 54583) 64 37 (-6826) := join (a:=64) (n:=32) (m:=5) (z:=(-17353)) (w:=10527) p54583x2_3 p54583x3_4
private theorem p54583x0_4 : Sum (page 54583) 0 101 (-3612) := join (a:=0) (n:=64) (m:=37) (z:=3214) (w:=(-6826)) p54583x0_2 p54583x2_4
private theorem r54583 : Mixed 54583 54584 := rect_one (certify (K:=177) (blocks:=101) (s:=427) (t:=(-3612)) (by decide +kernel) s54583x0_1 p54583x0_4 (by decide +kernel))
private theorem g54583 : Mixed 54584 54601 := from_sparse (skip_interval (n:=17) (w:=0x8238080604028080e40018089e04548081208) (by decide +kernel))
private theorem s54601x0_1 : Sum (candidate 54601) 1 177 391 := checked (by decide +kernel)
private theorem p54601x0_1 : Sum (page 54601) 0 32 16833 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54601x1_2 : Sum (page 54601) 32 32 (-13607) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54601x0_2 : Sum (page 54601) 0 64 3226 := join (a:=0) (n:=32) (m:=32) (z:=16833) (w:=(-13607)) p54601x0_1 p54601x1_2
private theorem p54601x2_3 : Sum (page 54601) 64 32 (-17326) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54601x3_4 : Sum (page 54601) 96 5 10524 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54601x2_4 : Sum (page 54601) 64 37 (-6802) := join (a:=64) (n:=32) (m:=5) (z:=(-17326)) (w:=10524) p54601x2_3 p54601x3_4
private theorem p54601x0_4 : Sum (page 54601) 0 101 (-3576) := join (a:=0) (n:=64) (m:=37) (z:=3226) (w:=(-6802)) p54601x0_2 p54601x2_4
private theorem r54601 : Mixed 54601 54602 := rect_one (certify (K:=177) (blocks:=101) (s:=391) (t:=(-3576)) (by decide +kernel) s54601x0_1 p54601x0_4 (by decide +kernel))
private theorem g54601 : Mixed 54602 54617 := from_sparse (skip_interval (n:=15) (w:=0x20060206810c202018400e02028101202) (by decide +kernel))
private theorem s54617x0_1 : Sum (candidate 54617) 1 177 378 := checked (by decide +kernel)
private theorem p54617x0_1 : Sum (page 54617) 0 32 16837 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54617x1_2 : Sum (page 54617) 32 32 (-13578) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54617x0_2 : Sum (page 54617) 0 64 3259 := join (a:=0) (n:=32) (m:=32) (z:=16837) (w:=(-13578)) p54617x0_1 p54617x1_2
private theorem p54617x2_3 : Sum (page 54617) 64 32 (-17349) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54617x3_4 : Sum (page 54617) 96 5 10527 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54617x2_4 : Sum (page 54617) 64 37 (-6822) := join (a:=64) (n:=32) (m:=5) (z:=(-17349)) (w:=10527) p54617x2_3 p54617x3_4
private theorem p54617x0_4 : Sum (page 54617) 0 101 (-3563) := join (a:=0) (n:=64) (m:=37) (z:=3259) (w:=(-6822)) p54617x0_2 p54617x2_4
private theorem r54617 : Mixed 54617 54618 := rect_one (certify (K:=177) (blocks:=101) (s:=378) (t:=(-3563)) (by decide +kernel) s54617x0_1 p54617x0_4 (by decide +kernel))
private theorem g54617 : Mixed 54618 54623 := from_sparse (skip_interval (n:=5) (w:=0x20d8118202) (by decide +kernel))
private theorem s54623x0_1 : Sum (candidate 54623) 1 177 383 := checked (by decide +kernel)
private theorem p54623x0_1 : Sum (page 54623) 0 32 16822 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54623x1_2 : Sum (page 54623) 32 32 (-13554) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54623x0_2 : Sum (page 54623) 0 64 3268 := join (a:=0) (n:=32) (m:=32) (z:=16822) (w:=(-13554)) p54623x0_1 p54623x1_2
private theorem p54623x2_3 : Sum (page 54623) 64 32 (-17367) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54623x3_4 : Sum (page 54623) 96 5 10531 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54623x2_4 : Sum (page 54623) 64 37 (-6836) := join (a:=64) (n:=32) (m:=5) (z:=(-17367)) (w:=10531) p54623x2_3 p54623x3_4
private theorem p54623x0_4 : Sum (page 54623) 0 101 (-3568) := join (a:=0) (n:=64) (m:=37) (z:=3268) (w:=(-6836)) p54623x0_2 p54623x2_4
private theorem r54623 : Mixed 54623 54624 := rect_one (certify (K:=177) (blocks:=101) (s:=383) (t:=(-3568)) (by decide +kernel) s54623x0_1 p54623x0_4 (by decide +kernel))
private theorem g54623 : Mixed 54624 54629 := from_sparse (skip_interval (n:=5) (w:=0x401808fa20) (by decide +kernel))
private theorem s54629x0_1 : Sum (candidate 54629) 1 176 410 := checked (by decide +kernel)
private theorem p54629x0_1 : Sum (page 54629) 0 32 16845 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54629x1_2 : Sum (page 54629) 32 32 (-13613) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54629x0_2 : Sum (page 54629) 0 64 3232 := join (a:=0) (n:=32) (m:=32) (z:=16845) (w:=(-13613)) p54629x0_1 p54629x1_2
private theorem p54629x2_3 : Sum (page 54629) 64 32 (-17336) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54629x3_4 : Sum (page 54629) 96 5 10527 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54629x2_4 : Sum (page 54629) 64 37 (-6809) := join (a:=64) (n:=32) (m:=5) (z:=(-17336)) (w:=10527) p54629x2_3 p54629x3_4
private theorem p54629x0_4 : Sum (page 54629) 0 101 (-3577) := join (a:=0) (n:=64) (m:=37) (z:=3232) (w:=(-6809)) p54629x0_2 p54629x2_4
private theorem r54629 : Mixed 54629 54630 := rect_one (certify (K:=176) (blocks:=101) (s:=410) (t:=(-3577)) (by decide +kernel) s54629x0_1 p54629x0_4 (by decide +kernel))
private theorem g54629 : Mixed 54630 54631 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s54631x0_1 : Sum (candidate 54631) 1 176 395 := checked (by decide +kernel)
private theorem p54631x0_1 : Sum (page 54631) 0 32 16862 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54631x1_2 : Sum (page 54631) 32 32 (-13617) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54631x0_2 : Sum (page 54631) 0 64 3245 := join (a:=0) (n:=32) (m:=32) (z:=16862) (w:=(-13617)) p54631x0_1 p54631x1_2
private theorem p54631x2_3 : Sum (page 54631) 64 32 (-17329) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54631x3_4 : Sum (page 54631) 96 5 10522 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54631x2_4 : Sum (page 54631) 64 37 (-6807) := join (a:=64) (n:=32) (m:=5) (z:=(-17329)) (w:=10522) p54631x2_3 p54631x3_4
private theorem p54631x0_4 : Sum (page 54631) 0 101 (-3562) := join (a:=0) (n:=64) (m:=37) (z:=3245) (w:=(-6807)) p54631x0_2 p54631x2_4
private theorem r54631 : Mixed 54631 54632 := rect_one (certify (K:=176) (blocks:=101) (s:=395) (t:=(-3562)) (by decide +kernel) s54631x0_1 p54631x0_4 (by decide +kernel))
private theorem g54631 : Mixed 54632 54647 := from_sparse (skip_interval (n:=15) (w:=0x806041a808ca10048081604028080608) (by decide +kernel))
private theorem s54647x0_1 : Sum (candidate 54647) 1 176 374 := checked (by decide +kernel)
private theorem p54647x0_1 : Sum (page 54647) 0 32 16883 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54647x1_2 : Sum (page 54647) 32 32 (-13632) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54647x0_2 : Sum (page 54647) 0 64 3251 := join (a:=0) (n:=32) (m:=32) (z:=16883) (w:=(-13632)) p54647x0_1 p54647x1_2
private theorem p54647x2_3 : Sum (page 54647) 64 32 (-17303) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54647x3_4 : Sum (page 54647) 96 5 10511 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54647x2_4 : Sum (page 54647) 64 37 (-6792) := join (a:=64) (n:=32) (m:=5) (z:=(-17303)) (w:=10511) p54647x2_3 p54647x3_4
private theorem p54647x0_4 : Sum (page 54647) 0 101 (-3541) := join (a:=0) (n:=64) (m:=37) (z:=3251) (w:=(-6792)) p54647x0_2 p54647x2_4
private theorem r54647 : Mixed 54647 54648 := rect_one (certify (K:=176) (blocks:=101) (s:=374) (t:=(-3541)) (by decide +kernel) s54647x0_1 p54647x0_4 (by decide +kernel))
private theorem g54647 : Mixed 54648 54667 := from_sparse (skip_interval (n:=19) (w:=0x80a08018085e04058081280028083e04018080e08) (by decide +kernel))
private theorem s54667x0_1 : Sum (candidate 54667) 1 176 324 := checked (by decide +kernel)
private theorem p54667x0_1 : Sum (page 54667) 0 32 16820 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54667x1_2 : Sum (page 54667) 32 32 (-13519) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54667x0_2 : Sum (page 54667) 0 64 3301 := join (a:=0) (n:=32) (m:=32) (z:=16820) (w:=(-13519)) p54667x0_1 p54667x1_2
private theorem p54667x2_3 : Sum (page 54667) 64 32 (-17283) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54667x3_4 : Sum (page 54667) 96 5 10491 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54667x2_4 : Sum (page 54667) 64 37 (-6792) := join (a:=64) (n:=32) (m:=5) (z:=(-17283)) (w:=10491) p54667x2_3 p54667x3_4
private theorem p54667x0_4 : Sum (page 54667) 0 101 (-3491) := join (a:=0) (n:=64) (m:=37) (z:=3301) (w:=(-6792)) p54667x0_2 p54667x2_4
private theorem r54667 : Mixed 54667 54668 := rect_one (certify (K:=176) (blocks:=101) (s:=324) (t:=(-3491)) (by decide +kernel) s54667x0_1 p54667x0_4 (by decide +kernel))
private theorem g54667 : Mixed 54668 54673 := from_sparse (skip_interval (n:=5) (w:=0x100b8080604) (by decide +kernel))
private theorem s54673x0_1 : Sum (candidate 54673) 1 176 346 := checked (by decide +kernel)
private theorem p54673x0_1 : Sum (page 54673) 0 32 16802 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54673x1_2 : Sum (page 54673) 32 32 (-13520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54673x0_2 : Sum (page 54673) 0 64 3282 := join (a:=0) (n:=32) (m:=32) (z:=16802) (w:=(-13520)) p54673x0_1 p54673x1_2
private theorem p54673x2_3 : Sum (page 54673) 64 32 (-17281) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54673x3_4 : Sum (page 54673) 96 5 10486 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54673x2_4 : Sum (page 54673) 64 37 (-6795) := join (a:=64) (n:=32) (m:=5) (z:=(-17281)) (w:=10486) p54673x2_3 p54673x3_4
private theorem p54673x0_4 : Sum (page 54673) 0 101 (-3513) := join (a:=0) (n:=64) (m:=37) (z:=3282) (w:=(-6795)) p54673x0_2 p54673x2_4
private theorem r54673 : Mixed 54673 54674 := rect_one (certify (K:=176) (blocks:=101) (s:=346) (t:=(-3513)) (by decide +kernel) s54673x0_1 p54673x0_4 (by decide +kernel))
private theorem g54673 : Mixed 54674 54679 := from_sparse (skip_interval (n:=5) (w:=0x2038103202) (by decide +kernel))
private theorem s54679x0_1 : Sum (candidate 54679) 1 176 374 := checked (by decide +kernel)
private theorem p54679x0_1 : Sum (page 54679) 0 32 16787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54679x1_2 : Sum (page 54679) 32 32 (-13566) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54679x0_2 : Sum (page 54679) 0 64 3221 := join (a:=0) (n:=32) (m:=32) (z:=16787) (w:=(-13566)) p54679x0_1 p54679x1_2
private theorem p54679x2_3 : Sum (page 54679) 64 32 (-17267) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54679x3_4 : Sum (page 54679) 96 5 10505 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54679x2_4 : Sum (page 54679) 64 37 (-6762) := join (a:=64) (n:=32) (m:=5) (z:=(-17267)) (w:=10505) p54679x2_3 p54679x3_4
private theorem p54679x0_4 : Sum (page 54679) 0 101 (-3541) := join (a:=0) (n:=64) (m:=37) (z:=3221) (w:=(-6762)) p54679x0_2 p54679x2_4
private theorem r54679 : Mixed 54679 54680 := rect_one (certify (K:=176) (blocks:=101) (s:=374) (t:=(-3541)) (by decide +kernel) s54679x0_1 p54679x0_4 (by decide +kernel))
private theorem g54679 : Mixed 54680 54709 := from_sparse (skip_interval (n:=29) (w:=0x471808061005808260401808a608028081204038082220018080a044a8080608) (by decide +kernel))
private theorem s54709x0_1 : Sum (candidate 54709) 1 176 337 := checked (by decide +kernel)
private theorem p54709x0_1 : Sum (page 54709) 0 32 16860 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54709x1_2 : Sum (page 54709) 32 32 (-13570) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54709x0_2 : Sum (page 54709) 0 64 3290 := join (a:=0) (n:=32) (m:=32) (z:=16860) (w:=(-13570)) p54709x0_1 p54709x1_2
private theorem p54709x2_3 : Sum (page 54709) 64 32 (-17290) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54709x3_4 : Sum (page 54709) 96 5 10496 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54709x2_4 : Sum (page 54709) 64 37 (-6794) := join (a:=64) (n:=32) (m:=5) (z:=(-17290)) (w:=10496) p54709x2_3 p54709x3_4
private theorem p54709x0_4 : Sum (page 54709) 0 101 (-3504) := join (a:=0) (n:=64) (m:=37) (z:=3290) (w:=(-6794)) p54709x0_2 p54709x2_4
private theorem r54709 : Mixed 54709 54710 := rect_one (certify (K:=176) (blocks:=101) (s:=337) (t:=(-3504)) (by decide +kernel) s54709x0_1 p54709x0_4 (by decide +kernel))
private theorem g54709 : Mixed 54710 54713 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s54713x0_1 : Sum (candidate 54713) 1 176 308 := checked (by decide +kernel)
private theorem p54713x0_1 : Sum (page 54713) 0 32 16832 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54713x1_2 : Sum (page 54713) 32 32 (-13544) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54713x0_2 : Sum (page 54713) 0 64 3288 := join (a:=0) (n:=32) (m:=32) (z:=16832) (w:=(-13544)) p54713x0_1 p54713x1_2
private theorem p54713x2_3 : Sum (page 54713) 64 32 (-17259) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54713x3_4 : Sum (page 54713) 96 5 10496 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54713x2_4 : Sum (page 54713) 64 37 (-6763) := join (a:=64) (n:=32) (m:=5) (z:=(-17259)) (w:=10496) p54713x2_3 p54713x3_4
private theorem p54713x0_4 : Sum (page 54713) 0 101 (-3475) := join (a:=0) (n:=64) (m:=37) (z:=3288) (w:=(-6763)) p54713x0_2 p54713x2_4
private theorem r54713 : Mixed 54713 54714 := rect_one (certify (K:=176) (blocks:=101) (s:=308) (t:=(-3475)) (by decide +kernel) s54713x0_1 p54713x0_4 (by decide +kernel))
private theorem g54713 : Mixed 54714 54721 := from_sparse (skip_interval (n:=7) (w:=0x1000e02018100a02) (by decide +kernel))
private theorem s54721x0_1 : Sum (candidate 54721) 1 176 322 := checked (by decide +kernel)
private theorem p54721x0_1 : Sum (page 54721) 0 32 16744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54721x1_2 : Sum (page 54721) 32 32 (-13466) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54721x0_2 : Sum (page 54721) 0 64 3278 := join (a:=0) (n:=32) (m:=32) (z:=16744) (w:=(-13466)) p54721x0_1 p54721x1_2
private theorem p54721x2_3 : Sum (page 54721) 64 32 (-17257) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54721x3_4 : Sum (page 54721) 96 5 10490 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54721x2_4 : Sum (page 54721) 64 37 (-6767) := join (a:=64) (n:=32) (m:=5) (z:=(-17257)) (w:=10490) p54721x2_3 p54721x3_4
private theorem p54721x0_4 : Sum (page 54721) 0 101 (-3489) := join (a:=0) (n:=64) (m:=37) (z:=3278) (w:=(-6767)) p54721x0_2 p54721x2_4
private theorem r54721 : Mixed 54721 54722 := rect_one (certify (K:=176) (blocks:=101) (s:=322) (t:=(-3489)) (by decide +kernel) s54721x0_1 p54721x0_4 (by decide +kernel))
private theorem g54721 : Mixed 54722 54727 := from_sparse (skip_interval (n:=5) (w:=0x20c8100602) (by decide +kernel))
private theorem s54727x0_1 : Sum (candidate 54727) 1 176 324 := checked (by decide +kernel)
private theorem p54727x0_1 : Sum (page 54727) 0 32 16804 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54727x1_2 : Sum (page 54727) 32 32 (-13520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54727x0_2 : Sum (page 54727) 0 64 3284 := join (a:=0) (n:=32) (m:=32) (z:=16804) (w:=(-13520)) p54727x0_1 p54727x1_2
private theorem p54727x2_3 : Sum (page 54727) 64 32 (-17275) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54727x3_4 : Sum (page 54727) 96 5 10500 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54727x2_4 : Sum (page 54727) 64 37 (-6775) := join (a:=64) (n:=32) (m:=5) (z:=(-17275)) (w:=10500) p54727x2_3 p54727x3_4
private theorem p54727x0_4 : Sum (page 54727) 0 101 (-3491) := join (a:=0) (n:=64) (m:=37) (z:=3284) (w:=(-6775)) p54727x0_2 p54727x2_4
private theorem r54727 : Mixed 54727 54728 := rect_one (certify (K:=176) (blocks:=101) (s:=324) (t:=(-3491)) (by decide +kernel) s54727x0_1 p54727x0_4 (by decide +kernel))
private theorem g54727 : Mixed 54728 54751 := from_sparse (skip_interval (n:=23) (w:=0x86a04048080a0806808060409808fe10018086204728083608) (by decide +kernel))
private theorem s54751x0_1 : Sum (candidate 54751) 1 176 380 := checked (by decide +kernel)
private theorem p54751x0_1 : Sum (page 54751) 0 32 16818 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54751x1_2 : Sum (page 54751) 32 32 (-13628) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54751x0_2 : Sum (page 54751) 0 64 3190 := join (a:=0) (n:=32) (m:=32) (z:=16818) (w:=(-13628)) p54751x0_1 p54751x1_2
private theorem p54751x2_3 : Sum (page 54751) 64 32 (-17244) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54751x3_4 : Sum (page 54751) 96 5 10507 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54751x2_4 : Sum (page 54751) 64 37 (-6737) := join (a:=64) (n:=32) (m:=5) (z:=(-17244)) (w:=10507) p54751x2_3 p54751x3_4
private theorem p54751x0_4 : Sum (page 54751) 0 101 (-3547) := join (a:=0) (n:=64) (m:=37) (z:=3190) (w:=(-6737)) p54751x0_2 p54751x2_4
private theorem r54751 : Mixed 54751 54752 := rect_one (certify (K:=176) (blocks:=101) (s:=380) (t:=(-3547)) (by decide +kernel) s54751x0_1 p54751x0_4 (by decide +kernel))
private theorem g54751 : Mixed 54752 54767 := from_sparse (skip_interval (n:=15) (w:=0x812040b8080e08018082204028080620) (by decide +kernel))
private theorem s54767x0_1 : Sum (candidate 54767) 1 176 359 := checked (by decide +kernel)
private theorem p54767x0_1 : Sum (page 54767) 0 32 16777 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54767x1_2 : Sum (page 54767) 32 32 (-13595) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54767x0_2 : Sum (page 54767) 0 64 3182 := join (a:=0) (n:=32) (m:=32) (z:=16777) (w:=(-13595)) p54767x0_1 p54767x1_2
private theorem p54767x2_3 : Sum (page 54767) 64 32 (-17245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54767x3_4 : Sum (page 54767) 96 5 10537 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54767x2_4 : Sum (page 54767) 64 37 (-6708) := join (a:=64) (n:=32) (m:=5) (z:=(-17245)) (w:=10537) p54767x2_3 p54767x3_4
private theorem p54767x0_4 : Sum (page 54767) 0 101 (-3526) := join (a:=0) (n:=64) (m:=37) (z:=3182) (w:=(-6708)) p54767x0_2 p54767x2_4
private theorem r54767 : Mixed 54767 54768 := rect_one (certify (K:=176) (blocks:=101) (s:=359) (t:=(-3526)) (by decide +kernel) s54767x0_1 p54767x0_4 (by decide +kernel))
private theorem g54767 : Mixed 54768 54773 := from_sparse (skip_interval (n:=5) (w:=0x4018081610) (by decide +kernel))
private theorem s54773x0_1 : Sum (candidate 54773) 1 176 342 := checked (by decide +kernel)
private theorem p54773x0_1 : Sum (page 54773) 0 32 16787 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54773x1_2 : Sum (page 54773) 32 32 (-13579) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54773x0_2 : Sum (page 54773) 0 64 3208 := join (a:=0) (n:=32) (m:=32) (z:=16787) (w:=(-13579)) p54773x0_1 p54773x1_2
private theorem p54773x2_3 : Sum (page 54773) 64 32 (-17251) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54773x3_4 : Sum (page 54773) 96 5 10534 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54773x2_4 : Sum (page 54773) 64 37 (-6717) := join (a:=64) (n:=32) (m:=5) (z:=(-17251)) (w:=10534) p54773x2_3 p54773x3_4
private theorem p54773x0_4 : Sum (page 54773) 0 101 (-3509) := join (a:=0) (n:=64) (m:=37) (z:=3208) (w:=(-6717)) p54773x0_2 p54773x2_4
private theorem r54773 : Mixed 54773 54774 := rect_one (certify (K:=176) (blocks:=101) (s:=342) (t:=(-3509)) (by decide +kernel) s54773x0_1 p54773x0_4 (by decide +kernel))
private theorem g54773 : Mixed 54774 54779 := from_sparse (skip_interval (n:=5) (w:=0x2018203202) (by decide +kernel))
private theorem s54779x0_1 : Sum (candidate 54779) 1 176 318 := checked (by decide +kernel)
private theorem p54779x0_1 : Sum (page 54779) 0 32 16800 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54779x1_2 : Sum (page 54779) 32 32 (-13559) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54779x0_2 : Sum (page 54779) 0 64 3241 := join (a:=0) (n:=32) (m:=32) (z:=16800) (w:=(-13559)) p54779x0_1 p54779x1_2
private theorem p54779x2_3 : Sum (page 54779) 64 32 (-17250) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54779x3_4 : Sum (page 54779) 96 5 10524 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54779x2_4 : Sum (page 54779) 64 37 (-6726) := join (a:=64) (n:=32) (m:=5) (z:=(-17250)) (w:=10524) p54779x2_3 p54779x3_4
private theorem p54779x0_4 : Sum (page 54779) 0 101 (-3485) := join (a:=0) (n:=64) (m:=37) (z:=3241) (w:=(-6726)) p54779x0_2 p54779x2_4
private theorem r54779 : Mixed 54779 54780 := rect_one (certify (K:=176) (blocks:=101) (s:=318) (t:=(-3485)) (by decide +kernel) s54779x0_1 p54779x0_4 (by decide +kernel))
private theorem g54779 : Mixed 54780 54787 := from_sparse (skip_interval (n:=7) (w:=0x80a6b0d8083a04) (by decide +kernel))
private theorem s54787x0_1 : Sum (candidate 54787) 1 176 313 := checked (by decide +kernel)
private theorem p54787x0_1 : Sum (page 54787) 0 32 16749 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54787x1_2 : Sum (page 54787) 32 32 (-13508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54787x0_2 : Sum (page 54787) 0 64 3241 := join (a:=0) (n:=32) (m:=32) (z:=16749) (w:=(-13508)) p54787x0_1 p54787x1_2
private theorem p54787x2_3 : Sum (page 54787) 64 32 (-17241) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54787x3_4 : Sum (page 54787) 96 5 10520 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54787x2_4 : Sum (page 54787) 64 37 (-6721) := join (a:=64) (n:=32) (m:=5) (z:=(-17241)) (w:=10520) p54787x2_3 p54787x3_4
private theorem p54787x0_4 : Sum (page 54787) 0 101 (-3480) := join (a:=0) (n:=64) (m:=37) (z:=3241) (w:=(-6721)) p54787x0_2 p54787x2_4
private theorem r54787 : Mixed 54787 54788 := rect_one (certify (K:=176) (blocks:=101) (s:=313) (t:=(-3480)) (by decide +kernel) s54787x0_1 p54787x0_4 (by decide +kernel))
private theorem g54787 : Mixed 54788 54799 := from_sparse (skip_interval (n:=11) (w:=0x84a04018093a08058080604) (by decide +kernel))
private theorem s54799x0_1 : Sum (candidate 54799) 1 176 291 := checked (by decide +kernel)
private theorem p54799x0_1 : Sum (page 54799) 0 32 16819 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54799x1_2 : Sum (page 54799) 32 32 (-13530) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54799x0_2 : Sum (page 54799) 0 64 3289 := join (a:=0) (n:=32) (m:=32) (z:=16819) (w:=(-13530)) p54799x0_1 p54799x1_2
private theorem p54799x2_3 : Sum (page 54799) 64 32 (-17276) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54799x3_4 : Sum (page 54799) 96 5 10529 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54799x2_4 : Sum (page 54799) 64 37 (-6747) := join (a:=64) (n:=32) (m:=5) (z:=(-17276)) (w:=10529) p54799x2_3 p54799x3_4
private theorem p54799x0_4 : Sum (page 54799) 0 101 (-3458) := join (a:=0) (n:=64) (m:=37) (z:=3289) (w:=(-6747)) p54799x0_2 p54799x2_4
private theorem r54799 : Mixed 54799 54800 := rect_one (certify (K:=176) (blocks:=101) (s:=291) (t:=(-3458)) (by decide +kernel) s54799x0_1 p54799x0_4 (by decide +kernel))
private theorem g54799 : Mixed 54800 54829 := from_sparse (skip_interval (n:=29) (w:=0x4368080608248081a04048080e200280806041d8082e08018080a04038081210) (by decide +kernel))
private theorem s54829x0_1 : Sum (candidate 54829) 1 176 340 := checked (by decide +kernel)
private theorem p54829x0_1 : Sum (page 54829) 0 32 16811 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54829x1_2 : Sum (page 54829) 32 32 (-13523) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54829x0_2 : Sum (page 54829) 0 64 3288 := join (a:=0) (n:=32) (m:=32) (z:=16811) (w:=(-13523)) p54829x0_1 p54829x1_2
private theorem p54829x2_3 : Sum (page 54829) 64 32 (-17314) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54829x3_4 : Sum (page 54829) 96 5 10519 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54829x2_4 : Sum (page 54829) 64 37 (-6795) := join (a:=64) (n:=32) (m:=5) (z:=(-17314)) (w:=10519) p54829x2_3 p54829x3_4
private theorem p54829x0_4 : Sum (page 54829) 0 101 (-3507) := join (a:=0) (n:=64) (m:=37) (z:=3288) (w:=(-6795)) p54829x0_2 p54829x2_4
private theorem r54829 : Mixed 54829 54830 := rect_one (certify (K:=176) (blocks:=101) (s:=340) (t:=(-3507)) (by decide +kernel) s54829x0_1 p54829x0_4 (by decide +kernel))
private theorem g54829 : Mixed 54830 54833 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem h0_1 : Mixed 54361 54362 := r54361
private theorem h1_2 : Mixed 54362 54367 := g54361
private theorem h2_3 : Mixed 54367 54368 := r54367
private theorem h1_3 : Mixed 54362 54368 := mixed_join (b:=54367) h1_2 h2_3
private theorem h0_3 : Mixed 54361 54368 := mixed_join (b:=54362) h0_1 h1_3
private theorem h3_4 : Mixed 54368 54371 := g54367
private theorem h4_5 : Mixed 54371 54372 := r54371
private theorem h5_6 : Mixed 54372 54377 := g54371
private theorem h4_6 : Mixed 54371 54377 := mixed_join (b:=54372) h4_5 h5_6
private theorem h3_6 : Mixed 54368 54377 := mixed_join (b:=54371) h3_4 h4_6
private theorem h0_6 : Mixed 54361 54377 := mixed_join (b:=54368) h0_3 h3_6
private theorem h6_7 : Mixed 54377 54378 := r54377
private theorem h7_8 : Mixed 54378 54401 := g54377
private theorem h8_9 : Mixed 54401 54402 := r54401
private theorem h7_9 : Mixed 54378 54402 := mixed_join (b:=54401) h7_8 h8_9
private theorem h6_9 : Mixed 54377 54402 := mixed_join (b:=54378) h6_7 h7_9
private theorem h9_10 : Mixed 54402 54403 := g54401
private theorem h10_11 : Mixed 54403 54404 := r54403
private theorem h11_12 : Mixed 54404 54409 := g54403
private theorem h10_12 : Mixed 54403 54409 := mixed_join (b:=54404) h10_11 h11_12
private theorem h9_12 : Mixed 54402 54409 := mixed_join (b:=54403) h9_10 h10_12
private theorem h6_12 : Mixed 54377 54409 := mixed_join (b:=54402) h6_9 h9_12
private theorem h0_12 : Mixed 54361 54409 := mixed_join (b:=54377) h0_6 h6_12
private theorem h12_13 : Mixed 54409 54410 := r54409
private theorem h13_14 : Mixed 54410 54413 := g54409
private theorem h14_15 : Mixed 54413 54414 := r54413
private theorem h13_15 : Mixed 54410 54414 := mixed_join (b:=54413) h13_14 h14_15
private theorem h12_15 : Mixed 54409 54414 := mixed_join (b:=54410) h12_13 h13_15
private theorem h15_16 : Mixed 54414 54419 := g54413
private theorem h16_17 : Mixed 54419 54420 := r54419
private theorem h17_18 : Mixed 54420 54421 := g54419
private theorem h16_18 : Mixed 54419 54421 := mixed_join (b:=54420) h16_17 h17_18
private theorem h15_18 : Mixed 54414 54421 := mixed_join (b:=54419) h15_16 h16_18
private theorem h12_18 : Mixed 54409 54421 := mixed_join (b:=54414) h12_15 h15_18
private theorem h18_19 : Mixed 54421 54422 := r54421
private theorem h19_20 : Mixed 54422 54437 := g54421
private theorem h20_21 : Mixed 54437 54438 := r54437
private theorem h19_21 : Mixed 54422 54438 := mixed_join (b:=54437) h19_20 h20_21
private theorem h18_21 : Mixed 54421 54438 := mixed_join (b:=54422) h18_19 h19_21
private theorem h21_22 : Mixed 54438 54443 := g54437
private theorem h22_23 : Mixed 54443 54444 := r54443
private theorem h23_24 : Mixed 54444 54449 := g54443
private theorem h22_24 : Mixed 54443 54449 := mixed_join (b:=54444) h22_23 h23_24
private theorem h21_24 : Mixed 54438 54449 := mixed_join (b:=54443) h21_22 h22_24
private theorem h18_24 : Mixed 54421 54449 := mixed_join (b:=54438) h18_21 h21_24
private theorem h12_24 : Mixed 54409 54449 := mixed_join (b:=54421) h12_18 h18_24
private theorem h0_24 : Mixed 54361 54449 := mixed_join (b:=54409) h0_12 h12_24
private theorem h24_25 : Mixed 54449 54450 := r54449
private theorem h25_26 : Mixed 54450 54469 := g54449
private theorem h26_27 : Mixed 54469 54470 := r54469
private theorem h25_27 : Mixed 54450 54470 := mixed_join (b:=54469) h25_26 h26_27
private theorem h24_27 : Mixed 54449 54470 := mixed_join (b:=54450) h24_25 h25_27
private theorem h27_28 : Mixed 54470 54493 := g54469
private theorem h28_29 : Mixed 54493 54494 := r54493
private theorem h29_30 : Mixed 54494 54497 := g54493
private theorem h28_30 : Mixed 54493 54497 := mixed_join (b:=54494) h28_29 h29_30
private theorem h27_30 : Mixed 54470 54497 := mixed_join (b:=54493) h27_28 h28_30
private theorem h24_30 : Mixed 54449 54497 := mixed_join (b:=54470) h24_27 h27_30
private theorem h30_31 : Mixed 54497 54498 := r54497
private theorem h31_32 : Mixed 54498 54499 := g54497
private theorem h32_33 : Mixed 54499 54500 := r54499
private theorem h31_33 : Mixed 54498 54500 := mixed_join (b:=54499) h31_32 h32_33
private theorem h30_33 : Mixed 54497 54500 := mixed_join (b:=54498) h30_31 h31_33
private theorem h33_34 : Mixed 54500 54503 := g54499
private theorem h34_35 : Mixed 54503 54504 := r54503
private theorem h35_36 : Mixed 54504 54517 := g54503
private theorem h34_36 : Mixed 54503 54517 := mixed_join (b:=54504) h34_35 h35_36
private theorem h33_36 : Mixed 54500 54517 := mixed_join (b:=54503) h33_34 h34_36
private theorem h30_36 : Mixed 54497 54517 := mixed_join (b:=54500) h30_33 h33_36
private theorem h24_36 : Mixed 54449 54517 := mixed_join (b:=54497) h24_30 h30_36
private theorem h36_37 : Mixed 54517 54518 := r54517
private theorem h37_38 : Mixed 54518 54521 := g54517
private theorem h38_39 : Mixed 54521 54522 := r54521
private theorem h37_39 : Mixed 54518 54522 := mixed_join (b:=54521) h37_38 h38_39
private theorem h36_39 : Mixed 54517 54522 := mixed_join (b:=54518) h36_37 h37_39
private theorem h39_40 : Mixed 54522 54539 := g54521
private theorem h40_41 : Mixed 54539 54540 := r54539
private theorem h41_42 : Mixed 54540 54541 := g54539
private theorem h40_42 : Mixed 54539 54541 := mixed_join (b:=54540) h40_41 h41_42
private theorem h39_42 : Mixed 54522 54541 := mixed_join (b:=54539) h39_40 h40_42
private theorem h36_42 : Mixed 54517 54541 := mixed_join (b:=54522) h36_39 h39_42
private theorem h42_43 : Mixed 54541 54542 := r54541
private theorem h43_44 : Mixed 54542 54547 := g54541
private theorem h44_45 : Mixed 54547 54548 := r54547
private theorem h43_45 : Mixed 54542 54548 := mixed_join (b:=54547) h43_44 h44_45
private theorem h42_45 : Mixed 54541 54548 := mixed_join (b:=54542) h42_43 h43_45
private theorem h45_46 : Mixed 54548 54559 := g54547
private theorem h46_47 : Mixed 54559 54560 := r54559
private theorem h47_48 : Mixed 54560 54563 := g54559
private theorem h46_48 : Mixed 54559 54563 := mixed_join (b:=54560) h46_47 h47_48
private theorem h45_48 : Mixed 54548 54563 := mixed_join (b:=54559) h45_46 h46_48
private theorem h42_48 : Mixed 54541 54563 := mixed_join (b:=54548) h42_45 h45_48
private theorem h36_48 : Mixed 54517 54563 := mixed_join (b:=54541) h36_42 h42_48
private theorem h24_48 : Mixed 54449 54563 := mixed_join (b:=54517) h24_36 h36_48
private theorem h0_48 : Mixed 54361 54563 := mixed_join (b:=54449) h0_24 h24_48
private theorem h48_49 : Mixed 54563 54564 := r54563
private theorem h49_50 : Mixed 54564 54577 := g54563
private theorem h50_51 : Mixed 54577 54578 := r54577
private theorem h49_51 : Mixed 54564 54578 := mixed_join (b:=54577) h49_50 h50_51
private theorem h48_51 : Mixed 54563 54578 := mixed_join (b:=54564) h48_49 h49_51
private theorem h51_52 : Mixed 54578 54581 := g54577
private theorem h52_53 : Mixed 54581 54582 := r54581
private theorem h53_54 : Mixed 54582 54583 := g54581
private theorem h52_54 : Mixed 54581 54583 := mixed_join (b:=54582) h52_53 h53_54
private theorem h51_54 : Mixed 54578 54583 := mixed_join (b:=54581) h51_52 h52_54
private theorem h48_54 : Mixed 54563 54583 := mixed_join (b:=54578) h48_51 h51_54
private theorem h54_55 : Mixed 54583 54584 := r54583
private theorem h55_56 : Mixed 54584 54601 := g54583
private theorem h56_57 : Mixed 54601 54602 := r54601
private theorem h55_57 : Mixed 54584 54602 := mixed_join (b:=54601) h55_56 h56_57
private theorem h54_57 : Mixed 54583 54602 := mixed_join (b:=54584) h54_55 h55_57
private theorem h57_58 : Mixed 54602 54617 := g54601
private theorem h58_59 : Mixed 54617 54618 := r54617
private theorem h59_60 : Mixed 54618 54623 := g54617
private theorem h58_60 : Mixed 54617 54623 := mixed_join (b:=54618) h58_59 h59_60
private theorem h57_60 : Mixed 54602 54623 := mixed_join (b:=54617) h57_58 h58_60
private theorem h54_60 : Mixed 54583 54623 := mixed_join (b:=54602) h54_57 h57_60
private theorem h48_60 : Mixed 54563 54623 := mixed_join (b:=54583) h48_54 h54_60
private theorem h60_61 : Mixed 54623 54624 := r54623
private theorem h61_62 : Mixed 54624 54629 := g54623
private theorem h62_63 : Mixed 54629 54630 := r54629
private theorem h61_63 : Mixed 54624 54630 := mixed_join (b:=54629) h61_62 h62_63
private theorem h60_63 : Mixed 54623 54630 := mixed_join (b:=54624) h60_61 h61_63
private theorem h63_64 : Mixed 54630 54631 := g54629
private theorem h64_65 : Mixed 54631 54632 := r54631
private theorem h65_66 : Mixed 54632 54647 := g54631
private theorem h64_66 : Mixed 54631 54647 := mixed_join (b:=54632) h64_65 h65_66
private theorem h63_66 : Mixed 54630 54647 := mixed_join (b:=54631) h63_64 h64_66
private theorem h60_66 : Mixed 54623 54647 := mixed_join (b:=54630) h60_63 h63_66
private theorem h66_67 : Mixed 54647 54648 := r54647
private theorem h67_68 : Mixed 54648 54667 := g54647
private theorem h68_69 : Mixed 54667 54668 := r54667
private theorem h67_69 : Mixed 54648 54668 := mixed_join (b:=54667) h67_68 h68_69
private theorem h66_69 : Mixed 54647 54668 := mixed_join (b:=54648) h66_67 h67_69
private theorem h69_70 : Mixed 54668 54673 := g54667
private theorem h70_71 : Mixed 54673 54674 := r54673
private theorem h71_72 : Mixed 54674 54679 := g54673
private theorem h70_72 : Mixed 54673 54679 := mixed_join (b:=54674) h70_71 h71_72
private theorem h69_72 : Mixed 54668 54679 := mixed_join (b:=54673) h69_70 h70_72
private theorem h66_72 : Mixed 54647 54679 := mixed_join (b:=54668) h66_69 h69_72
private theorem h60_72 : Mixed 54623 54679 := mixed_join (b:=54647) h60_66 h66_72
private theorem h48_72 : Mixed 54563 54679 := mixed_join (b:=54623) h48_60 h60_72
private theorem h72_73 : Mixed 54679 54680 := r54679
private theorem h73_74 : Mixed 54680 54709 := g54679
private theorem h74_75 : Mixed 54709 54710 := r54709
private theorem h73_75 : Mixed 54680 54710 := mixed_join (b:=54709) h73_74 h74_75
private theorem h72_75 : Mixed 54679 54710 := mixed_join (b:=54680) h72_73 h73_75
private theorem h75_76 : Mixed 54710 54713 := g54709
private theorem h76_77 : Mixed 54713 54714 := r54713
private theorem h77_78 : Mixed 54714 54721 := g54713
private theorem h76_78 : Mixed 54713 54721 := mixed_join (b:=54714) h76_77 h77_78
private theorem h75_78 : Mixed 54710 54721 := mixed_join (b:=54713) h75_76 h76_78
private theorem h72_78 : Mixed 54679 54721 := mixed_join (b:=54710) h72_75 h75_78
private theorem h78_79 : Mixed 54721 54722 := r54721
private theorem h79_80 : Mixed 54722 54727 := g54721
private theorem h80_81 : Mixed 54727 54728 := r54727
private theorem h79_81 : Mixed 54722 54728 := mixed_join (b:=54727) h79_80 h80_81
private theorem h78_81 : Mixed 54721 54728 := mixed_join (b:=54722) h78_79 h79_81
private theorem h81_82 : Mixed 54728 54751 := g54727
private theorem h82_83 : Mixed 54751 54752 := r54751
private theorem h83_84 : Mixed 54752 54767 := g54751
private theorem h82_84 : Mixed 54751 54767 := mixed_join (b:=54752) h82_83 h83_84
private theorem h81_84 : Mixed 54728 54767 := mixed_join (b:=54751) h81_82 h82_84
private theorem h78_84 : Mixed 54721 54767 := mixed_join (b:=54728) h78_81 h81_84
private theorem h72_84 : Mixed 54679 54767 := mixed_join (b:=54721) h72_78 h78_84
private theorem h84_85 : Mixed 54767 54768 := r54767
private theorem h85_86 : Mixed 54768 54773 := g54767
private theorem h86_87 : Mixed 54773 54774 := r54773
private theorem h85_87 : Mixed 54768 54774 := mixed_join (b:=54773) h85_86 h86_87
private theorem h84_87 : Mixed 54767 54774 := mixed_join (b:=54768) h84_85 h85_87
private theorem h87_88 : Mixed 54774 54779 := g54773
private theorem h88_89 : Mixed 54779 54780 := r54779
private theorem h89_90 : Mixed 54780 54787 := g54779
private theorem h88_90 : Mixed 54779 54787 := mixed_join (b:=54780) h88_89 h89_90
private theorem h87_90 : Mixed 54774 54787 := mixed_join (b:=54779) h87_88 h88_90
private theorem h84_90 : Mixed 54767 54787 := mixed_join (b:=54774) h84_87 h87_90
private theorem h90_91 : Mixed 54787 54788 := r54787
private theorem h91_92 : Mixed 54788 54799 := g54787
private theorem h92_93 : Mixed 54799 54800 := r54799
private theorem h91_93 : Mixed 54788 54800 := mixed_join (b:=54799) h91_92 h92_93
private theorem h90_93 : Mixed 54787 54800 := mixed_join (b:=54788) h90_91 h91_93
private theorem h93_94 : Mixed 54800 54829 := g54799
private theorem h94_95 : Mixed 54829 54830 := r54829
private theorem h95_96 : Mixed 54830 54833 := g54829
private theorem h94_96 : Mixed 54829 54833 := mixed_join (b:=54830) h94_95 h95_96
private theorem h93_96 : Mixed 54800 54833 := mixed_join (b:=54829) h93_94 h94_96
private theorem h90_96 : Mixed 54787 54833 := mixed_join (b:=54800) h90_93 h93_96
private theorem h84_96 : Mixed 54767 54833 := mixed_join (b:=54787) h84_90 h90_96
private theorem h72_96 : Mixed 54679 54833 := mixed_join (b:=54767) h72_84 h84_96
private theorem h48_96 : Mixed 54563 54833 := mixed_join (b:=54679) h48_72 h72_96
private theorem h0_96 : Mixed 54361 54833 := mixed_join (b:=54563) h0_48 h48_96
public theorem rows : Mixed 54361 54833 := h0_96
end ButheNumeric.Rect.RectGroup117
