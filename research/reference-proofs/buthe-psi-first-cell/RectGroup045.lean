module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup045
private theorem s18307x0_1 : Sum (candidate 18307) 1 192 619 := checked (by decide +kernel)
private theorem s18307x1_2 : Sum (candidate 18307) 193 114 (-988) := checked (by decide +kernel)
private theorem s18307x0_2 : Sum (candidate 18307) 1 306 (-369) := join (a:=1) (n:=192) (m:=114) (z:=619) (w:=(-988)) s18307x0_1 s18307x1_2
private theorem p18307x0_1 : Sum (page 18307) 0 32 50270 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18307x1_2 : Sum (page 18307) 32 32 (-40606) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18307x2_3 : Sum (page 18307) 64 32 (-51805) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18307x1_3 : Sum (page 18307) 32 64 (-92411) := join (a:=32) (n:=32) (m:=32) (z:=(-40606)) (w:=(-51805)) p18307x1_2 p18307x2_3
private theorem p18307x0_3 : Sum (page 18307) 0 96 (-42141) := join (a:=0) (n:=32) (m:=64) (z:=50270) (w:=(-92411)) p18307x0_1 p18307x1_3
private theorem p18307x3_4 : Sum (page 18307) 96 32 36770 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18307x4_5 : Sum (page 18307) 128 32 5466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18307x5_6 : Sum (page 18307) 160 14 27815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18307x4_6 : Sum (page 18307) 128 46 33281 := join (a:=128) (n:=32) (m:=14) (z:=5466) (w:=27815) p18307x4_5 p18307x5_6
private theorem p18307x3_6 : Sum (page 18307) 96 78 70051 := join (a:=96) (n:=32) (m:=46) (z:=36770) (w:=33281) p18307x3_4 p18307x4_6
private theorem p18307x0_6 : Sum (page 18307) 0 174 27910 := join (a:=0) (n:=96) (m:=78) (z:=(-42141)) (w:=70051) p18307x0_3 p18307x3_6
private theorem r18307 : Mixed 18307 18308 := rect_one (certify (K:=306) (blocks:=174) (s:=(-369)) (t:=27910) (by decide +kernel) s18307x0_2 p18307x0_6 (by decide +kernel))
private theorem g18307 : Mixed 18308 18311 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s18311x0_1 : Sum (candidate 18311) 1 192 642 := checked (by decide +kernel)
private theorem s18311x1_2 : Sum (candidate 18311) 193 114 (-985) := checked (by decide +kernel)
private theorem s18311x0_2 : Sum (candidate 18311) 1 306 (-343) := join (a:=1) (n:=192) (m:=114) (z:=642) (w:=(-985)) s18311x0_1 s18311x1_2
private theorem p18311x0_1 : Sum (page 18311) 0 32 50261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18311x1_2 : Sum (page 18311) 32 32 (-40495) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18311x2_3 : Sum (page 18311) 64 32 (-51790) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18311x1_3 : Sum (page 18311) 32 64 (-92285) := join (a:=32) (n:=32) (m:=32) (z:=(-40495)) (w:=(-51790)) p18311x1_2 p18311x2_3
private theorem p18311x0_3 : Sum (page 18311) 0 96 (-42024) := join (a:=0) (n:=32) (m:=64) (z:=50261) (w:=(-92285)) p18311x0_1 p18311x1_3
private theorem p18311x3_4 : Sum (page 18311) 96 32 36713 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18311x4_5 : Sum (page 18311) 128 32 5408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18311x5_6 : Sum (page 18311) 160 14 27787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18311x4_6 : Sum (page 18311) 128 46 33195 := join (a:=128) (n:=32) (m:=14) (z:=5408) (w:=27787) p18311x4_5 p18311x5_6
private theorem p18311x3_6 : Sum (page 18311) 96 78 69908 := join (a:=96) (n:=32) (m:=46) (z:=36713) (w:=33195) p18311x3_4 p18311x4_6
private theorem p18311x0_6 : Sum (page 18311) 0 174 27884 := join (a:=0) (n:=96) (m:=78) (z:=(-42024)) (w:=69908) p18311x0_3 p18311x3_6
private theorem r18311 : Mixed 18311 18312 := rect_one (certify (K:=306) (blocks:=174) (s:=(-343)) (t:=27884) (by decide +kernel) s18311x0_2 p18311x0_6 (by decide +kernel))
private theorem g18311 : Mixed 18312 18313 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s18313x0_1 : Sum (candidate 18313) 1 192 585 := checked (by decide +kernel)
private theorem s18313x1_2 : Sum (candidate 18313) 193 114 (-947) := checked (by decide +kernel)
private theorem s18313x0_2 : Sum (candidate 18313) 1 306 (-362) := join (a:=1) (n:=192) (m:=114) (z:=585) (w:=(-947)) s18313x0_1 s18313x1_2
private theorem p18313x0_1 : Sum (page 18313) 0 32 50280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18313x1_2 : Sum (page 18313) 32 32 (-40485) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18313x2_3 : Sum (page 18313) 64 32 (-51758) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18313x1_3 : Sum (page 18313) 32 64 (-92243) := join (a:=32) (n:=32) (m:=32) (z:=(-40485)) (w:=(-51758)) p18313x1_2 p18313x2_3
private theorem p18313x0_3 : Sum (page 18313) 0 96 (-41963) := join (a:=0) (n:=32) (m:=64) (z:=50280) (w:=(-92243)) p18313x0_1 p18313x1_3
private theorem p18313x3_4 : Sum (page 18313) 96 32 36738 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18313x4_5 : Sum (page 18313) 128 32 5373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18313x5_6 : Sum (page 18313) 160 14 27755 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18313x4_6 : Sum (page 18313) 128 46 33128 := join (a:=128) (n:=32) (m:=14) (z:=5373) (w:=27755) p18313x4_5 p18313x5_6
private theorem p18313x3_6 : Sum (page 18313) 96 78 69866 := join (a:=96) (n:=32) (m:=46) (z:=36738) (w:=33128) p18313x3_4 p18313x4_6
private theorem p18313x0_6 : Sum (page 18313) 0 174 27903 := join (a:=0) (n:=96) (m:=78) (z:=(-41963)) (w:=69866) p18313x0_3 p18313x3_6
private theorem r18313 : Mixed 18313 18314 := rect_one (certify (K:=306) (blocks:=174) (s:=(-362)) (t:=27903) (by decide +kernel) s18313x0_2 p18313x0_6 (by decide +kernel))
private theorem g18313 : Mixed 18314 18329 := from_sparse (skip_interval (n:=15) (w:=0x2006020c8109202018400e02068101202) (by decide +kernel))
private theorem s18329x0_1 : Sum (candidate 18329) 1 192 654 := checked (by decide +kernel)
private theorem s18329x1_2 : Sum (candidate 18329) 193 114 (-990) := checked (by decide +kernel)
private theorem s18329x0_2 : Sum (candidate 18329) 1 306 (-336) := join (a:=1) (n:=192) (m:=114) (z:=654) (w:=(-990)) s18329x0_1 s18329x1_2
private theorem p18329x0_1 : Sum (page 18329) 0 32 50269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18329x1_2 : Sum (page 18329) 32 32 (-40499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18329x2_3 : Sum (page 18329) 64 32 (-51670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18329x1_3 : Sum (page 18329) 32 64 (-92169) := join (a:=32) (n:=32) (m:=32) (z:=(-40499)) (w:=(-51670)) p18329x1_2 p18329x2_3
private theorem p18329x0_3 : Sum (page 18329) 0 96 (-41900) := join (a:=0) (n:=32) (m:=64) (z:=50269) (w:=(-92169)) p18329x0_1 p18329x1_3
private theorem p18329x3_4 : Sum (page 18329) 96 32 36639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18329x4_5 : Sum (page 18329) 128 32 5432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18329x5_6 : Sum (page 18329) 160 14 27706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18329x4_6 : Sum (page 18329) 128 46 33138 := join (a:=128) (n:=32) (m:=14) (z:=5432) (w:=27706) p18329x4_5 p18329x5_6
private theorem p18329x3_6 : Sum (page 18329) 96 78 69777 := join (a:=96) (n:=32) (m:=46) (z:=36639) (w:=33138) p18329x3_4 p18329x4_6
private theorem p18329x0_6 : Sum (page 18329) 0 174 27877 := join (a:=0) (n:=96) (m:=78) (z:=(-41900)) (w:=69777) p18329x0_3 p18329x3_6
private theorem r18329 : Mixed 18329 18330 := rect_one (certify (K:=306) (blocks:=174) (s:=(-336)) (t:=27877) (by decide +kernel) s18329x0_2 p18329x0_6 (by decide +kernel))
private theorem g18329 : Mixed 18330 18341 := from_sparse (skip_interval (n:=11) (w:=0x100602058800a020d8102e02) (by decide +kernel))
private theorem s18341x0_1 : Sum (candidate 18341) 1 192 591 := checked (by decide +kernel)
private theorem s18341x1_2 : Sum (candidate 18341) 193 114 (-937) := checked (by decide +kernel)
private theorem s18341x0_2 : Sum (candidate 18341) 1 306 (-346) := join (a:=1) (n:=192) (m:=114) (z:=591) (w:=(-937)) s18341x0_1 s18341x1_2
private theorem p18341x0_1 : Sum (page 18341) 0 32 50188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18341x1_2 : Sum (page 18341) 32 32 (-40433) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18341x2_3 : Sum (page 18341) 64 32 (-51677) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18341x1_3 : Sum (page 18341) 32 64 (-92110) := join (a:=32) (n:=32) (m:=32) (z:=(-40433)) (w:=(-51677)) p18341x1_2 p18341x2_3
private theorem p18341x0_3 : Sum (page 18341) 0 96 (-41922) := join (a:=0) (n:=32) (m:=64) (z:=50188) (w:=(-92110)) p18341x0_1 p18341x1_3
private theorem p18341x3_4 : Sum (page 18341) 96 32 36637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18341x4_5 : Sum (page 18341) 128 32 5465 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18341x5_6 : Sum (page 18341) 160 14 27707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18341x4_6 : Sum (page 18341) 128 46 33172 := join (a:=128) (n:=32) (m:=14) (z:=5465) (w:=27707) p18341x4_5 p18341x5_6
private theorem p18341x3_6 : Sum (page 18341) 96 78 69809 := join (a:=96) (n:=32) (m:=46) (z:=36637) (w:=33172) p18341x3_4 p18341x4_6
private theorem p18341x0_6 : Sum (page 18341) 0 174 27887 := join (a:=0) (n:=96) (m:=78) (z:=(-41922)) (w:=69809) p18341x0_3 p18341x3_6
private theorem r18341 : Mixed 18341 18342 := rect_one (certify (K:=306) (blocks:=174) (s:=(-346)) (t:=27887) (by decide +kernel) s18341x0_2 p18341x0_6 (by decide +kernel))
private theorem g18341 : Mixed 18342 18353 := from_sparse (skip_interval (n:=11) (w:=0x4012021d8100e02018201a02) (by decide +kernel))
private theorem s18353x0_1 : Sum (candidate 18353) 1 192 590 := checked (by decide +kernel)
private theorem s18353x1_2 : Sum (candidate 18353) 193 115 (-907) := checked (by decide +kernel)
private theorem s18353x0_2 : Sum (candidate 18353) 1 307 (-317) := join (a:=1) (n:=192) (m:=115) (z:=590) (w:=(-907)) s18353x0_1 s18353x1_2
private theorem p18353x0_1 : Sum (page 18353) 0 32 50155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18353x1_2 : Sum (page 18353) 32 32 (-40400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18353x2_3 : Sum (page 18353) 64 32 (-51637) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18353x1_3 : Sum (page 18353) 32 64 (-92037) := join (a:=32) (n:=32) (m:=32) (z:=(-40400)) (w:=(-51637)) p18353x1_2 p18353x2_3
private theorem p18353x0_3 : Sum (page 18353) 0 96 (-41882) := join (a:=0) (n:=32) (m:=64) (z:=50155) (w:=(-92037)) p18353x0_1 p18353x1_3
private theorem p18353x3_4 : Sum (page 18353) 96 32 36637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18353x4_5 : Sum (page 18353) 128 32 5443 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18353x5_6 : Sum (page 18353) 160 13 16084 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18353x4_6 : Sum (page 18353) 128 45 21527 := join (a:=128) (n:=32) (m:=13) (z:=5443) (w:=16084) p18353x4_5 p18353x5_6
private theorem p18353x3_6 : Sum (page 18353) 96 77 58164 := join (a:=96) (n:=32) (m:=45) (z:=36637) (w:=21527) p18353x3_4 p18353x4_6
private theorem p18353x0_6 : Sum (page 18353) 0 173 16282 := join (a:=0) (n:=96) (m:=77) (z:=(-41882)) (w:=58164) p18353x0_3 p18353x3_6
private theorem r18353 : Mixed 18353 18354 := rect_one (certify (K:=307) (blocks:=173) (s:=(-317)) (t:=16282) (by decide +kernel) s18353x0_2 p18353x0_6 (by decide +kernel))
private theorem g18353 : Mixed 18354 18367 := from_sparse (skip_interval (n:=13) (w:=0x2028100602038201602018100a02) (by decide +kernel))
private theorem s18367x0_1 : Sum (candidate 18367) 1 192 676 := checked (by decide +kernel)
private theorem s18367x1_2 : Sum (candidate 18367) 193 115 (-908) := checked (by decide +kernel)
private theorem s18367x0_2 : Sum (candidate 18367) 1 307 (-232) := join (a:=1) (n:=192) (m:=115) (z:=676) (w:=(-908)) s18367x0_1 s18367x1_2
private theorem p18367x0_1 : Sum (page 18367) 0 32 50118 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18367x1_2 : Sum (page 18367) 32 32 (-40443) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18367x2_3 : Sum (page 18367) 64 32 (-51626) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18367x1_3 : Sum (page 18367) 32 64 (-92069) := join (a:=32) (n:=32) (m:=32) (z:=(-40443)) (w:=(-51626)) p18367x1_2 p18367x2_3
private theorem p18367x0_3 : Sum (page 18367) 0 96 (-41951) := join (a:=0) (n:=32) (m:=64) (z:=50118) (w:=(-92069)) p18367x0_1 p18367x1_3
private theorem p18367x3_4 : Sum (page 18367) 96 32 36619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18367x4_5 : Sum (page 18367) 128 32 5437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18367x5_6 : Sum (page 18367) 160 13 16092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18367x4_6 : Sum (page 18367) 128 45 21529 := join (a:=128) (n:=32) (m:=13) (z:=5437) (w:=16092) p18367x4_5 p18367x5_6
private theorem p18367x3_6 : Sum (page 18367) 96 77 58148 := join (a:=96) (n:=32) (m:=45) (z:=36619) (w:=21529) p18367x3_4 p18367x4_6
private theorem p18367x0_6 : Sum (page 18367) 0 173 16197 := join (a:=0) (n:=96) (m:=77) (z:=(-41951)) (w:=58148) p18367x0_3 p18367x3_6
private theorem r18367 : Mixed 18367 18368 := rect_one (certify (K:=307) (blocks:=173) (s:=(-232)) (t:=16197) (by decide +kernel) s18367x0_2 p18367x0_6 (by decide +kernel))
private theorem g18367 : Mixed 18368 18371 := from_sparse (skip_interval (n:=3) (w:=0x81240) (by decide +kernel))
private theorem s18371x0_1 : Sum (candidate 18371) 1 192 610 := checked (by decide +kernel)
private theorem s18371x1_2 : Sum (candidate 18371) 193 115 (-787) := checked (by decide +kernel)
private theorem s18371x0_2 : Sum (candidate 18371) 1 307 (-177) := join (a:=1) (n:=192) (m:=115) (z:=610) (w:=(-787)) s18371x0_1 s18371x1_2
private theorem p18371x0_1 : Sum (page 18371) 0 32 50147 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18371x1_2 : Sum (page 18371) 32 32 (-40384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18371x2_3 : Sum (page 18371) 64 32 (-51641) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18371x1_3 : Sum (page 18371) 32 64 (-92025) := join (a:=32) (n:=32) (m:=32) (z:=(-40384)) (w:=(-51641)) p18371x1_2 p18371x2_3
private theorem p18371x0_3 : Sum (page 18371) 0 96 (-41878) := join (a:=0) (n:=32) (m:=64) (z:=50147) (w:=(-92025)) p18371x0_1 p18371x1_3
private theorem p18371x3_4 : Sum (page 18371) 96 32 36544 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18371x4_5 : Sum (page 18371) 128 32 5405 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18371x5_6 : Sum (page 18371) 160 13 16071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18371x4_6 : Sum (page 18371) 128 45 21476 := join (a:=128) (n:=32) (m:=13) (z:=5405) (w:=16071) p18371x4_5 p18371x5_6
private theorem p18371x3_6 : Sum (page 18371) 96 77 58020 := join (a:=96) (n:=32) (m:=45) (z:=36544) (w:=21476) p18371x3_4 p18371x4_6
private theorem p18371x0_6 : Sum (page 18371) 0 173 16142 := join (a:=0) (n:=96) (m:=77) (z:=(-41878)) (w:=58020) p18371x0_3 p18371x3_6
private theorem r18371 : Mixed 18371 18372 := rect_one (certify (K:=307) (blocks:=173) (s:=(-177)) (t:=16142) (by decide +kernel) s18371x0_2 p18371x0_6 (by decide +kernel))
private theorem g18371 : Mixed 18372 18379 := from_sparse (skip_interval (n:=7) (w:=0x82208018082604) (by decide +kernel))
private theorem s18379x0_1 : Sum (candidate 18379) 1 192 608 := checked (by decide +kernel)
private theorem s18379x1_2 : Sum (candidate 18379) 193 115 (-901) := checked (by decide +kernel)
private theorem s18379x0_2 : Sum (candidate 18379) 1 307 (-293) := join (a:=1) (n:=192) (m:=115) (z:=608) (w:=(-901)) s18379x0_1 s18379x1_2
private theorem p18379x0_1 : Sum (page 18379) 0 32 50125 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18379x1_2 : Sum (page 18379) 32 32 (-40332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18379x2_3 : Sum (page 18379) 64 32 (-51537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18379x1_3 : Sum (page 18379) 32 64 (-91869) := join (a:=32) (n:=32) (m:=32) (z:=(-40332)) (w:=(-51537)) p18379x1_2 p18379x2_3
private theorem p18379x0_3 : Sum (page 18379) 0 96 (-41744) := join (a:=0) (n:=32) (m:=64) (z:=50125) (w:=(-91869)) p18379x0_1 p18379x1_3
private theorem p18379x3_4 : Sum (page 18379) 96 32 36560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18379x4_5 : Sum (page 18379) 128 32 5426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18379x5_6 : Sum (page 18379) 160 13 16016 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18379x4_6 : Sum (page 18379) 128 45 21442 := join (a:=128) (n:=32) (m:=13) (z:=5426) (w:=16016) p18379x4_5 p18379x5_6
private theorem p18379x3_6 : Sum (page 18379) 96 77 58002 := join (a:=96) (n:=32) (m:=45) (z:=36560) (w:=21442) p18379x3_4 p18379x4_6
private theorem p18379x0_6 : Sum (page 18379) 0 173 16258 := join (a:=0) (n:=96) (m:=77) (z:=(-41744)) (w:=58002) p18379x0_3 p18379x3_6
private theorem r18379 : Mixed 18379 18380 := rect_one (certify (K:=307) (blocks:=173) (s:=(-293)) (t:=16258) (by decide +kernel) s18379x0_2 p18379x0_6 (by decide +kernel))
private theorem g18379 : Mixed 18380 18397 := from_sparse (skip_interval (n:=17) (w:=0x40280806081a8080e04288080a100f8080604) (by decide +kernel))
private theorem s18397x0_1 : Sum (candidate 18397) 1 192 715 := checked (by decide +kernel)
private theorem s18397x1_2 : Sum (candidate 18397) 193 114 (-988) := checked (by decide +kernel)
private theorem s18397x0_2 : Sum (candidate 18397) 1 306 (-273) := join (a:=1) (n:=192) (m:=114) (z:=715) (w:=(-988)) s18397x0_1 s18397x1_2
private theorem p18397x0_1 : Sum (page 18397) 0 32 50080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18397x1_2 : Sum (page 18397) 32 32 (-40376) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18397x2_3 : Sum (page 18397) 64 32 (-51543) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18397x1_3 : Sum (page 18397) 32 64 (-91919) := join (a:=32) (n:=32) (m:=32) (z:=(-40376)) (w:=(-51543)) p18397x1_2 p18397x2_3
private theorem p18397x0_3 : Sum (page 18397) 0 96 (-41839) := join (a:=0) (n:=32) (m:=64) (z:=50080) (w:=(-91919)) p18397x0_1 p18397x1_3
private theorem p18397x3_4 : Sum (page 18397) 96 32 36559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18397x4_5 : Sum (page 18397) 128 32 5433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18397x5_6 : Sum (page 18397) 160 13 16033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18397x4_6 : Sum (page 18397) 128 45 21466 := join (a:=128) (n:=32) (m:=13) (z:=5433) (w:=16033) p18397x4_5 p18397x5_6
private theorem p18397x3_6 : Sum (page 18397) 96 77 58025 := join (a:=96) (n:=32) (m:=45) (z:=36559) (w:=21466) p18397x3_4 p18397x4_6
private theorem p18397x0_6 : Sum (page 18397) 0 173 16186 := join (a:=0) (n:=96) (m:=77) (z:=(-41839)) (w:=58025) p18397x0_3 p18397x3_6
private theorem r18397 : Mixed 18397 18398 := rect_one (certify (K:=306) (blocks:=173) (s:=(-273)) (t:=16186) (by decide +kernel) s18397x0_2 p18397x0_6 (by decide +kernel))
private theorem g18397 : Mixed 18398 18401 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s18401x0_1 : Sum (candidate 18401) 1 192 619 := checked (by decide +kernel)
private theorem s18401x1_2 : Sum (candidate 18401) 193 114 (-1020) := checked (by decide +kernel)
private theorem s18401x0_2 : Sum (candidate 18401) 1 306 (-401) := join (a:=1) (n:=192) (m:=114) (z:=619) (w:=(-1020)) s18401x0_1 s18401x1_2
private theorem p18401x0_1 : Sum (page 18401) 0 32 50022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18401x1_2 : Sum (page 18401) 32 32 (-40307) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18401x2_3 : Sum (page 18401) 64 32 (-51477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18401x1_3 : Sum (page 18401) 32 64 (-91784) := join (a:=32) (n:=32) (m:=32) (z:=(-40307)) (w:=(-51477)) p18401x1_2 p18401x2_3
private theorem p18401x0_3 : Sum (page 18401) 0 96 (-41762) := join (a:=0) (n:=32) (m:=64) (z:=50022) (w:=(-91784)) p18401x0_1 p18401x1_3
private theorem p18401x3_4 : Sum (page 18401) 96 32 36637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18401x4_5 : Sum (page 18401) 128 32 5410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18401x5_6 : Sum (page 18401) 160 13 16029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18401x4_6 : Sum (page 18401) 128 45 21439 := join (a:=128) (n:=32) (m:=13) (z:=5410) (w:=16029) p18401x4_5 p18401x5_6
private theorem p18401x3_6 : Sum (page 18401) 96 77 58076 := join (a:=96) (n:=32) (m:=45) (z:=36637) (w:=21439) p18401x3_4 p18401x4_6
private theorem p18401x0_6 : Sum (page 18401) 0 173 16314 := join (a:=0) (n:=96) (m:=77) (z:=(-41762)) (w:=58076) p18401x0_3 p18401x3_6
private theorem r18401 : Mixed 18401 18402 := rect_one (certify (K:=306) (blocks:=173) (s:=(-401)) (t:=16314) (by decide +kernel) s18401x0_2 p18401x0_6 (by decide +kernel))
private theorem g18401 : Mixed 18402 18413 := from_sparse (skip_interval (n:=11) (w:=0x100602148209e02048100e02) (by decide +kernel))
private theorem s18413x0_1 : Sum (candidate 18413) 1 192 790 := checked (by decide +kernel)
private theorem s18413x1_2 : Sum (candidate 18413) 193 114 (-983) := checked (by decide +kernel)
private theorem s18413x0_2 : Sum (candidate 18413) 1 306 (-193) := join (a:=1) (n:=192) (m:=114) (z:=790) (w:=(-983)) s18413x0_1 s18413x1_2
private theorem p18413x0_1 : Sum (page 18413) 0 32 49992 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18413x1_2 : Sum (page 18413) 32 32 (-40356) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18413x2_3 : Sum (page 18413) 64 32 (-51467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18413x1_3 : Sum (page 18413) 32 64 (-91823) := join (a:=32) (n:=32) (m:=32) (z:=(-40356)) (w:=(-51467)) p18413x1_2 p18413x2_3
private theorem p18413x0_3 : Sum (page 18413) 0 96 (-41831) := join (a:=0) (n:=32) (m:=64) (z:=49992) (w:=(-91823)) p18413x0_1 p18413x1_3
private theorem p18413x3_4 : Sum (page 18413) 96 32 36493 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18413x4_5 : Sum (page 18413) 128 32 5390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18413x5_6 : Sum (page 18413) 160 13 16054 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18413x4_6 : Sum (page 18413) 128 45 21444 := join (a:=128) (n:=32) (m:=13) (z:=5390) (w:=16054) p18413x4_5 p18413x5_6
private theorem p18413x3_6 : Sum (page 18413) 96 77 57937 := join (a:=96) (n:=32) (m:=45) (z:=36493) (w:=21444) p18413x3_4 p18413x4_6
private theorem p18413x0_6 : Sum (page 18413) 0 173 16106 := join (a:=0) (n:=96) (m:=77) (z:=(-41831)) (w:=57937) p18413x0_3 p18413x3_6
private theorem r18413 : Mixed 18413 18414 := rect_one (certify (K:=306) (blocks:=173) (s:=(-193)) (t:=16106) (by decide +kernel) s18413x0_2 p18413x0_6 (by decide +kernel))
private theorem g18413 : Mixed 18414 18427 := from_sparse (skip_interval (n:=13) (w:=0x20c820120236810e202018400a02) (by decide +kernel))
private theorem s18427x0_1 : Sum (candidate 18427) 1 192 601 := checked (by decide +kernel)
private theorem s18427x1_2 : Sum (candidate 18427) 193 114 (-915) := checked (by decide +kernel)
private theorem s18427x0_2 : Sum (candidate 18427) 1 306 (-314) := join (a:=1) (n:=192) (m:=114) (z:=601) (w:=(-915)) s18427x0_1 s18427x1_2
private theorem p18427x0_1 : Sum (page 18427) 0 32 49970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18427x1_2 : Sum (page 18427) 32 32 (-40258) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18427x2_3 : Sum (page 18427) 64 32 (-51384) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18427x1_3 : Sum (page 18427) 32 64 (-91642) := join (a:=32) (n:=32) (m:=32) (z:=(-40258)) (w:=(-51384)) p18427x1_2 p18427x2_3
private theorem p18427x0_3 : Sum (page 18427) 0 96 (-41672) := join (a:=0) (n:=32) (m:=64) (z:=49970) (w:=(-91642)) p18427x0_1 p18427x1_3
private theorem p18427x3_4 : Sum (page 18427) 96 32 36442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18427x4_5 : Sum (page 18427) 128 32 5430 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18427x5_6 : Sum (page 18427) 160 13 16027 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18427x4_6 : Sum (page 18427) 128 45 21457 := join (a:=128) (n:=32) (m:=13) (z:=5430) (w:=16027) p18427x4_5 p18427x5_6
private theorem p18427x3_6 : Sum (page 18427) 96 77 57899 := join (a:=96) (n:=32) (m:=45) (z:=36442) (w:=21457) p18427x3_4 p18427x4_6
private theorem p18427x0_6 : Sum (page 18427) 0 173 16227 := join (a:=0) (n:=96) (m:=77) (z:=(-41672)) (w:=57899) p18427x0_3 p18427x3_6
private theorem r18427 : Mixed 18427 18428 := rect_one (certify (K:=306) (blocks:=173) (s:=(-314)) (t:=16227) (by decide +kernel) s18427x0_2 p18427x0_6 (by decide +kernel))
private theorem g18427 : Mixed 18428 18433 := from_sparse (skip_interval (n:=5) (w:=0x9038080604) (by decide +kernel))
private theorem s18433x0_1 : Sum (candidate 18433) 1 192 646 := checked (by decide +kernel)
private theorem s18433x1_2 : Sum (candidate 18433) 193 114 (-878) := checked (by decide +kernel)
private theorem s18433x0_2 : Sum (candidate 18433) 1 306 (-232) := join (a:=1) (n:=192) (m:=114) (z:=646) (w:=(-878)) s18433x0_1 s18433x1_2
private theorem p18433x0_1 : Sum (page 18433) 0 32 49935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18433x1_2 : Sum (page 18433) 32 32 (-40282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18433x2_3 : Sum (page 18433) 64 32 (-51424) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18433x1_3 : Sum (page 18433) 32 64 (-91706) := join (a:=32) (n:=32) (m:=32) (z:=(-40282)) (w:=(-51424)) p18433x1_2 p18433x2_3
private theorem p18433x0_3 : Sum (page 18433) 0 96 (-41771) := join (a:=0) (n:=32) (m:=64) (z:=49935) (w:=(-91706)) p18433x0_1 p18433x1_3
private theorem p18433x3_4 : Sum (page 18433) 96 32 36474 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18433x4_5 : Sum (page 18433) 128 32 5470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18433x5_6 : Sum (page 18433) 160 13 15972 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18433x4_6 : Sum (page 18433) 128 45 21442 := join (a:=128) (n:=32) (m:=13) (z:=5470) (w:=15972) p18433x4_5 p18433x5_6
private theorem p18433x3_6 : Sum (page 18433) 96 77 57916 := join (a:=96) (n:=32) (m:=45) (z:=36474) (w:=21442) p18433x3_4 p18433x4_6
private theorem p18433x0_6 : Sum (page 18433) 0 173 16145 := join (a:=0) (n:=96) (m:=77) (z:=(-41771)) (w:=57916) p18433x0_3 p18433x3_6
private theorem r18433 : Mixed 18433 18434 := rect_one (certify (K:=306) (blocks:=173) (s:=(-232)) (t:=16145) (by decide +kernel) s18433x0_2 p18433x0_6 (by decide +kernel))
private theorem g18433 : Mixed 18434 18439 := from_sparse (skip_interval (n:=5) (w:=0x2338100602) (by decide +kernel))
private theorem s18439x0_1 : Sum (candidate 18439) 1 192 568 := checked (by decide +kernel)
private theorem s18439x1_2 : Sum (candidate 18439) 193 114 (-863) := checked (by decide +kernel)
private theorem s18439x0_2 : Sum (candidate 18439) 1 306 (-295) := join (a:=1) (n:=192) (m:=114) (z:=568) (w:=(-863)) s18439x0_1 s18439x1_2
private theorem p18439x0_1 : Sum (page 18439) 0 32 49921 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18439x1_2 : Sum (page 18439) 32 32 (-40212) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18439x2_3 : Sum (page 18439) 64 32 (-51437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18439x1_3 : Sum (page 18439) 32 64 (-91649) := join (a:=32) (n:=32) (m:=32) (z:=(-40212)) (w:=(-51437)) p18439x1_2 p18439x2_3
private theorem p18439x0_3 : Sum (page 18439) 0 96 (-41728) := join (a:=0) (n:=32) (m:=64) (z:=49921) (w:=(-91649)) p18439x0_1 p18439x1_3
private theorem p18439x3_4 : Sum (page 18439) 96 32 36470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18439x4_5 : Sum (page 18439) 128 32 5481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18439x5_6 : Sum (page 18439) 160 13 15985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18439x4_6 : Sum (page 18439) 128 45 21466 := join (a:=128) (n:=32) (m:=13) (z:=5481) (w:=15985) p18439x4_5 p18439x5_6
private theorem p18439x3_6 : Sum (page 18439) 96 77 57936 := join (a:=96) (n:=32) (m:=45) (z:=36470) (w:=21466) p18439x3_4 p18439x4_6
private theorem p18439x0_6 : Sum (page 18439) 0 173 16208 := join (a:=0) (n:=96) (m:=77) (z:=(-41728)) (w:=57936) p18439x0_3 p18439x3_6
private theorem r18439 : Mixed 18439 18440 := rect_one (certify (K:=306) (blocks:=173) (s:=(-295)) (t:=16208) (by decide +kernel) s18439x0_2 p18439x0_6 (by decide +kernel))
private theorem g18439 : Mixed 18440 18443 := from_sparse (skip_interval (n:=3) (w:=0x83608) (by decide +kernel))
private theorem s18443x0_1 : Sum (candidate 18443) 1 192 601 := checked (by decide +kernel)
private theorem s18443x1_2 : Sum (candidate 18443) 193 114 (-926) := checked (by decide +kernel)
private theorem s18443x0_2 : Sum (candidate 18443) 1 306 (-325) := join (a:=1) (n:=192) (m:=114) (z:=601) (w:=(-926)) s18443x0_1 s18443x1_2
private theorem p18443x0_1 : Sum (page 18443) 0 32 49954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18443x1_2 : Sum (page 18443) 32 32 (-40232) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18443x2_3 : Sum (page 18443) 64 32 (-51402) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18443x1_3 : Sum (page 18443) 32 64 (-91634) := join (a:=32) (n:=32) (m:=32) (z:=(-40232)) (w:=(-51402)) p18443x1_2 p18443x2_3
private theorem p18443x0_3 : Sum (page 18443) 0 96 (-41680) := join (a:=0) (n:=32) (m:=64) (z:=49954) (w:=(-91634)) p18443x0_1 p18443x1_3
private theorem p18443x3_4 : Sum (page 18443) 96 32 36534 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18443x4_5 : Sum (page 18443) 128 32 5425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18443x5_6 : Sum (page 18443) 160 13 15959 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18443x4_6 : Sum (page 18443) 128 45 21384 := join (a:=128) (n:=32) (m:=13) (z:=5425) (w:=15959) p18443x4_5 p18443x5_6
private theorem p18443x3_6 : Sum (page 18443) 96 77 57918 := join (a:=96) (n:=32) (m:=45) (z:=36534) (w:=21384) p18443x3_4 p18443x4_6
private theorem p18443x0_6 : Sum (page 18443) 0 173 16238 := join (a:=0) (n:=96) (m:=77) (z:=(-41680)) (w:=57918) p18443x0_3 p18443x3_6
private theorem r18443 : Mixed 18443 18444 := rect_one (certify (K:=306) (blocks:=173) (s:=(-325)) (t:=16238) (by decide +kernel) s18443x0_2 p18443x0_6 (by decide +kernel))
private theorem g18443 : Mixed 18444 18451 := from_sparse (skip_interval (n:=7) (w:=0x82610018080a04) (by decide +kernel))
private theorem s18451x0_1 : Sum (candidate 18451) 1 192 692 := checked (by decide +kernel)
private theorem s18451x1_2 : Sum (candidate 18451) 193 113 (-906) := checked (by decide +kernel)
private theorem s18451x0_2 : Sum (candidate 18451) 1 305 (-214) := join (a:=1) (n:=192) (m:=113) (z:=692) (w:=(-906)) s18451x0_1 s18451x1_2
private theorem p18451x0_1 : Sum (page 18451) 0 32 49951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18451x1_2 : Sum (page 18451) 32 32 (-40258) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18451x2_3 : Sum (page 18451) 64 32 (-51357) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18451x1_3 : Sum (page 18451) 32 64 (-91615) := join (a:=32) (n:=32) (m:=32) (z:=(-40258)) (w:=(-51357)) p18451x1_2 p18451x2_3
private theorem p18451x0_3 : Sum (page 18451) 0 96 (-41664) := join (a:=0) (n:=32) (m:=64) (z:=49951) (w:=(-91615)) p18451x0_1 p18451x1_3
private theorem p18451x3_4 : Sum (page 18451) 96 32 36442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18451x4_5 : Sum (page 18451) 128 32 5332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18451x5_6 : Sum (page 18451) 160 13 15965 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18451x4_6 : Sum (page 18451) 128 45 21297 := join (a:=128) (n:=32) (m:=13) (z:=5332) (w:=15965) p18451x4_5 p18451x5_6
private theorem p18451x3_6 : Sum (page 18451) 96 77 57739 := join (a:=96) (n:=32) (m:=45) (z:=36442) (w:=21297) p18451x3_4 p18451x4_6
private theorem p18451x0_6 : Sum (page 18451) 0 173 16075 := join (a:=0) (n:=96) (m:=77) (z:=(-41664)) (w:=57739) p18451x0_3 p18451x3_6
private theorem r18451 : Mixed 18451 18452 := rect_one (certify (K:=305) (blocks:=173) (s:=(-214)) (t:=16075) (by decide +kernel) s18451x0_2 p18451x0_6 (by decide +kernel))
private theorem g18451 : Mixed 18452 18457 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s18457x0_1 : Sum (candidate 18457) 1 192 670 := checked (by decide +kernel)
private theorem s18457x1_2 : Sum (candidate 18457) 193 113 (-922) := checked (by decide +kernel)
private theorem s18457x0_2 : Sum (candidate 18457) 1 305 (-252) := join (a:=1) (n:=192) (m:=113) (z:=670) (w:=(-922)) s18457x0_1 s18457x1_2
private theorem p18457x0_1 : Sum (page 18457) 0 32 49885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18457x1_2 : Sum (page 18457) 32 32 (-40225) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18457x2_3 : Sum (page 18457) 64 32 (-51288) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18457x1_3 : Sum (page 18457) 32 64 (-91513) := join (a:=32) (n:=32) (m:=32) (z:=(-40225)) (w:=(-51288)) p18457x1_2 p18457x2_3
private theorem p18457x0_3 : Sum (page 18457) 0 96 (-41628) := join (a:=0) (n:=32) (m:=64) (z:=49885) (w:=(-91513)) p18457x0_1 p18457x1_3
private theorem p18457x3_4 : Sum (page 18457) 96 32 36380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18457x4_5 : Sum (page 18457) 128 32 5378 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18457x5_6 : Sum (page 18457) 160 13 15983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18457x4_6 : Sum (page 18457) 128 45 21361 := join (a:=128) (n:=32) (m:=13) (z:=5378) (w:=15983) p18457x4_5 p18457x5_6
private theorem p18457x3_6 : Sum (page 18457) 96 77 57741 := join (a:=96) (n:=32) (m:=45) (z:=36380) (w:=21361) p18457x3_4 p18457x4_6
private theorem p18457x0_6 : Sum (page 18457) 0 173 16113 := join (a:=0) (n:=96) (m:=77) (z:=(-41628)) (w:=57741) p18457x0_3 p18457x3_6
private theorem r18457 : Mixed 18457 18458 := rect_one (certify (K:=305) (blocks:=173) (s:=(-252)) (t:=16113) (by decide +kernel) s18457x0_2 p18457x0_6 (by decide +kernel))
private theorem g18457 : Mixed 18458 18461 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s18461x0_1 : Sum (candidate 18461) 1 192 687 := checked (by decide +kernel)
private theorem s18461x1_2 : Sum (candidate 18461) 193 113 (-932) := checked (by decide +kernel)
private theorem s18461x0_2 : Sum (candidate 18461) 1 305 (-245) := join (a:=1) (n:=192) (m:=113) (z:=687) (w:=(-932)) s18461x0_1 s18461x1_2
private theorem p18461x0_1 : Sum (page 18461) 0 32 49910 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18461x1_2 : Sum (page 18461) 32 32 (-40190) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18461x2_3 : Sum (page 18461) 64 32 (-51329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18461x1_3 : Sum (page 18461) 32 64 (-91519) := join (a:=32) (n:=32) (m:=32) (z:=(-40190)) (w:=(-51329)) p18461x1_2 p18461x2_3
private theorem p18461x0_3 : Sum (page 18461) 0 96 (-41609) := join (a:=0) (n:=32) (m:=64) (z:=49910) (w:=(-91519)) p18461x0_1 p18461x1_3
private theorem p18461x3_4 : Sum (page 18461) 96 32 36334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18461x4_5 : Sum (page 18461) 128 32 5403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18461x5_6 : Sum (page 18461) 160 13 15978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18461x4_6 : Sum (page 18461) 128 45 21381 := join (a:=128) (n:=32) (m:=13) (z:=5403) (w:=15978) p18461x4_5 p18461x5_6
private theorem p18461x3_6 : Sum (page 18461) 96 77 57715 := join (a:=96) (n:=32) (m:=45) (z:=36334) (w:=21381) p18461x3_4 p18461x4_6
private theorem p18461x0_6 : Sum (page 18461) 0 173 16106 := join (a:=0) (n:=96) (m:=77) (z:=(-41609)) (w:=57715) p18461x0_3 p18461x3_6
private theorem r18461 : Mixed 18461 18462 := rect_one (certify (K:=305) (blocks:=173) (s:=(-245)) (t:=16106) (by decide +kernel) s18461x0_2 p18461x0_6 (by decide +kernel))
private theorem g18461 : Mixed 18462 18481 := from_sparse (skip_interval (n:=19) (w:=0x402202048103202188200602058107602018804a02) (by decide +kernel))
private theorem s18481x0_1 : Sum (candidate 18481) 1 192 731 := checked (by decide +kernel)
private theorem s18481x1_2 : Sum (candidate 18481) 193 113 (-1101) := checked (by decide +kernel)
private theorem s18481x0_2 : Sum (candidate 18481) 1 305 (-370) := join (a:=1) (n:=192) (m:=113) (z:=731) (w:=(-1101)) s18481x0_1 s18481x1_2
private theorem p18481x0_1 : Sum (page 18481) 0 32 49830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18481x1_2 : Sum (page 18481) 32 32 (-40147) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18481x2_3 : Sum (page 18481) 64 32 (-51287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18481x1_3 : Sum (page 18481) 32 64 (-91434) := join (a:=32) (n:=32) (m:=32) (z:=(-40147)) (w:=(-51287)) p18481x1_2 p18481x2_3
private theorem p18481x0_3 : Sum (page 18481) 0 96 (-41604) := join (a:=0) (n:=32) (m:=64) (z:=49830) (w:=(-91434)) p18481x0_1 p18481x1_3
private theorem p18481x3_4 : Sum (page 18481) 96 32 36415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18481x4_5 : Sum (page 18481) 128 32 5437 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18481x5_6 : Sum (page 18481) 160 13 15983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18481x4_6 : Sum (page 18481) 128 45 21420 := join (a:=128) (n:=32) (m:=13) (z:=5437) (w:=15983) p18481x4_5 p18481x5_6
private theorem p18481x3_6 : Sum (page 18481) 96 77 57835 := join (a:=96) (n:=32) (m:=45) (z:=36415) (w:=21420) p18481x3_4 p18481x4_6
private theorem p18481x0_6 : Sum (page 18481) 0 173 16231 := join (a:=0) (n:=96) (m:=77) (z:=(-41604)) (w:=57835) p18481x0_3 p18481x3_6
private theorem r18481 : Mixed 18481 18482 := rect_one (certify (K:=305) (blocks:=173) (s:=(-370)) (t:=16231) (by decide +kernel) s18481x0_2 p18481x0_6 (by decide +kernel))
private theorem g18481 : Mixed 18482 18493 := from_sparse (skip_interval (n:=11) (w:=0x101602018200e02028100602) (by decide +kernel))
private theorem s18493x0_1 : Sum (candidate 18493) 1 192 777 := checked (by decide +kernel)
private theorem s18493x1_2 : Sum (candidate 18493) 193 113 (-948) := checked (by decide +kernel)
private theorem s18493x0_2 : Sum (candidate 18493) 1 305 (-171) := join (a:=1) (n:=192) (m:=113) (z:=777) (w:=(-948)) s18493x0_1 s18493x1_2
private theorem p18493x0_1 : Sum (page 18493) 0 32 49772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18493x1_2 : Sum (page 18493) 32 32 (-40141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18493x2_3 : Sum (page 18493) 64 32 (-51254) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18493x1_3 : Sum (page 18493) 32 64 (-91395) := join (a:=32) (n:=32) (m:=32) (z:=(-40141)) (w:=(-51254)) p18493x1_2 p18493x2_3
private theorem p18493x0_3 : Sum (page 18493) 0 96 (-41623) := join (a:=0) (n:=32) (m:=64) (z:=49772) (w:=(-91395)) p18493x0_1 p18493x1_3
private theorem p18493x3_4 : Sum (page 18493) 96 32 36329 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18493x4_5 : Sum (page 18493) 128 32 5402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18493x5_6 : Sum (page 18493) 160 13 15924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18493x4_6 : Sum (page 18493) 128 45 21326 := join (a:=128) (n:=32) (m:=13) (z:=5402) (w:=15924) p18493x4_5 p18493x5_6
private theorem p18493x3_6 : Sum (page 18493) 96 77 57655 := join (a:=96) (n:=32) (m:=45) (z:=36329) (w:=21326) p18493x3_4 p18493x4_6
private theorem p18493x0_6 : Sum (page 18493) 0 173 16032 := join (a:=0) (n:=96) (m:=77) (z:=(-41623)) (w:=57655) p18493x0_3 p18493x3_6
private theorem r18493 : Mixed 18493 18494 := rect_one (certify (K:=305) (blocks:=173) (s:=(-171)) (t:=16032) (by decide +kernel) s18493x0_2 p18493x0_6 (by decide +kernel))
private theorem g18493 : Mixed 18494 18503 := from_sparse (skip_interval (n:=9) (w:=0x2018101a021a9003602) (by decide +kernel))
private theorem s18503x0_1 : Sum (candidate 18503) 1 192 791 := checked (by decide +kernel)
private theorem s18503x1_2 : Sum (candidate 18503) 193 113 (-909) := checked (by decide +kernel)
private theorem s18503x0_2 : Sum (candidate 18503) 1 305 (-118) := join (a:=1) (n:=192) (m:=113) (z:=791) (w:=(-909)) s18503x0_1 s18503x1_2
private theorem p18503x0_1 : Sum (page 18503) 0 32 49730 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18503x1_2 : Sum (page 18503) 32 32 (-40058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18503x2_3 : Sum (page 18503) 64 32 (-51195) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18503x1_3 : Sum (page 18503) 32 64 (-91253) := join (a:=32) (n:=32) (m:=32) (z:=(-40058)) (w:=(-51195)) p18503x1_2 p18503x2_3
private theorem p18503x0_3 : Sum (page 18503) 0 96 (-41523) := join (a:=0) (n:=32) (m:=64) (z:=49730) (w:=(-91253)) p18503x0_1 p18503x1_3
private theorem p18503x3_4 : Sum (page 18503) 96 32 36300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18503x4_5 : Sum (page 18503) 128 32 5326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18503x5_6 : Sum (page 18503) 160 13 15876 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18503x4_6 : Sum (page 18503) 128 45 21202 := join (a:=128) (n:=32) (m:=13) (z:=5326) (w:=15876) p18503x4_5 p18503x5_6
private theorem p18503x3_6 : Sum (page 18503) 96 77 57502 := join (a:=96) (n:=32) (m:=45) (z:=36300) (w:=21202) p18503x3_4 p18503x4_6
private theorem p18503x0_6 : Sum (page 18503) 0 173 15979 := join (a:=0) (n:=96) (m:=77) (z:=(-41523)) (w:=57502) p18503x0_3 p18503x3_6
private theorem r18503 : Mixed 18503 18504 := rect_one (certify (K:=305) (blocks:=173) (s:=(-118)) (t:=15979) (by decide +kernel) s18503x0_2 p18503x0_6 (by decide +kernel))
private theorem g18503 : Mixed 18504 18517 := from_sparse (skip_interval (n:=13) (w:=0x402808121035808a604018080a08) (by decide +kernel))
private theorem s18517x0_1 : Sum (candidate 18517) 1 192 614 := checked (by decide +kernel)
private theorem s18517x1_2 : Sum (candidate 18517) 193 112 (-900) := checked (by decide +kernel)
private theorem s18517x0_2 : Sum (candidate 18517) 1 304 (-286) := join (a:=1) (n:=192) (m:=112) (z:=614) (w:=(-900)) s18517x0_1 s18517x1_2
private theorem p18517x0_1 : Sum (page 18517) 0 32 49724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18517x1_2 : Sum (page 18517) 32 32 (-40087) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18517x2_3 : Sum (page 18517) 64 32 (-51194) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18517x1_3 : Sum (page 18517) 32 64 (-91281) := join (a:=32) (n:=32) (m:=32) (z:=(-40087)) (w:=(-51194)) p18517x1_2 p18517x2_3
private theorem p18517x0_3 : Sum (page 18517) 0 96 (-41557) := join (a:=0) (n:=32) (m:=64) (z:=49724) (w:=(-91281)) p18517x0_1 p18517x1_3
private theorem p18517x3_4 : Sum (page 18517) 96 32 36320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18517x4_5 : Sum (page 18517) 128 32 5389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18517x5_6 : Sum (page 18517) 160 13 15943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18517x4_6 : Sum (page 18517) 128 45 21332 := join (a:=128) (n:=32) (m:=13) (z:=5389) (w:=15943) p18517x4_5 p18517x5_6
private theorem p18517x3_6 : Sum (page 18517) 96 77 57652 := join (a:=96) (n:=32) (m:=45) (z:=36320) (w:=21332) p18517x3_4 p18517x4_6
private theorem p18517x0_6 : Sum (page 18517) 0 173 16095 := join (a:=0) (n:=96) (m:=77) (z:=(-41557)) (w:=57652) p18517x0_3 p18517x3_6
private theorem r18517 : Mixed 18517 18518 := rect_one (certify (K:=304) (blocks:=173) (s:=(-286)) (t:=16095) (by decide +kernel) s18517x0_2 p18517x0_6 (by decide +kernel))
private theorem g18517 : Mixed 18518 18521 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s18521x0_1 : Sum (candidate 18521) 1 192 568 := checked (by decide +kernel)
private theorem s18521x1_2 : Sum (candidate 18521) 193 112 (-884) := checked (by decide +kernel)
private theorem s18521x0_2 : Sum (candidate 18521) 1 304 (-316) := join (a:=1) (n:=192) (m:=112) (z:=568) (w:=(-884)) s18521x0_1 s18521x1_2
private theorem p18521x0_1 : Sum (page 18521) 0 32 49707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18521x1_2 : Sum (page 18521) 32 32 (-40097) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18521x2_3 : Sum (page 18521) 64 32 (-51167) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18521x1_3 : Sum (page 18521) 32 64 (-91264) := join (a:=32) (n:=32) (m:=32) (z:=(-40097)) (w:=(-51167)) p18521x1_2 p18521x2_3
private theorem p18521x0_3 : Sum (page 18521) 0 96 (-41557) := join (a:=0) (n:=32) (m:=64) (z:=49707) (w:=(-91264)) p18521x0_1 p18521x1_3
private theorem p18521x3_4 : Sum (page 18521) 96 32 36337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18521x4_5 : Sum (page 18521) 128 32 5430 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18521x5_6 : Sum (page 18521) 160 13 15915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18521x4_6 : Sum (page 18521) 128 45 21345 := join (a:=128) (n:=32) (m:=13) (z:=5430) (w:=15915) p18521x4_5 p18521x5_6
private theorem p18521x3_6 : Sum (page 18521) 96 77 57682 := join (a:=96) (n:=32) (m:=45) (z:=36337) (w:=21345) p18521x3_4 p18521x4_6
private theorem p18521x0_6 : Sum (page 18521) 0 173 16125 := join (a:=0) (n:=96) (m:=77) (z:=(-41557)) (w:=57682) p18521x0_3 p18521x3_6
private theorem r18521 : Mixed 18521 18522 := rect_one (certify (K:=304) (blocks:=173) (s:=(-316)) (t:=16125) (by decide +kernel) s18521x0_2 p18521x0_6 (by decide +kernel))
private theorem g18521 : Mixed 18522 18523 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s18523x0_1 : Sum (candidate 18523) 1 192 563 := checked (by decide +kernel)
private theorem s18523x1_2 : Sum (candidate 18523) 193 112 (-900) := checked (by decide +kernel)
private theorem s18523x0_2 : Sum (candidate 18523) 1 304 (-337) := join (a:=1) (n:=192) (m:=112) (z:=563) (w:=(-900)) s18523x0_1 s18523x1_2
private theorem p18523x0_1 : Sum (page 18523) 0 32 49738 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18523x1_2 : Sum (page 18523) 32 32 (-40110) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18523x2_3 : Sum (page 18523) 64 32 (-51153) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18523x1_3 : Sum (page 18523) 32 64 (-91263) := join (a:=32) (n:=32) (m:=32) (z:=(-40110)) (w:=(-51153)) p18523x1_2 p18523x2_3
private theorem p18523x0_3 : Sum (page 18523) 0 96 (-41525) := join (a:=0) (n:=32) (m:=64) (z:=49738) (w:=(-91263)) p18523x0_1 p18523x1_3
private theorem p18523x3_4 : Sum (page 18523) 96 32 36345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18523x4_5 : Sum (page 18523) 128 32 5394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18523x5_6 : Sum (page 18523) 160 13 15932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18523x4_6 : Sum (page 18523) 128 45 21326 := join (a:=128) (n:=32) (m:=13) (z:=5394) (w:=15932) p18523x4_5 p18523x5_6
private theorem p18523x3_6 : Sum (page 18523) 96 77 57671 := join (a:=96) (n:=32) (m:=45) (z:=36345) (w:=21326) p18523x3_4 p18523x4_6
private theorem p18523x0_6 : Sum (page 18523) 0 173 16146 := join (a:=0) (n:=96) (m:=77) (z:=(-41525)) (w:=57671) p18523x0_3 p18523x3_6
private theorem r18523 : Mixed 18523 18524 := rect_one (certify (K:=304) (blocks:=173) (s:=(-337)) (t:=16146) (by decide +kernel) s18523x0_2 p18523x0_6 (by decide +kernel))
private theorem g18523 : Mixed 18524 18539 := from_sparse (skip_interval (n:=15) (w:=0x80608028085604048080e20308080604) (by decide +kernel))
private theorem s18539x0_1 : Sum (candidate 18539) 1 192 631 := checked (by decide +kernel)
private theorem s18539x1_2 : Sum (candidate 18539) 193 112 (-882) := checked (by decide +kernel)
private theorem s18539x0_2 : Sum (candidate 18539) 1 304 (-251) := join (a:=1) (n:=192) (m:=112) (z:=631) (w:=(-882)) s18539x0_1 s18539x1_2
private theorem p18539x0_1 : Sum (page 18539) 0 32 49658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18539x1_2 : Sum (page 18539) 32 32 (-40031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18539x2_3 : Sum (page 18539) 64 32 (-51170) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18539x1_3 : Sum (page 18539) 32 64 (-91201) := join (a:=32) (n:=32) (m:=32) (z:=(-40031)) (w:=(-51170)) p18539x1_2 p18539x2_3
private theorem p18539x0_3 : Sum (page 18539) 0 96 (-41543) := join (a:=0) (n:=32) (m:=64) (z:=49658) (w:=(-91201)) p18539x0_1 p18539x1_3
private theorem p18539x3_4 : Sum (page 18539) 96 32 36230 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18539x4_5 : Sum (page 18539) 128 32 5438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18539x5_6 : Sum (page 18539) 160 13 15935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18539x4_6 : Sum (page 18539) 128 45 21373 := join (a:=128) (n:=32) (m:=13) (z:=5438) (w:=15935) p18539x4_5 p18539x5_6
private theorem p18539x3_6 : Sum (page 18539) 96 77 57603 := join (a:=96) (n:=32) (m:=45) (z:=36230) (w:=21373) p18539x3_4 p18539x4_6
private theorem p18539x0_6 : Sum (page 18539) 0 173 16060 := join (a:=0) (n:=96) (m:=77) (z:=(-41543)) (w:=57603) p18539x0_3 p18539x3_6
private theorem r18539 : Mixed 18539 18540 := rect_one (certify (K:=304) (blocks:=173) (s:=(-251)) (t:=16060) (by decide +kernel) s18539x0_2 p18539x0_6 (by decide +kernel))
private theorem g18539 : Mixed 18540 18541 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s18541x0_1 : Sum (candidate 18541) 1 192 696 := checked (by decide +kernel)
private theorem s18541x1_2 : Sum (candidate 18541) 193 112 (-947) := checked (by decide +kernel)
private theorem s18541x0_2 : Sum (candidate 18541) 1 304 (-251) := join (a:=1) (n:=192) (m:=112) (z:=696) (w:=(-947)) s18541x0_1 s18541x1_2
private theorem p18541x0_1 : Sum (page 18541) 0 32 49629 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18541x1_2 : Sum (page 18541) 32 32 (-39963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18541x2_3 : Sum (page 18541) 64 32 (-51171) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18541x1_3 : Sum (page 18541) 32 64 (-91134) := join (a:=32) (n:=32) (m:=32) (z:=(-39963)) (w:=(-51171)) p18541x1_2 p18541x2_3
private theorem p18541x0_3 : Sum (page 18541) 0 96 (-41505) := join (a:=0) (n:=32) (m:=64) (z:=49629) (w:=(-91134)) p18541x0_1 p18541x1_3
private theorem p18541x3_4 : Sum (page 18541) 96 32 36272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18541x4_5 : Sum (page 18541) 128 32 5393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18541x5_6 : Sum (page 18541) 160 13 15900 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18541x4_6 : Sum (page 18541) 128 45 21293 := join (a:=128) (n:=32) (m:=13) (z:=5393) (w:=15900) p18541x4_5 p18541x5_6
private theorem p18541x3_6 : Sum (page 18541) 96 77 57565 := join (a:=96) (n:=32) (m:=45) (z:=36272) (w:=21293) p18541x3_4 p18541x4_6
private theorem p18541x0_6 : Sum (page 18541) 0 173 16060 := join (a:=0) (n:=96) (m:=77) (z:=(-41505)) (w:=57565) p18541x0_3 p18541x3_6
private theorem r18541 : Mixed 18541 18542 := rect_one (certify (K:=304) (blocks:=173) (s:=(-251)) (t:=16060) (by decide +kernel) s18541x0_2 p18541x0_6 (by decide +kernel))
private theorem g18541 : Mixed 18542 18553 := from_sparse (skip_interval (n:=11) (w:=0x201a02288102202028400602) (by decide +kernel))
private theorem s18553x0_1 : Sum (candidate 18553) 1 192 763 := checked (by decide +kernel)
private theorem s18553x1_2 : Sum (candidate 18553) 193 112 (-1021) := checked (by decide +kernel)
private theorem s18553x0_2 : Sum (candidate 18553) 1 304 (-258) := join (a:=1) (n:=192) (m:=112) (z:=763) (w:=(-1021)) s18553x0_1 s18553x1_2
private theorem p18553x0_1 : Sum (page 18553) 0 32 49667 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18553x1_2 : Sum (page 18553) 32 32 (-39973) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18553x2_3 : Sum (page 18553) 64 32 (-51063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18553x1_3 : Sum (page 18553) 32 64 (-91036) := join (a:=32) (n:=32) (m:=32) (z:=(-39973)) (w:=(-51063)) p18553x1_2 p18553x2_3
private theorem p18553x0_3 : Sum (page 18553) 0 96 (-41369) := join (a:=0) (n:=32) (m:=64) (z:=49667) (w:=(-91036)) p18553x0_1 p18553x1_3
private theorem p18553x3_4 : Sum (page 18553) 96 32 36241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18553x4_5 : Sum (page 18553) 128 32 5326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18553x5_6 : Sum (page 18553) 160 13 15869 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18553x4_6 : Sum (page 18553) 128 45 21195 := join (a:=128) (n:=32) (m:=13) (z:=5326) (w:=15869) p18553x4_5 p18553x5_6
private theorem p18553x3_6 : Sum (page 18553) 96 77 57436 := join (a:=96) (n:=32) (m:=45) (z:=36241) (w:=21195) p18553x3_4 p18553x4_6
private theorem p18553x0_6 : Sum (page 18553) 0 173 16067 := join (a:=0) (n:=96) (m:=77) (z:=(-41369)) (w:=57436) p18553x0_3 p18553x3_6
private theorem r18553 : Mixed 18553 18554 := rect_one (certify (K:=304) (blocks:=173) (s:=(-258)) (t:=16067) (by decide +kernel) s18553x0_2 p18553x0_6 (by decide +kernel))
private theorem g18553 : Mixed 18554 18583 := from_sparse (skip_interval (n:=29) (w:=0x20881006020684032020181062020f820120202810260201a008602038100602) (by decide +kernel))
private theorem s18583x0_1 : Sum (candidate 18583) 1 192 605 := checked (by decide +kernel)
private theorem s18583x1_2 : Sum (candidate 18583) 193 113 (-947) := checked (by decide +kernel)
private theorem s18583x0_2 : Sum (candidate 18583) 1 305 (-342) := join (a:=1) (n:=192) (m:=113) (z:=605) (w:=(-947)) s18583x0_1 s18583x1_2
private theorem p18583x0_1 : Sum (page 18583) 0 32 49585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18583x1_2 : Sum (page 18583) 32 32 (-39914) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18583x2_3 : Sum (page 18583) 64 32 (-50958) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18583x1_3 : Sum (page 18583) 32 64 (-90872) := join (a:=32) (n:=32) (m:=32) (z:=(-39914)) (w:=(-50958)) p18583x1_2 p18583x2_3
private theorem p18583x0_3 : Sum (page 18583) 0 96 (-41287) := join (a:=0) (n:=32) (m:=64) (z:=49585) (w:=(-90872)) p18583x0_1 p18583x1_3
private theorem p18583x3_4 : Sum (page 18583) 96 32 36187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18583x4_5 : Sum (page 18583) 128 32 5426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18583x5_6 : Sum (page 18583) 160 12 29602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18583x4_6 : Sum (page 18583) 128 44 35028 := join (a:=128) (n:=32) (m:=12) (z:=5426) (w:=29602) p18583x4_5 p18583x5_6
private theorem p18583x3_6 : Sum (page 18583) 96 76 71215 := join (a:=96) (n:=32) (m:=44) (z:=36187) (w:=35028) p18583x3_4 p18583x4_6
private theorem p18583x0_6 : Sum (page 18583) 0 172 29928 := join (a:=0) (n:=96) (m:=76) (z:=(-41287)) (w:=71215) p18583x0_3 p18583x3_6
private theorem r18583 : Mixed 18583 18584 := rect_one (certify (K:=305) (blocks:=172) (s:=(-342)) (t:=29928) (by decide +kernel) s18583x0_2 p18583x0_6 (by decide +kernel))
private theorem g18583 : Mixed 18584 18587 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s18587x0_1 : Sum (candidate 18587) 1 192 669 := checked (by decide +kernel)
private theorem s18587x1_2 : Sum (candidate 18587) 193 113 (-888) := checked (by decide +kernel)
private theorem s18587x0_2 : Sum (candidate 18587) 1 305 (-219) := join (a:=1) (n:=192) (m:=113) (z:=669) (w:=(-888)) s18587x0_1 s18587x1_2
private theorem p18587x0_1 : Sum (page 18587) 0 32 49568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18587x1_2 : Sum (page 18587) 32 32 (-39947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18587x2_3 : Sum (page 18587) 64 32 (-51024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18587x1_3 : Sum (page 18587) 32 64 (-90971) := join (a:=32) (n:=32) (m:=32) (z:=(-39947)) (w:=(-51024)) p18587x1_2 p18587x2_3
private theorem p18587x0_3 : Sum (page 18587) 0 96 (-41403) := join (a:=0) (n:=32) (m:=64) (z:=49568) (w:=(-90971)) p18587x0_1 p18587x1_3
private theorem p18587x3_4 : Sum (page 18587) 96 32 36201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18587x4_5 : Sum (page 18587) 128 32 5387 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18587x5_6 : Sum (page 18587) 160 12 29620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18587x4_6 : Sum (page 18587) 128 44 35007 := join (a:=128) (n:=32) (m:=12) (z:=5387) (w:=29620) p18587x4_5 p18587x5_6
private theorem p18587x3_6 : Sum (page 18587) 96 76 71208 := join (a:=96) (n:=32) (m:=44) (z:=36201) (w:=35007) p18587x3_4 p18587x4_6
private theorem p18587x0_6 : Sum (page 18587) 0 172 29805 := join (a:=0) (n:=96) (m:=76) (z:=(-41403)) (w:=71208) p18587x0_3 p18587x3_6
private theorem r18587 : Mixed 18587 18588 := rect_one (certify (K:=305) (blocks:=172) (s:=(-219)) (t:=29805) (by decide +kernel) s18587x0_2 p18587x0_6 (by decide +kernel))
private theorem g18587 : Mixed 18588 18593 := from_sparse (skip_interval (n:=5) (w:=0x20018083a04) (by decide +kernel))
private theorem s18593x0_1 : Sum (candidate 18593) 1 192 709 := checked (by decide +kernel)
private theorem s18593x1_2 : Sum (candidate 18593) 193 113 (-834) := checked (by decide +kernel)
private theorem s18593x0_2 : Sum (candidate 18593) 1 305 (-125) := join (a:=1) (n:=192) (m:=113) (z:=709) (w:=(-834)) s18593x0_1 s18593x1_2
private theorem p18593x0_1 : Sum (page 18593) 0 32 49543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18593x1_2 : Sum (page 18593) 32 32 (-39954) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18593x2_3 : Sum (page 18593) 64 32 (-51031) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18593x1_3 : Sum (page 18593) 32 64 (-90985) := join (a:=32) (n:=32) (m:=32) (z:=(-39954)) (w:=(-51031)) p18593x1_2 p18593x2_3
private theorem p18593x0_3 : Sum (page 18593) 0 96 (-41442) := join (a:=0) (n:=32) (m:=64) (z:=49543) (w:=(-90985)) p18593x0_1 p18593x1_3
private theorem p18593x3_4 : Sum (page 18593) 96 32 36188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18593x4_5 : Sum (page 18593) 128 32 5357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18593x5_6 : Sum (page 18593) 160 12 29608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18593x4_6 : Sum (page 18593) 128 44 34965 := join (a:=128) (n:=32) (m:=12) (z:=5357) (w:=29608) p18593x4_5 p18593x5_6
private theorem p18593x3_6 : Sum (page 18593) 96 76 71153 := join (a:=96) (n:=32) (m:=44) (z:=36188) (w:=34965) p18593x3_4 p18593x4_6
private theorem p18593x0_6 : Sum (page 18593) 0 172 29711 := join (a:=0) (n:=96) (m:=76) (z:=(-41442)) (w:=71153) p18593x0_3 p18593x3_6
private theorem r18593 : Mixed 18593 18594 := rect_one (certify (K:=305) (blocks:=172) (s:=(-125)) (t:=29711) (by decide +kernel) s18593x0_2 p18593x0_6 (by decide +kernel))
private theorem g18593 : Mixed 18594 18617 := from_sparse (skip_interval (n:=23) (w:=0x200602038104a02018402e02028103602058200e02018100a02) (by decide +kernel))
private theorem s18617x0_1 : Sum (candidate 18617) 1 192 704 := checked (by decide +kernel)
private theorem s18617x1_2 : Sum (candidate 18617) 193 112 (-753) := checked (by decide +kernel)
private theorem s18617x0_2 : Sum (candidate 18617) 1 304 (-49) := join (a:=1) (n:=192) (m:=112) (z:=704) (w:=(-753)) s18617x0_1 s18617x1_2
private theorem p18617x0_1 : Sum (page 18617) 0 32 49451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18617x1_2 : Sum (page 18617) 32 32 (-39816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18617x2_3 : Sum (page 18617) 64 32 (-51015) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18617x1_3 : Sum (page 18617) 32 64 (-90831) := join (a:=32) (n:=32) (m:=32) (z:=(-39816)) (w:=(-51015)) p18617x1_2 p18617x2_3
private theorem p18617x0_3 : Sum (page 18617) 0 96 (-41380) := join (a:=0) (n:=32) (m:=64) (z:=49451) (w:=(-90831)) p18617x0_1 p18617x1_3
private theorem p18617x3_4 : Sum (page 18617) 96 32 36041 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18617x4_5 : Sum (page 18617) 128 32 5350 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18617x5_6 : Sum (page 18617) 160 12 29527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18617x4_6 : Sum (page 18617) 128 44 34877 := join (a:=128) (n:=32) (m:=12) (z:=5350) (w:=29527) p18617x4_5 p18617x5_6
private theorem p18617x3_6 : Sum (page 18617) 96 76 70918 := join (a:=96) (n:=32) (m:=44) (z:=36041) (w:=34877) p18617x3_4 p18617x4_6
private theorem p18617x0_6 : Sum (page 18617) 0 172 29538 := join (a:=0) (n:=96) (m:=76) (z:=(-41380)) (w:=70918) p18617x0_3 p18617x3_6
private theorem r18617 : Mixed 18617 18618 := rect_one (certify (K:=304) (blocks:=172) (s:=(-49)) (t:=29538) (by decide +kernel) s18617x0_2 p18617x0_6 (by decide +kernel))
private theorem g18617 : Mixed 18618 18637 := from_sparse (skip_interval (n:=19) (w:=0x100a02018203e020681006023e9001602048105602) (by decide +kernel))
private theorem s18637x0_1 : Sum (candidate 18637) 1 192 757 := checked (by decide +kernel)
private theorem s18637x1_2 : Sum (candidate 18637) 193 112 (-941) := checked (by decide +kernel)
private theorem s18637x0_2 : Sum (candidate 18637) 1 304 (-184) := join (a:=1) (n:=192) (m:=112) (z:=757) (w:=(-941)) s18637x0_1 s18637x1_2
private theorem p18637x0_1 : Sum (page 18637) 0 32 49444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18637x1_2 : Sum (page 18637) 32 32 (-39884) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18637x2_3 : Sum (page 18637) 64 32 (-50888) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18637x1_3 : Sum (page 18637) 32 64 (-90772) := join (a:=32) (n:=32) (m:=32) (z:=(-39884)) (w:=(-50888)) p18637x1_2 p18637x2_3
private theorem p18637x0_3 : Sum (page 18637) 0 96 (-41328) := join (a:=0) (n:=32) (m:=64) (z:=49444) (w:=(-90772)) p18637x0_1 p18637x1_3
private theorem p18637x3_4 : Sum (page 18637) 96 32 36090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18637x4_5 : Sum (page 18637) 128 32 5396 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18637x5_6 : Sum (page 18637) 160 12 29515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18637x4_6 : Sum (page 18637) 128 44 34911 := join (a:=128) (n:=32) (m:=12) (z:=5396) (w:=29515) p18637x4_5 p18637x5_6
private theorem p18637x3_6 : Sum (page 18637) 96 76 71001 := join (a:=96) (n:=32) (m:=44) (z:=36090) (w:=34911) p18637x3_4 p18637x4_6
private theorem p18637x0_6 : Sum (page 18637) 0 172 29673 := join (a:=0) (n:=96) (m:=76) (z:=(-41328)) (w:=71001) p18637x0_3 p18637x3_6
private theorem r18637 : Mixed 18637 18638 := rect_one (certify (K:=304) (blocks:=172) (s:=(-184)) (t:=29673) (by decide +kernel) s18637x0_2 p18637x0_6 (by decide +kernel))
private theorem g18637 : Mixed 18638 18661 := from_sparse (skip_interval (n:=23) (w:=0x105e020d8800a020b8100602088203a0201810ce02038401202) (by decide +kernel))
private theorem s18661x0_1 : Sum (candidate 18661) 1 192 915 := checked (by decide +kernel)
private theorem s18661x1_2 : Sum (candidate 18661) 193 112 (-1051) := checked (by decide +kernel)
private theorem s18661x0_2 : Sum (candidate 18661) 1 304 (-136) := join (a:=1) (n:=192) (m:=112) (z:=915) (w:=(-1051)) s18661x0_1 s18661x1_2
private theorem p18661x0_1 : Sum (page 18661) 0 32 49318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18661x1_2 : Sum (page 18661) 32 32 (-39760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18661x2_3 : Sum (page 18661) 64 32 (-50745) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18661x1_3 : Sum (page 18661) 32 64 (-90505) := join (a:=32) (n:=32) (m:=32) (z:=(-39760)) (w:=(-50745)) p18661x1_2 p18661x2_3
private theorem p18661x0_3 : Sum (page 18661) 0 96 (-41187) := join (a:=0) (n:=32) (m:=64) (z:=49318) (w:=(-90505)) p18661x0_1 p18661x1_3
private theorem p18661x3_4 : Sum (page 18661) 96 32 36018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18661x4_5 : Sum (page 18661) 128 32 5350 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18661x5_6 : Sum (page 18661) 160 12 29444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18661x4_6 : Sum (page 18661) 128 44 34794 := join (a:=128) (n:=32) (m:=12) (z:=5350) (w:=29444) p18661x4_5 p18661x5_6
private theorem p18661x3_6 : Sum (page 18661) 96 76 70812 := join (a:=96) (n:=32) (m:=44) (z:=36018) (w:=34794) p18661x3_4 p18661x4_6
private theorem p18661x0_6 : Sum (page 18661) 0 172 29625 := join (a:=0) (n:=96) (m:=76) (z:=(-41187)) (w:=70812) p18661x0_3 p18661x3_6
private theorem r18661 : Mixed 18661 18662 := rect_one (certify (K:=304) (blocks:=172) (s:=(-136)) (t:=29625) (by decide +kernel) s18661x0_2 p18661x0_6 (by decide +kernel))
private theorem g18661 : Mixed 18662 18671 := from_sparse (skip_interval (n:=9) (w:=0x2018101602028200602) (by decide +kernel))
private theorem s18671x0_1 : Sum (candidate 18671) 1 192 756 := checked (by decide +kernel)
private theorem s18671x1_2 : Sum (candidate 18671) 193 112 (-896) := checked (by decide +kernel)
private theorem s18671x0_2 : Sum (candidate 18671) 1 304 (-140) := join (a:=1) (n:=192) (m:=112) (z:=756) (w:=(-896)) s18671x0_1 s18671x1_2
private theorem p18671x0_1 : Sum (page 18671) 0 32 49322 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18671x1_2 : Sum (page 18671) 32 32 (-39709) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18671x2_3 : Sum (page 18671) 64 32 (-50798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18671x1_3 : Sum (page 18671) 32 64 (-90507) := join (a:=32) (n:=32) (m:=32) (z:=(-39709)) (w:=(-50798)) p18671x1_2 p18671x2_3
private theorem p18671x0_3 : Sum (page 18671) 0 96 (-41185) := join (a:=0) (n:=32) (m:=64) (z:=49322) (w:=(-90507)) p18671x0_1 p18671x1_3
private theorem p18671x3_4 : Sum (page 18671) 96 32 36081 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18671x4_5 : Sum (page 18671) 128 32 5318 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18671x5_6 : Sum (page 18671) 160 12 29415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18671x4_6 : Sum (page 18671) 128 44 34733 := join (a:=128) (n:=32) (m:=12) (z:=5318) (w:=29415) p18671x4_5 p18671x5_6
private theorem p18671x3_6 : Sum (page 18671) 96 76 70814 := join (a:=96) (n:=32) (m:=44) (z:=36081) (w:=34733) p18671x3_4 p18671x4_6
private theorem p18671x0_6 : Sum (page 18671) 0 172 29629 := join (a:=0) (n:=96) (m:=76) (z:=(-41185)) (w:=70814) p18671x0_3 p18671x3_6
private theorem r18671 : Mixed 18671 18672 := rect_one (certify (K:=304) (blocks:=172) (s:=(-140)) (t:=29629) (by decide +kernel) s18671x0_2 p18671x0_6 (by decide +kernel))
private theorem g18671 : Mixed 18672 18679 := from_sparse (skip_interval (n:=7) (w:=0x82604048088e10) (by decide +kernel))
private theorem s18679x0_1 : Sum (candidate 18679) 1 192 527 := checked (by decide +kernel)
private theorem s18679x1_2 : Sum (candidate 18679) 193 111 (-843) := checked (by decide +kernel)
private theorem s18679x0_2 : Sum (candidate 18679) 1 303 (-316) := join (a:=1) (n:=192) (m:=111) (z:=527) (w:=(-843)) s18679x0_1 s18679x1_2
private theorem p18679x0_1 : Sum (page 18679) 0 32 49296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18679x1_2 : Sum (page 18679) 32 32 (-39771) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18679x2_3 : Sum (page 18679) 64 32 (-50654) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18679x1_3 : Sum (page 18679) 32 64 (-90425) := join (a:=32) (n:=32) (m:=32) (z:=(-39771)) (w:=(-50654)) p18679x1_2 p18679x2_3
private theorem p18679x0_3 : Sum (page 18679) 0 96 (-41129) := join (a:=0) (n:=32) (m:=64) (z:=49296) (w:=(-90425)) p18679x0_1 p18679x1_3
private theorem p18679x3_4 : Sum (page 18679) 96 32 36038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18679x4_5 : Sum (page 18679) 128 32 5391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18679x5_6 : Sum (page 18679) 160 12 29408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18679x4_6 : Sum (page 18679) 128 44 34799 := join (a:=128) (n:=32) (m:=12) (z:=5391) (w:=29408) p18679x4_5 p18679x5_6
private theorem p18679x3_6 : Sum (page 18679) 96 76 70837 := join (a:=96) (n:=32) (m:=44) (z:=36038) (w:=34799) p18679x3_4 p18679x4_6
private theorem p18679x0_6 : Sum (page 18679) 0 172 29708 := join (a:=0) (n:=96) (m:=76) (z:=(-41129)) (w:=70837) p18679x0_3 p18679x3_6
private theorem r18679 : Mixed 18679 18680 := rect_one (certify (K:=303) (blocks:=172) (s:=(-316)) (t:=29708) (by decide +kernel) s18679x0_2 p18679x0_6 (by decide +kernel))
private theorem g18679 : Mixed 18680 18691 := from_sparse (skip_interval (n:=11) (w:=0x81649018080a04038080608) (by decide +kernel))
private theorem s18691x0_1 : Sum (candidate 18691) 1 192 726 := checked (by decide +kernel)
private theorem s18691x1_2 : Sum (candidate 18691) 193 111 (-784) := checked (by decide +kernel)
private theorem s18691x0_2 : Sum (candidate 18691) 1 303 (-58) := join (a:=1) (n:=192) (m:=111) (z:=726) (w:=(-784)) s18691x0_1 s18691x1_2
private theorem p18691x0_1 : Sum (page 18691) 0 32 49258 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18691x1_2 : Sum (page 18691) 32 32 (-39769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18691x2_3 : Sum (page 18691) 64 32 (-50761) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18691x1_3 : Sum (page 18691) 32 64 (-90530) := join (a:=32) (n:=32) (m:=32) (z:=(-39769)) (w:=(-50761)) p18691x1_2 p18691x2_3
private theorem p18691x0_3 : Sum (page 18691) 0 96 (-41272) := join (a:=0) (n:=32) (m:=64) (z:=49258) (w:=(-90530)) p18691x0_1 p18691x1_3
private theorem p18691x3_4 : Sum (page 18691) 96 32 35966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18691x4_5 : Sum (page 18691) 128 32 5359 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18691x5_6 : Sum (page 18691) 160 12 29397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18691x4_6 : Sum (page 18691) 128 44 34756 := join (a:=128) (n:=32) (m:=12) (z:=5359) (w:=29397) p18691x4_5 p18691x5_6
private theorem p18691x3_6 : Sum (page 18691) 96 76 70722 := join (a:=96) (n:=32) (m:=44) (z:=35966) (w:=34756) p18691x3_4 p18691x4_6
private theorem p18691x0_6 : Sum (page 18691) 0 172 29450 := join (a:=0) (n:=96) (m:=76) (z:=(-41272)) (w:=70722) p18691x0_3 p18691x3_6
private theorem r18691 : Mixed 18691 18692 := rect_one (certify (K:=303) (blocks:=172) (s:=(-58)) (t:=29450) (by decide +kernel) s18691x0_2 p18691x0_6 (by decide +kernel))
private theorem g18691 : Mixed 18692 18701 := from_sparse (skip_interval (n:=9) (w:=0x4018080e08028081204) (by decide +kernel))
private theorem s18701x0_1 : Sum (candidate 18701) 1 192 556 := checked (by decide +kernel)
private theorem s18701x1_2 : Sum (candidate 18701) 193 111 (-718) := checked (by decide +kernel)
private theorem s18701x0_2 : Sum (candidate 18701) 1 303 (-162) := join (a:=1) (n:=192) (m:=111) (z:=556) (w:=(-718)) s18701x0_1 s18701x1_2
private theorem p18701x0_1 : Sum (page 18701) 0 32 49260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18701x1_2 : Sum (page 18701) 32 32 (-39649) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18701x2_3 : Sum (page 18701) 64 32 (-50693) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18701x1_3 : Sum (page 18701) 32 64 (-90342) := join (a:=32) (n:=32) (m:=32) (z:=(-39649)) (w:=(-50693)) p18701x1_2 p18701x2_3
private theorem p18701x0_3 : Sum (page 18701) 0 96 (-41082) := join (a:=0) (n:=32) (m:=64) (z:=49260) (w:=(-90342)) p18701x0_1 p18701x1_3
private theorem p18701x3_4 : Sum (page 18701) 96 32 35949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18701x4_5 : Sum (page 18701) 128 32 5276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18701x5_6 : Sum (page 18701) 160 12 29411 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18701x4_6 : Sum (page 18701) 128 44 34687 := join (a:=128) (n:=32) (m:=12) (z:=5276) (w:=29411) p18701x4_5 p18701x5_6
private theorem p18701x3_6 : Sum (page 18701) 96 76 70636 := join (a:=96) (n:=32) (m:=44) (z:=35949) (w:=34687) p18701x3_4 p18701x4_6
private theorem p18701x0_6 : Sum (page 18701) 0 172 29554 := join (a:=0) (n:=96) (m:=76) (z:=(-41082)) (w:=70636) p18701x0_3 p18701x3_6
private theorem r18701 : Mixed 18701 18702 := rect_one (certify (K:=303) (blocks:=172) (s:=(-162)) (t:=29554) (by decide +kernel) s18701x0_2 p18701x0_6 (by decide +kernel))
private theorem g18701 : Mixed 18702 18713 := from_sparse (skip_interval (n:=11) (w:=0x209a021a8101a02018407602) (by decide +kernel))
private theorem s18713x0_1 : Sum (candidate 18713) 1 192 694 := checked (by decide +kernel)
private theorem s18713x1_2 : Sum (candidate 18713) 193 111 (-889) := checked (by decide +kernel)
private theorem s18713x0_2 : Sum (candidate 18713) 1 303 (-195) := join (a:=1) (n:=192) (m:=111) (z:=694) (w:=(-889)) s18713x0_1 s18713x1_2
private theorem p18713x0_1 : Sum (page 18713) 0 32 49198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18713x1_2 : Sum (page 18713) 32 32 (-39597) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18713x2_3 : Sum (page 18713) 64 32 (-50690) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18713x1_3 : Sum (page 18713) 32 64 (-90287) := join (a:=32) (n:=32) (m:=32) (z:=(-39597)) (w:=(-50690)) p18713x1_2 p18713x2_3
private theorem p18713x0_3 : Sum (page 18713) 0 96 (-41089) := join (a:=0) (n:=32) (m:=64) (z:=49198) (w:=(-90287)) p18713x0_1 p18713x1_3
private theorem p18713x3_4 : Sum (page 18713) 96 32 35958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18713x4_5 : Sum (page 18713) 128 32 5325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18713x5_6 : Sum (page 18713) 160 12 29393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18713x4_6 : Sum (page 18713) 128 44 34718 := join (a:=128) (n:=32) (m:=12) (z:=5325) (w:=29393) p18713x4_5 p18713x5_6
private theorem p18713x3_6 : Sum (page 18713) 96 76 70676 := join (a:=96) (n:=32) (m:=44) (z:=35958) (w:=34718) p18713x3_4 p18713x4_6
private theorem p18713x0_6 : Sum (page 18713) 0 172 29587 := join (a:=0) (n:=96) (m:=76) (z:=(-41089)) (w:=70676) p18713x0_3 p18713x3_6
private theorem r18713 : Mixed 18713 18714 := rect_one (certify (K:=303) (blocks:=172) (s:=(-195)) (t:=29587) (by decide +kernel) s18713x0_2 p18713x0_6 (by decide +kernel))
private theorem g18713 : Mixed 18714 18719 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s18719x0_1 : Sum (candidate 18719) 1 192 765 := checked (by decide +kernel)
private theorem s18719x1_2 : Sum (candidate 18719) 193 111 (-813) := checked (by decide +kernel)
private theorem s18719x0_2 : Sum (candidate 18719) 1 303 (-48) := join (a:=1) (n:=192) (m:=111) (z:=765) (w:=(-813)) s18719x0_1 s18719x1_2
private theorem p18719x0_1 : Sum (page 18719) 0 32 49162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18719x1_2 : Sum (page 18719) 32 32 (-39676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18719x2_3 : Sum (page 18719) 64 32 (-50672) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18719x1_3 : Sum (page 18719) 32 64 (-90348) := join (a:=32) (n:=32) (m:=32) (z:=(-39676)) (w:=(-50672)) p18719x1_2 p18719x2_3
private theorem p18719x0_3 : Sum (page 18719) 0 96 (-41186) := join (a:=0) (n:=32) (m:=64) (z:=49162) (w:=(-90348)) p18719x0_1 p18719x1_3
private theorem p18719x3_4 : Sum (page 18719) 96 32 35921 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18719x4_5 : Sum (page 18719) 128 32 5348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18719x5_6 : Sum (page 18719) 160 12 29357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18719x4_6 : Sum (page 18719) 128 44 34705 := join (a:=128) (n:=32) (m:=12) (z:=5348) (w:=29357) p18719x4_5 p18719x5_6
private theorem p18719x3_6 : Sum (page 18719) 96 76 70626 := join (a:=96) (n:=32) (m:=44) (z:=35921) (w:=34705) p18719x3_4 p18719x4_6
private theorem p18719x0_6 : Sum (page 18719) 0 172 29440 := join (a:=0) (n:=96) (m:=76) (z:=(-41186)) (w:=70626) p18719x0_3 p18719x3_6
private theorem r18719 : Mixed 18719 18720 := rect_one (certify (K:=303) (blocks:=172) (s:=(-48)) (t:=29440) (by decide +kernel) s18719x0_2 p18719x0_6 (by decide +kernel))
private theorem g18719 : Mixed 18720 18731 := from_sparse (skip_interval (n:=11) (w:=0x812081e808320401808c220) (by decide +kernel))
private theorem s18731x0_1 : Sum (candidate 18731) 1 192 871 := checked (by decide +kernel)
private theorem s18731x1_2 : Sum (candidate 18731) 193 111 (-976) := checked (by decide +kernel)
private theorem s18731x0_2 : Sum (candidate 18731) 1 303 (-105) := join (a:=1) (n:=192) (m:=111) (z:=871) (w:=(-976)) s18731x0_1 s18731x1_2
private theorem p18731x0_1 : Sum (page 18731) 0 32 49171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18731x1_2 : Sum (page 18731) 32 32 (-39632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18731x2_3 : Sum (page 18731) 64 32 (-50580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18731x1_3 : Sum (page 18731) 32 64 (-90212) := join (a:=32) (n:=32) (m:=32) (z:=(-39632)) (w:=(-50580)) p18731x1_2 p18731x2_3
private theorem p18731x0_3 : Sum (page 18731) 0 96 (-41041) := join (a:=0) (n:=32) (m:=64) (z:=49171) (w:=(-90212)) p18731x0_1 p18731x1_3
private theorem p18731x3_4 : Sum (page 18731) 96 32 35871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18731x4_5 : Sum (page 18731) 128 32 5334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18731x5_6 : Sum (page 18731) 160 12 29333 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18731x4_6 : Sum (page 18731) 128 44 34667 := join (a:=128) (n:=32) (m:=12) (z:=5334) (w:=29333) p18731x4_5 p18731x5_6
private theorem p18731x3_6 : Sum (page 18731) 96 76 70538 := join (a:=96) (n:=32) (m:=44) (z:=35871) (w:=34667) p18731x3_4 p18731x4_6
private theorem p18731x0_6 : Sum (page 18731) 0 172 29497 := join (a:=0) (n:=96) (m:=76) (z:=(-41041)) (w:=70538) p18731x0_3 p18731x3_6
private theorem r18731 : Mixed 18731 18732 := rect_one (certify (K:=303) (blocks:=172) (s:=(-105)) (t:=29497) (by decide +kernel) s18731x0_2 p18731x0_6 (by decide +kernel))
private theorem g18731 : Mixed 18732 18743 := from_sparse (skip_interval (n:=11) (w:=0x80604038085210018081604) (by decide +kernel))
private theorem s18743x0_1 : Sum (candidate 18743) 1 192 795 := checked (by decide +kernel)
private theorem s18743x1_2 : Sum (candidate 18743) 193 110 (-1014) := checked (by decide +kernel)
private theorem s18743x0_2 : Sum (candidate 18743) 1 302 (-219) := join (a:=1) (n:=192) (m:=110) (z:=795) (w:=(-1014)) s18743x0_1 s18743x1_2
private theorem p18743x0_1 : Sum (page 18743) 0 32 49101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18743x1_2 : Sum (page 18743) 32 32 (-39570) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18743x2_3 : Sum (page 18743) 64 32 (-50528) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18743x1_3 : Sum (page 18743) 32 64 (-90098) := join (a:=32) (n:=32) (m:=32) (z:=(-39570)) (w:=(-50528)) p18743x1_2 p18743x2_3
private theorem p18743x0_3 : Sum (page 18743) 0 96 (-40997) := join (a:=0) (n:=32) (m:=64) (z:=49101) (w:=(-90098)) p18743x0_1 p18743x1_3
private theorem p18743x3_4 : Sum (page 18743) 96 32 35888 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18743x4_5 : Sum (page 18743) 128 32 5326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18743x5_6 : Sum (page 18743) 160 12 29297 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18743x4_6 : Sum (page 18743) 128 44 34623 := join (a:=128) (n:=32) (m:=12) (z:=5326) (w:=29297) p18743x4_5 p18743x5_6
private theorem p18743x3_6 : Sum (page 18743) 96 76 70511 := join (a:=96) (n:=32) (m:=44) (z:=35888) (w:=34623) p18743x3_4 p18743x4_6
private theorem p18743x0_6 : Sum (page 18743) 0 172 29514 := join (a:=0) (n:=96) (m:=76) (z:=(-40997)) (w:=70511) p18743x0_3 p18743x3_6
private theorem r18743 : Mixed 18743 18744 := rect_one (certify (K:=302) (blocks:=172) (s:=(-219)) (t:=29514) (by decide +kernel) s18743x0_2 p18743x0_6 (by decide +kernel))
private theorem g18743 : Mixed 18744 18749 := from_sparse (skip_interval (n:=5) (w:=0x4048080a08) (by decide +kernel))
private theorem s18749x0_1 : Sum (candidate 18749) 1 192 791 := checked (by decide +kernel)
private theorem s18749x1_2 : Sum (candidate 18749) 193 110 (-941) := checked (by decide +kernel)
private theorem s18749x0_2 : Sum (candidate 18749) 1 302 (-150) := join (a:=1) (n:=192) (m:=110) (z:=791) (w:=(-941)) s18749x0_1 s18749x1_2
private theorem p18749x0_1 : Sum (page 18749) 0 32 49113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18749x1_2 : Sum (page 18749) 32 32 (-39568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18749x2_3 : Sum (page 18749) 64 32 (-50605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18749x1_3 : Sum (page 18749) 32 64 (-90173) := join (a:=32) (n:=32) (m:=32) (z:=(-39568)) (w:=(-50605)) p18749x1_2 p18749x2_3
private theorem p18749x0_3 : Sum (page 18749) 0 96 (-41060) := join (a:=0) (n:=32) (m:=64) (z:=49113) (w:=(-90173)) p18749x0_1 p18749x1_3
private theorem p18749x3_4 : Sum (page 18749) 96 32 35888 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18749x4_5 : Sum (page 18749) 128 32 5296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18749x5_6 : Sum (page 18749) 160 12 29321 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18749x4_6 : Sum (page 18749) 128 44 34617 := join (a:=128) (n:=32) (m:=12) (z:=5296) (w:=29321) p18749x4_5 p18749x5_6
private theorem p18749x3_6 : Sum (page 18749) 96 76 70505 := join (a:=96) (n:=32) (m:=44) (z:=35888) (w:=34617) p18749x3_4 p18749x4_6
private theorem p18749x0_6 : Sum (page 18749) 0 172 29445 := join (a:=0) (n:=96) (m:=76) (z:=(-41060)) (w:=70505) p18749x0_3 p18749x3_6
private theorem r18749 : Mixed 18749 18750 := rect_one (certify (K:=302) (blocks:=172) (s:=(-150)) (t:=29445) (by decide +kernel) s18749x0_2 p18749x0_6 (by decide +kernel))
private theorem g18749 : Mixed 18750 18757 := from_sparse (skip_interval (n:=7) (w:=0x100a02019002202) (by decide +kernel))
private theorem s18757x0_1 : Sum (candidate 18757) 1 192 768 := checked (by decide +kernel)
private theorem s18757x1_2 : Sum (candidate 18757) 193 110 (-977) := checked (by decide +kernel)
private theorem s18757x0_2 : Sum (candidate 18757) 1 302 (-209) := join (a:=1) (n:=192) (m:=110) (z:=768) (w:=(-977)) s18757x0_1 s18757x1_2
private theorem p18757x0_1 : Sum (page 18757) 0 32 49055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18757x1_2 : Sum (page 18757) 32 32 (-39554) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18757x2_3 : Sum (page 18757) 64 32 (-50498) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18757x1_3 : Sum (page 18757) 32 64 (-90052) := join (a:=32) (n:=32) (m:=32) (z:=(-39554)) (w:=(-50498)) p18757x1_2 p18757x2_3
private theorem p18757x0_3 : Sum (page 18757) 0 96 (-40997) := join (a:=0) (n:=32) (m:=64) (z:=49055) (w:=(-90052)) p18757x0_1 p18757x1_3
private theorem p18757x3_4 : Sum (page 18757) 96 32 35887 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18757x4_5 : Sum (page 18757) 128 32 5288 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18757x5_6 : Sum (page 18757) 160 12 29326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18757x4_6 : Sum (page 18757) 128 44 34614 := join (a:=128) (n:=32) (m:=12) (z:=5288) (w:=29326) p18757x4_5 p18757x5_6
private theorem p18757x3_6 : Sum (page 18757) 96 76 70501 := join (a:=96) (n:=32) (m:=44) (z:=35887) (w:=34614) p18757x3_4 p18757x4_6
private theorem p18757x0_6 : Sum (page 18757) 0 172 29504 := join (a:=0) (n:=96) (m:=76) (z:=(-40997)) (w:=70501) p18757x0_3 p18757x3_6
private theorem r18757 : Mixed 18757 18758 := rect_one (certify (K:=302) (blocks:=172) (s:=(-209)) (t:=29504) (by decide +kernel) s18757x0_2 p18757x0_6 (by decide +kernel))
private theorem g18757 : Mixed 18758 18769 := from_sparse (skip_interval (n:=11) (w:=0x4062020d8103a02248200602) (by decide +kernel))
private theorem s18769x0_1 : Sum (candidate 18769) 1 192 633 := checked (by decide +kernel)
private theorem s18769x1_2 : Sum (candidate 18769) 193 110 (-761) := checked (by decide +kernel)
private theorem s18769x0_2 : Sum (candidate 18769) 1 302 (-128) := join (a:=1) (n:=192) (m:=110) (z:=633) (w:=(-761)) s18769x0_1 s18769x1_2
private theorem p18769x0_1 : Sum (page 18769) 0 32 49139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18769x1_2 : Sum (page 18769) 32 32 (-39593) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18769x2_3 : Sum (page 18769) 64 32 (-50565) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18769x1_3 : Sum (page 18769) 32 64 (-90158) := join (a:=32) (n:=32) (m:=32) (z:=(-39593)) (w:=(-50565)) p18769x1_2 p18769x2_3
private theorem p18769x0_3 : Sum (page 18769) 0 96 (-41019) := join (a:=0) (n:=32) (m:=64) (z:=49139) (w:=(-90158)) p18769x0_1 p18769x1_3
private theorem p18769x3_4 : Sum (page 18769) 96 32 35762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18769x4_5 : Sum (page 18769) 128 32 5348 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18769x5_6 : Sum (page 18769) 160 12 29332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18769x4_6 : Sum (page 18769) 128 44 34680 := join (a:=128) (n:=32) (m:=12) (z:=5348) (w:=29332) p18769x4_5 p18769x5_6
private theorem p18769x3_6 : Sum (page 18769) 96 76 70442 := join (a:=96) (n:=32) (m:=44) (z:=35762) (w:=34680) p18769x3_4 p18769x4_6
private theorem p18769x0_6 : Sum (page 18769) 0 172 29423 := join (a:=0) (n:=96) (m:=76) (z:=(-41019)) (w:=70442) p18769x0_3 p18769x3_6
private theorem r18769 : Mixed 18769 18770 := rect_one (certify (K:=302) (blocks:=172) (s:=(-128)) (t:=29423) (by decide +kernel) s18769x0_2 p18769x0_6 (by decide +kernel))
private theorem g18769 : Mixed 18770 18773 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s18773x0_1 : Sum (candidate 18773) 1 192 656 := checked (by decide +kernel)
private theorem s18773x1_2 : Sum (candidate 18773) 193 110 (-877) := checked (by decide +kernel)
private theorem s18773x0_2 : Sum (candidate 18773) 1 302 (-221) := join (a:=1) (n:=192) (m:=110) (z:=656) (w:=(-877)) s18773x0_1 s18773x1_2
private theorem p18773x0_1 : Sum (page 18773) 0 32 49047 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18773x1_2 : Sum (page 18773) 32 32 (-39500) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18773x2_3 : Sum (page 18773) 64 32 (-50486) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18773x1_3 : Sum (page 18773) 32 64 (-89986) := join (a:=32) (n:=32) (m:=32) (z:=(-39500)) (w:=(-50486)) p18773x1_2 p18773x2_3
private theorem p18773x0_3 : Sum (page 18773) 0 96 (-40939) := join (a:=0) (n:=32) (m:=64) (z:=49047) (w:=(-89986)) p18773x0_1 p18773x1_3
private theorem p18773x3_4 : Sum (page 18773) 96 32 35805 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18773x4_5 : Sum (page 18773) 128 32 5361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18773x5_6 : Sum (page 18773) 160 12 29289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18773x4_6 : Sum (page 18773) 128 44 34650 := join (a:=128) (n:=32) (m:=12) (z:=5361) (w:=29289) p18773x4_5 p18773x5_6
private theorem p18773x3_6 : Sum (page 18773) 96 76 70455 := join (a:=96) (n:=32) (m:=44) (z:=35805) (w:=34650) p18773x3_4 p18773x4_6
private theorem p18773x0_6 : Sum (page 18773) 0 172 29516 := join (a:=0) (n:=96) (m:=76) (z:=(-40939)) (w:=70455) p18773x0_3 p18773x3_6
private theorem r18773 : Mixed 18773 18774 := rect_one (certify (K:=302) (blocks:=172) (s:=(-221)) (t:=29516) (by decide +kernel) s18773x0_2 p18773x0_6 (by decide +kernel))
private theorem g18773 : Mixed 18774 18787 := from_sparse (skip_interval (n:=13) (w:=0x202880120203810b202018203202) (by decide +kernel))
private theorem s18787x0_1 : Sum (candidate 18787) 1 192 448 := checked (by decide +kernel)
private theorem s18787x1_2 : Sum (candidate 18787) 193 111 (-627) := checked (by decide +kernel)
private theorem s18787x0_2 : Sum (candidate 18787) 1 303 (-179) := join (a:=1) (n:=192) (m:=111) (z:=448) (w:=(-627)) s18787x0_1 s18787x1_2
private theorem p18787x0_1 : Sum (page 18787) 0 32 49046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18787x1_2 : Sum (page 18787) 32 32 (-39469) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18787x2_3 : Sum (page 18787) 64 32 (-50370) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18787x1_3 : Sum (page 18787) 32 64 (-89839) := join (a:=32) (n:=32) (m:=32) (z:=(-39469)) (w:=(-50370)) p18787x1_2 p18787x2_3
private theorem p18787x0_3 : Sum (page 18787) 0 96 (-40793) := join (a:=0) (n:=32) (m:=64) (z:=49046) (w:=(-89839)) p18787x0_1 p18787x1_3
private theorem p18787x3_4 : Sum (page 18787) 96 32 35806 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18787x4_5 : Sum (page 18787) 128 32 5324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18787x5_6 : Sum (page 18787) 160 11 23174 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18787x4_6 : Sum (page 18787) 128 43 28498 := join (a:=128) (n:=32) (m:=11) (z:=5324) (w:=23174) p18787x4_5 p18787x5_6
private theorem p18787x3_6 : Sum (page 18787) 96 75 64304 := join (a:=96) (n:=32) (m:=43) (z:=35806) (w:=28498) p18787x3_4 p18787x4_6
private theorem p18787x0_6 : Sum (page 18787) 0 171 23511 := join (a:=0) (n:=96) (m:=75) (z:=(-40793)) (w:=64304) p18787x0_3 p18787x3_6
private theorem r18787 : Mixed 18787 18788 := rect_one (certify (K:=303) (blocks:=171) (s:=(-179)) (t:=23511) (by decide +kernel) s18787x0_2 p18787x0_6 (by decide +kernel))
private theorem g18787 : Mixed 18788 18793 := from_sparse (skip_interval (n:=5) (w:=0x8098080604) (by decide +kernel))
private theorem s18793x0_1 : Sum (candidate 18793) 1 192 593 := checked (by decide +kernel)
private theorem s18793x1_2 : Sum (candidate 18793) 193 111 (-585) := checked (by decide +kernel)
private theorem s18793x0_2 : Sum (candidate 18793) 1 303 8 := join (a:=1) (n:=192) (m:=111) (z:=593) (w:=(-585)) s18793x0_1 s18793x1_2
private theorem p18793x0_1 : Sum (page 18793) 0 32 49059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18793x1_2 : Sum (page 18793) 32 32 (-39515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18793x2_3 : Sum (page 18793) 64 32 (-50434) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18793x1_3 : Sum (page 18793) 32 64 (-89949) := join (a:=32) (n:=32) (m:=32) (z:=(-39515)) (w:=(-50434)) p18793x1_2 p18793x2_3
private theorem p18793x0_3 : Sum (page 18793) 0 96 (-40890) := join (a:=0) (n:=32) (m:=64) (z:=49059) (w:=(-89949)) p18793x0_1 p18793x1_3
private theorem p18793x3_4 : Sum (page 18793) 96 32 35771 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18793x4_5 : Sum (page 18793) 128 32 5264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18793x5_6 : Sum (page 18793) 160 11 23179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18793x4_6 : Sum (page 18793) 128 43 28443 := join (a:=128) (n:=32) (m:=11) (z:=5264) (w:=23179) p18793x4_5 p18793x5_6
private theorem p18793x3_6 : Sum (page 18793) 96 75 64214 := join (a:=96) (n:=32) (m:=43) (z:=35771) (w:=28443) p18793x3_4 p18793x4_6
private theorem p18793x0_6 : Sum (page 18793) 0 171 23324 := join (a:=0) (n:=96) (m:=75) (z:=(-40890)) (w:=64214) p18793x0_3 p18793x3_6
private theorem r18793 : Mixed 18793 18794 := rect_one (certify (K:=303) (blocks:=171) (s:=8) (t:=23324) (by decide +kernel) s18793x0_2 p18793x0_6 (by decide +kernel))
private theorem g18793 : Mixed 18794 18797 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem h0_1 : Mixed 18307 18308 := r18307
private theorem h1_2 : Mixed 18308 18311 := g18307
private theorem h2_3 : Mixed 18311 18312 := r18311
private theorem h1_3 : Mixed 18308 18312 := mixed_join (b:=18311) h1_2 h2_3
private theorem h0_3 : Mixed 18307 18312 := mixed_join (b:=18308) h0_1 h1_3
private theorem h3_4 : Mixed 18312 18313 := g18311
private theorem h4_5 : Mixed 18313 18314 := r18313
private theorem h5_6 : Mixed 18314 18329 := g18313
private theorem h4_6 : Mixed 18313 18329 := mixed_join (b:=18314) h4_5 h5_6
private theorem h3_6 : Mixed 18312 18329 := mixed_join (b:=18313) h3_4 h4_6
private theorem h0_6 : Mixed 18307 18329 := mixed_join (b:=18312) h0_3 h3_6
private theorem h6_7 : Mixed 18329 18330 := r18329
private theorem h7_8 : Mixed 18330 18341 := g18329
private theorem h8_9 : Mixed 18341 18342 := r18341
private theorem h7_9 : Mixed 18330 18342 := mixed_join (b:=18341) h7_8 h8_9
private theorem h6_9 : Mixed 18329 18342 := mixed_join (b:=18330) h6_7 h7_9
private theorem h9_10 : Mixed 18342 18353 := g18341
private theorem h10_11 : Mixed 18353 18354 := r18353
private theorem h11_12 : Mixed 18354 18367 := g18353
private theorem h10_12 : Mixed 18353 18367 := mixed_join (b:=18354) h10_11 h11_12
private theorem h9_12 : Mixed 18342 18367 := mixed_join (b:=18353) h9_10 h10_12
private theorem h6_12 : Mixed 18329 18367 := mixed_join (b:=18342) h6_9 h9_12
private theorem h0_12 : Mixed 18307 18367 := mixed_join (b:=18329) h0_6 h6_12
private theorem h12_13 : Mixed 18367 18368 := r18367
private theorem h13_14 : Mixed 18368 18371 := g18367
private theorem h14_15 : Mixed 18371 18372 := r18371
private theorem h13_15 : Mixed 18368 18372 := mixed_join (b:=18371) h13_14 h14_15
private theorem h12_15 : Mixed 18367 18372 := mixed_join (b:=18368) h12_13 h13_15
private theorem h15_16 : Mixed 18372 18379 := g18371
private theorem h16_17 : Mixed 18379 18380 := r18379
private theorem h17_18 : Mixed 18380 18397 := g18379
private theorem h16_18 : Mixed 18379 18397 := mixed_join (b:=18380) h16_17 h17_18
private theorem h15_18 : Mixed 18372 18397 := mixed_join (b:=18379) h15_16 h16_18
private theorem h12_18 : Mixed 18367 18397 := mixed_join (b:=18372) h12_15 h15_18
private theorem h18_19 : Mixed 18397 18398 := r18397
private theorem h19_20 : Mixed 18398 18401 := g18397
private theorem h20_21 : Mixed 18401 18402 := r18401
private theorem h19_21 : Mixed 18398 18402 := mixed_join (b:=18401) h19_20 h20_21
private theorem h18_21 : Mixed 18397 18402 := mixed_join (b:=18398) h18_19 h19_21
private theorem h21_22 : Mixed 18402 18413 := g18401
private theorem h22_23 : Mixed 18413 18414 := r18413
private theorem h23_24 : Mixed 18414 18427 := g18413
private theorem h22_24 : Mixed 18413 18427 := mixed_join (b:=18414) h22_23 h23_24
private theorem h21_24 : Mixed 18402 18427 := mixed_join (b:=18413) h21_22 h22_24
private theorem h18_24 : Mixed 18397 18427 := mixed_join (b:=18402) h18_21 h21_24
private theorem h12_24 : Mixed 18367 18427 := mixed_join (b:=18397) h12_18 h18_24
private theorem h0_24 : Mixed 18307 18427 := mixed_join (b:=18367) h0_12 h12_24
private theorem h24_25 : Mixed 18427 18428 := r18427
private theorem h25_26 : Mixed 18428 18433 := g18427
private theorem h26_27 : Mixed 18433 18434 := r18433
private theorem h25_27 : Mixed 18428 18434 := mixed_join (b:=18433) h25_26 h26_27
private theorem h24_27 : Mixed 18427 18434 := mixed_join (b:=18428) h24_25 h25_27
private theorem h27_28 : Mixed 18434 18439 := g18433
private theorem h28_29 : Mixed 18439 18440 := r18439
private theorem h29_30 : Mixed 18440 18443 := g18439
private theorem h28_30 : Mixed 18439 18443 := mixed_join (b:=18440) h28_29 h29_30
private theorem h27_30 : Mixed 18434 18443 := mixed_join (b:=18439) h27_28 h28_30
private theorem h24_30 : Mixed 18427 18443 := mixed_join (b:=18434) h24_27 h27_30
private theorem h30_31 : Mixed 18443 18444 := r18443
private theorem h31_32 : Mixed 18444 18451 := g18443
private theorem h32_33 : Mixed 18451 18452 := r18451
private theorem h31_33 : Mixed 18444 18452 := mixed_join (b:=18451) h31_32 h32_33
private theorem h30_33 : Mixed 18443 18452 := mixed_join (b:=18444) h30_31 h31_33
private theorem h33_34 : Mixed 18452 18457 := g18451
private theorem h34_35 : Mixed 18457 18458 := r18457
private theorem h35_36 : Mixed 18458 18461 := g18457
private theorem h34_36 : Mixed 18457 18461 := mixed_join (b:=18458) h34_35 h35_36
private theorem h33_36 : Mixed 18452 18461 := mixed_join (b:=18457) h33_34 h34_36
private theorem h30_36 : Mixed 18443 18461 := mixed_join (b:=18452) h30_33 h33_36
private theorem h24_36 : Mixed 18427 18461 := mixed_join (b:=18443) h24_30 h30_36
private theorem h36_37 : Mixed 18461 18462 := r18461
private theorem h37_38 : Mixed 18462 18481 := g18461
private theorem h38_39 : Mixed 18481 18482 := r18481
private theorem h37_39 : Mixed 18462 18482 := mixed_join (b:=18481) h37_38 h38_39
private theorem h36_39 : Mixed 18461 18482 := mixed_join (b:=18462) h36_37 h37_39
private theorem h39_40 : Mixed 18482 18493 := g18481
private theorem h40_41 : Mixed 18493 18494 := r18493
private theorem h41_42 : Mixed 18494 18503 := g18493
private theorem h40_42 : Mixed 18493 18503 := mixed_join (b:=18494) h40_41 h41_42
private theorem h39_42 : Mixed 18482 18503 := mixed_join (b:=18493) h39_40 h40_42
private theorem h36_42 : Mixed 18461 18503 := mixed_join (b:=18482) h36_39 h39_42
private theorem h42_43 : Mixed 18503 18504 := r18503
private theorem h43_44 : Mixed 18504 18517 := g18503
private theorem h44_45 : Mixed 18517 18518 := r18517
private theorem h43_45 : Mixed 18504 18518 := mixed_join (b:=18517) h43_44 h44_45
private theorem h42_45 : Mixed 18503 18518 := mixed_join (b:=18504) h42_43 h43_45
private theorem h45_46 : Mixed 18518 18521 := g18517
private theorem h46_47 : Mixed 18521 18522 := r18521
private theorem h47_48 : Mixed 18522 18523 := g18521
private theorem h46_48 : Mixed 18521 18523 := mixed_join (b:=18522) h46_47 h47_48
private theorem h45_48 : Mixed 18518 18523 := mixed_join (b:=18521) h45_46 h46_48
private theorem h42_48 : Mixed 18503 18523 := mixed_join (b:=18518) h42_45 h45_48
private theorem h36_48 : Mixed 18461 18523 := mixed_join (b:=18503) h36_42 h42_48
private theorem h24_48 : Mixed 18427 18523 := mixed_join (b:=18461) h24_36 h36_48
private theorem h0_48 : Mixed 18307 18523 := mixed_join (b:=18427) h0_24 h24_48
private theorem h48_49 : Mixed 18523 18524 := r18523
private theorem h49_50 : Mixed 18524 18539 := g18523
private theorem h50_51 : Mixed 18539 18540 := r18539
private theorem h49_51 : Mixed 18524 18540 := mixed_join (b:=18539) h49_50 h50_51
private theorem h48_51 : Mixed 18523 18540 := mixed_join (b:=18524) h48_49 h49_51
private theorem h51_52 : Mixed 18540 18541 := g18539
private theorem h52_53 : Mixed 18541 18542 := r18541
private theorem h53_54 : Mixed 18542 18553 := g18541
private theorem h52_54 : Mixed 18541 18553 := mixed_join (b:=18542) h52_53 h53_54
private theorem h51_54 : Mixed 18540 18553 := mixed_join (b:=18541) h51_52 h52_54
private theorem h48_54 : Mixed 18523 18553 := mixed_join (b:=18540) h48_51 h51_54
private theorem h54_55 : Mixed 18553 18554 := r18553
private theorem h55_56 : Mixed 18554 18583 := g18553
private theorem h56_57 : Mixed 18583 18584 := r18583
private theorem h55_57 : Mixed 18554 18584 := mixed_join (b:=18583) h55_56 h56_57
private theorem h54_57 : Mixed 18553 18584 := mixed_join (b:=18554) h54_55 h55_57
private theorem h57_58 : Mixed 18584 18587 := g18583
private theorem h58_59 : Mixed 18587 18588 := r18587
private theorem h59_60 : Mixed 18588 18593 := g18587
private theorem h58_60 : Mixed 18587 18593 := mixed_join (b:=18588) h58_59 h59_60
private theorem h57_60 : Mixed 18584 18593 := mixed_join (b:=18587) h57_58 h58_60
private theorem h54_60 : Mixed 18553 18593 := mixed_join (b:=18584) h54_57 h57_60
private theorem h48_60 : Mixed 18523 18593 := mixed_join (b:=18553) h48_54 h54_60
private theorem h60_61 : Mixed 18593 18594 := r18593
private theorem h61_62 : Mixed 18594 18617 := g18593
private theorem h62_63 : Mixed 18617 18618 := r18617
private theorem h61_63 : Mixed 18594 18618 := mixed_join (b:=18617) h61_62 h62_63
private theorem h60_63 : Mixed 18593 18618 := mixed_join (b:=18594) h60_61 h61_63
private theorem h63_64 : Mixed 18618 18637 := g18617
private theorem h64_65 : Mixed 18637 18638 := r18637
private theorem h65_66 : Mixed 18638 18661 := g18637
private theorem h64_66 : Mixed 18637 18661 := mixed_join (b:=18638) h64_65 h65_66
private theorem h63_66 : Mixed 18618 18661 := mixed_join (b:=18637) h63_64 h64_66
private theorem h60_66 : Mixed 18593 18661 := mixed_join (b:=18618) h60_63 h63_66
private theorem h66_67 : Mixed 18661 18662 := r18661
private theorem h67_68 : Mixed 18662 18671 := g18661
private theorem h68_69 : Mixed 18671 18672 := r18671
private theorem h67_69 : Mixed 18662 18672 := mixed_join (b:=18671) h67_68 h68_69
private theorem h66_69 : Mixed 18661 18672 := mixed_join (b:=18662) h66_67 h67_69
private theorem h69_70 : Mixed 18672 18679 := g18671
private theorem h70_71 : Mixed 18679 18680 := r18679
private theorem h71_72 : Mixed 18680 18691 := g18679
private theorem h70_72 : Mixed 18679 18691 := mixed_join (b:=18680) h70_71 h71_72
private theorem h69_72 : Mixed 18672 18691 := mixed_join (b:=18679) h69_70 h70_72
private theorem h66_72 : Mixed 18661 18691 := mixed_join (b:=18672) h66_69 h69_72
private theorem h60_72 : Mixed 18593 18691 := mixed_join (b:=18661) h60_66 h66_72
private theorem h48_72 : Mixed 18523 18691 := mixed_join (b:=18593) h48_60 h60_72
private theorem h72_73 : Mixed 18691 18692 := r18691
private theorem h73_74 : Mixed 18692 18701 := g18691
private theorem h74_75 : Mixed 18701 18702 := r18701
private theorem h73_75 : Mixed 18692 18702 := mixed_join (b:=18701) h73_74 h74_75
private theorem h72_75 : Mixed 18691 18702 := mixed_join (b:=18692) h72_73 h73_75
private theorem h75_76 : Mixed 18702 18713 := g18701
private theorem h76_77 : Mixed 18713 18714 := r18713
private theorem h77_78 : Mixed 18714 18719 := g18713
private theorem h76_78 : Mixed 18713 18719 := mixed_join (b:=18714) h76_77 h77_78
private theorem h75_78 : Mixed 18702 18719 := mixed_join (b:=18713) h75_76 h76_78
private theorem h72_78 : Mixed 18691 18719 := mixed_join (b:=18702) h72_75 h75_78
private theorem h78_79 : Mixed 18719 18720 := r18719
private theorem h79_80 : Mixed 18720 18731 := g18719
private theorem h80_81 : Mixed 18731 18732 := r18731
private theorem h79_81 : Mixed 18720 18732 := mixed_join (b:=18731) h79_80 h80_81
private theorem h78_81 : Mixed 18719 18732 := mixed_join (b:=18720) h78_79 h79_81
private theorem h81_82 : Mixed 18732 18743 := g18731
private theorem h82_83 : Mixed 18743 18744 := r18743
private theorem h83_84 : Mixed 18744 18749 := g18743
private theorem h82_84 : Mixed 18743 18749 := mixed_join (b:=18744) h82_83 h83_84
private theorem h81_84 : Mixed 18732 18749 := mixed_join (b:=18743) h81_82 h82_84
private theorem h78_84 : Mixed 18719 18749 := mixed_join (b:=18732) h78_81 h81_84
private theorem h72_84 : Mixed 18691 18749 := mixed_join (b:=18719) h72_78 h78_84
private theorem h84_85 : Mixed 18749 18750 := r18749
private theorem h85_86 : Mixed 18750 18757 := g18749
private theorem h86_87 : Mixed 18757 18758 := r18757
private theorem h85_87 : Mixed 18750 18758 := mixed_join (b:=18757) h85_86 h86_87
private theorem h84_87 : Mixed 18749 18758 := mixed_join (b:=18750) h84_85 h85_87
private theorem h87_88 : Mixed 18758 18769 := g18757
private theorem h88_89 : Mixed 18769 18770 := r18769
private theorem h89_90 : Mixed 18770 18773 := g18769
private theorem h88_90 : Mixed 18769 18773 := mixed_join (b:=18770) h88_89 h89_90
private theorem h87_90 : Mixed 18758 18773 := mixed_join (b:=18769) h87_88 h88_90
private theorem h84_90 : Mixed 18749 18773 := mixed_join (b:=18758) h84_87 h87_90
private theorem h90_91 : Mixed 18773 18774 := r18773
private theorem h91_92 : Mixed 18774 18787 := g18773
private theorem h92_93 : Mixed 18787 18788 := r18787
private theorem h91_93 : Mixed 18774 18788 := mixed_join (b:=18787) h91_92 h92_93
private theorem h90_93 : Mixed 18773 18788 := mixed_join (b:=18774) h90_91 h91_93
private theorem h93_94 : Mixed 18788 18793 := g18787
private theorem h94_95 : Mixed 18793 18794 := r18793
private theorem h95_96 : Mixed 18794 18797 := g18793
private theorem h94_96 : Mixed 18793 18797 := mixed_join (b:=18794) h94_95 h95_96
private theorem h93_96 : Mixed 18788 18797 := mixed_join (b:=18793) h93_94 h94_96
private theorem h90_96 : Mixed 18773 18797 := mixed_join (b:=18788) h90_93 h93_96
private theorem h84_96 : Mixed 18749 18797 := mixed_join (b:=18773) h84_90 h90_96
private theorem h72_96 : Mixed 18691 18797 := mixed_join (b:=18749) h72_84 h84_96
private theorem h48_96 : Mixed 18523 18797 := mixed_join (b:=18691) h48_72 h72_96
private theorem h0_96 : Mixed 18307 18797 := mixed_join (b:=18523) h0_48 h48_96
public theorem rows : Mixed 18307 18797 := h0_96
end ButheNumeric.Rect.RectGroup045
