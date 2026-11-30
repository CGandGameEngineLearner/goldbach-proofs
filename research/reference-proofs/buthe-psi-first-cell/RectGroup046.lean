module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup046
private theorem s18797x0_1 : Sum (candidate 18797) 1 192 710 := checked (by decide +kernel)
private theorem s18797x1_2 : Sum (candidate 18797) 193 111 (-595) := checked (by decide +kernel)
private theorem s18797x0_2 : Sum (candidate 18797) 1 303 115 := join (a:=1) (n:=192) (m:=111) (z:=710) (w:=(-595)) s18797x0_1 s18797x1_2
private theorem p18797x0_1 : Sum (page 18797) 0 32 48958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18797x1_2 : Sum (page 18797) 32 32 (-39504) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18797x2_3 : Sum (page 18797) 64 32 (-50492) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18797x1_3 : Sum (page 18797) 32 64 (-89996) := join (a:=32) (n:=32) (m:=32) (z:=(-39504)) (w:=(-50492)) p18797x1_2 p18797x2_3
private theorem p18797x0_3 : Sum (page 18797) 0 96 (-41038) := join (a:=0) (n:=32) (m:=64) (z:=48958) (w:=(-89996)) p18797x0_1 p18797x1_3
private theorem p18797x3_4 : Sum (page 18797) 96 32 35756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18797x4_5 : Sum (page 18797) 128 32 5337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18797x5_6 : Sum (page 18797) 160 11 23162 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18797x4_6 : Sum (page 18797) 128 43 28499 := join (a:=128) (n:=32) (m:=11) (z:=5337) (w:=23162) p18797x4_5 p18797x5_6
private theorem p18797x3_6 : Sum (page 18797) 96 75 64255 := join (a:=96) (n:=32) (m:=43) (z:=35756) (w:=28499) p18797x3_4 p18797x4_6
private theorem p18797x0_6 : Sum (page 18797) 0 171 23217 := join (a:=0) (n:=96) (m:=75) (z:=(-41038)) (w:=64255) p18797x0_3 p18797x3_6
private theorem r18797 : Mixed 18797 18798 := rect_one (certify (K:=303) (blocks:=171) (s:=115) (t:=23217) (by decide +kernel) s18797x0_2 p18797x0_6 (by decide +kernel))
private theorem g18797 : Mixed 18798 18803 := from_sparse (skip_interval (n:=5) (w:=0x2048401602) (by decide +kernel))
private theorem s18803x0_1 : Sum (candidate 18803) 1 192 754 := checked (by decide +kernel)
private theorem s18803x1_2 : Sum (candidate 18803) 193 111 (-715) := checked (by decide +kernel)
private theorem s18803x0_2 : Sum (candidate 18803) 1 303 39 := join (a:=1) (n:=192) (m:=111) (z:=754) (w:=(-715)) s18803x0_1 s18803x1_2
private theorem p18803x0_1 : Sum (page 18803) 0 32 49003 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18803x1_2 : Sum (page 18803) 32 32 (-39472) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18803x2_3 : Sum (page 18803) 64 32 (-50442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18803x1_3 : Sum (page 18803) 32 64 (-89914) := join (a:=32) (n:=32) (m:=32) (z:=(-39472)) (w:=(-50442)) p18803x1_2 p18803x2_3
private theorem p18803x0_3 : Sum (page 18803) 0 96 (-40911) := join (a:=0) (n:=32) (m:=64) (z:=49003) (w:=(-89914)) p18803x0_1 p18803x1_3
private theorem p18803x3_4 : Sum (page 18803) 96 32 35761 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18803x4_5 : Sum (page 18803) 128 32 5310 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18803x5_6 : Sum (page 18803) 160 11 23133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18803x4_6 : Sum (page 18803) 128 43 28443 := join (a:=128) (n:=32) (m:=11) (z:=5310) (w:=23133) p18803x4_5 p18803x5_6
private theorem p18803x3_6 : Sum (page 18803) 96 75 64204 := join (a:=96) (n:=32) (m:=43) (z:=35761) (w:=28443) p18803x3_4 p18803x4_6
private theorem p18803x0_6 : Sum (page 18803) 0 171 23293 := join (a:=0) (n:=96) (m:=75) (z:=(-40911)) (w:=64204) p18803x0_3 p18803x3_6
private theorem r18803 : Mixed 18803 18804 := rect_one (certify (K:=303) (blocks:=171) (s:=39) (t:=23293) (by decide +kernel) s18803x0_2 p18803x0_6 (by decide +kernel))
private theorem g18803 : Mixed 18804 18839 := from_sparse (skip_interval (n:=35) (w:=0x81204028084a100180826042180806080380816040d8083e80028080604068080e08018080a04) (by decide +kernel))
private theorem s18839x0_1 : Sum (candidate 18839) 1 192 805 := checked (by decide +kernel)
private theorem s18839x1_2 : Sum (candidate 18839) 193 111 (-744) := checked (by decide +kernel)
private theorem s18839x0_2 : Sum (candidate 18839) 1 303 61 := join (a:=1) (n:=192) (m:=111) (z:=805) (w:=(-744)) s18839x0_1 s18839x1_2
private theorem p18839x0_1 : Sum (page 18839) 0 32 48895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18839x1_2 : Sum (page 18839) 32 32 (-39450) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18839x2_3 : Sum (page 18839) 64 32 (-50245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18839x1_3 : Sum (page 18839) 32 64 (-89695) := join (a:=32) (n:=32) (m:=32) (z:=(-39450)) (w:=(-50245)) p18839x1_2 p18839x2_3
private theorem p18839x0_3 : Sum (page 18839) 0 96 (-40800) := join (a:=0) (n:=32) (m:=64) (z:=48895) (w:=(-89695)) p18839x0_1 p18839x1_3
private theorem p18839x3_4 : Sum (page 18839) 96 32 35665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18839x4_5 : Sum (page 18839) 128 32 5277 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18839x5_6 : Sum (page 18839) 160 11 23129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18839x4_6 : Sum (page 18839) 128 43 28406 := join (a:=128) (n:=32) (m:=11) (z:=5277) (w:=23129) p18839x4_5 p18839x5_6
private theorem p18839x3_6 : Sum (page 18839) 96 75 64071 := join (a:=96) (n:=32) (m:=43) (z:=35665) (w:=28406) p18839x3_4 p18839x4_6
private theorem p18839x0_6 : Sum (page 18839) 0 171 23271 := join (a:=0) (n:=96) (m:=75) (z:=(-40800)) (w:=64071) p18839x0_3 p18839x3_6
private theorem r18839 : Mixed 18839 18840 := rect_one (certify (K:=303) (blocks:=171) (s:=61) (t:=23271) (by decide +kernel) s18839x0_2 p18839x0_6 (by decide +kernel))
private theorem g18839 : Mixed 18840 18859 := from_sparse (skip_interval (n:=19) (w:=0x8da08048082204038080620178080a0401808a608) (by decide +kernel))
private theorem s18859x0_1 : Sum (candidate 18859) 1 192 763 := checked (by decide +kernel)
private theorem s18859x1_2 : Sum (candidate 18859) 193 110 (-646) := checked (by decide +kernel)
private theorem s18859x0_2 : Sum (candidate 18859) 1 302 117 := join (a:=1) (n:=192) (m:=110) (z:=763) (w:=(-646)) s18859x0_1 s18859x1_2
private theorem p18859x0_1 : Sum (page 18859) 0 32 48836 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18859x1_2 : Sum (page 18859) 32 32 (-39346) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18859x2_3 : Sum (page 18859) 64 32 (-50324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18859x1_3 : Sum (page 18859) 32 64 (-89670) := join (a:=32) (n:=32) (m:=32) (z:=(-39346)) (w:=(-50324)) p18859x1_2 p18859x2_3
private theorem p18859x0_3 : Sum (page 18859) 0 96 (-40834) := join (a:=0) (n:=32) (m:=64) (z:=48836) (w:=(-89670)) p18859x0_1 p18859x1_3
private theorem p18859x3_4 : Sum (page 18859) 96 32 35612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18859x4_5 : Sum (page 18859) 128 32 5287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18859x5_6 : Sum (page 18859) 160 11 23073 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18859x4_6 : Sum (page 18859) 128 43 28360 := join (a:=128) (n:=32) (m:=11) (z:=5287) (w:=23073) p18859x4_5 p18859x5_6
private theorem p18859x3_6 : Sum (page 18859) 96 75 63972 := join (a:=96) (n:=32) (m:=43) (z:=35612) (w:=28360) p18859x3_4 p18859x4_6
private theorem p18859x0_6 : Sum (page 18859) 0 171 23138 := join (a:=0) (n:=96) (m:=75) (z:=(-40834)) (w:=63972) p18859x0_3 p18859x3_6
private theorem r18859 : Mixed 18859 18860 := rect_one (certify (K:=302) (blocks:=171) (s:=117) (t:=23138) (by decide +kernel) s18859x0_2 p18859x0_6 (by decide +kernel))
private theorem g18859 : Mixed 18860 18869 := from_sparse (skip_interval (n:=9) (w:=0x4018080a10068080604) (by decide +kernel))
private theorem s18869x0_1 : Sum (candidate 18869) 1 192 577 := checked (by decide +kernel)
private theorem s18869x1_2 : Sum (candidate 18869) 193 110 (-616) := checked (by decide +kernel)
private theorem s18869x0_2 : Sum (candidate 18869) 1 302 (-39) := join (a:=1) (n:=192) (m:=110) (z:=577) (w:=(-616)) s18869x0_1 s18869x1_2
private theorem p18869x0_1 : Sum (page 18869) 0 32 48823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18869x1_2 : Sum (page 18869) 32 32 (-39383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18869x2_3 : Sum (page 18869) 64 32 (-50184) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18869x1_3 : Sum (page 18869) 32 64 (-89567) := join (a:=32) (n:=32) (m:=32) (z:=(-39383)) (w:=(-50184)) p18869x1_2 p18869x2_3
private theorem p18869x0_3 : Sum (page 18869) 0 96 (-40744) := join (a:=0) (n:=32) (m:=64) (z:=48823) (w:=(-89567)) p18869x0_1 p18869x1_3
private theorem p18869x3_4 : Sum (page 18869) 96 32 35662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18869x4_5 : Sum (page 18869) 128 32 5288 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18869x5_6 : Sum (page 18869) 160 11 23088 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18869x4_6 : Sum (page 18869) 128 43 28376 := join (a:=128) (n:=32) (m:=11) (z:=5288) (w:=23088) p18869x4_5 p18869x5_6
private theorem p18869x3_6 : Sum (page 18869) 96 75 64038 := join (a:=96) (n:=32) (m:=43) (z:=35662) (w:=28376) p18869x3_4 p18869x4_6
private theorem p18869x0_6 : Sum (page 18869) 0 171 23294 := join (a:=0) (n:=96) (m:=75) (z:=(-40744)) (w:=64038) p18869x0_3 p18869x3_6
private theorem r18869 : Mixed 18869 18870 := rect_one (certify (K:=302) (blocks:=171) (s:=(-39)) (t:=23294) (by decide +kernel) s18869x0_2 p18869x0_6 (by decide +kernel))
private theorem g18869 : Mixed 18870 18899 := from_sparse (skip_interval (n:=29) (w:=0x2018400a02038101202068201602018102e0227900060215810fa0228820e202) (by decide +kernel))
private theorem s18899x0_1 : Sum (candidate 18899) 1 192 621 := checked (by decide +kernel)
private theorem s18899x1_2 : Sum (candidate 18899) 193 110 (-646) := checked (by decide +kernel)
private theorem s18899x0_2 : Sum (candidate 18899) 1 302 (-25) := join (a:=1) (n:=192) (m:=110) (z:=621) (w:=(-646)) s18899x0_1 s18899x1_2
private theorem p18899x0_1 : Sum (page 18899) 0 32 48729 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18899x1_2 : Sum (page 18899) 32 32 (-39249) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18899x2_3 : Sum (page 18899) 64 32 (-50143) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18899x1_3 : Sum (page 18899) 32 64 (-89392) := join (a:=32) (n:=32) (m:=32) (z:=(-39249)) (w:=(-50143)) p18899x1_2 p18899x2_3
private theorem p18899x0_3 : Sum (page 18899) 0 96 (-40663) := join (a:=0) (n:=32) (m:=64) (z:=48729) (w:=(-89392)) p18899x0_1 p18899x1_3
private theorem p18899x3_4 : Sum (page 18899) 96 32 35628 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18899x4_5 : Sum (page 18899) 128 32 5260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18899x5_6 : Sum (page 18899) 160 11 23055 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18899x4_6 : Sum (page 18899) 128 43 28315 := join (a:=128) (n:=32) (m:=11) (z:=5260) (w:=23055) p18899x4_5 p18899x5_6
private theorem p18899x3_6 : Sum (page 18899) 96 75 63943 := join (a:=96) (n:=32) (m:=43) (z:=35628) (w:=28315) p18899x3_4 p18899x4_6
private theorem p18899x0_6 : Sum (page 18899) 0 171 23280 := join (a:=0) (n:=96) (m:=75) (z:=(-40663)) (w:=63943) p18899x0_3 p18899x3_6
private theorem r18899 : Mixed 18899 18900 := rect_one (certify (K:=302) (blocks:=171) (s:=(-25)) (t:=23280) (by decide +kernel) s18899x0_2 p18899x0_6 (by decide +kernel))
private theorem g18899 : Mixed 18900 18911 := from_sparse (skip_interval (n:=11) (w:=0x81204038080a08018085204) (by decide +kernel))
private theorem s18911x0_1 : Sum (candidate 18911) 1 192 861 := checked (by decide +kernel)
private theorem s18911x1_2 : Sum (candidate 18911) 193 109 (-831) := checked (by decide +kernel)
private theorem s18911x0_2 : Sum (candidate 18911) 1 301 30 := join (a:=1) (n:=192) (m:=109) (z:=861) (w:=(-831)) s18911x0_1 s18911x1_2
private theorem p18911x0_1 : Sum (page 18911) 0 32 48697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18911x1_2 : Sum (page 18911) 32 32 (-39347) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18911x2_3 : Sum (page 18911) 64 32 (-50121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18911x1_3 : Sum (page 18911) 32 64 (-89468) := join (a:=32) (n:=32) (m:=32) (z:=(-39347)) (w:=(-50121)) p18911x1_2 p18911x2_3
private theorem p18911x0_3 : Sum (page 18911) 0 96 (-40771) := join (a:=0) (n:=32) (m:=64) (z:=48697) (w:=(-89468)) p18911x0_1 p18911x1_3
private theorem p18911x3_4 : Sum (page 18911) 96 32 35607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18911x4_5 : Sum (page 18911) 128 32 5270 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18911x5_6 : Sum (page 18911) 160 11 23042 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18911x4_6 : Sum (page 18911) 128 43 28312 := join (a:=128) (n:=32) (m:=11) (z:=5270) (w:=23042) p18911x4_5 p18911x5_6
private theorem p18911x3_6 : Sum (page 18911) 96 75 63919 := join (a:=96) (n:=32) (m:=43) (z:=35607) (w:=28312) p18911x3_4 p18911x4_6
private theorem p18911x0_6 : Sum (page 18911) 0 171 23148 := join (a:=0) (n:=96) (m:=75) (z:=(-40771)) (w:=63919) p18911x0_3 p18911x3_6
private theorem r18911 : Mixed 18911 18912 := rect_one (certify (K:=301) (blocks:=171) (s:=30) (t:=23148) (by decide +kernel) s18911x0_2 p18911x0_6 (by decide +kernel))
private theorem g18911 : Mixed 18912 18913 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s18913x0_1 : Sum (candidate 18913) 1 192 824 := checked (by decide +kernel)
private theorem s18913x1_2 : Sum (candidate 18913) 193 109 (-835) := checked (by decide +kernel)
private theorem s18913x0_2 : Sum (candidate 18913) 1 301 (-11) := join (a:=1) (n:=192) (m:=109) (z:=824) (w:=(-835)) s18913x0_1 s18913x1_2
private theorem p18913x0_1 : Sum (page 18913) 0 32 48694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18913x1_2 : Sum (page 18913) 32 32 (-39267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18913x2_3 : Sum (page 18913) 64 32 (-50072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18913x1_3 : Sum (page 18913) 32 64 (-89339) := join (a:=32) (n:=32) (m:=32) (z:=(-39267)) (w:=(-50072)) p18913x1_2 p18913x2_3
private theorem p18913x0_3 : Sum (page 18913) 0 96 (-40645) := join (a:=0) (n:=32) (m:=64) (z:=48694) (w:=(-89339)) p18913x0_1 p18913x1_3
private theorem p18913x3_4 : Sum (page 18913) 96 32 35579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18913x4_5 : Sum (page 18913) 128 32 5244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18913x5_6 : Sum (page 18913) 160 11 23011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18913x4_6 : Sum (page 18913) 128 43 28255 := join (a:=128) (n:=32) (m:=11) (z:=5244) (w:=23011) p18913x4_5 p18913x5_6
private theorem p18913x3_6 : Sum (page 18913) 96 75 63834 := join (a:=96) (n:=32) (m:=43) (z:=35579) (w:=28255) p18913x3_4 p18913x4_6
private theorem p18913x0_6 : Sum (page 18913) 0 171 23189 := join (a:=0) (n:=96) (m:=75) (z:=(-40645)) (w:=63834) p18913x0_3 p18913x3_6
private theorem r18913 : Mixed 18913 18914 := rect_one (certify (K:=301) (blocks:=171) (s:=(-11)) (t:=23189) (by decide +kernel) s18913x0_2 p18913x0_6 (by decide +kernel))
private theorem g18913 : Mixed 18914 18917 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s18917x0_1 : Sum (candidate 18917) 1 192 765 := checked (by decide +kernel)
private theorem s18917x1_2 : Sum (candidate 18917) 193 109 (-746) := checked (by decide +kernel)
private theorem s18917x0_2 : Sum (candidate 18917) 1 301 19 := join (a:=1) (n:=192) (m:=109) (z:=765) (w:=(-746)) s18917x0_1 s18917x1_2
private theorem p18917x0_1 : Sum (page 18917) 0 32 48689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18917x1_2 : Sum (page 18917) 32 32 (-39198) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18917x2_3 : Sum (page 18917) 64 32 (-50125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18917x1_3 : Sum (page 18917) 32 64 (-89323) := join (a:=32) (n:=32) (m:=32) (z:=(-39198)) (w:=(-50125)) p18917x1_2 p18917x2_3
private theorem p18917x0_3 : Sum (page 18917) 0 96 (-40634) := join (a:=0) (n:=32) (m:=64) (z:=48689) (w:=(-89323)) p18917x0_1 p18917x1_3
private theorem p18917x3_4 : Sum (page 18917) 96 32 35513 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18917x4_5 : Sum (page 18917) 128 32 5263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18917x5_6 : Sum (page 18917) 160 11 23017 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18917x4_6 : Sum (page 18917) 128 43 28280 := join (a:=128) (n:=32) (m:=11) (z:=5263) (w:=23017) p18917x4_5 p18917x5_6
private theorem p18917x3_6 : Sum (page 18917) 96 75 63793 := join (a:=96) (n:=32) (m:=43) (z:=35513) (w:=28280) p18917x3_4 p18917x4_6
private theorem p18917x0_6 : Sum (page 18917) 0 171 23159 := join (a:=0) (n:=96) (m:=75) (z:=(-40634)) (w:=63793) p18917x0_3 p18917x3_6
private theorem r18917 : Mixed 18917 18918 := rect_one (certify (K:=301) (blocks:=171) (s:=19) (t:=23159) (by decide +kernel) s18917x0_2 p18917x0_6 (by decide +kernel))
private theorem g18917 : Mixed 18918 18919 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s18919x0_1 : Sum (candidate 18919) 1 192 834 := checked (by decide +kernel)
private theorem s18919x1_2 : Sum (candidate 18919) 193 109 (-777) := checked (by decide +kernel)
private theorem s18919x0_2 : Sum (candidate 18919) 1 301 57 := join (a:=1) (n:=192) (m:=109) (z:=834) (w:=(-777)) s18919x0_1 s18919x1_2
private theorem p18919x0_1 : Sum (page 18919) 0 32 48683 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18919x1_2 : Sum (page 18919) 32 32 (-39188) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18919x2_3 : Sum (page 18919) 64 32 (-50108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18919x1_3 : Sum (page 18919) 32 64 (-89296) := join (a:=32) (n:=32) (m:=32) (z:=(-39188)) (w:=(-50108)) p18919x1_2 p18919x2_3
private theorem p18919x0_3 : Sum (page 18919) 0 96 (-40613) := join (a:=0) (n:=32) (m:=64) (z:=48683) (w:=(-89296)) p18919x0_1 p18919x1_3
private theorem p18919x3_4 : Sum (page 18919) 96 32 35483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18919x4_5 : Sum (page 18919) 128 32 5252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18919x5_6 : Sum (page 18919) 160 11 22999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18919x4_6 : Sum (page 18919) 128 43 28251 := join (a:=128) (n:=32) (m:=11) (z:=5252) (w:=22999) p18919x4_5 p18919x5_6
private theorem p18919x3_6 : Sum (page 18919) 96 75 63734 := join (a:=96) (n:=32) (m:=43) (z:=35483) (w:=28251) p18919x3_4 p18919x4_6
private theorem p18919x0_6 : Sum (page 18919) 0 171 23121 := join (a:=0) (n:=96) (m:=75) (z:=(-40613)) (w:=63734) p18919x0_3 p18919x3_6
private theorem r18919 : Mixed 18919 18920 := rect_one (certify (K:=301) (blocks:=171) (s:=57) (t:=23121) (by decide +kernel) s18919x0_2 p18919x0_6 (by decide +kernel))
private theorem g18919 : Mixed 18920 18947 := from_sparse (skip_interval (n:=27) (w:=0x81225098081a04018083a08028080604058082e100d80832043f8080608) (by decide +kernel))
private theorem s18947x0_1 : Sum (candidate 18947) 1 192 666 := checked (by decide +kernel)
private theorem s18947x1_2 : Sum (candidate 18947) 193 109 (-674) := checked (by decide +kernel)
private theorem s18947x0_2 : Sum (candidate 18947) 1 301 (-8) := join (a:=1) (n:=192) (m:=109) (z:=666) (w:=(-674)) s18947x0_1 s18947x1_2
private theorem p18947x0_1 : Sum (page 18947) 0 32 48601 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18947x1_2 : Sum (page 18947) 32 32 (-39141) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18947x2_3 : Sum (page 18947) 64 32 (-50025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18947x1_3 : Sum (page 18947) 32 64 (-89166) := join (a:=32) (n:=32) (m:=32) (z:=(-39141)) (w:=(-50025)) p18947x1_2 p18947x2_3
private theorem p18947x0_3 : Sum (page 18947) 0 96 (-40565) := join (a:=0) (n:=32) (m:=64) (z:=48601) (w:=(-89166)) p18947x0_1 p18947x1_3
private theorem p18947x3_4 : Sum (page 18947) 96 32 35523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18947x4_5 : Sum (page 18947) 128 32 5221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18947x5_6 : Sum (page 18947) 160 11 23007 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18947x4_6 : Sum (page 18947) 128 43 28228 := join (a:=128) (n:=32) (m:=11) (z:=5221) (w:=23007) p18947x4_5 p18947x5_6
private theorem p18947x3_6 : Sum (page 18947) 96 75 63751 := join (a:=96) (n:=32) (m:=43) (z:=35523) (w:=28228) p18947x3_4 p18947x4_6
private theorem p18947x0_6 : Sum (page 18947) 0 171 23186 := join (a:=0) (n:=96) (m:=75) (z:=(-40565)) (w:=63751) p18947x0_3 p18947x3_6
private theorem r18947 : Mixed 18947 18948 := rect_one (certify (K:=301) (blocks:=171) (s:=(-8)) (t:=23186) (by decide +kernel) s18947x0_2 p18947x0_6 (by decide +kernel))
private theorem g18947 : Mixed 18948 18959 := from_sparse (skip_interval (n:=11) (w:=0x80604028081608018080e04) (by decide +kernel))
private theorem s18959x0_1 : Sum (candidate 18959) 1 192 727 := checked (by decide +kernel)
private theorem s18959x1_2 : Sum (candidate 18959) 193 109 (-666) := checked (by decide +kernel)
private theorem s18959x0_2 : Sum (candidate 18959) 1 301 61 := join (a:=1) (n:=192) (m:=109) (z:=727) (w:=(-666)) s18959x0_1 s18959x1_2
private theorem p18959x0_1 : Sum (page 18959) 0 32 48568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18959x1_2 : Sum (page 18959) 32 32 (-39139) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18959x2_3 : Sum (page 18959) 64 32 (-49957) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18959x1_3 : Sum (page 18959) 32 64 (-89096) := join (a:=32) (n:=32) (m:=32) (z:=(-39139)) (w:=(-49957)) p18959x1_2 p18959x2_3
private theorem p18959x0_3 : Sum (page 18959) 0 96 (-40528) := join (a:=0) (n:=32) (m:=64) (z:=48568) (w:=(-89096)) p18959x0_1 p18959x1_3
private theorem p18959x3_4 : Sum (page 18959) 96 32 35473 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18959x4_5 : Sum (page 18959) 128 32 5196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18959x5_6 : Sum (page 18959) 160 11 22976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18959x4_6 : Sum (page 18959) 128 43 28172 := join (a:=128) (n:=32) (m:=11) (z:=5196) (w:=22976) p18959x4_5 p18959x5_6
private theorem p18959x3_6 : Sum (page 18959) 96 75 63645 := join (a:=96) (n:=32) (m:=43) (z:=35473) (w:=28172) p18959x3_4 p18959x4_6
private theorem p18959x0_6 : Sum (page 18959) 0 171 23117 := join (a:=0) (n:=96) (m:=75) (z:=(-40528)) (w:=63645) p18959x0_3 p18959x3_6
private theorem r18959 : Mixed 18959 18960 := rect_one (certify (K:=301) (blocks:=171) (s:=61) (t:=23117) (by decide +kernel) s18959x0_2 p18959x0_6 (by decide +kernel))
private theorem g18959 : Mixed 18960 18973 := from_sparse (skip_interval (n:=13) (w:=0x41e8080608068080a04048088610) (by decide +kernel))
private theorem s18973x0_1 : Sum (candidate 18973) 1 192 842 := checked (by decide +kernel)
private theorem s18973x1_2 : Sum (candidate 18973) 193 109 (-645) := checked (by decide +kernel)
private theorem s18973x0_2 : Sum (candidate 18973) 1 301 197 := join (a:=1) (n:=192) (m:=109) (z:=842) (w:=(-645)) s18973x0_1 s18973x1_2
private theorem p18973x0_1 : Sum (page 18973) 0 32 48546 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18973x1_2 : Sum (page 18973) 32 32 (-39215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18973x2_3 : Sum (page 18973) 64 32 (-50011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18973x1_3 : Sum (page 18973) 32 64 (-89226) := join (a:=32) (n:=32) (m:=32) (z:=(-39215)) (w:=(-50011)) p18973x1_2 p18973x2_3
private theorem p18973x0_3 : Sum (page 18973) 0 96 (-40680) := join (a:=0) (n:=32) (m:=64) (z:=48546) (w:=(-89226)) p18973x0_1 p18973x1_3
private theorem p18973x3_4 : Sum (page 18973) 96 32 35431 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18973x4_5 : Sum (page 18973) 128 32 5278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18973x5_6 : Sum (page 18973) 160 11 22952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18973x4_6 : Sum (page 18973) 128 43 28230 := join (a:=128) (n:=32) (m:=11) (z:=5278) (w:=22952) p18973x4_5 p18973x5_6
private theorem p18973x3_6 : Sum (page 18973) 96 75 63661 := join (a:=96) (n:=32) (m:=43) (z:=35431) (w:=28230) p18973x3_4 p18973x4_6
private theorem p18973x0_6 : Sum (page 18973) 0 171 22981 := join (a:=0) (n:=96) (m:=75) (z:=(-40680)) (w:=63661) p18973x0_3 p18973x3_6
private theorem r18973 : Mixed 18973 18974 := rect_one (certify (K:=301) (blocks:=171) (s:=197) (t:=22981) (by decide +kernel) s18973x0_2 p18973x0_6 (by decide +kernel))
private theorem g18973 : Mixed 18974 18979 := from_sparse (skip_interval (n:=5) (w:=0x2038800602) (by decide +kernel))
private theorem s18979x0_1 : Sum (candidate 18979) 1 192 589 := checked (by decide +kernel)
private theorem s18979x1_2 : Sum (candidate 18979) 193 108 (-637) := checked (by decide +kernel)
private theorem s18979x0_2 : Sum (candidate 18979) 1 300 (-48) := join (a:=1) (n:=192) (m:=108) (z:=589) (w:=(-637)) s18979x0_1 s18979x1_2
private theorem p18979x0_1 : Sum (page 18979) 0 32 48541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18979x1_2 : Sum (page 18979) 32 32 (-39044) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18979x2_3 : Sum (page 18979) 64 32 (-49994) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18979x1_3 : Sum (page 18979) 32 64 (-89038) := join (a:=32) (n:=32) (m:=32) (z:=(-39044)) (w:=(-49994)) p18979x1_2 p18979x2_3
private theorem p18979x0_3 : Sum (page 18979) 0 96 (-40497) := join (a:=0) (n:=32) (m:=64) (z:=48541) (w:=(-89038)) p18979x0_1 p18979x1_3
private theorem p18979x3_4 : Sum (page 18979) 96 32 35389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18979x4_5 : Sum (page 18979) 128 32 5324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18979x5_6 : Sum (page 18979) 160 11 22933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18979x4_6 : Sum (page 18979) 128 43 28257 := join (a:=128) (n:=32) (m:=11) (z:=5324) (w:=22933) p18979x4_5 p18979x5_6
private theorem p18979x3_6 : Sum (page 18979) 96 75 63646 := join (a:=96) (n:=32) (m:=43) (z:=35389) (w:=28257) p18979x3_4 p18979x4_6
private theorem p18979x0_6 : Sum (page 18979) 0 171 23149 := join (a:=0) (n:=96) (m:=75) (z:=(-40497)) (w:=63646) p18979x0_3 p18979x3_6
private theorem r18979 : Mixed 18979 18980 := rect_one (certify (K:=300) (blocks:=171) (s:=(-48)) (t:=23149) (by decide +kernel) s18979x0_2 p18979x0_6 (by decide +kernel))
private theorem g18979 : Mixed 18980 19001 := from_sparse (skip_interval (n:=21) (w:=0x804808f204028080610038082204018080a08148083604) (by decide +kernel))
private theorem s19001x0_1 : Sum (candidate 19001) 1 192 671 := checked (by decide +kernel)
private theorem s19001x1_2 : Sum (candidate 19001) 193 108 (-661) := checked (by decide +kernel)
private theorem s19001x0_2 : Sum (candidate 19001) 1 300 10 := join (a:=1) (n:=192) (m:=108) (z:=671) (w:=(-661)) s19001x0_1 s19001x1_2
private theorem p19001x0_1 : Sum (page 19001) 0 32 48454 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19001x1_2 : Sum (page 19001) 32 32 (-39081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19001x2_3 : Sum (page 19001) 64 32 (-49861) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19001x1_3 : Sum (page 19001) 32 64 (-88942) := join (a:=32) (n:=32) (m:=32) (z:=(-39081)) (w:=(-49861)) p19001x1_2 p19001x2_3
private theorem p19001x0_3 : Sum (page 19001) 0 96 (-40488) := join (a:=0) (n:=32) (m:=64) (z:=48454) (w:=(-88942)) p19001x0_1 p19001x1_3
private theorem p19001x3_4 : Sum (page 19001) 96 32 35378 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19001x4_5 : Sum (page 19001) 128 32 5238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19001x5_6 : Sum (page 19001) 160 11 22963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19001x4_6 : Sum (page 19001) 128 43 28201 := join (a:=128) (n:=32) (m:=11) (z:=5238) (w:=22963) p19001x4_5 p19001x5_6
private theorem p19001x3_6 : Sum (page 19001) 96 75 63579 := join (a:=96) (n:=32) (m:=43) (z:=35378) (w:=28201) p19001x3_4 p19001x4_6
private theorem p19001x0_6 : Sum (page 19001) 0 171 23091 := join (a:=0) (n:=96) (m:=75) (z:=(-40488)) (w:=63579) p19001x0_3 p19001x3_6
private theorem r19001 : Mixed 19001 19002 := rect_one (certify (K:=300) (blocks:=171) (s:=10) (t:=23091) (by decide +kernel) s19001x0_2 p19001x0_6 (by decide +kernel))
private theorem g19001 : Mixed 19002 19009 := from_sparse (skip_interval (n:=7) (w:=0x100a602018103e02) (by decide +kernel))
private theorem s19009x0_1 : Sum (candidate 19009) 1 192 821 := checked (by decide +kernel)
private theorem s19009x1_2 : Sum (candidate 19009) 193 110 (-538) := checked (by decide +kernel)
private theorem s19009x0_2 : Sum (candidate 19009) 1 302 283 := join (a:=1) (n:=192) (m:=110) (z:=821) (w:=(-538)) s19009x0_1 s19009x1_2
private theorem p19009x0_1 : Sum (page 19009) 0 32 48403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19009x1_2 : Sum (page 19009) 32 32 (-39008) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19009x2_3 : Sum (page 19009) 64 32 (-49905) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19009x1_3 : Sum (page 19009) 32 64 (-88913) := join (a:=32) (n:=32) (m:=32) (z:=(-39008)) (w:=(-49905)) p19009x1_2 p19009x2_3
private theorem p19009x0_3 : Sum (page 19009) 0 96 (-40510) := join (a:=0) (n:=32) (m:=64) (z:=48403) (w:=(-88913)) p19009x0_1 p19009x1_3
private theorem p19009x3_4 : Sum (page 19009) 96 32 35344 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19009x4_5 : Sum (page 19009) 128 32 5211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19009x5_6 : Sum (page 19009) 160 10 22927 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19009x4_6 : Sum (page 19009) 128 42 28138 := join (a:=128) (n:=32) (m:=10) (z:=5211) (w:=22927) p19009x4_5 p19009x5_6
private theorem p19009x3_6 : Sum (page 19009) 96 74 63482 := join (a:=96) (n:=32) (m:=42) (z:=35344) (w:=28138) p19009x3_4 p19009x4_6
private theorem p19009x0_6 : Sum (page 19009) 0 170 22972 := join (a:=0) (n:=96) (m:=74) (z:=(-40510)) (w:=63482) p19009x0_3 p19009x3_6
private theorem r19009 : Mixed 19009 19010 := rect_one (certify (K:=302) (blocks:=170) (s:=283) (t:=22972) (by decide +kernel) s19009x0_2 p19009x0_6 (by decide +kernel))
private theorem g19009 : Mixed 19010 19013 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s19013x0_1 : Sum (candidate 19013) 1 192 836 := checked (by decide +kernel)
private theorem s19013x1_2 : Sum (candidate 19013) 193 110 (-587) := checked (by decide +kernel)
private theorem s19013x0_2 : Sum (candidate 19013) 1 302 249 := join (a:=1) (n:=192) (m:=110) (z:=836) (w:=(-587)) s19013x0_1 s19013x1_2
private theorem p19013x0_1 : Sum (page 19013) 0 32 48470 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19013x1_2 : Sum (page 19013) 32 32 (-39068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19013x2_3 : Sum (page 19013) 64 32 (-49864) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19013x1_3 : Sum (page 19013) 32 64 (-88932) := join (a:=32) (n:=32) (m:=32) (z:=(-39068)) (w:=(-49864)) p19013x1_2 p19013x2_3
private theorem p19013x0_3 : Sum (page 19013) 0 96 (-40462) := join (a:=0) (n:=32) (m:=64) (z:=48470) (w:=(-88932)) p19013x0_1 p19013x1_3
private theorem p19013x3_4 : Sum (page 19013) 96 32 35369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19013x4_5 : Sum (page 19013) 128 32 5184 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19013x5_6 : Sum (page 19013) 160 10 22915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19013x4_6 : Sum (page 19013) 128 42 28099 := join (a:=128) (n:=32) (m:=10) (z:=5184) (w:=22915) p19013x4_5 p19013x5_6
private theorem p19013x3_6 : Sum (page 19013) 96 74 63468 := join (a:=96) (n:=32) (m:=42) (z:=35369) (w:=28099) p19013x3_4 p19013x4_6
private theorem p19013x0_6 : Sum (page 19013) 0 170 23006 := join (a:=0) (n:=96) (m:=74) (z:=(-40462)) (w:=63468) p19013x0_3 p19013x3_6
private theorem r19013 : Mixed 19013 19014 := rect_one (certify (K:=302) (blocks:=170) (s:=249) (t:=23006) (by decide +kernel) s19013x0_2 p19013x0_6 (by decide +kernel))
private theorem g19013 : Mixed 19014 19031 := from_sparse (skip_interval (n:=17) (w:=0x2018106a020c84006020b8100e02048200a02) (by decide +kernel))
private theorem s19031x0_1 : Sum (candidate 19031) 1 192 721 := checked (by decide +kernel)
private theorem s19031x1_2 : Sum (candidate 19031) 193 109 (-664) := checked (by decide +kernel)
private theorem s19031x0_2 : Sum (candidate 19031) 1 301 57 := join (a:=1) (n:=192) (m:=109) (z:=721) (w:=(-664)) s19031x0_1 s19031x1_2
private theorem p19031x0_1 : Sum (page 19031) 0 32 48298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19031x1_2 : Sum (page 19031) 32 32 (-38917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19031x2_3 : Sum (page 19031) 64 32 (-49833) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19031x1_3 : Sum (page 19031) 32 64 (-88750) := join (a:=32) (n:=32) (m:=32) (z:=(-38917)) (w:=(-49833)) p19031x1_2 p19031x2_3
private theorem p19031x0_3 : Sum (page 19031) 0 96 (-40452) := join (a:=0) (n:=32) (m:=64) (z:=48298) (w:=(-88750)) p19031x0_1 p19031x1_3
private theorem p19031x3_4 : Sum (page 19031) 96 32 35372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19031x4_5 : Sum (page 19031) 128 32 5305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19031x5_6 : Sum (page 19031) 160 10 22896 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19031x4_6 : Sum (page 19031) 128 42 28201 := join (a:=128) (n:=32) (m:=10) (z:=5305) (w:=22896) p19031x4_5 p19031x5_6
private theorem p19031x3_6 : Sum (page 19031) 96 74 63573 := join (a:=96) (n:=32) (m:=42) (z:=35372) (w:=28201) p19031x3_4 p19031x4_6
private theorem p19031x0_6 : Sum (page 19031) 0 170 23121 := join (a:=0) (n:=96) (m:=74) (z:=(-40452)) (w:=63573) p19031x0_3 p19031x3_6
private theorem r19031 : Mixed 19031 19032 := rect_one (certify (K:=301) (blocks:=170) (s:=57) (t:=23121) (by decide +kernel) s19031x0_2 p19031x0_6 (by decide +kernel))
private theorem g19031 : Mixed 19032 19037 := from_sparse (skip_interval (n:=5) (w:=0x4288080e08) (by decide +kernel))
private theorem s19037x0_1 : Sum (candidate 19037) 1 192 795 := checked (by decide +kernel)
private theorem s19037x1_2 : Sum (candidate 19037) 193 109 (-596) := checked (by decide +kernel)
private theorem s19037x0_2 : Sum (candidate 19037) 1 301 199 := join (a:=1) (n:=192) (m:=109) (z:=795) (w:=(-596)) s19037x0_1 s19037x1_2
private theorem p19037x0_1 : Sum (page 19037) 0 32 48368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19037x1_2 : Sum (page 19037) 32 32 (-38988) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19037x2_3 : Sum (page 19037) 64 32 (-49815) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19037x1_3 : Sum (page 19037) 32 64 (-88803) := join (a:=32) (n:=32) (m:=32) (z:=(-38988)) (w:=(-49815)) p19037x1_2 p19037x2_3
private theorem p19037x0_3 : Sum (page 19037) 0 96 (-40435) := join (a:=0) (n:=32) (m:=64) (z:=48368) (w:=(-88803)) p19037x0_1 p19037x1_3
private theorem p19037x3_4 : Sum (page 19037) 96 32 35307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19037x4_5 : Sum (page 19037) 128 32 5252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19037x5_6 : Sum (page 19037) 160 10 22855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19037x4_6 : Sum (page 19037) 128 42 28107 := join (a:=128) (n:=32) (m:=10) (z:=5252) (w:=22855) p19037x4_5 p19037x5_6
private theorem p19037x3_6 : Sum (page 19037) 96 74 63414 := join (a:=96) (n:=32) (m:=42) (z:=35307) (w:=28107) p19037x3_4 p19037x4_6
private theorem p19037x0_6 : Sum (page 19037) 0 170 22979 := join (a:=0) (n:=96) (m:=74) (z:=(-40435)) (w:=63414) p19037x0_3 p19037x3_6
private theorem r19037 : Mixed 19037 19038 := rect_one (certify (K:=301) (blocks:=170) (s:=199) (t:=22979) (by decide +kernel) s19037x0_2 p19037x0_6 (by decide +kernel))
private theorem g19037 : Mixed 19038 19051 := from_sparse (skip_interval (n:=13) (w:=0x2158200602028111202018809e02) (by decide +kernel))
private theorem s19051x0_1 : Sum (candidate 19051) 1 192 718 := checked (by decide +kernel)
private theorem s19051x1_2 : Sum (candidate 19051) 193 109 (-541) := checked (by decide +kernel)
private theorem s19051x0_2 : Sum (candidate 19051) 1 301 177 := join (a:=1) (n:=192) (m:=109) (z:=718) (w:=(-541)) s19051x0_1 s19051x1_2
private theorem p19051x0_1 : Sum (page 19051) 0 32 48306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19051x1_2 : Sum (page 19051) 32 32 (-39003) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19051x2_3 : Sum (page 19051) 64 32 (-49683) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19051x1_3 : Sum (page 19051) 32 64 (-88686) := join (a:=32) (n:=32) (m:=32) (z:=(-39003)) (w:=(-49683)) p19051x1_2 p19051x2_3
private theorem p19051x0_3 : Sum (page 19051) 0 96 (-40380) := join (a:=0) (n:=32) (m:=64) (z:=48306) (w:=(-88686)) p19051x0_1 p19051x1_3
private theorem p19051x3_4 : Sum (page 19051) 96 32 35313 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19051x4_5 : Sum (page 19051) 128 32 5233 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19051x5_6 : Sum (page 19051) 160 10 22835 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19051x4_6 : Sum (page 19051) 128 42 28068 := join (a:=128) (n:=32) (m:=10) (z:=5233) (w:=22835) p19051x4_5 p19051x5_6
private theorem p19051x3_6 : Sum (page 19051) 96 74 63381 := join (a:=96) (n:=32) (m:=42) (z:=35313) (w:=28068) p19051x3_4 p19051x4_6
private theorem p19051x0_6 : Sum (page 19051) 0 170 23001 := join (a:=0) (n:=96) (m:=74) (z:=(-40380)) (w:=63381) p19051x0_3 p19051x3_6
private theorem r19051 : Mixed 19051 19052 := rect_one (certify (K:=301) (blocks:=170) (s:=177) (t:=23001) (by decide +kernel) s19051x0_2 p19051x0_6 (by decide +kernel))
private theorem g19051 : Mixed 19052 19069 := from_sparse (skip_interval (n:=17) (w:=0x40b8080608058086204018082210028081204) (by decide +kernel))
private theorem s19069x0_1 : Sum (candidate 19069) 1 192 625 := checked (by decide +kernel)
private theorem s19069x1_2 : Sum (candidate 19069) 193 109 (-388) := checked (by decide +kernel)
private theorem s19069x0_2 : Sum (candidate 19069) 1 301 237 := join (a:=1) (n:=192) (m:=109) (z:=625) (w:=(-388)) s19069x0_1 s19069x1_2
private theorem p19069x0_1 : Sum (page 19069) 0 32 48282 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19069x1_2 : Sum (page 19069) 32 32 (-38978) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19069x2_3 : Sum (page 19069) 64 32 (-49716) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19069x1_3 : Sum (page 19069) 32 64 (-88694) := join (a:=32) (n:=32) (m:=32) (z:=(-38978)) (w:=(-49716)) p19069x1_2 p19069x2_3
private theorem p19069x0_3 : Sum (page 19069) 0 96 (-40412) := join (a:=0) (n:=32) (m:=64) (z:=48282) (w:=(-88694)) p19069x0_1 p19069x1_3
private theorem p19069x3_4 : Sum (page 19069) 96 32 35301 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19069x4_5 : Sum (page 19069) 128 32 5192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19069x5_6 : Sum (page 19069) 160 10 22860 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19069x4_6 : Sum (page 19069) 128 42 28052 := join (a:=128) (n:=32) (m:=10) (z:=5192) (w:=22860) p19069x4_5 p19069x5_6
private theorem p19069x3_6 : Sum (page 19069) 96 74 63353 := join (a:=96) (n:=32) (m:=42) (z:=35301) (w:=28052) p19069x3_4 p19069x4_6
private theorem p19069x0_6 : Sum (page 19069) 0 170 22941 := join (a:=0) (n:=96) (m:=74) (z:=(-40412)) (w:=63353) p19069x0_3 p19069x3_6
private theorem r19069 : Mixed 19069 19070 := rect_one (certify (K:=301) (blocks:=170) (s:=237) (t:=22941) (by decide +kernel) s19069x0_2 p19069x0_6 (by decide +kernel))
private theorem g19069 : Mixed 19070 19073 := from_sparse (skip_interval (n:=3) (w:=0x2001202) (by decide +kernel))
private theorem s19073x0_1 : Sum (candidate 19073) 1 192 676 := checked (by decide +kernel)
private theorem s19073x1_2 : Sum (candidate 19073) 193 109 (-364) := checked (by decide +kernel)
private theorem s19073x0_2 : Sum (candidate 19073) 1 301 312 := join (a:=1) (n:=192) (m:=109) (z:=676) (w:=(-364)) s19073x0_1 s19073x1_2
private theorem p19073x0_1 : Sum (page 19073) 0 32 48269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19073x1_2 : Sum (page 19073) 32 32 (-38956) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19073x2_3 : Sum (page 19073) 64 32 (-49735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19073x1_3 : Sum (page 19073) 32 64 (-88691) := join (a:=32) (n:=32) (m:=32) (z:=(-38956)) (w:=(-49735)) p19073x1_2 p19073x2_3
private theorem p19073x0_3 : Sum (page 19073) 0 96 (-40422) := join (a:=0) (n:=32) (m:=64) (z:=48269) (w:=(-88691)) p19073x0_1 p19073x1_3
private theorem p19073x3_4 : Sum (page 19073) 96 32 35254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19073x4_5 : Sum (page 19073) 128 32 5188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19073x5_6 : Sum (page 19073) 160 10 22846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19073x4_6 : Sum (page 19073) 128 42 28034 := join (a:=128) (n:=32) (m:=10) (z:=5188) (w:=22846) p19073x4_5 p19073x5_6
private theorem p19073x3_6 : Sum (page 19073) 96 74 63288 := join (a:=96) (n:=32) (m:=42) (z:=35254) (w:=28034) p19073x3_4 p19073x4_6
private theorem p19073x0_6 : Sum (page 19073) 0 170 22866 := join (a:=0) (n:=96) (m:=74) (z:=(-40422)) (w:=63288) p19073x0_3 p19073x3_6
private theorem r19073 : Mixed 19073 19074 := rect_one (certify (K:=301) (blocks:=170) (s:=312) (t:=22866) (by decide +kernel) s19073x0_2 p19073x0_6 (by decide +kernel))
private theorem g19073 : Mixed 19074 19079 := from_sparse (skip_interval (n:=5) (w:=0x2018103202) (by decide +kernel))
private theorem s19079x0_1 : Sum (candidate 19079) 1 192 508 := checked (by decide +kernel)
private theorem s19079x1_2 : Sum (candidate 19079) 193 109 (-344) := checked (by decide +kernel)
private theorem s19079x0_2 : Sum (candidate 19079) 1 301 164 := join (a:=1) (n:=192) (m:=109) (z:=508) (w:=(-344)) s19079x0_1 s19079x1_2
private theorem p19079x0_1 : Sum (page 19079) 0 32 48260 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19079x1_2 : Sum (page 19079) 32 32 (-38884) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19079x2_3 : Sum (page 19079) 64 32 (-49665) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19079x1_3 : Sum (page 19079) 32 64 (-88549) := join (a:=32) (n:=32) (m:=32) (z:=(-38884)) (w:=(-49665)) p19079x1_2 p19079x2_3
private theorem p19079x0_3 : Sum (page 19079) 0 96 (-40289) := join (a:=0) (n:=32) (m:=64) (z:=48260) (w:=(-88549)) p19079x0_1 p19079x1_3
private theorem p19079x3_4 : Sum (page 19079) 96 32 35164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19079x4_5 : Sum (page 19079) 128 32 5290 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19079x5_6 : Sum (page 19079) 160 10 22849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19079x4_6 : Sum (page 19079) 128 42 28139 := join (a:=128) (n:=32) (m:=10) (z:=5290) (w:=22849) p19079x4_5 p19079x5_6
private theorem p19079x3_6 : Sum (page 19079) 96 74 63303 := join (a:=96) (n:=32) (m:=42) (z:=35164) (w:=28139) p19079x3_4 p19079x4_6
private theorem p19079x0_6 : Sum (page 19079) 0 170 23014 := join (a:=0) (n:=96) (m:=74) (z:=(-40289)) (w:=63303) p19079x0_3 p19079x3_6
private theorem r19079 : Mixed 19079 19080 := rect_one (certify (K:=301) (blocks:=170) (s:=164) (t:=23014) (by decide +kernel) s19079x0_2 p19079x0_6 (by decide +kernel))
private theorem g19079 : Mixed 19080 19081 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s19081x0_1 : Sum (candidate 19081) 1 192 475 := checked (by decide +kernel)
private theorem s19081x1_2 : Sum (candidate 19081) 193 109 (-390) := checked (by decide +kernel)
private theorem s19081x0_2 : Sum (candidate 19081) 1 301 85 := join (a:=1) (n:=192) (m:=109) (z:=475) (w:=(-390)) s19081x0_1 s19081x1_2
private theorem p19081x0_1 : Sum (page 19081) 0 32 48252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19081x1_2 : Sum (page 19081) 32 32 (-38830) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19081x2_3 : Sum (page 19081) 64 32 (-49666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19081x1_3 : Sum (page 19081) 32 64 (-88496) := join (a:=32) (n:=32) (m:=32) (z:=(-38830)) (w:=(-49666)) p19081x1_2 p19081x2_3
private theorem p19081x0_3 : Sum (page 19081) 0 96 (-40244) := join (a:=0) (n:=32) (m:=64) (z:=48252) (w:=(-88496)) p19081x0_1 p19081x1_3
private theorem p19081x3_4 : Sum (page 19081) 96 32 35197 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19081x4_5 : Sum (page 19081) 128 32 5303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19081x5_6 : Sum (page 19081) 160 10 22837 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19081x4_6 : Sum (page 19081) 128 42 28140 := join (a:=128) (n:=32) (m:=10) (z:=5303) (w:=22837) p19081x4_5 p19081x5_6
private theorem p19081x3_6 : Sum (page 19081) 96 74 63337 := join (a:=96) (n:=32) (m:=42) (z:=35197) (w:=28140) p19081x3_4 p19081x4_6
private theorem p19081x0_6 : Sum (page 19081) 0 170 23093 := join (a:=0) (n:=96) (m:=74) (z:=(-40244)) (w:=63337) p19081x0_3 p19081x3_6
private theorem r19081 : Mixed 19081 19082 := rect_one (certify (K:=301) (blocks:=170) (s:=85) (t:=23093) (by decide +kernel) s19081x0_2 p19081x0_6 (by decide +kernel))
private theorem g19081 : Mixed 19082 19087 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s19087x0_1 : Sum (candidate 19087) 1 192 534 := checked (by decide +kernel)
private theorem s19087x1_2 : Sum (candidate 19087) 193 108 (-482) := checked (by decide +kernel)
private theorem s19087x0_2 : Sum (candidate 19087) 1 300 52 := join (a:=1) (n:=192) (m:=108) (z:=534) (w:=(-482)) s19087x0_1 s19087x1_2
private theorem p19087x0_1 : Sum (page 19087) 0 32 48282 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19087x1_2 : Sum (page 19087) 32 32 (-38892) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19087x2_3 : Sum (page 19087) 64 32 (-49623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19087x1_3 : Sum (page 19087) 32 64 (-88515) := join (a:=32) (n:=32) (m:=32) (z:=(-38892)) (w:=(-49623)) p19087x1_2 p19087x2_3
private theorem p19087x0_3 : Sum (page 19087) 0 96 (-40233) := join (a:=0) (n:=32) (m:=64) (z:=48282) (w:=(-88515)) p19087x0_1 p19087x1_3
private theorem p19087x3_4 : Sum (page 19087) 96 32 35206 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19087x4_5 : Sum (page 19087) 128 32 5264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19087x5_6 : Sum (page 19087) 160 10 22812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19087x4_6 : Sum (page 19087) 128 42 28076 := join (a:=128) (n:=32) (m:=10) (z:=5264) (w:=22812) p19087x4_5 p19087x5_6
private theorem p19087x3_6 : Sum (page 19087) 96 74 63282 := join (a:=96) (n:=32) (m:=42) (z:=35206) (w:=28076) p19087x3_4 p19087x4_6
private theorem p19087x0_6 : Sum (page 19087) 0 170 23049 := join (a:=0) (n:=96) (m:=74) (z:=(-40233)) (w:=63282) p19087x0_3 p19087x3_6
private theorem r19087 : Mixed 19087 19088 := rect_one (certify (K:=300) (blocks:=170) (s:=52) (t:=23049) (by decide +kernel) s19087x0_2 p19087x0_6 (by decide +kernel))
private theorem g19087 : Mixed 19088 19121 := from_sparse (skip_interval (n:=33) (w:=0x10018080e040280806080e808c204048080a2003808060423808e208018087a04088083610) (by decide +kernel))
private theorem s19121x0_1 : Sum (candidate 19121) 1 192 827 := checked (by decide +kernel)
private theorem s19121x1_2 : Sum (candidate 19121) 193 108 (-511) := checked (by decide +kernel)
private theorem s19121x0_2 : Sum (candidate 19121) 1 300 316 := join (a:=1) (n:=192) (m:=108) (z:=827) (w:=(-511)) s19121x0_1 s19121x1_2
private theorem p19121x0_1 : Sum (page 19121) 0 32 48246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19121x1_2 : Sum (page 19121) 32 32 (-38898) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19121x2_3 : Sum (page 19121) 64 32 (-49624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19121x1_3 : Sum (page 19121) 32 64 (-88522) := join (a:=32) (n:=32) (m:=32) (z:=(-38898)) (w:=(-49624)) p19121x1_2 p19121x2_3
private theorem p19121x0_3 : Sum (page 19121) 0 96 (-40276) := join (a:=0) (n:=32) (m:=64) (z:=48246) (w:=(-88522)) p19121x0_1 p19121x1_3
private theorem p19121x3_4 : Sum (page 19121) 96 32 35097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19121x4_5 : Sum (page 19121) 128 32 5165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19121x5_6 : Sum (page 19121) 160 10 22799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19121x4_6 : Sum (page 19121) 128 42 27964 := join (a:=128) (n:=32) (m:=10) (z:=5165) (w:=22799) p19121x4_5 p19121x5_6
private theorem p19121x3_6 : Sum (page 19121) 96 74 63061 := join (a:=96) (n:=32) (m:=42) (z:=35097) (w:=27964) p19121x3_4 p19121x4_6
private theorem p19121x0_6 : Sum (page 19121) 0 170 22785 := join (a:=0) (n:=96) (m:=74) (z:=(-40276)) (w:=63061) p19121x0_3 p19121x3_6
private theorem r19121 : Mixed 19121 19122 := rect_one (certify (K:=300) (blocks:=170) (s:=316) (t:=22785) (by decide +kernel) s19121x0_2 p19121x0_6 (by decide +kernel))
private theorem g19121 : Mixed 19122 19139 := from_sparse (skip_interval (n:=17) (w:=0x2019000a021a8100602058203e02048101a02) (by decide +kernel))
private theorem s19139x0_1 : Sum (candidate 19139) 1 192 515 := checked (by decide +kernel)
private theorem s19139x1_2 : Sum (candidate 19139) 193 108 (-325) := checked (by decide +kernel)
private theorem s19139x0_2 : Sum (candidate 19139) 1 300 190 := join (a:=1) (n:=192) (m:=108) (z:=515) (w:=(-325)) s19139x0_1 s19139x1_2
private theorem p19139x0_1 : Sum (page 19139) 0 32 48122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19139x1_2 : Sum (page 19139) 32 32 (-38844) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19139x2_3 : Sum (page 19139) 64 32 (-49576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19139x1_3 : Sum (page 19139) 32 64 (-88420) := join (a:=32) (n:=32) (m:=32) (z:=(-38844)) (w:=(-49576)) p19139x1_2 p19139x2_3
private theorem p19139x0_3 : Sum (page 19139) 0 96 (-40298) := join (a:=0) (n:=32) (m:=64) (z:=48122) (w:=(-88420)) p19139x0_1 p19139x1_3
private theorem p19139x3_4 : Sum (page 19139) 96 32 35142 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19139x4_5 : Sum (page 19139) 128 32 5305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19139x5_6 : Sum (page 19139) 160 10 22762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19139x4_6 : Sum (page 19139) 128 42 28067 := join (a:=128) (n:=32) (m:=10) (z:=5305) (w:=22762) p19139x4_5 p19139x5_6
private theorem p19139x3_6 : Sum (page 19139) 96 74 63209 := join (a:=96) (n:=32) (m:=42) (z:=35142) (w:=28067) p19139x3_4 p19139x4_6
private theorem p19139x0_6 : Sum (page 19139) 0 170 22911 := join (a:=0) (n:=96) (m:=74) (z:=(-40298)) (w:=63209) p19139x0_3 p19139x3_6
private theorem r19139 : Mixed 19139 19140 := rect_one (certify (K:=300) (blocks:=170) (s:=190) (t:=22911) (by decide +kernel) s19139x0_2 p19139x0_6 (by decide +kernel))
private theorem g19139 : Mixed 19140 19141 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s19141x0_1 : Sum (candidate 19141) 1 192 544 := checked (by decide +kernel)
private theorem s19141x1_2 : Sum (candidate 19141) 193 108 (-372) := checked (by decide +kernel)
private theorem s19141x0_2 : Sum (candidate 19141) 1 300 172 := join (a:=1) (n:=192) (m:=108) (z:=544) (w:=(-372)) s19141x0_1 s19141x1_2
private theorem p19141x0_1 : Sum (page 19141) 0 32 48129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19141x1_2 : Sum (page 19141) 32 32 (-38816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19141x2_3 : Sum (page 19141) 64 32 (-49592) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19141x1_3 : Sum (page 19141) 32 64 (-88408) := join (a:=32) (n:=32) (m:=32) (z:=(-38816)) (w:=(-49592)) p19141x1_2 p19141x2_3
private theorem p19141x0_3 : Sum (page 19141) 0 96 (-40279) := join (a:=0) (n:=32) (m:=64) (z:=48129) (w:=(-88408)) p19141x0_1 p19141x1_3
private theorem p19141x3_4 : Sum (page 19141) 96 32 35152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19141x4_5 : Sum (page 19141) 128 32 5280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19141x5_6 : Sum (page 19141) 160 10 22776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19141x4_6 : Sum (page 19141) 128 42 28056 := join (a:=128) (n:=32) (m:=10) (z:=5280) (w:=22776) p19141x4_5 p19141x5_6
private theorem p19141x3_6 : Sum (page 19141) 96 74 63208 := join (a:=96) (n:=32) (m:=42) (z:=35152) (w:=28056) p19141x3_4 p19141x4_6
private theorem p19141x0_6 : Sum (page 19141) 0 170 22929 := join (a:=0) (n:=96) (m:=74) (z:=(-40279)) (w:=63208) p19141x0_3 p19141x3_6
private theorem r19141 : Mixed 19141 19142 := rect_one (certify (K:=300) (blocks:=170) (s:=172) (t:=22929) (by decide +kernel) s19141x0_2 p19141x0_6 (by decide +kernel))
private theorem g19141 : Mixed 19142 19157 := from_sparse (skip_interval (n:=15) (w:=0x100602358401602018105202028203602) (by decide +kernel))
private theorem s19157x0_1 : Sum (candidate 19157) 1 192 520 := checked (by decide +kernel)
private theorem s19157x1_2 : Sum (candidate 19157) 193 107 (-419) := checked (by decide +kernel)
private theorem s19157x0_2 : Sum (candidate 19157) 1 299 101 := join (a:=1) (n:=192) (m:=107) (z:=520) (w:=(-419)) s19157x0_1 s19157x1_2
private theorem p19157x0_1 : Sum (page 19157) 0 32 48061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19157x1_2 : Sum (page 19157) 32 32 (-38757) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19157x2_3 : Sum (page 19157) 64 32 (-49403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19157x1_3 : Sum (page 19157) 32 64 (-88160) := join (a:=32) (n:=32) (m:=32) (z:=(-38757)) (w:=(-49403)) p19157x1_2 p19157x2_3
private theorem p19157x0_3 : Sum (page 19157) 0 96 (-40099) := join (a:=0) (n:=32) (m:=64) (z:=48061) (w:=(-88160)) p19157x0_1 p19157x1_3
private theorem p19157x3_4 : Sum (page 19157) 96 32 35093 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19157x4_5 : Sum (page 19157) 128 32 5173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19157x5_6 : Sum (page 19157) 160 10 22756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19157x4_6 : Sum (page 19157) 128 42 27929 := join (a:=128) (n:=32) (m:=10) (z:=5173) (w:=22756) p19157x4_5 p19157x5_6
private theorem p19157x3_6 : Sum (page 19157) 96 74 63022 := join (a:=96) (n:=32) (m:=42) (z:=35093) (w:=27929) p19157x3_4 p19157x4_6
private theorem p19157x0_6 : Sum (page 19157) 0 170 22923 := join (a:=0) (n:=96) (m:=74) (z:=(-40099)) (w:=63022) p19157x0_3 p19157x3_6
private theorem r19157 : Mixed 19157 19158 := rect_one (certify (K:=299) (blocks:=170) (s:=101) (t:=22923) (by decide +kernel) s19157x0_2 p19157x0_6 (by decide +kernel))
private theorem g19157 : Mixed 19158 19163 := from_sparse (skip_interval (n:=5) (w:=0x2048206202) (by decide +kernel))
private theorem s19163x0_1 : Sum (candidate 19163) 1 192 648 := checked (by decide +kernel)
private theorem s19163x1_2 : Sum (candidate 19163) 193 107 (-485) := checked (by decide +kernel)
private theorem s19163x0_2 : Sum (candidate 19163) 1 299 163 := join (a:=1) (n:=192) (m:=107) (z:=648) (w:=(-485)) s19163x0_1 s19163x1_2
private theorem p19163x0_1 : Sum (page 19163) 0 32 48043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19163x1_2 : Sum (page 19163) 32 32 (-38719) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19163x2_3 : Sum (page 19163) 64 32 (-49390) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19163x1_3 : Sum (page 19163) 32 64 (-88109) := join (a:=32) (n:=32) (m:=32) (z:=(-38719)) (w:=(-49390)) p19163x1_2 p19163x2_3
private theorem p19163x0_3 : Sum (page 19163) 0 96 (-40066) := join (a:=0) (n:=32) (m:=64) (z:=48043) (w:=(-88109)) p19163x0_1 p19163x1_3
private theorem p19163x3_4 : Sum (page 19163) 96 32 35073 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19163x4_5 : Sum (page 19163) 128 32 5154 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19163x5_6 : Sum (page 19163) 160 10 22700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19163x4_6 : Sum (page 19163) 128 42 27854 := join (a:=128) (n:=32) (m:=10) (z:=5154) (w:=22700) p19163x4_5 p19163x5_6
private theorem p19163x3_6 : Sum (page 19163) 96 74 62927 := join (a:=96) (n:=32) (m:=42) (z:=35073) (w:=27854) p19163x3_4 p19163x4_6
private theorem p19163x0_6 : Sum (page 19163) 0 170 22861 := join (a:=0) (n:=96) (m:=74) (z:=(-40066)) (w:=62927) p19163x0_3 p19163x3_6
private theorem r19163 : Mixed 19163 19164 := rect_one (certify (K:=299) (blocks:=170) (s:=163) (t:=22861) (by decide +kernel) s19163x0_2 p19163x0_6 (by decide +kernel))
private theorem g19163 : Mixed 19164 19181 := from_sparse (skip_interval (n:=17) (w:=0x404808fe080c8080604098083a20018080a04) (by decide +kernel))
private theorem s19181x0_1 : Sum (candidate 19181) 1 192 628 := checked (by decide +kernel)
private theorem s19181x1_2 : Sum (candidate 19181) 193 107 (-447) := checked (by decide +kernel)
private theorem s19181x0_2 : Sum (candidate 19181) 1 299 181 := join (a:=1) (n:=192) (m:=107) (z:=628) (w:=(-447)) s19181x0_1 s19181x1_2
private theorem p19181x0_1 : Sum (page 19181) 0 32 48012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19181x1_2 : Sum (page 19181) 32 32 (-38686) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19181x2_3 : Sum (page 19181) 64 32 (-49431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19181x1_3 : Sum (page 19181) 32 64 (-88117) := join (a:=32) (n:=32) (m:=32) (z:=(-38686)) (w:=(-49431)) p19181x1_2 p19181x2_3
private theorem p19181x0_3 : Sum (page 19181) 0 96 (-40105) := join (a:=0) (n:=32) (m:=64) (z:=48012) (w:=(-88117)) p19181x0_1 p19181x1_3
private theorem p19181x3_4 : Sum (page 19181) 96 32 35044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19181x4_5 : Sum (page 19181) 128 32 5195 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19181x5_6 : Sum (page 19181) 160 10 22709 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19181x4_6 : Sum (page 19181) 128 42 27904 := join (a:=128) (n:=32) (m:=10) (z:=5195) (w:=22709) p19181x4_5 p19181x5_6
private theorem p19181x3_6 : Sum (page 19181) 96 74 62948 := join (a:=96) (n:=32) (m:=42) (z:=35044) (w:=27904) p19181x3_4 p19181x4_6
private theorem p19181x0_6 : Sum (page 19181) 0 170 22843 := join (a:=0) (n:=96) (m:=74) (z:=(-40105)) (w:=62948) p19181x0_3 p19181x3_6
private theorem r19181 : Mixed 19181 19182 := rect_one (certify (K:=299) (blocks:=170) (s:=181) (t:=22843) (by decide +kernel) s19181x0_2 p19181x0_6 (by decide +kernel))
private theorem g19181 : Mixed 19182 19183 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s19183x0_1 : Sum (candidate 19183) 1 192 607 := checked (by decide +kernel)
private theorem s19183x1_2 : Sum (candidate 19183) 193 107 (-432) := checked (by decide +kernel)
private theorem s19183x0_2 : Sum (candidate 19183) 1 299 175 := join (a:=1) (n:=192) (m:=107) (z:=607) (w:=(-432)) s19183x0_1 s19183x1_2
private theorem p19183x0_1 : Sum (page 19183) 0 32 48078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19183x1_2 : Sum (page 19183) 32 32 (-38772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19183x2_3 : Sum (page 19183) 64 32 (-49414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19183x1_3 : Sum (page 19183) 32 64 (-88186) := join (a:=32) (n:=32) (m:=32) (z:=(-38772)) (w:=(-49414)) p19183x1_2 p19183x2_3
private theorem p19183x0_3 : Sum (page 19183) 0 96 (-40108) := join (a:=0) (n:=32) (m:=64) (z:=48078) (w:=(-88186)) p19183x0_1 p19183x1_3
private theorem p19183x3_4 : Sum (page 19183) 96 32 35057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19183x4_5 : Sum (page 19183) 128 32 5173 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19183x5_6 : Sum (page 19183) 160 10 22727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19183x4_6 : Sum (page 19183) 128 42 27900 := join (a:=128) (n:=32) (m:=10) (z:=5173) (w:=22727) p19183x4_5 p19183x5_6
private theorem p19183x3_6 : Sum (page 19183) 96 74 62957 := join (a:=96) (n:=32) (m:=42) (z:=35057) (w:=27900) p19183x3_4 p19183x4_6
private theorem p19183x0_6 : Sum (page 19183) 0 170 22849 := join (a:=0) (n:=96) (m:=74) (z:=(-40108)) (w:=62957) p19183x0_3 p19183x3_6
private theorem r19183 : Mixed 19183 19184 := rect_one (certify (K:=299) (blocks:=170) (s:=175) (t:=22849) (by decide +kernel) s19183x0_2 p19183x0_6 (by decide +kernel))
private theorem g19183 : Mixed 19184 19207 := from_sparse (skip_interval (n:=23) (w:=0x80a04018080e4b248089e04028082208018083e04038080610) (by decide +kernel))
private theorem s19207x0_1 : Sum (candidate 19207) 1 192 578 := checked (by decide +kernel)
private theorem s19207x1_2 : Sum (candidate 19207) 193 107 (-313) := checked (by decide +kernel)
private theorem s19207x0_2 : Sum (candidate 19207) 1 299 265 := join (a:=1) (n:=192) (m:=107) (z:=578) (w:=(-313)) s19207x0_1 s19207x1_2
private theorem p19207x0_1 : Sum (page 19207) 0 32 47924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19207x1_2 : Sum (page 19207) 32 32 (-38662) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19207x2_3 : Sum (page 19207) 64 32 (-49333) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19207x1_3 : Sum (page 19207) 32 64 (-87995) := join (a:=32) (n:=32) (m:=32) (z:=(-38662)) (w:=(-49333)) p19207x1_2 p19207x2_3
private theorem p19207x0_3 : Sum (page 19207) 0 96 (-40071) := join (a:=0) (n:=32) (m:=64) (z:=47924) (w:=(-87995)) p19207x0_1 p19207x1_3
private theorem p19207x3_4 : Sum (page 19207) 96 32 34960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19207x4_5 : Sum (page 19207) 128 32 5180 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19207x5_6 : Sum (page 19207) 160 10 22690 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19207x4_6 : Sum (page 19207) 128 42 27870 := join (a:=128) (n:=32) (m:=10) (z:=5180) (w:=22690) p19207x4_5 p19207x5_6
private theorem p19207x3_6 : Sum (page 19207) 96 74 62830 := join (a:=96) (n:=32) (m:=42) (z:=34960) (w:=27870) p19207x3_4 p19207x4_6
private theorem p19207x0_6 : Sum (page 19207) 0 170 22759 := join (a:=0) (n:=96) (m:=74) (z:=(-40071)) (w:=62830) p19207x0_3 p19207x3_6
private theorem r19207 : Mixed 19207 19208 := rect_one (certify (K:=299) (blocks:=170) (s:=265) (t:=22759) (by decide +kernel) s19207x0_2 p19207x0_6 (by decide +kernel))
private theorem g19207 : Mixed 19208 19211 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s19211x0_1 : Sum (candidate 19211) 1 192 618 := checked (by decide +kernel)
private theorem s19211x1_2 : Sum (candidate 19211) 193 107 (-346) := checked (by decide +kernel)
private theorem s19211x0_2 : Sum (candidate 19211) 1 299 272 := join (a:=1) (n:=192) (m:=107) (z:=618) (w:=(-346)) s19211x0_1 s19211x1_2
private theorem p19211x0_1 : Sum (page 19211) 0 32 47963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19211x1_2 : Sum (page 19211) 32 32 (-38643) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19211x2_3 : Sum (page 19211) 64 32 (-49366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19211x1_3 : Sum (page 19211) 32 64 (-88009) := join (a:=32) (n:=32) (m:=32) (z:=(-38643)) (w:=(-49366)) p19211x1_2 p19211x2_3
private theorem p19211x0_3 : Sum (page 19211) 0 96 (-40046) := join (a:=0) (n:=32) (m:=64) (z:=47963) (w:=(-88009)) p19211x0_1 p19211x1_3
private theorem p19211x3_4 : Sum (page 19211) 96 32 34971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19211x4_5 : Sum (page 19211) 128 32 5153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19211x5_6 : Sum (page 19211) 160 10 22674 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19211x4_6 : Sum (page 19211) 128 42 27827 := join (a:=128) (n:=32) (m:=10) (z:=5153) (w:=22674) p19211x4_5 p19211x5_6
private theorem p19211x3_6 : Sum (page 19211) 96 74 62798 := join (a:=96) (n:=32) (m:=42) (z:=34971) (w:=27827) p19211x3_4 p19211x4_6
private theorem p19211x0_6 : Sum (page 19211) 0 170 22752 := join (a:=0) (n:=96) (m:=74) (z:=(-40046)) (w:=62798) p19211x0_3 p19211x3_6
private theorem r19211 : Mixed 19211 19212 := rect_one (certify (K:=299) (blocks:=170) (s:=272) (t:=22752) (by decide +kernel) s19211x0_2 p19211x0_6 (by decide +kernel))
private theorem g19211 : Mixed 19212 19213 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s19213x0_1 : Sum (candidate 19213) 1 192 674 := checked (by decide +kernel)
private theorem s19213x1_2 : Sum (candidate 19213) 193 106 (-456) := checked (by decide +kernel)
private theorem s19213x0_2 : Sum (candidate 19213) 1 298 218 := join (a:=1) (n:=192) (m:=106) (z:=674) (w:=(-456)) s19213x0_1 s19213x1_2
private theorem p19213x0_1 : Sum (page 19213) 0 32 48025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19213x1_2 : Sum (page 19213) 32 32 (-38663) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19213x2_3 : Sum (page 19213) 64 32 (-49452) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19213x1_3 : Sum (page 19213) 32 64 (-88115) := join (a:=32) (n:=32) (m:=32) (z:=(-38663)) (w:=(-49452)) p19213x1_2 p19213x2_3
private theorem p19213x0_3 : Sum (page 19213) 0 96 (-40090) := join (a:=0) (n:=32) (m:=64) (z:=48025) (w:=(-88115)) p19213x0_1 p19213x1_3
private theorem p19213x3_4 : Sum (page 19213) 96 32 34960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19213x4_5 : Sum (page 19213) 128 32 5179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19213x5_6 : Sum (page 19213) 160 10 22680 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19213x4_6 : Sum (page 19213) 128 42 27859 := join (a:=128) (n:=32) (m:=10) (z:=5179) (w:=22680) p19213x4_5 p19213x5_6
private theorem p19213x3_6 : Sum (page 19213) 96 74 62819 := join (a:=96) (n:=32) (m:=42) (z:=34960) (w:=27859) p19213x3_4 p19213x4_6
private theorem p19213x0_6 : Sum (page 19213) 0 170 22729 := join (a:=0) (n:=96) (m:=74) (z:=(-40090)) (w:=62819) p19213x0_3 p19213x3_6
private theorem r19213 : Mixed 19213 19214 := rect_one (certify (K:=298) (blocks:=170) (s:=218) (t:=22729) (by decide +kernel) s19213x0_2 p19213x0_6 (by decide +kernel))
private theorem g19213 : Mixed 19214 19219 := from_sparse (skip_interval (n:=5) (w:=0x2058401202) (by decide +kernel))
private theorem s19219x0_1 : Sum (candidate 19219) 1 192 682 := checked (by decide +kernel)
private theorem s19219x1_2 : Sum (candidate 19219) 193 106 (-429) := checked (by decide +kernel)
private theorem s19219x0_2 : Sum (candidate 19219) 1 298 253 := join (a:=1) (n:=192) (m:=106) (z:=682) (w:=(-429)) s19219x0_1 s19219x1_2
private theorem p19219x0_1 : Sum (page 19219) 0 32 47883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19219x1_2 : Sum (page 19219) 32 32 (-38629) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19219x2_3 : Sum (page 19219) 64 32 (-49354) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19219x1_3 : Sum (page 19219) 32 64 (-87983) := join (a:=32) (n:=32) (m:=32) (z:=(-38629)) (w:=(-49354)) p19219x1_2 p19219x2_3
private theorem p19219x0_3 : Sum (page 19219) 0 96 (-40100) := join (a:=0) (n:=32) (m:=64) (z:=47883) (w:=(-87983)) p19219x0_1 p19219x1_3
private theorem p19219x3_4 : Sum (page 19219) 96 32 34996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19219x4_5 : Sum (page 19219) 128 32 5132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19219x5_6 : Sum (page 19219) 160 10 22666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19219x4_6 : Sum (page 19219) 128 42 27798 := join (a:=128) (n:=32) (m:=10) (z:=5132) (w:=22666) p19219x4_5 p19219x5_6
private theorem p19219x3_6 : Sum (page 19219) 96 74 62794 := join (a:=96) (n:=32) (m:=42) (z:=34996) (w:=27798) p19219x3_4 p19219x4_6
private theorem p19219x0_6 : Sum (page 19219) 0 170 22694 := join (a:=0) (n:=96) (m:=74) (z:=(-40100)) (w:=62794) p19219x0_3 p19219x3_6
private theorem r19219 : Mixed 19219 19220 := rect_one (certify (K:=298) (blocks:=170) (s:=253) (t:=22694) (by decide +kernel) s19219x0_2 p19219x0_6 (by decide +kernel))
private theorem g19219 : Mixed 19220 19231 := from_sparse (skip_interval (n:=11) (w:=0x80e04018083208178080604) (by decide +kernel))
private theorem s19231x0_1 : Sum (candidate 19231) 1 192 510 := checked (by decide +kernel)
private theorem s19231x1_2 : Sum (candidate 19231) 193 106 (-463) := checked (by decide +kernel)
private theorem s19231x0_2 : Sum (candidate 19231) 1 298 47 := join (a:=1) (n:=192) (m:=106) (z:=510) (w:=(-463)) s19231x0_1 s19231x1_2
private theorem p19231x0_1 : Sum (page 19231) 0 32 47906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19231x1_2 : Sum (page 19231) 32 32 (-38596) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19231x2_3 : Sum (page 19231) 64 32 (-49159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19231x1_3 : Sum (page 19231) 32 64 (-87755) := join (a:=32) (n:=32) (m:=32) (z:=(-38596)) (w:=(-49159)) p19231x1_2 p19231x2_3
private theorem p19231x0_3 : Sum (page 19231) 0 96 (-39849) := join (a:=0) (n:=32) (m:=64) (z:=47906) (w:=(-87755)) p19231x0_1 p19231x1_3
private theorem p19231x3_4 : Sum (page 19231) 96 32 34937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19231x4_5 : Sum (page 19231) 128 32 5185 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19231x5_6 : Sum (page 19231) 160 10 22627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19231x4_6 : Sum (page 19231) 128 42 27812 := join (a:=128) (n:=32) (m:=10) (z:=5185) (w:=22627) p19231x4_5 p19231x5_6
private theorem p19231x3_6 : Sum (page 19231) 96 74 62749 := join (a:=96) (n:=32) (m:=42) (z:=34937) (w:=27812) p19231x3_4 p19231x4_6
private theorem p19231x0_6 : Sum (page 19231) 0 170 22900 := join (a:=0) (n:=96) (m:=74) (z:=(-39849)) (w:=62749) p19231x0_3 p19231x3_6
private theorem r19231 : Mixed 19231 19232 := rect_one (certify (K:=298) (blocks:=170) (s:=47) (t:=22900) (by decide +kernel) s19231x0_2 p19231x0_6 (by decide +kernel))
private theorem g19231 : Mixed 19232 19237 := from_sparse (skip_interval (n:=5) (w:=0x4028081220) (by decide +kernel))
private theorem s19237x0_1 : Sum (candidate 19237) 1 192 574 := checked (by decide +kernel)
private theorem s19237x1_2 : Sum (candidate 19237) 193 108 (-272) := checked (by decide +kernel)
private theorem s19237x0_2 : Sum (candidate 19237) 1 300 302 := join (a:=1) (n:=192) (m:=108) (z:=574) (w:=(-272)) s19237x0_1 s19237x1_2
private theorem p19237x0_1 : Sum (page 19237) 0 32 47897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19237x1_2 : Sum (page 19237) 32 32 (-38607) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19237x2_3 : Sum (page 19237) 64 32 (-49266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19237x1_3 : Sum (page 19237) 32 64 (-87873) := join (a:=32) (n:=32) (m:=32) (z:=(-38607)) (w:=(-49266)) p19237x1_2 p19237x2_3
private theorem p19237x0_3 : Sum (page 19237) 0 96 (-39976) := join (a:=0) (n:=32) (m:=64) (z:=47897) (w:=(-87873)) p19237x0_1 p19237x1_3
private theorem p19237x3_4 : Sum (page 19237) 96 32 34945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19237x4_5 : Sum (page 19237) 128 32 5236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19237x5_6 : Sum (page 19237) 160 9 24094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19237x4_6 : Sum (page 19237) 128 41 29330 := join (a:=128) (n:=32) (m:=9) (z:=5236) (w:=24094) p19237x4_5 p19237x5_6
private theorem p19237x3_6 : Sum (page 19237) 96 73 64275 := join (a:=96) (n:=32) (m:=41) (z:=34945) (w:=29330) p19237x3_4 p19237x4_6
private theorem p19237x0_6 : Sum (page 19237) 0 169 24299 := join (a:=0) (n:=96) (m:=73) (z:=(-39976)) (w:=64275) p19237x0_3 p19237x3_6
private theorem r19237 : Mixed 19237 19238 := rect_one (certify (K:=300) (blocks:=169) (s:=302) (t:=24299) (by decide +kernel) s19237x0_2 p19237x0_6 (by decide +kernel))
private theorem g19237 : Mixed 19238 19249 := from_sparse (skip_interval (n:=11) (w:=0x402602018100e02238200602) (by decide +kernel))
private theorem s19249x0_1 : Sum (candidate 19249) 1 192 595 := checked (by decide +kernel)
private theorem s19249x1_2 : Sum (candidate 19249) 193 108 (-308) := checked (by decide +kernel)
private theorem s19249x0_2 : Sum (candidate 19249) 1 300 287 := join (a:=1) (n:=192) (m:=108) (z:=595) (w:=(-308)) s19249x0_1 s19249x1_2
private theorem p19249x0_1 : Sum (page 19249) 0 32 47875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19249x1_2 : Sum (page 19249) 32 32 (-38588) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19249x2_3 : Sum (page 19249) 64 32 (-49316) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19249x1_3 : Sum (page 19249) 32 64 (-87904) := join (a:=32) (n:=32) (m:=32) (z:=(-38588)) (w:=(-49316)) p19249x1_2 p19249x2_3
private theorem p19249x0_3 : Sum (page 19249) 0 96 (-40029) := join (a:=0) (n:=32) (m:=64) (z:=47875) (w:=(-87904)) p19249x0_1 p19249x1_3
private theorem p19249x3_4 : Sum (page 19249) 96 32 34962 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19249x4_5 : Sum (page 19249) 128 32 5248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19249x5_6 : Sum (page 19249) 160 9 24133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19249x4_6 : Sum (page 19249) 128 41 29381 := join (a:=128) (n:=32) (m:=9) (z:=5248) (w:=24133) p19249x4_5 p19249x5_6
private theorem p19249x3_6 : Sum (page 19249) 96 73 64343 := join (a:=96) (n:=32) (m:=41) (z:=34962) (w:=29381) p19249x3_4 p19249x4_6
private theorem p19249x0_6 : Sum (page 19249) 0 169 24314 := join (a:=0) (n:=96) (m:=73) (z:=(-40029)) (w:=64343) p19249x0_3 p19249x3_6
private theorem r19249 : Mixed 19249 19250 := rect_one (certify (K:=300) (blocks:=169) (s:=287) (t:=24314) (by decide +kernel) s19249x0_2 p19249x0_6 (by decide +kernel))
private theorem g19249 : Mixed 19250 19259 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02068103602) (by decide +kernel))
private theorem s19259x0_1 : Sum (candidate 19259) 1 192 576 := checked (by decide +kernel)
private theorem s19259x1_2 : Sum (candidate 19259) 193 108 (-213) := checked (by decide +kernel)
private theorem s19259x0_2 : Sum (candidate 19259) 1 300 363 := join (a:=1) (n:=192) (m:=108) (z:=576) (w:=(-213)) s19259x0_1 s19259x1_2
private theorem p19259x0_1 : Sum (page 19259) 0 32 47835 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19259x1_2 : Sum (page 19259) 32 32 (-38536) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19259x2_3 : Sum (page 19259) 64 32 (-49183) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19259x1_3 : Sum (page 19259) 32 64 (-87719) := join (a:=32) (n:=32) (m:=32) (z:=(-38536)) (w:=(-49183)) p19259x1_2 p19259x2_3
private theorem p19259x0_3 : Sum (page 19259) 0 96 (-39884) := join (a:=0) (n:=32) (m:=64) (z:=47835) (w:=(-87719)) p19259x0_1 p19259x1_3
private theorem p19259x3_4 : Sum (page 19259) 96 32 34859 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19259x4_5 : Sum (page 19259) 128 32 5157 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19259x5_6 : Sum (page 19259) 160 9 24106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19259x4_6 : Sum (page 19259) 128 41 29263 := join (a:=128) (n:=32) (m:=9) (z:=5157) (w:=24106) p19259x4_5 p19259x5_6
private theorem p19259x3_6 : Sum (page 19259) 96 73 64122 := join (a:=96) (n:=32) (m:=41) (z:=34859) (w:=29263) p19259x3_4 p19259x4_6
private theorem p19259x0_6 : Sum (page 19259) 0 169 24238 := join (a:=0) (n:=96) (m:=73) (z:=(-39884)) (w:=64122) p19259x0_3 p19259x3_6
private theorem r19259 : Mixed 19259 19260 := rect_one (certify (K:=300) (blocks:=169) (s:=363) (t:=24238) (by decide +kernel) s19259x0_2 p19259x0_6 (by decide +kernel))
private theorem g19259 : Mixed 19260 19267 := from_sparse (skip_interval (n:=7) (w:=0x80a40018081604) (by decide +kernel))
private theorem s19267x0_1 : Sum (candidate 19267) 1 192 653 := checked (by decide +kernel)
private theorem s19267x1_2 : Sum (candidate 19267) 193 107 (-317) := checked (by decide +kernel)
private theorem s19267x0_2 : Sum (candidate 19267) 1 299 336 := join (a:=1) (n:=192) (m:=107) (z:=653) (w:=(-317)) s19267x0_1 s19267x1_2
private theorem p19267x0_1 : Sum (page 19267) 0 32 47822 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19267x1_2 : Sum (page 19267) 32 32 (-38589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19267x2_3 : Sum (page 19267) 64 32 (-49127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19267x1_3 : Sum (page 19267) 32 64 (-87716) := join (a:=32) (n:=32) (m:=32) (z:=(-38589)) (w:=(-49127)) p19267x1_2 p19267x2_3
private theorem p19267x0_3 : Sum (page 19267) 0 96 (-39894) := join (a:=0) (n:=32) (m:=64) (z:=47822) (w:=(-87716)) p19267x0_1 p19267x1_3
private theorem p19267x3_4 : Sum (page 19267) 96 32 34890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19267x4_5 : Sum (page 19267) 128 32 5081 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19267x5_6 : Sum (page 19267) 160 9 24106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19267x4_6 : Sum (page 19267) 128 41 29187 := join (a:=128) (n:=32) (m:=9) (z:=5081) (w:=24106) p19267x4_5 p19267x5_6
private theorem p19267x3_6 : Sum (page 19267) 96 73 64077 := join (a:=96) (n:=32) (m:=41) (z:=34890) (w:=29187) p19267x3_4 p19267x4_6
private theorem p19267x0_6 : Sum (page 19267) 0 169 24183 := join (a:=0) (n:=96) (m:=73) (z:=(-39894)) (w:=64077) p19267x0_3 p19267x3_6
private theorem r19267 : Mixed 19267 19268 := rect_one (certify (K:=299) (blocks:=169) (s:=336) (t:=24183) (by decide +kernel) s19267x0_2 p19267x0_6 (by decide +kernel))
private theorem g19267 : Mixed 19268 19273 := from_sparse (skip_interval (n:=5) (w:=0x8038081204) (by decide +kernel))
private theorem s19273x0_1 : Sum (candidate 19273) 1 192 500 := checked (by decide +kernel)
private theorem s19273x1_2 : Sum (candidate 19273) 193 107 (-141) := checked (by decide +kernel)
private theorem s19273x0_2 : Sum (candidate 19273) 1 299 359 := join (a:=1) (n:=192) (m:=107) (z:=500) (w:=(-141)) s19273x0_1 s19273x1_2
private theorem p19273x0_1 : Sum (page 19273) 0 32 47781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19273x1_2 : Sum (page 19273) 32 32 (-38474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19273x2_3 : Sum (page 19273) 64 32 (-49179) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19273x1_3 : Sum (page 19273) 32 64 (-87653) := join (a:=32) (n:=32) (m:=32) (z:=(-38474)) (w:=(-49179)) p19273x1_2 p19273x2_3
private theorem p19273x0_3 : Sum (page 19273) 0 96 (-39872) := join (a:=0) (n:=32) (m:=64) (z:=47781) (w:=(-87653)) p19273x0_1 p19273x1_3
private theorem p19273x3_4 : Sum (page 19273) 96 32 34829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19273x4_5 : Sum (page 19273) 128 32 5116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19273x5_6 : Sum (page 19273) 160 9 24087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19273x4_6 : Sum (page 19273) 128 41 29203 := join (a:=128) (n:=32) (m:=9) (z:=5116) (w:=24087) p19273x4_5 p19273x5_6
private theorem p19273x3_6 : Sum (page 19273) 96 73 64032 := join (a:=96) (n:=32) (m:=41) (z:=34829) (w:=29203) p19273x3_4 p19273x4_6
private theorem p19273x0_6 : Sum (page 19273) 0 169 24160 := join (a:=0) (n:=96) (m:=73) (z:=(-39872)) (w:=64032) p19273x0_3 p19273x3_6
private theorem r19273 : Mixed 19273 19274 := rect_one (certify (K:=299) (blocks:=169) (s:=359) (t:=24160) (by decide +kernel) s19273x0_2 p19273x0_6 (by decide +kernel))
private theorem g19273 : Mixed 19274 19289 := from_sparse (skip_interval (n:=15) (w:=0x201202028101602018401a02128100602) (by decide +kernel))
private theorem s19289x0_1 : Sum (candidate 19289) 1 192 432 := checked (by decide +kernel)
private theorem s19289x1_2 : Sum (candidate 19289) 193 107 (-209) := checked (by decide +kernel)
private theorem s19289x0_2 : Sum (candidate 19289) 1 299 223 := join (a:=1) (n:=192) (m:=107) (z:=432) (w:=(-209)) s19289x0_1 s19289x1_2
private theorem p19289x0_1 : Sum (page 19289) 0 32 47745 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19289x1_2 : Sum (page 19289) 32 32 (-38511) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19289x2_3 : Sum (page 19289) 64 32 (-49180) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19289x1_3 : Sum (page 19289) 32 64 (-87691) := join (a:=32) (n:=32) (m:=32) (z:=(-38511)) (w:=(-49180)) p19289x1_2 p19289x2_3
private theorem p19289x0_3 : Sum (page 19289) 0 96 (-39946) := join (a:=0) (n:=32) (m:=64) (z:=47745) (w:=(-87691)) p19289x0_1 p19289x1_3
private theorem p19289x3_4 : Sum (page 19289) 96 32 34942 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19289x4_5 : Sum (page 19289) 128 32 5242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19289x5_6 : Sum (page 19289) 160 9 24058 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19289x4_6 : Sum (page 19289) 128 41 29300 := join (a:=128) (n:=32) (m:=9) (z:=5242) (w:=24058) p19289x4_5 p19289x5_6
private theorem p19289x3_6 : Sum (page 19289) 96 73 64242 := join (a:=96) (n:=32) (m:=41) (z:=34942) (w:=29300) p19289x3_4 p19289x4_6
private theorem p19289x0_6 : Sum (page 19289) 0 169 24296 := join (a:=0) (n:=96) (m:=73) (z:=(-39946)) (w:=64242) p19289x0_3 p19289x3_6
private theorem r19289 : Mixed 19289 19290 := rect_one (certify (K:=299) (blocks:=169) (s:=223) (t:=24296) (by decide +kernel) s19289x0_2 p19289x0_6 (by decide +kernel))
private theorem g19289 : Mixed 19290 19301 := from_sparse (skip_interval (n:=11) (w:=0x1006020b8800a0201810ca02) (by decide +kernel))
private theorem s19301x0_1 : Sum (candidate 19301) 1 192 418 := checked (by decide +kernel)
private theorem s19301x1_2 : Sum (candidate 19301) 193 107 (-157) := checked (by decide +kernel)
private theorem s19301x0_2 : Sum (candidate 19301) 1 299 261 := join (a:=1) (n:=192) (m:=107) (z:=418) (w:=(-157)) s19301x0_1 s19301x1_2
private theorem p19301x0_1 : Sum (page 19301) 0 32 47718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19301x1_2 : Sum (page 19301) 32 32 (-38417) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19301x2_3 : Sum (page 19301) 64 32 (-49055) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19301x1_3 : Sum (page 19301) 32 64 (-87472) := join (a:=32) (n:=32) (m:=32) (z:=(-38417)) (w:=(-49055)) p19301x1_2 p19301x2_3
private theorem p19301x0_3 : Sum (page 19301) 0 96 (-39754) := join (a:=0) (n:=32) (m:=64) (z:=47718) (w:=(-87472)) p19301x0_1 p19301x1_3
private theorem p19301x3_4 : Sum (page 19301) 96 32 34759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19301x4_5 : Sum (page 19301) 128 32 5233 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19301x5_6 : Sum (page 19301) 160 9 24020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19301x4_6 : Sum (page 19301) 128 41 29253 := join (a:=128) (n:=32) (m:=9) (z:=5233) (w:=24020) p19301x4_5 p19301x5_6
private theorem p19301x3_6 : Sum (page 19301) 96 73 64012 := join (a:=96) (n:=32) (m:=41) (z:=34759) (w:=29253) p19301x3_4 p19301x4_6
private theorem p19301x0_6 : Sum (page 19301) 0 169 24258 := join (a:=0) (n:=96) (m:=73) (z:=(-39754)) (w:=64012) p19301x0_3 p19301x3_6
private theorem r19301 : Mixed 19301 19302 := rect_one (certify (K:=299) (blocks:=169) (s:=261) (t:=24258) (by decide +kernel) s19301x0_2 p19301x0_6 (by decide +kernel))
private theorem g19301 : Mixed 19302 19309 := from_sparse (skip_interval (n:=7) (w:=0x1056020d820c202) (by decide +kernel))
private theorem s19309x0_1 : Sum (candidate 19309) 1 192 644 := checked (by decide +kernel)
private theorem s19309x1_2 : Sum (candidate 19309) 193 107 (-265) := checked (by decide +kernel)
private theorem s19309x0_2 : Sum (candidate 19309) 1 299 379 := join (a:=1) (n:=192) (m:=107) (z:=644) (w:=(-265)) s19309x0_1 s19309x1_2
private theorem p19309x0_1 : Sum (page 19309) 0 32 47699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19309x1_2 : Sum (page 19309) 32 32 (-38464) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19309x2_3 : Sum (page 19309) 64 32 (-49109) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19309x1_3 : Sum (page 19309) 32 64 (-87573) := join (a:=32) (n:=32) (m:=32) (z:=(-38464)) (w:=(-49109)) p19309x1_2 p19309x2_3
private theorem p19309x0_3 : Sum (page 19309) 0 96 (-39874) := join (a:=0) (n:=32) (m:=64) (z:=47699) (w:=(-87573)) p19309x0_1 p19309x1_3
private theorem p19309x3_4 : Sum (page 19309) 96 32 34781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19309x4_5 : Sum (page 19309) 128 32 5198 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19309x5_6 : Sum (page 19309) 160 9 24035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19309x4_6 : Sum (page 19309) 128 41 29233 := join (a:=128) (n:=32) (m:=9) (z:=5198) (w:=24035) p19309x4_5 p19309x5_6
private theorem p19309x3_6 : Sum (page 19309) 96 73 64014 := join (a:=96) (n:=32) (m:=41) (z:=34781) (w:=29233) p19309x3_4 p19309x4_6
private theorem p19309x0_6 : Sum (page 19309) 0 169 24140 := join (a:=0) (n:=96) (m:=73) (z:=(-39874)) (w:=64014) p19309x0_3 p19309x3_6
private theorem r19309 : Mixed 19309 19310 := rect_one (certify (K:=299) (blocks:=169) (s:=379) (t:=24140) (by decide +kernel) s19309x0_2 p19309x0_6 (by decide +kernel))
private theorem g19309 : Mixed 19310 19319 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02038400602) (by decide +kernel))
private theorem s19319x0_1 : Sum (candidate 19319) 1 192 664 := checked (by decide +kernel)
private theorem s19319x1_2 : Sum (candidate 19319) 193 107 (-270) := checked (by decide +kernel)
private theorem s19319x0_2 : Sum (candidate 19319) 1 299 394 := join (a:=1) (n:=192) (m:=107) (z:=664) (w:=(-270)) s19319x0_1 s19319x1_2
private theorem p19319x0_1 : Sum (page 19319) 0 32 47695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19319x1_2 : Sum (page 19319) 32 32 (-38397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19319x2_3 : Sum (page 19319) 64 32 (-49075) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19319x1_3 : Sum (page 19319) 32 64 (-87472) := join (a:=32) (n:=32) (m:=32) (z:=(-38397)) (w:=(-49075)) p19319x1_2 p19319x2_3
private theorem p19319x0_3 : Sum (page 19319) 0 96 (-39777) := join (a:=0) (n:=32) (m:=64) (z:=47695) (w:=(-87472)) p19319x0_1 p19319x1_3
private theorem p19319x3_4 : Sum (page 19319) 96 32 34793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19319x4_5 : Sum (page 19319) 128 32 5080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19319x5_6 : Sum (page 19319) 160 9 24029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19319x4_6 : Sum (page 19319) 128 41 29109 := join (a:=128) (n:=32) (m:=9) (z:=5080) (w:=24029) p19319x4_5 p19319x5_6
private theorem p19319x3_6 : Sum (page 19319) 96 73 63902 := join (a:=96) (n:=32) (m:=41) (z:=34793) (w:=29109) p19319x3_4 p19319x4_6
private theorem p19319x0_6 : Sum (page 19319) 0 169 24125 := join (a:=0) (n:=96) (m:=73) (z:=(-39777)) (w:=63902) p19319x0_3 p19319x3_6
private theorem r19319 : Mixed 19319 19320 := rect_one (certify (K:=299) (blocks:=169) (s:=394) (t:=24125) (by decide +kernel) s19319x0_2 p19319x0_6 (by decide +kernel))
private theorem g19319 : Mixed 19320 19321 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s19321x0_1 : Sum (candidate 19321) 1 192 645 := checked (by decide +kernel)
private theorem s19321x1_2 : Sum (candidate 19321) 193 107 (-266) := checked (by decide +kernel)
private theorem s19321x0_2 : Sum (candidate 19321) 1 299 379 := join (a:=1) (n:=192) (m:=107) (z:=645) (w:=(-266)) s19321x0_1 s19321x1_2
private theorem p19321x0_1 : Sum (page 19321) 0 32 47677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19321x1_2 : Sum (page 19321) 32 32 (-38380) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19321x2_3 : Sum (page 19321) 64 32 (-49076) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19321x1_3 : Sum (page 19321) 32 64 (-87456) := join (a:=32) (n:=32) (m:=32) (z:=(-38380)) (w:=(-49076)) p19321x1_2 p19321x2_3
private theorem p19321x0_3 : Sum (page 19321) 0 96 (-39779) := join (a:=0) (n:=32) (m:=64) (z:=47677) (w:=(-87456)) p19321x0_1 p19321x1_3
private theorem p19321x3_4 : Sum (page 19321) 96 32 34815 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19321x4_5 : Sum (page 19321) 128 32 5082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19321x5_6 : Sum (page 19321) 160 9 24022 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19321x4_6 : Sum (page 19321) 128 41 29104 := join (a:=128) (n:=32) (m:=9) (z:=5082) (w:=24022) p19321x4_5 p19321x5_6
private theorem p19321x3_6 : Sum (page 19321) 96 73 63919 := join (a:=96) (n:=32) (m:=41) (z:=34815) (w:=29104) p19321x3_4 p19321x4_6
private theorem p19321x0_6 : Sum (page 19321) 0 169 24140 := join (a:=0) (n:=96) (m:=73) (z:=(-39779)) (w:=63919) p19321x0_3 p19321x3_6
private theorem r19321 : Mixed 19321 19322 := rect_one (certify (K:=299) (blocks:=169) (s:=379) (t:=24140) (by decide +kernel) s19321x0_2 p19321x0_6 (by decide +kernel))
private theorem g19321 : Mixed 19322 19333 := from_sparse (skip_interval (n:=11) (w:=0x101a0201a000e020c8101202) (by decide +kernel))
private theorem s19333x0_1 : Sum (candidate 19333) 1 192 609 := checked (by decide +kernel)
private theorem s19333x1_2 : Sum (candidate 19333) 193 106 (-338) := checked (by decide +kernel)
private theorem s19333x0_2 : Sum (candidate 19333) 1 298 271 := join (a:=1) (n:=192) (m:=106) (z:=609) (w:=(-338)) s19333x0_1 s19333x1_2
private theorem p19333x0_1 : Sum (page 19333) 0 32 47665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19333x1_2 : Sum (page 19333) 32 32 (-38423) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19333x2_3 : Sum (page 19333) 64 32 (-49007) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19333x1_3 : Sum (page 19333) 32 64 (-87430) := join (a:=32) (n:=32) (m:=32) (z:=(-38423)) (w:=(-49007)) p19333x1_2 p19333x2_3
private theorem p19333x0_3 : Sum (page 19333) 0 96 (-39765) := join (a:=0) (n:=32) (m:=64) (z:=47665) (w:=(-87430)) p19333x0_1 p19333x1_3
private theorem p19333x3_4 : Sum (page 19333) 96 32 34828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19333x4_5 : Sum (page 19333) 128 32 5091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19333x5_6 : Sum (page 19333) 160 9 24012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p19333x4_6 : Sum (page 19333) 128 41 29103 := join (a:=128) (n:=32) (m:=9) (z:=5091) (w:=24012) p19333x4_5 p19333x5_6
private theorem p19333x3_6 : Sum (page 19333) 96 73 63931 := join (a:=96) (n:=32) (m:=41) (z:=34828) (w:=29103) p19333x3_4 p19333x4_6
private theorem p19333x0_6 : Sum (page 19333) 0 169 24166 := join (a:=0) (n:=96) (m:=73) (z:=(-39765)) (w:=63931) p19333x0_3 p19333x3_6
private theorem r19333 : Mixed 19333 19334 := rect_one (certify (K:=298) (blocks:=169) (s:=271) (t:=24166) (by decide +kernel) s19333x0_2 p19333x0_6 (by decide +kernel))
private theorem g19333 : Mixed 19334 19373 := from_sparse (skip_interval (n:=39) (w:=0x10060203820d60201810860209880a202068100a02018204a02058100602028402e0204810a6021e8200602) (by decide +kernel))
private theorem h0_1 : Mixed 18797 18798 := r18797
private theorem h1_2 : Mixed 18798 18803 := g18797
private theorem h2_3 : Mixed 18803 18804 := r18803
private theorem h1_3 : Mixed 18798 18804 := mixed_join (b:=18803) h1_2 h2_3
private theorem h0_3 : Mixed 18797 18804 := mixed_join (b:=18798) h0_1 h1_3
private theorem h3_4 : Mixed 18804 18839 := g18803
private theorem h4_5 : Mixed 18839 18840 := r18839
private theorem h5_6 : Mixed 18840 18859 := g18839
private theorem h4_6 : Mixed 18839 18859 := mixed_join (b:=18840) h4_5 h5_6
private theorem h3_6 : Mixed 18804 18859 := mixed_join (b:=18839) h3_4 h4_6
private theorem h0_6 : Mixed 18797 18859 := mixed_join (b:=18804) h0_3 h3_6
private theorem h6_7 : Mixed 18859 18860 := r18859
private theorem h7_8 : Mixed 18860 18869 := g18859
private theorem h8_9 : Mixed 18869 18870 := r18869
private theorem h7_9 : Mixed 18860 18870 := mixed_join (b:=18869) h7_8 h8_9
private theorem h6_9 : Mixed 18859 18870 := mixed_join (b:=18860) h6_7 h7_9
private theorem h9_10 : Mixed 18870 18899 := g18869
private theorem h10_11 : Mixed 18899 18900 := r18899
private theorem h11_12 : Mixed 18900 18911 := g18899
private theorem h10_12 : Mixed 18899 18911 := mixed_join (b:=18900) h10_11 h11_12
private theorem h9_12 : Mixed 18870 18911 := mixed_join (b:=18899) h9_10 h10_12
private theorem h6_12 : Mixed 18859 18911 := mixed_join (b:=18870) h6_9 h9_12
private theorem h0_12 : Mixed 18797 18911 := mixed_join (b:=18859) h0_6 h6_12
private theorem h12_13 : Mixed 18911 18912 := r18911
private theorem h13_14 : Mixed 18912 18913 := g18911
private theorem h14_15 : Mixed 18913 18914 := r18913
private theorem h13_15 : Mixed 18912 18914 := mixed_join (b:=18913) h13_14 h14_15
private theorem h12_15 : Mixed 18911 18914 := mixed_join (b:=18912) h12_13 h13_15
private theorem h15_16 : Mixed 18914 18917 := g18913
private theorem h16_17 : Mixed 18917 18918 := r18917
private theorem h17_18 : Mixed 18918 18919 := g18917
private theorem h16_18 : Mixed 18917 18919 := mixed_join (b:=18918) h16_17 h17_18
private theorem h15_18 : Mixed 18914 18919 := mixed_join (b:=18917) h15_16 h16_18
private theorem h12_18 : Mixed 18911 18919 := mixed_join (b:=18914) h12_15 h15_18
private theorem h18_19 : Mixed 18919 18920 := r18919
private theorem h19_20 : Mixed 18920 18947 := g18919
private theorem h20_21 : Mixed 18947 18948 := r18947
private theorem h19_21 : Mixed 18920 18948 := mixed_join (b:=18947) h19_20 h20_21
private theorem h18_21 : Mixed 18919 18948 := mixed_join (b:=18920) h18_19 h19_21
private theorem h21_22 : Mixed 18948 18959 := g18947
private theorem h22_23 : Mixed 18959 18960 := r18959
private theorem h23_24 : Mixed 18960 18973 := g18959
private theorem h22_24 : Mixed 18959 18973 := mixed_join (b:=18960) h22_23 h23_24
private theorem h21_24 : Mixed 18948 18973 := mixed_join (b:=18959) h21_22 h22_24
private theorem h18_24 : Mixed 18919 18973 := mixed_join (b:=18948) h18_21 h21_24
private theorem h12_24 : Mixed 18911 18973 := mixed_join (b:=18919) h12_18 h18_24
private theorem h0_24 : Mixed 18797 18973 := mixed_join (b:=18911) h0_12 h12_24
private theorem h24_25 : Mixed 18973 18974 := r18973
private theorem h25_26 : Mixed 18974 18979 := g18973
private theorem h26_27 : Mixed 18979 18980 := r18979
private theorem h25_27 : Mixed 18974 18980 := mixed_join (b:=18979) h25_26 h26_27
private theorem h24_27 : Mixed 18973 18980 := mixed_join (b:=18974) h24_25 h25_27
private theorem h27_28 : Mixed 18980 19001 := g18979
private theorem h28_29 : Mixed 19001 19002 := r19001
private theorem h29_30 : Mixed 19002 19009 := g19001
private theorem h28_30 : Mixed 19001 19009 := mixed_join (b:=19002) h28_29 h29_30
private theorem h27_30 : Mixed 18980 19009 := mixed_join (b:=19001) h27_28 h28_30
private theorem h24_30 : Mixed 18973 19009 := mixed_join (b:=18980) h24_27 h27_30
private theorem h30_31 : Mixed 19009 19010 := r19009
private theorem h31_32 : Mixed 19010 19013 := g19009
private theorem h32_33 : Mixed 19013 19014 := r19013
private theorem h31_33 : Mixed 19010 19014 := mixed_join (b:=19013) h31_32 h32_33
private theorem h30_33 : Mixed 19009 19014 := mixed_join (b:=19010) h30_31 h31_33
private theorem h33_34 : Mixed 19014 19031 := g19013
private theorem h34_35 : Mixed 19031 19032 := r19031
private theorem h35_36 : Mixed 19032 19037 := g19031
private theorem h34_36 : Mixed 19031 19037 := mixed_join (b:=19032) h34_35 h35_36
private theorem h33_36 : Mixed 19014 19037 := mixed_join (b:=19031) h33_34 h34_36
private theorem h30_36 : Mixed 19009 19037 := mixed_join (b:=19014) h30_33 h33_36
private theorem h24_36 : Mixed 18973 19037 := mixed_join (b:=19009) h24_30 h30_36
private theorem h36_37 : Mixed 19037 19038 := r19037
private theorem h37_38 : Mixed 19038 19051 := g19037
private theorem h38_39 : Mixed 19051 19052 := r19051
private theorem h37_39 : Mixed 19038 19052 := mixed_join (b:=19051) h37_38 h38_39
private theorem h36_39 : Mixed 19037 19052 := mixed_join (b:=19038) h36_37 h37_39
private theorem h39_40 : Mixed 19052 19069 := g19051
private theorem h40_41 : Mixed 19069 19070 := r19069
private theorem h41_42 : Mixed 19070 19073 := g19069
private theorem h40_42 : Mixed 19069 19073 := mixed_join (b:=19070) h40_41 h41_42
private theorem h39_42 : Mixed 19052 19073 := mixed_join (b:=19069) h39_40 h40_42
private theorem h36_42 : Mixed 19037 19073 := mixed_join (b:=19052) h36_39 h39_42
private theorem h42_43 : Mixed 19073 19074 := r19073
private theorem h43_44 : Mixed 19074 19079 := g19073
private theorem h44_45 : Mixed 19079 19080 := r19079
private theorem h43_45 : Mixed 19074 19080 := mixed_join (b:=19079) h43_44 h44_45
private theorem h42_45 : Mixed 19073 19080 := mixed_join (b:=19074) h42_43 h43_45
private theorem h45_46 : Mixed 19080 19081 := g19079
private theorem h46_47 : Mixed 19081 19082 := r19081
private theorem h47_48 : Mixed 19082 19087 := g19081
private theorem h46_48 : Mixed 19081 19087 := mixed_join (b:=19082) h46_47 h47_48
private theorem h45_48 : Mixed 19080 19087 := mixed_join (b:=19081) h45_46 h46_48
private theorem h42_48 : Mixed 19073 19087 := mixed_join (b:=19080) h42_45 h45_48
private theorem h36_48 : Mixed 19037 19087 := mixed_join (b:=19073) h36_42 h42_48
private theorem h24_48 : Mixed 18973 19087 := mixed_join (b:=19037) h24_36 h36_48
private theorem h0_48 : Mixed 18797 19087 := mixed_join (b:=18973) h0_24 h24_48
private theorem h48_49 : Mixed 19087 19088 := r19087
private theorem h49_50 : Mixed 19088 19121 := g19087
private theorem h50_51 : Mixed 19121 19122 := r19121
private theorem h49_51 : Mixed 19088 19122 := mixed_join (b:=19121) h49_50 h50_51
private theorem h48_51 : Mixed 19087 19122 := mixed_join (b:=19088) h48_49 h49_51
private theorem h51_52 : Mixed 19122 19139 := g19121
private theorem h52_53 : Mixed 19139 19140 := r19139
private theorem h53_54 : Mixed 19140 19141 := g19139
private theorem h52_54 : Mixed 19139 19141 := mixed_join (b:=19140) h52_53 h53_54
private theorem h51_54 : Mixed 19122 19141 := mixed_join (b:=19139) h51_52 h52_54
private theorem h48_54 : Mixed 19087 19141 := mixed_join (b:=19122) h48_51 h51_54
private theorem h54_55 : Mixed 19141 19142 := r19141
private theorem h55_56 : Mixed 19142 19157 := g19141
private theorem h56_57 : Mixed 19157 19158 := r19157
private theorem h55_57 : Mixed 19142 19158 := mixed_join (b:=19157) h55_56 h56_57
private theorem h54_57 : Mixed 19141 19158 := mixed_join (b:=19142) h54_55 h55_57
private theorem h57_58 : Mixed 19158 19163 := g19157
private theorem h58_59 : Mixed 19163 19164 := r19163
private theorem h59_60 : Mixed 19164 19181 := g19163
private theorem h58_60 : Mixed 19163 19181 := mixed_join (b:=19164) h58_59 h59_60
private theorem h57_60 : Mixed 19158 19181 := mixed_join (b:=19163) h57_58 h58_60
private theorem h54_60 : Mixed 19141 19181 := mixed_join (b:=19158) h54_57 h57_60
private theorem h48_60 : Mixed 19087 19181 := mixed_join (b:=19141) h48_54 h54_60
private theorem h60_61 : Mixed 19181 19182 := r19181
private theorem h61_62 : Mixed 19182 19183 := g19181
private theorem h62_63 : Mixed 19183 19184 := r19183
private theorem h61_63 : Mixed 19182 19184 := mixed_join (b:=19183) h61_62 h62_63
private theorem h60_63 : Mixed 19181 19184 := mixed_join (b:=19182) h60_61 h61_63
private theorem h63_64 : Mixed 19184 19207 := g19183
private theorem h64_65 : Mixed 19207 19208 := r19207
private theorem h65_66 : Mixed 19208 19211 := g19207
private theorem h64_66 : Mixed 19207 19211 := mixed_join (b:=19208) h64_65 h65_66
private theorem h63_66 : Mixed 19184 19211 := mixed_join (b:=19207) h63_64 h64_66
private theorem h60_66 : Mixed 19181 19211 := mixed_join (b:=19184) h60_63 h63_66
private theorem h66_67 : Mixed 19211 19212 := r19211
private theorem h67_68 : Mixed 19212 19213 := g19211
private theorem h68_69 : Mixed 19213 19214 := r19213
private theorem h67_69 : Mixed 19212 19214 := mixed_join (b:=19213) h67_68 h68_69
private theorem h66_69 : Mixed 19211 19214 := mixed_join (b:=19212) h66_67 h67_69
private theorem h69_70 : Mixed 19214 19219 := g19213
private theorem h70_71 : Mixed 19219 19220 := r19219
private theorem h71_72 : Mixed 19220 19231 := g19219
private theorem h70_72 : Mixed 19219 19231 := mixed_join (b:=19220) h70_71 h71_72
private theorem h69_72 : Mixed 19214 19231 := mixed_join (b:=19219) h69_70 h70_72
private theorem h66_72 : Mixed 19211 19231 := mixed_join (b:=19214) h66_69 h69_72
private theorem h60_72 : Mixed 19181 19231 := mixed_join (b:=19211) h60_66 h66_72
private theorem h48_72 : Mixed 19087 19231 := mixed_join (b:=19181) h48_60 h60_72
private theorem h72_73 : Mixed 19231 19232 := r19231
private theorem h73_74 : Mixed 19232 19237 := g19231
private theorem h74_75 : Mixed 19237 19238 := r19237
private theorem h73_75 : Mixed 19232 19238 := mixed_join (b:=19237) h73_74 h74_75
private theorem h72_75 : Mixed 19231 19238 := mixed_join (b:=19232) h72_73 h73_75
private theorem h75_76 : Mixed 19238 19249 := g19237
private theorem h76_77 : Mixed 19249 19250 := r19249
private theorem h77_78 : Mixed 19250 19259 := g19249
private theorem h76_78 : Mixed 19249 19259 := mixed_join (b:=19250) h76_77 h77_78
private theorem h75_78 : Mixed 19238 19259 := mixed_join (b:=19249) h75_76 h76_78
private theorem h72_78 : Mixed 19231 19259 := mixed_join (b:=19238) h72_75 h75_78
private theorem h78_79 : Mixed 19259 19260 := r19259
private theorem h79_80 : Mixed 19260 19267 := g19259
private theorem h80_81 : Mixed 19267 19268 := r19267
private theorem h79_81 : Mixed 19260 19268 := mixed_join (b:=19267) h79_80 h80_81
private theorem h78_81 : Mixed 19259 19268 := mixed_join (b:=19260) h78_79 h79_81
private theorem h81_82 : Mixed 19268 19273 := g19267
private theorem h82_83 : Mixed 19273 19274 := r19273
private theorem h83_84 : Mixed 19274 19289 := g19273
private theorem h82_84 : Mixed 19273 19289 := mixed_join (b:=19274) h82_83 h83_84
private theorem h81_84 : Mixed 19268 19289 := mixed_join (b:=19273) h81_82 h82_84
private theorem h78_84 : Mixed 19259 19289 := mixed_join (b:=19268) h78_81 h81_84
private theorem h72_84 : Mixed 19231 19289 := mixed_join (b:=19259) h72_78 h78_84
private theorem h84_85 : Mixed 19289 19290 := r19289
private theorem h85_86 : Mixed 19290 19301 := g19289
private theorem h86_87 : Mixed 19301 19302 := r19301
private theorem h85_87 : Mixed 19290 19302 := mixed_join (b:=19301) h85_86 h86_87
private theorem h84_87 : Mixed 19289 19302 := mixed_join (b:=19290) h84_85 h85_87
private theorem h87_88 : Mixed 19302 19309 := g19301
private theorem h88_89 : Mixed 19309 19310 := r19309
private theorem h89_90 : Mixed 19310 19319 := g19309
private theorem h88_90 : Mixed 19309 19319 := mixed_join (b:=19310) h88_89 h89_90
private theorem h87_90 : Mixed 19302 19319 := mixed_join (b:=19309) h87_88 h88_90
private theorem h84_90 : Mixed 19289 19319 := mixed_join (b:=19302) h84_87 h87_90
private theorem h90_91 : Mixed 19319 19320 := r19319
private theorem h91_92 : Mixed 19320 19321 := g19319
private theorem h92_93 : Mixed 19321 19322 := r19321
private theorem h91_93 : Mixed 19320 19322 := mixed_join (b:=19321) h91_92 h92_93
private theorem h90_93 : Mixed 19319 19322 := mixed_join (b:=19320) h90_91 h91_93
private theorem h93_94 : Mixed 19322 19333 := g19321
private theorem h94_95 : Mixed 19333 19334 := r19333
private theorem h95_96 : Mixed 19334 19373 := g19333
private theorem h94_96 : Mixed 19333 19373 := mixed_join (b:=19334) h94_95 h95_96
private theorem h93_96 : Mixed 19322 19373 := mixed_join (b:=19333) h93_94 h94_96
private theorem h90_96 : Mixed 19319 19373 := mixed_join (b:=19322) h90_93 h93_96
private theorem h84_96 : Mixed 19289 19373 := mixed_join (b:=19319) h84_90 h90_96
private theorem h72_96 : Mixed 19231 19373 := mixed_join (b:=19289) h72_84 h84_96
private theorem h48_96 : Mixed 19087 19373 := mixed_join (b:=19231) h48_72 h72_96
private theorem h0_96 : Mixed 18797 19373 := mixed_join (b:=19087) h0_48 h48_96
public theorem rows : Mixed 18797 19373 := h0_96
end ButheNumeric.Rect.RectGroup046
