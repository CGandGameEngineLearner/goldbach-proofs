module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup118
private theorem s54833x0_1 : Sum (candidate 54833) 1 176 352 := checked (by decide +kernel)
private theorem p54833x0_1 : Sum (page 54833) 0 32 16817 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54833x1_2 : Sum (page 54833) 32 32 (-13515) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54833x0_2 : Sum (page 54833) 0 64 3302 := join (a:=0) (n:=32) (m:=32) (z:=16817) (w:=(-13515)) p54833x0_1 p54833x1_2
private theorem p54833x2_3 : Sum (page 54833) 64 32 (-17338) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54833x3_4 : Sum (page 54833) 96 5 10517 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54833x2_4 : Sum (page 54833) 64 37 (-6821) := join (a:=64) (n:=32) (m:=5) (z:=(-17338)) (w:=10517) p54833x2_3 p54833x3_4
private theorem p54833x0_4 : Sum (page 54833) 0 101 (-3519) := join (a:=0) (n:=64) (m:=37) (z:=3302) (w:=(-6821)) p54833x0_2 p54833x2_4
private theorem r54833 : Mixed 54833 54834 := rect_one (certify (K:=176) (blocks:=101) (s:=352) (t:=(-3519)) (by decide +kernel) s54833x0_1 p54833x0_4 (by decide +kernel))
private theorem g54833 : Mixed 54834 54851 := from_sparse (skip_interval (n:=17) (w:=0x2019001a02028100602568203a02288100a02) (by decide +kernel))
private theorem s54851x0_1 : Sum (candidate 54851) 1 176 370 := checked (by decide +kernel)
private theorem p54851x0_1 : Sum (page 54851) 0 32 16765 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54851x1_2 : Sum (page 54851) 32 32 (-13510) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54851x0_2 : Sum (page 54851) 0 64 3255 := join (a:=0) (n:=32) (m:=32) (z:=16765) (w:=(-13510)) p54851x0_1 p54851x1_2
private theorem p54851x2_3 : Sum (page 54851) 64 32 (-17298) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54851x3_4 : Sum (page 54851) 96 5 10506 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54851x2_4 : Sum (page 54851) 64 37 (-6792) := join (a:=64) (n:=32) (m:=5) (z:=(-17298)) (w:=10506) p54851x2_3 p54851x3_4
private theorem p54851x0_4 : Sum (page 54851) 0 101 (-3537) := join (a:=0) (n:=64) (m:=37) (z:=3255) (w:=(-6792)) p54851x0_2 p54851x2_4
private theorem r54851 : Mixed 54851 54852 := rect_one (certify (K:=176) (blocks:=101) (s:=370) (t:=(-3537)) (by decide +kernel) s54851x0_1 p54851x0_4 (by decide +kernel))
private theorem g54851 : Mixed 54852 54869 := from_sparse (skip_interval (n:=17) (w:=0x4018080a10298080604038081608048082604) (by decide +kernel))
private theorem s54869x0_1 : Sum (candidate 54869) 1 176 339 := checked (by decide +kernel)
private theorem p54869x0_1 : Sum (page 54869) 0 32 16796 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54869x1_2 : Sum (page 54869) 32 32 (-13512) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54869x0_2 : Sum (page 54869) 0 64 3284 := join (a:=0) (n:=32) (m:=32) (z:=16796) (w:=(-13512)) p54869x0_1 p54869x1_2
private theorem p54869x2_3 : Sum (page 54869) 64 32 (-17279) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54869x3_4 : Sum (page 54869) 96 5 10489 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54869x2_4 : Sum (page 54869) 64 37 (-6790) := join (a:=64) (n:=32) (m:=5) (z:=(-17279)) (w:=10489) p54869x2_3 p54869x3_4
private theorem p54869x0_4 : Sum (page 54869) 0 101 (-3506) := join (a:=0) (n:=64) (m:=37) (z:=3284) (w:=(-6790)) p54869x0_2 p54869x2_4
private theorem r54869 : Mixed 54869 54870 := rect_one (certify (K:=176) (blocks:=101) (s:=339) (t:=(-3506)) (by decide +kernel) s54869x0_1 p54869x0_4 (by decide +kernel))
private theorem g54869 : Mixed 54870 54877 := from_sparse (skip_interval (n:=7) (w:=0x10fa02048204a02) (by decide +kernel))
private theorem s54877x0_1 : Sum (candidate 54877) 1 176 336 := checked (by decide +kernel)
private theorem p54877x0_1 : Sum (page 54877) 0 32 16780 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54877x1_2 : Sum (page 54877) 32 32 (-13486) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54877x0_2 : Sum (page 54877) 0 64 3294 := join (a:=0) (n:=32) (m:=32) (z:=16780) (w:=(-13486)) p54877x0_1 p54877x1_2
private theorem p54877x2_3 : Sum (page 54877) 64 32 (-17271) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54877x3_4 : Sum (page 54877) 96 5 10474 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54877x2_4 : Sum (page 54877) 64 37 (-6797) := join (a:=64) (n:=32) (m:=5) (z:=(-17271)) (w:=10474) p54877x2_3 p54877x3_4
private theorem p54877x0_4 : Sum (page 54877) 0 101 (-3503) := join (a:=0) (n:=64) (m:=37) (z:=3294) (w:=(-6797)) p54877x0_2 p54877x2_4
private theorem r54877 : Mixed 54877 54878 := rect_one (certify (K:=176) (blocks:=101) (s:=336) (t:=(-3503)) (by decide +kernel) s54877x0_1 p54877x0_4 (by decide +kernel))
private theorem g54877 : Mixed 54878 54881 := from_sparse (skip_interval (n:=3) (w:=0x800602) (by decide +kernel))
private theorem s54881x0_1 : Sum (candidate 54881) 1 176 357 := checked (by decide +kernel)
private theorem p54881x0_1 : Sum (page 54881) 0 32 16792 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54881x1_2 : Sum (page 54881) 32 32 (-13503) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54881x0_2 : Sum (page 54881) 0 64 3289 := join (a:=0) (n:=32) (m:=32) (z:=16792) (w:=(-13503)) p54881x0_1 p54881x1_2
private theorem p54881x2_3 : Sum (page 54881) 64 32 (-17280) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54881x3_4 : Sum (page 54881) 96 5 10467 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54881x2_4 : Sum (page 54881) 64 37 (-6813) := join (a:=64) (n:=32) (m:=5) (z:=(-17280)) (w:=10467) p54881x2_3 p54881x3_4
private theorem p54881x0_4 : Sum (page 54881) 0 101 (-3524) := join (a:=0) (n:=64) (m:=37) (z:=3289) (w:=(-6813)) p54881x0_2 p54881x2_4
private theorem r54881 : Mixed 54881 54882 := rect_one (certify (K:=176) (blocks:=101) (s:=357) (t:=(-3524)) (by decide +kernel) s54881x0_1 p54881x0_4 (by decide +kernel))
private theorem g54881 : Mixed 54882 54907 := from_sparse (skip_interval (n:=25) (w:=0x2028200602038101a02018400a02088103602418200e02018108e02) (by decide +kernel))
private theorem s54907x0_1 : Sum (candidate 54907) 1 176 368 := checked (by decide +kernel)
private theorem p54907x0_1 : Sum (page 54907) 0 32 16768 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54907x1_2 : Sum (page 54907) 32 32 (-13525) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54907x0_2 : Sum (page 54907) 0 64 3243 := join (a:=0) (n:=32) (m:=32) (z:=16768) (w:=(-13525)) p54907x0_1 p54907x1_2
private theorem p54907x2_3 : Sum (page 54907) 64 32 (-17247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54907x3_4 : Sum (page 54907) 96 5 10469 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54907x2_4 : Sum (page 54907) 64 37 (-6778) := join (a:=64) (n:=32) (m:=5) (z:=(-17247)) (w:=10469) p54907x2_3 p54907x3_4
private theorem p54907x0_4 : Sum (page 54907) 0 101 (-3535) := join (a:=0) (n:=64) (m:=37) (z:=3243) (w:=(-6778)) p54907x0_2 p54907x2_4
private theorem r54907 : Mixed 54907 54908 := rect_one (certify (K:=176) (blocks:=101) (s:=368) (t:=(-3535)) (by decide +kernel) s54907x0_1 p54907x0_4 (by decide +kernel))
private theorem g54907 : Mixed 54908 54917 := from_sparse (skip_interval (n:=9) (w:=0x401808b280158081204) (by decide +kernel))
private theorem s54917x0_1 : Sum (candidate 54917) 1 176 440 := checked (by decide +kernel)
private theorem p54917x0_1 : Sum (page 54917) 0 32 16732 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54917x1_2 : Sum (page 54917) 32 32 (-13552) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54917x0_2 : Sum (page 54917) 0 64 3180 := join (a:=0) (n:=32) (m:=32) (z:=16732) (w:=(-13552)) p54917x0_1 p54917x1_2
private theorem p54917x2_3 : Sum (page 54917) 64 32 (-17247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54917x3_4 : Sum (page 54917) 96 5 10460 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54917x2_4 : Sum (page 54917) 64 37 (-6787) := join (a:=64) (n:=32) (m:=5) (z:=(-17247)) (w:=10460) p54917x2_3 p54917x3_4
private theorem p54917x0_4 : Sum (page 54917) 0 101 (-3607) := join (a:=0) (n:=64) (m:=37) (z:=3180) (w:=(-6787)) p54917x0_2 p54917x2_4
private theorem r54917 : Mixed 54917 54918 := rect_one (certify (K:=176) (blocks:=101) (s:=440) (t:=(-3607)) (by decide +kernel) s54917x0_1 p54917x0_4 (by decide +kernel))
private theorem g54917 : Mixed 54918 54919 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s54919x0_1 : Sum (candidate 54919) 1 176 419 := checked (by decide +kernel)
private theorem p54919x0_1 : Sum (page 54919) 0 32 16713 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54919x1_2 : Sum (page 54919) 32 32 (-13523) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54919x0_2 : Sum (page 54919) 0 64 3190 := join (a:=0) (n:=32) (m:=32) (z:=16713) (w:=(-13523)) p54919x0_1 p54919x1_2
private theorem p54919x2_3 : Sum (page 54919) 64 32 (-17234) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54919x3_4 : Sum (page 54919) 96 5 10458 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54919x2_4 : Sum (page 54919) 64 37 (-6776) := join (a:=64) (n:=32) (m:=5) (z:=(-17234)) (w:=10458) p54919x2_3 p54919x3_4
private theorem p54919x0_4 : Sum (page 54919) 0 101 (-3586) := join (a:=0) (n:=64) (m:=37) (z:=3190) (w:=(-6776)) p54919x0_2 p54919x2_4
private theorem r54919 : Mixed 54919 54920 := rect_one (certify (K:=176) (blocks:=101) (s:=419) (t:=(-3586)) (by decide +kernel) s54919x0_1 p54919x0_4 (by decide +kernel))
private theorem g54919 : Mixed 54920 54941 := from_sparse (skip_interval (n:=21) (w:=0x4018091208028080604518086210048083204058080608) (by decide +kernel))
private theorem s54941x0_1 : Sum (candidate 54941) 1 177 276 := checked (by decide +kernel)
private theorem p54941x0_1 : Sum (page 54941) 0 32 16781 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54941x1_2 : Sum (page 54941) 32 32 (-13525) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54941x0_2 : Sum (page 54941) 0 64 3256 := join (a:=0) (n:=32) (m:=32) (z:=16781) (w:=(-13525)) p54941x0_1 p54941x1_2
private theorem p54941x2_3 : Sum (page 54941) 64 32 (-17210) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54941x3_4 : Sum (page 54941) 96 4 3236 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54941x2_4 : Sum (page 54941) 64 36 (-13974) := join (a:=64) (n:=32) (m:=4) (z:=(-17210)) (w:=3236) p54941x2_3 p54941x3_4
private theorem p54941x0_4 : Sum (page 54941) 0 100 (-10718) := join (a:=0) (n:=64) (m:=36) (z:=3256) (w:=(-13974)) p54941x0_2 p54941x2_4
private theorem r54941 : Mixed 54941 54942 := rect_one (certify (K:=177) (blocks:=100) (s:=276) (t:=(-10718)) (by decide +kernel) s54941x0_1 p54941x0_4 (by decide +kernel))
private theorem g54941 : Mixed 54942 54949 := from_sparse (skip_interval (n:=7) (w:=0x102e020d8800e02) (by decide +kernel))
private theorem s54949x0_1 : Sum (candidate 54949) 1 177 258 := checked (by decide +kernel)
private theorem p54949x0_1 : Sum (page 54949) 0 32 16764 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54949x1_2 : Sum (page 54949) 32 32 (-13514) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54949x0_2 : Sum (page 54949) 0 64 3250 := join (a:=0) (n:=32) (m:=32) (z:=16764) (w:=(-13514)) p54949x0_1 p54949x1_2
private theorem p54949x2_3 : Sum (page 54949) 64 32 (-17182) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54949x3_4 : Sum (page 54949) 96 4 3232 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54949x2_4 : Sum (page 54949) 64 36 (-13950) := join (a:=64) (n:=32) (m:=4) (z:=(-17182)) (w:=3232) p54949x2_3 p54949x3_4
private theorem p54949x0_4 : Sum (page 54949) 0 100 (-10700) := join (a:=0) (n:=64) (m:=36) (z:=3250) (w:=(-13950)) p54949x0_2 p54949x2_4
private theorem r54949 : Mixed 54949 54950 := rect_one (certify (K:=177) (blocks:=100) (s:=258) (t:=(-10700)) (by decide +kernel) s54949x0_1 p54949x0_4 (by decide +kernel))
private theorem g54949 : Mixed 54950 54959 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02598200602) (by decide +kernel))
private theorem s54959x0_1 : Sum (candidate 54959) 1 177 248 := checked (by decide +kernel)
private theorem p54959x0_1 : Sum (page 54959) 0 32 16783 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54959x1_2 : Sum (page 54959) 32 32 (-13520) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54959x0_2 : Sum (page 54959) 0 64 3263 := join (a:=0) (n:=32) (m:=32) (z:=16783) (w:=(-13520)) p54959x0_1 p54959x1_2
private theorem p54959x2_3 : Sum (page 54959) 64 32 (-17170) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54959x3_4 : Sum (page 54959) 96 4 3217 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54959x2_4 : Sum (page 54959) 64 36 (-13953) := join (a:=64) (n:=32) (m:=4) (z:=(-17170)) (w:=3217) p54959x2_3 p54959x3_4
private theorem p54959x0_4 : Sum (page 54959) 0 100 (-10690) := join (a:=0) (n:=64) (m:=36) (z:=3263) (w:=(-13953)) p54959x0_2 p54959x2_4
private theorem r54959 : Mixed 54959 54960 := rect_one (certify (K:=177) (blocks:=100) (s:=248) (t:=(-10690)) (by decide +kernel) s54959x0_1 p54959x0_4 (by decide +kernel))
private theorem g54959 : Mixed 54960 54973 := from_sparse (skip_interval (n:=13) (w:=0x4038080608058080a04048082210) (by decide +kernel))
private theorem s54973x0_1 : Sum (candidate 54973) 1 177 290 := checked (by decide +kernel)
private theorem p54973x0_1 : Sum (page 54973) 0 32 16740 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54973x1_2 : Sum (page 54973) 32 32 (-13492) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54973x0_2 : Sum (page 54973) 0 64 3248 := join (a:=0) (n:=32) (m:=32) (z:=16740) (w:=(-13492)) p54973x0_1 p54973x1_2
private theorem p54973x2_3 : Sum (page 54973) 64 32 (-17198) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54973x3_4 : Sum (page 54973) 96 4 3218 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54973x2_4 : Sum (page 54973) 64 36 (-13980) := join (a:=64) (n:=32) (m:=4) (z:=(-17198)) (w:=3218) p54973x2_3 p54973x3_4
private theorem p54973x0_4 : Sum (page 54973) 0 100 (-10732) := join (a:=0) (n:=64) (m:=36) (z:=3248) (w:=(-13980)) p54973x0_2 p54973x2_4
private theorem r54973 : Mixed 54973 54974 := rect_one (certify (K:=177) (blocks:=100) (s:=290) (t:=(-10732)) (by decide +kernel) s54973x0_1 p54973x0_4 (by decide +kernel))
private theorem g54973 : Mixed 54974 54979 := from_sparse (skip_interval (n:=5) (w:=0x2069000602) (by decide +kernel))
private theorem s54979x0_1 : Sum (candidate 54979) 1 177 268 := checked (by decide +kernel)
private theorem p54979x0_1 : Sum (page 54979) 0 32 16682 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54979x1_2 : Sum (page 54979) 32 32 (-13451) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54979x0_2 : Sum (page 54979) 0 64 3231 := join (a:=0) (n:=32) (m:=32) (z:=16682) (w:=(-13451)) p54979x0_1 p54979x1_2
private theorem p54979x2_3 : Sum (page 54979) 64 32 (-17172) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54979x3_4 : Sum (page 54979) 96 4 3231 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54979x2_4 : Sum (page 54979) 64 36 (-13941) := join (a:=64) (n:=32) (m:=4) (z:=(-17172)) (w:=3231) p54979x2_3 p54979x3_4
private theorem p54979x0_4 : Sum (page 54979) 0 100 (-10710) := join (a:=0) (n:=64) (m:=36) (z:=3231) (w:=(-13941)) p54979x0_2 p54979x2_4
private theorem r54979 : Mixed 54979 54980 := rect_one (certify (K:=177) (blocks:=100) (s:=268) (t:=(-10710)) (by decide +kernel) s54979x0_1 p54979x0_4 (by decide +kernel))
private theorem g54979 : Mixed 54980 54983 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s54983x0_1 : Sum (candidate 54983) 1 177 273 := checked (by decide +kernel)
private theorem p54983x0_1 : Sum (page 54983) 0 32 16650 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54983x1_2 : Sum (page 54983) 32 32 (-13419) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54983x0_2 : Sum (page 54983) 0 64 3231 := join (a:=0) (n:=32) (m:=32) (z:=16650) (w:=(-13419)) p54983x0_1 p54983x1_2
private theorem p54983x2_3 : Sum (page 54983) 64 32 (-17180) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54983x3_4 : Sum (page 54983) 96 4 3234 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p54983x2_4 : Sum (page 54983) 64 36 (-13946) := join (a:=64) (n:=32) (m:=4) (z:=(-17180)) (w:=3234) p54983x2_3 p54983x3_4
private theorem p54983x0_4 : Sum (page 54983) 0 100 (-10715) := join (a:=0) (n:=64) (m:=36) (z:=3231) (w:=(-13946)) p54983x0_2 p54983x2_4
private theorem r54983 : Mixed 54983 54984 := rect_one (certify (K:=177) (blocks:=100) (s:=273) (t:=(-10715)) (by decide +kernel) s54983x0_1 p54983x0_4 (by decide +kernel))
private theorem g54983 : Mixed 54984 55001 := from_sparse (skip_interval (n:=17) (w:=0x82880856040280806103f8081604018080a08) (by decide +kernel))
private theorem s55001x0_1 : Sum (candidate 55001) 1 177 229 := checked (by decide +kernel)
private theorem p55001x0_1 : Sum (page 55001) 0 32 16771 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55001x1_2 : Sum (page 55001) 32 32 (-13511) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55001x0_2 : Sum (page 55001) 0 64 3260 := join (a:=0) (n:=32) (m:=32) (z:=16771) (w:=(-13511)) p55001x0_1 p55001x1_2
private theorem p55001x2_3 : Sum (page 55001) 64 32 (-17176) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55001x3_4 : Sum (page 55001) 96 4 3245 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55001x2_4 : Sum (page 55001) 64 36 (-13931) := join (a:=64) (n:=32) (m:=4) (z:=(-17176)) (w:=3245) p55001x2_3 p55001x3_4
private theorem p55001x0_4 : Sum (page 55001) 0 100 (-10671) := join (a:=0) (n:=64) (m:=36) (z:=3260) (w:=(-13931)) p55001x0_2 p55001x2_4
private theorem r55001 : Mixed 55001 55002 := rect_one (certify (K:=177) (blocks:=100) (s:=229) (t:=(-10671)) (by decide +kernel) s55001x0_1 p55001x0_4 (by decide +kernel))
private theorem g55001 : Mixed 55002 55009 := from_sparse (skip_interval (n:=7) (w:=0x808602018101a02) (by decide +kernel))
private theorem s55009x0_1 : Sum (candidate 55009) 1 177 196 := checked (by decide +kernel)
private theorem p55009x0_1 : Sum (page 55009) 0 32 16793 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55009x1_2 : Sum (page 55009) 32 32 (-13495) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55009x0_2 : Sum (page 55009) 0 64 3298 := join (a:=0) (n:=32) (m:=32) (z:=16793) (w:=(-13495)) p55009x0_1 p55009x1_2
private theorem p55009x2_3 : Sum (page 55009) 64 32 (-17180) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55009x3_4 : Sum (page 55009) 96 4 3244 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55009x2_4 : Sum (page 55009) 64 36 (-13936) := join (a:=64) (n:=32) (m:=4) (z:=(-17180)) (w:=3244) p55009x2_3 p55009x3_4
private theorem p55009x0_4 : Sum (page 55009) 0 100 (-10638) := join (a:=0) (n:=64) (m:=36) (z:=3298) (w:=(-13936)) p55009x0_2 p55009x2_4
private theorem r55009 : Mixed 55009 55010 := rect_one (certify (K:=177) (blocks:=100) (s:=196) (t:=(-10638)) (by decide +kernel) s55009x0_1 p55009x0_4 (by decide +kernel))
private theorem g55009 : Mixed 55010 55021 := from_sparse (skip_interval (n:=11) (w:=0x104a02048200a02038100602) (by decide +kernel))
private theorem s55021x0_1 : Sum (candidate 55021) 1 177 232 := checked (by decide +kernel)
private theorem p55021x0_1 : Sum (page 55021) 0 32 16770 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55021x1_2 : Sum (page 55021) 32 32 (-13513) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55021x0_2 : Sum (page 55021) 0 64 3257 := join (a:=0) (n:=32) (m:=32) (z:=16770) (w:=(-13513)) p55021x0_1 p55021x1_2
private theorem p55021x2_3 : Sum (page 55021) 64 32 (-17169) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55021x3_4 : Sum (page 55021) 96 4 3238 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55021x2_4 : Sum (page 55021) 64 36 (-13931) := join (a:=64) (n:=32) (m:=4) (z:=(-17169)) (w:=3238) p55021x2_3 p55021x3_4
private theorem p55021x0_4 : Sum (page 55021) 0 100 (-10674) := join (a:=0) (n:=64) (m:=36) (z:=3257) (w:=(-13931)) p55021x0_2 p55021x2_4
private theorem r55021 : Mixed 55021 55022 := rect_one (certify (K:=177) (blocks:=100) (s:=232) (t:=(-10674)) (by decide +kernel) s55021x0_1 p55021x0_4 (by decide +kernel))
private theorem g55021 : Mixed 55022 55049 := from_sparse (skip_interval (n:=27) (w:=0x20060202810260201b5c2e0217810120205820e2020181062020c8400602) (by decide +kernel))
private theorem s55049x0_1 : Sum (candidate 55049) 1 177 265 := checked (by decide +kernel)
private theorem p55049x0_1 : Sum (page 55049) 0 32 16723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55049x1_2 : Sum (page 55049) 32 32 (-13506) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55049x0_2 : Sum (page 55049) 0 64 3217 := join (a:=0) (n:=32) (m:=32) (z:=16723) (w:=(-13506)) p55049x0_1 p55049x1_2
private theorem p55049x2_3 : Sum (page 55049) 64 32 (-17178) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55049x3_4 : Sum (page 55049) 96 4 3254 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55049x2_4 : Sum (page 55049) 64 36 (-13924) := join (a:=64) (n:=32) (m:=4) (z:=(-17178)) (w:=3254) p55049x2_3 p55049x3_4
private theorem p55049x0_4 : Sum (page 55049) 0 100 (-10707) := join (a:=0) (n:=64) (m:=36) (z:=3217) (w:=(-13924)) p55049x0_2 p55049x2_4
private theorem r55049 : Mixed 55049 55050 := rect_one (certify (K:=177) (blocks:=100) (s:=265) (t:=(-10707)) (by decide +kernel) s55049x0_1 p55049x0_4 (by decide +kernel))
private theorem g55049 : Mixed 55050 55051 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s55051x0_1 : Sum (candidate 55051) 1 177 243 := checked (by decide +kernel)
private theorem p55051x0_1 : Sum (page 55051) 0 32 16705 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55051x1_2 : Sum (page 55051) 32 32 (-13474) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55051x0_2 : Sum (page 55051) 0 64 3231 := join (a:=0) (n:=32) (m:=32) (z:=16705) (w:=(-13474)) p55051x0_1 p55051x1_2
private theorem p55051x2_3 : Sum (page 55051) 64 32 (-17165) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55051x3_4 : Sum (page 55051) 96 4 3249 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55051x2_4 : Sum (page 55051) 64 36 (-13916) := join (a:=64) (n:=32) (m:=4) (z:=(-17165)) (w:=3249) p55051x2_3 p55051x3_4
private theorem p55051x0_4 : Sum (page 55051) 0 100 (-10685) := join (a:=0) (n:=64) (m:=36) (z:=3231) (w:=(-13916)) p55051x0_2 p55051x2_4
private theorem r55051 : Mixed 55051 55052 := rect_one (certify (K:=177) (blocks:=100) (s:=243) (t:=(-10685)) (by decide +kernel) s55051x0_1 p55051x0_4 (by decide +kernel))
private theorem g55051 : Mixed 55052 55057 := from_sparse (skip_interval (n:=5) (w:=0x10028083604) (by decide +kernel))
private theorem s55057x0_1 : Sum (candidate 55057) 1 177 255 := checked (by decide +kernel)
private theorem p55057x0_1 : Sum (page 55057) 0 32 16697 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55057x1_2 : Sum (page 55057) 32 32 (-13469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55057x0_2 : Sum (page 55057) 0 64 3228 := join (a:=0) (n:=32) (m:=32) (z:=16697) (w:=(-13469)) p55057x0_1 p55057x1_2
private theorem p55057x2_3 : Sum (page 55057) 64 32 (-17181) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55057x3_4 : Sum (page 55057) 96 4 3256 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55057x2_4 : Sum (page 55057) 64 36 (-13925) := join (a:=64) (n:=32) (m:=4) (z:=(-17181)) (w:=3256) p55057x2_3 p55057x3_4
private theorem p55057x0_4 : Sum (page 55057) 0 100 (-10697) := join (a:=0) (n:=64) (m:=36) (z:=3228) (w:=(-13925)) p55057x0_2 p55057x2_4
private theorem r55057 : Mixed 55057 55058 := rect_one (certify (K:=177) (blocks:=100) (s:=255) (t:=(-10697)) (by decide +kernel) s55057x0_1 p55057x0_4 (by decide +kernel))
private theorem g55057 : Mixed 55058 55061 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s55061x0_1 : Sum (candidate 55061) 1 177 234 := checked (by decide +kernel)
private theorem p55061x0_1 : Sum (page 55061) 0 32 16730 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55061x1_2 : Sum (page 55061) 32 32 (-13492) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55061x0_2 : Sum (page 55061) 0 64 3238 := join (a:=0) (n:=32) (m:=32) (z:=16730) (w:=(-13492)) p55061x0_1 p55061x1_2
private theorem p55061x2_3 : Sum (page 55061) 64 32 (-17182) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55061x3_4 : Sum (page 55061) 96 4 3268 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55061x2_4 : Sum (page 55061) 64 36 (-13914) := join (a:=64) (n:=32) (m:=4) (z:=(-17182)) (w:=3268) p55061x2_3 p55061x3_4
private theorem p55061x0_4 : Sum (page 55061) 0 100 (-10676) := join (a:=0) (n:=64) (m:=36) (z:=3238) (w:=(-13914)) p55061x0_2 p55061x2_4
private theorem r55061 : Mixed 55061 55062 := rect_one (certify (K:=177) (blocks:=100) (s:=234) (t:=(-10676)) (by decide +kernel) s55061x0_1 p55061x0_4 (by decide +kernel))
private theorem g55061 : Mixed 55062 55073 := from_sparse (skip_interval (n:=11) (w:=0x801202038106a02018202202) (by decide +kernel))
private theorem s55073x0_1 : Sum (candidate 55073) 1 177 238 := checked (by decide +kernel)
private theorem p55073x0_1 : Sum (page 55073) 0 32 16723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55073x1_2 : Sum (page 55073) 32 32 (-13508) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55073x0_2 : Sum (page 55073) 0 64 3215 := join (a:=0) (n:=32) (m:=32) (z:=16723) (w:=(-13508)) p55073x0_1 p55073x1_2
private theorem p55073x2_3 : Sum (page 55073) 64 32 (-17173) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55073x3_4 : Sum (page 55073) 96 4 3278 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55073x2_4 : Sum (page 55073) 64 36 (-13895) := join (a:=64) (n:=32) (m:=4) (z:=(-17173)) (w:=3278) p55073x2_3 p55073x3_4
private theorem p55073x0_4 : Sum (page 55073) 0 100 (-10680) := join (a:=0) (n:=64) (m:=36) (z:=3215) (w:=(-13895)) p55073x0_2 p55073x2_4
private theorem r55073 : Mixed 55073 55074 := rect_one (certify (K:=177) (blocks:=100) (s:=238) (t:=(-10680)) (by decide +kernel) s55073x0_1 p55073x0_4 (by decide +kernel))
private theorem g55073 : Mixed 55074 55079 := from_sparse (skip_interval (n:=5) (w:=0x2018103202) (by decide +kernel))
private theorem s55079x0_1 : Sum (candidate 55079) 1 177 261 := checked (by decide +kernel)
private theorem p55079x0_1 : Sum (page 55079) 0 32 16688 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55079x1_2 : Sum (page 55079) 32 32 (-13509) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55079x0_2 : Sum (page 55079) 0 64 3179 := join (a:=0) (n:=32) (m:=32) (z:=16688) (w:=(-13509)) p55079x0_1 p55079x1_2
private theorem p55079x2_3 : Sum (page 55079) 64 32 (-17154) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55079x3_4 : Sum (page 55079) 96 4 3272 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55079x2_4 : Sum (page 55079) 64 36 (-13882) := join (a:=64) (n:=32) (m:=4) (z:=(-17154)) (w:=3272) p55079x2_3 p55079x3_4
private theorem p55079x0_4 : Sum (page 55079) 0 100 (-10703) := join (a:=0) (n:=64) (m:=36) (z:=3179) (w:=(-13882)) p55079x0_2 p55079x2_4
private theorem r55079 : Mixed 55079 55080 := rect_one (certify (K:=177) (blocks:=100) (s:=261) (t:=(-10703)) (by decide +kernel) s55079x0_1 p55079x0_4 (by decide +kernel))
private theorem g55079 : Mixed 55080 55103 := from_sparse (skip_interval (n:=23) (w:=0x80604058080e08018084a042c80812100f8080a04018081a08) (by decide +kernel))
private theorem s55103x0_1 : Sum (candidate 55103) 1 177 253 := checked (by decide +kernel)
private theorem p55103x0_1 : Sum (page 55103) 0 32 16709 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55103x1_2 : Sum (page 55103) 32 32 (-13452) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55103x0_2 : Sum (page 55103) 0 64 3257 := join (a:=0) (n:=32) (m:=32) (z:=16709) (w:=(-13452)) p55103x0_1 p55103x1_2
private theorem p55103x2_3 : Sum (page 55103) 64 32 (-17227) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55103x3_4 : Sum (page 55103) 96 4 3275 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55103x2_4 : Sum (page 55103) 64 36 (-13952) := join (a:=64) (n:=32) (m:=4) (z:=(-17227)) (w:=3275) p55103x2_3 p55103x3_4
private theorem p55103x0_4 : Sum (page 55103) 0 100 (-10695) := join (a:=0) (n:=64) (m:=36) (z:=3257) (w:=(-13952)) p55103x0_2 p55103x2_4
private theorem r55103 : Mixed 55103 55104 := rect_one (certify (K:=177) (blocks:=100) (s:=253) (t:=(-10695)) (by decide +kernel) s55103x0_1 p55103x0_4 (by decide +kernel))
private theorem g55103 : Mixed 55104 55109 := from_sparse (skip_interval (n:=5) (w:=0x40d8080a40) (by decide +kernel))
private theorem s55109x0_1 : Sum (candidate 55109) 1 177 243 := checked (by decide +kernel)
private theorem p55109x0_1 : Sum (page 55109) 0 32 16689 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55109x1_2 : Sum (page 55109) 32 32 (-13406) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55109x0_2 : Sum (page 55109) 0 64 3283 := join (a:=0) (n:=32) (m:=32) (z:=16689) (w:=(-13406)) p55109x0_1 p55109x1_2
private theorem p55109x2_3 : Sum (page 55109) 64 32 (-17244) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55109x3_4 : Sum (page 55109) 96 4 3276 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55109x2_4 : Sum (page 55109) 64 36 (-13968) := join (a:=64) (n:=32) (m:=4) (z:=(-17244)) (w:=3276) p55109x2_3 p55109x3_4
private theorem p55109x0_4 : Sum (page 55109) 0 100 (-10685) := join (a:=0) (n:=64) (m:=36) (z:=3283) (w:=(-13968)) p55109x0_2 p55109x2_4
private theorem r55109 : Mixed 55109 55110 := rect_one (certify (K:=177) (blocks:=100) (s:=243) (t:=(-10685)) (by decide +kernel) s55109x0_1 p55109x0_4 (by decide +kernel))
private theorem g55109 : Mixed 55110 55117 := from_sparse (skip_interval (n:=7) (w:=0x100a02018200e02) (by decide +kernel))
private theorem s55117x0_1 : Sum (candidate 55117) 1 177 215 := checked (by decide +kernel)
private theorem p55117x0_1 : Sum (page 55117) 0 32 16721 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55117x1_2 : Sum (page 55117) 32 32 (-13433) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55117x0_2 : Sum (page 55117) 0 64 3288 := join (a:=0) (n:=32) (m:=32) (z:=16721) (w:=(-13433)) p55117x0_1 p55117x1_2
private theorem p55117x2_3 : Sum (page 55117) 64 32 (-17215) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55117x3_4 : Sum (page 55117) 96 4 3270 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55117x2_4 : Sum (page 55117) 64 36 (-13945) := join (a:=64) (n:=32) (m:=4) (z:=(-17215)) (w:=3270) p55117x2_3 p55117x3_4
private theorem p55117x0_4 : Sum (page 55117) 0 100 (-10657) := join (a:=0) (n:=64) (m:=36) (z:=3288) (w:=(-13945)) p55117x0_2 p55117x2_4
private theorem r55117 : Mixed 55117 55118 := rect_one (certify (K:=177) (blocks:=100) (s:=215) (t:=(-10657)) (by decide +kernel) s55117x0_1 p55117x0_4 (by decide +kernel))
private theorem g55117 : Mixed 55118 55127 := from_sparse (skip_interval (n:=9) (w:=0x2048118e02058400602) (by decide +kernel))
private theorem s55127x0_1 : Sum (candidate 55127) 1 177 250 := checked (by decide +kernel)
private theorem p55127x0_1 : Sum (page 55127) 0 32 16714 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55127x1_2 : Sum (page 55127) 32 32 (-13458) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55127x0_2 : Sum (page 55127) 0 64 3256 := join (a:=0) (n:=32) (m:=32) (z:=16714) (w:=(-13458)) p55127x0_1 p55127x1_2
private theorem p55127x2_3 : Sum (page 55127) 64 32 (-17213) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55127x3_4 : Sum (page 55127) 96 4 3265 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55127x2_4 : Sum (page 55127) 64 36 (-13948) := join (a:=64) (n:=32) (m:=4) (z:=(-17213)) (w:=3265) p55127x2_3 p55127x3_4
private theorem p55127x0_4 : Sum (page 55127) 0 100 (-10692) := join (a:=0) (n:=64) (m:=36) (z:=3256) (w:=(-13948)) p55127x0_2 p55127x2_4
private theorem r55127 : Mixed 55127 55128 := rect_one (certify (K:=177) (blocks:=100) (s:=250) (t:=(-10692)) (by decide +kernel) s55127x0_1 p55127x0_4 (by decide +kernel))
private theorem g55127 : Mixed 55128 55147 := from_sparse (skip_interval (n:=19) (w:=0x80a08048088604038080620028081a04018083a08) (by decide +kernel))
private theorem s55147x0_1 : Sum (candidate 55147) 1 177 275 := checked (by decide +kernel)
private theorem p55147x0_1 : Sum (page 55147) 0 32 16667 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55147x1_2 : Sum (page 55147) 32 32 (-13453) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55147x0_2 : Sum (page 55147) 0 64 3214 := join (a:=0) (n:=32) (m:=32) (z:=16667) (w:=(-13453)) p55147x0_1 p55147x1_2
private theorem p55147x2_3 : Sum (page 55147) 64 32 (-17194) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55147x3_4 : Sum (page 55147) 96 4 3263 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55147x2_4 : Sum (page 55147) 64 36 (-13931) := join (a:=64) (n:=32) (m:=4) (z:=(-17194)) (w:=3263) p55147x2_3 p55147x3_4
private theorem p55147x0_4 : Sum (page 55147) 0 100 (-10717) := join (a:=0) (n:=64) (m:=36) (z:=3214) (w:=(-13931)) p55147x0_2 p55147x2_4
private theorem r55147 : Mixed 55147 55148 := rect_one (certify (K:=177) (blocks:=100) (s:=275) (t:=(-10717)) (by decide +kernel) s55147x0_1 p55147x0_4 (by decide +kernel))
private theorem g55147 : Mixed 55148 55163 := from_sparse (skip_interval (n:=15) (w:=0x9c608068082604018080e10418080604) (by decide +kernel))
private theorem s55163x0_1 : Sum (candidate 55163) 1 177 224 := checked (by decide +kernel)
private theorem p55163x0_1 : Sum (page 55163) 0 32 16629 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55163x1_2 : Sum (page 55163) 32 32 (-13428) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55163x0_2 : Sum (page 55163) 0 64 3201 := join (a:=0) (n:=32) (m:=32) (z:=16629) (w:=(-13428)) p55163x0_1 p55163x1_2
private theorem p55163x2_3 : Sum (page 55163) 64 32 (-17130) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55163x3_4 : Sum (page 55163) 96 4 3263 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55163x2_4 : Sum (page 55163) 64 36 (-13867) := join (a:=64) (n:=32) (m:=4) (z:=(-17130)) (w:=3263) p55163x2_3 p55163x3_4
private theorem p55163x0_4 : Sum (page 55163) 0 100 (-10666) := join (a:=0) (n:=64) (m:=36) (z:=3201) (w:=(-13867)) p55163x0_2 p55163x2_4
private theorem r55163 : Mixed 55163 55164 := rect_one (certify (K:=177) (blocks:=100) (s:=224) (t:=(-10666)) (by decide +kernel) s55163x0_1 p55163x0_4 (by decide +kernel))
private theorem g55163 : Mixed 55164 55171 := from_sparse (skip_interval (n:=7) (w:=0x85680018080a04) (by decide +kernel))
private theorem s55171x0_1 : Sum (candidate 55171) 1 177 227 := checked (by decide +kernel)
private theorem p55171x0_1 : Sum (page 55171) 0 32 16642 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55171x1_2 : Sum (page 55171) 32 32 (-13465) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55171x0_2 : Sum (page 55171) 0 64 3177 := join (a:=0) (n:=32) (m:=32) (z:=16642) (w:=(-13465)) p55171x0_1 p55171x1_2
private theorem p55171x2_3 : Sum (page 55171) 64 32 (-17106) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55171x3_4 : Sum (page 55171) 96 4 3260 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55171x2_4 : Sum (page 55171) 64 36 (-13846) := join (a:=64) (n:=32) (m:=4) (z:=(-17106)) (w:=3260) p55171x2_3 p55171x3_4
private theorem p55171x0_4 : Sum (page 55171) 0 100 (-10669) := join (a:=0) (n:=64) (m:=36) (z:=3177) (w:=(-13846)) p55171x0_2 p55171x2_4
private theorem r55171 : Mixed 55171 55172 := rect_one (certify (K:=177) (blocks:=100) (s:=227) (t:=(-10669)) (by decide +kernel) s55171x0_1 p55171x0_4 (by decide +kernel))
private theorem g55171 : Mixed 55172 55201 := from_sparse (skip_interval (n:=29) (w:=0x205f808120402808c20801809ca04058080610458080e04048082e080c8080604) (by decide +kernel))
private theorem s55201x0_1 : Sum (candidate 55201) 1 176 303 := checked (by decide +kernel)
private theorem p55201x0_1 : Sum (page 55201) 0 32 16658 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55201x1_2 : Sum (page 55201) 32 32 (-13440) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55201x0_2 : Sum (page 55201) 0 64 3218 := join (a:=0) (n:=32) (m:=32) (z:=16658) (w:=(-13440)) p55201x0_1 p55201x1_2
private theorem p55201x2_3 : Sum (page 55201) 64 32 (-17133) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55201x3_4 : Sum (page 55201) 96 4 3229 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55201x2_4 : Sum (page 55201) 64 36 (-13904) := join (a:=64) (n:=32) (m:=4) (z:=(-17133)) (w:=3229) p55201x2_3 p55201x3_4
private theorem p55201x0_4 : Sum (page 55201) 0 100 (-10686) := join (a:=0) (n:=64) (m:=36) (z:=3218) (w:=(-13904)) p55201x0_2 p55201x2_4
private theorem r55201 : Mixed 55201 55202 := rect_one (certify (K:=176) (blocks:=100) (s:=303) (t:=(-10686)) (by decide +kernel) s55201x0_1 p55201x0_4 (by decide +kernel))
private theorem g55201 : Mixed 55202 55207 := from_sparse (skip_interval (n:=5) (w:=0x2028100602) (by decide +kernel))
private theorem s55207x0_1 : Sum (candidate 55207) 1 176 255 := checked (by decide +kernel)
private theorem p55207x0_1 : Sum (page 55207) 0 32 16652 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55207x1_2 : Sum (page 55207) 32 32 (-13436) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55207x0_2 : Sum (page 55207) 0 64 3216 := join (a:=0) (n:=32) (m:=32) (z:=16652) (w:=(-13436)) p55207x0_1 p55207x1_2
private theorem p55207x2_3 : Sum (page 55207) 64 32 (-17081) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55207x3_4 : Sum (page 55207) 96 4 3227 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55207x2_4 : Sum (page 55207) 64 36 (-13854) := join (a:=64) (n:=32) (m:=4) (z:=(-17081)) (w:=3227) p55207x2_3 p55207x3_4
private theorem p55207x0_4 : Sum (page 55207) 0 100 (-10638) := join (a:=0) (n:=64) (m:=36) (z:=3216) (w:=(-13854)) p55207x0_2 p55207x2_4
private theorem r55207 : Mixed 55207 55208 := rect_one (certify (K:=176) (blocks:=100) (s:=255) (t:=(-10638)) (by decide +kernel) s55207x0_1 p55207x0_4 (by decide +kernel))
private theorem g55207 : Mixed 55208 55213 := from_sparse (skip_interval (n:=5) (w:=0x4068080608) (by decide +kernel))
private theorem s55213x0_1 : Sum (candidate 55213) 1 176 264 := checked (by decide +kernel)
private theorem p55213x0_1 : Sum (page 55213) 0 32 16703 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55213x1_2 : Sum (page 55213) 32 32 (-13478) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55213x0_2 : Sum (page 55213) 0 64 3225 := join (a:=0) (n:=32) (m:=32) (z:=16703) (w:=(-13478)) p55213x0_1 p55213x1_2
private theorem p55213x2_3 : Sum (page 55213) 64 32 (-17096) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55213x3_4 : Sum (page 55213) 96 4 3224 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55213x2_4 : Sum (page 55213) 64 36 (-13872) := join (a:=64) (n:=32) (m:=4) (z:=(-17096)) (w:=3224) p55213x2_3 p55213x3_4
private theorem p55213x0_4 : Sum (page 55213) 0 100 (-10647) := join (a:=0) (n:=64) (m:=36) (z:=3225) (w:=(-13872)) p55213x0_2 p55213x2_4
private theorem r55213 : Mixed 55213 55214 := rect_one (certify (K:=176) (blocks:=100) (s:=264) (t:=(-10647)) (by decide +kernel) s55213x0_1 p55213x0_4 (by decide +kernel))
private theorem g55213 : Mixed 55214 55217 := from_sparse (skip_interval (n:=3) (w:=0x403602) (by decide +kernel))
private theorem s55217x0_1 : Sum (candidate 55217) 1 176 233 := checked (by decide +kernel)
private theorem p55217x0_1 : Sum (page 55217) 0 32 16717 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55217x1_2 : Sum (page 55217) 32 32 (-13467) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55217x0_2 : Sum (page 55217) 0 64 3250 := join (a:=0) (n:=32) (m:=32) (z:=16717) (w:=(-13467)) p55217x0_1 p55217x1_2
private theorem p55217x2_3 : Sum (page 55217) 64 32 (-17094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55217x3_4 : Sum (page 55217) 96 4 3228 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55217x2_4 : Sum (page 55217) 64 36 (-13866) := join (a:=64) (n:=32) (m:=4) (z:=(-17094)) (w:=3228) p55217x2_3 p55217x3_4
private theorem p55217x0_4 : Sum (page 55217) 0 100 (-10616) := join (a:=0) (n:=64) (m:=36) (z:=3250) (w:=(-13866)) p55217x0_2 p55217x2_4
private theorem r55217 : Mixed 55217 55218 := rect_one (certify (K:=176) (blocks:=100) (s:=233) (t:=(-10616)) (by decide +kernel) s55217x0_1 p55217x0_4 (by decide +kernel))
private theorem g55217 : Mixed 55218 55219 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s55219x0_1 : Sum (candidate 55219) 1 176 236 := checked (by decide +kernel)
private theorem p55219x0_1 : Sum (page 55219) 0 32 16725 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55219x1_2 : Sum (page 55219) 32 32 (-13469) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55219x0_2 : Sum (page 55219) 0 64 3256 := join (a:=0) (n:=32) (m:=32) (z:=16725) (w:=(-13469)) p55219x0_1 p55219x1_2
private theorem p55219x2_3 : Sum (page 55219) 64 32 (-17109) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55219x3_4 : Sum (page 55219) 96 4 3234 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55219x2_4 : Sum (page 55219) 64 36 (-13875) := join (a:=64) (n:=32) (m:=4) (z:=(-17109)) (w:=3234) p55219x2_3 p55219x3_4
private theorem p55219x0_4 : Sum (page 55219) 0 100 (-10619) := join (a:=0) (n:=64) (m:=36) (z:=3256) (w:=(-13875)) p55219x0_2 p55219x2_4
private theorem r55219 : Mixed 55219 55220 := rect_one (certify (K:=176) (blocks:=100) (s:=236) (t:=(-10619)) (by decide +kernel) s55219x0_1 p55219x0_4 (by decide +kernel))
private theorem g55219 : Mixed 55220 55229 := from_sparse (skip_interval (n:=9) (w:=0x40180832080b8080604) (by decide +kernel))
private theorem s55229x0_1 : Sum (candidate 55229) 1 176 297 := checked (by decide +kernel)
private theorem p55229x0_1 : Sum (page 55229) 0 32 16648 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55229x1_2 : Sum (page 55229) 32 32 (-13453) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55229x0_2 : Sum (page 55229) 0 64 3195 := join (a:=0) (n:=32) (m:=32) (z:=16648) (w:=(-13453)) p55229x0_1 p55229x1_2
private theorem p55229x2_3 : Sum (page 55229) 64 32 (-17100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55229x3_4 : Sum (page 55229) 96 4 3225 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55229x2_4 : Sum (page 55229) 64 36 (-13875) := join (a:=64) (n:=32) (m:=4) (z:=(-17100)) (w:=3225) p55229x2_3 p55229x3_4
private theorem p55229x0_4 : Sum (page 55229) 0 100 (-10680) := join (a:=0) (n:=64) (m:=36) (z:=3195) (w:=(-13875)) p55229x0_2 p55229x2_4
private theorem r55229 : Mixed 55229 55230 := rect_one (certify (K:=176) (blocks:=100) (s:=297) (t:=(-10680)) (by decide +kernel) s55229x0_1 p55229x0_4 (by decide +kernel))
private theorem g55229 : Mixed 55230 55243 := from_sparse (skip_interval (n:=13) (w:=0x2128200602038100a02049001602) (by decide +kernel))
private theorem s55243x0_1 : Sum (candidate 55243) 1 176 318 := checked (by decide +kernel)
private theorem p55243x0_1 : Sum (page 55243) 0 32 16648 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55243x1_2 : Sum (page 55243) 32 32 (-13450) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55243x0_2 : Sum (page 55243) 0 64 3198 := join (a:=0) (n:=32) (m:=32) (z:=16648) (w:=(-13450)) p55243x0_1 p55243x1_2
private theorem p55243x2_3 : Sum (page 55243) 64 32 (-17112) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55243x3_4 : Sum (page 55243) 96 4 3213 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55243x2_4 : Sum (page 55243) 64 36 (-13899) := join (a:=64) (n:=32) (m:=4) (z:=(-17112)) (w:=3213) p55243x2_3 p55243x3_4
private theorem p55243x0_4 : Sum (page 55243) 0 100 (-10701) := join (a:=0) (n:=64) (m:=36) (z:=3198) (w:=(-13899)) p55243x0_2 p55243x2_4
private theorem r55243 : Mixed 55243 55244 := rect_one (certify (K:=176) (blocks:=100) (s:=318) (t:=(-10701)) (by decide +kernel) s55243x0_1 p55243x0_4 (by decide +kernel))
private theorem g55243 : Mixed 55244 55249 := from_sparse (skip_interval (n:=5) (w:=0x10328080604) (by decide +kernel))
private theorem s55249x0_1 : Sum (candidate 55249) 1 176 319 := checked (by decide +kernel)
private theorem p55249x0_1 : Sum (page 55249) 0 32 16645 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55249x1_2 : Sum (page 55249) 32 32 (-13437) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55249x0_2 : Sum (page 55249) 0 64 3208 := join (a:=0) (n:=32) (m:=32) (z:=16645) (w:=(-13437)) p55249x0_1 p55249x1_2
private theorem p55249x2_3 : Sum (page 55249) 64 32 (-17125) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55249x3_4 : Sum (page 55249) 96 4 3215 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55249x2_4 : Sum (page 55249) 64 36 (-13910) := join (a:=64) (n:=32) (m:=4) (z:=(-17125)) (w:=3215) p55249x2_3 p55249x3_4
private theorem p55249x0_4 : Sum (page 55249) 0 100 (-10702) := join (a:=0) (n:=64) (m:=36) (z:=3208) (w:=(-13910)) p55249x0_2 p55249x2_4
private theorem r55249 : Mixed 55249 55250 := rect_one (certify (K:=176) (blocks:=100) (s:=319) (t:=(-10702)) (by decide +kernel) s55249x0_1 p55249x0_4 (by decide +kernel))
private theorem g55249 : Mixed 55250 55259 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02058101202) (by decide +kernel))
private theorem s55259x0_1 : Sum (candidate 55259) 1 176 333 := checked (by decide +kernel)
private theorem p55259x0_1 : Sum (page 55259) 0 32 16608 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55259x1_2 : Sum (page 55259) 32 32 (-13369) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55259x0_2 : Sum (page 55259) 0 64 3239 := join (a:=0) (n:=32) (m:=32) (z:=16608) (w:=(-13369)) p55259x0_1 p55259x1_2
private theorem p55259x2_3 : Sum (page 55259) 64 32 (-17166) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55259x3_4 : Sum (page 55259) 96 4 3211 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55259x2_4 : Sum (page 55259) 64 36 (-13955) := join (a:=64) (n:=32) (m:=4) (z:=(-17166)) (w:=3211) p55259x2_3 p55259x3_4
private theorem p55259x0_4 : Sum (page 55259) 0 100 (-10716) := join (a:=0) (n:=64) (m:=36) (z:=3239) (w:=(-13955)) p55259x0_2 p55259x2_4
private theorem r55259 : Mixed 55259 55260 := rect_one (certify (K:=176) (blocks:=100) (s:=333) (t:=(-10716)) (by decide +kernel) s55259x0_1 p55259x0_4 (by decide +kernel))
private theorem g55259 : Mixed 55260 55291 := from_sparse (skip_interval (n:=31) (w:=0x81a08048080a041d8080610038094e04018083e08098083604088080a20018089204) (by decide +kernel))
private theorem s55291x0_1 : Sum (candidate 55291) 1 176 275 := checked (by decide +kernel)
private theorem p55291x0_1 : Sum (page 55291) 0 32 16665 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55291x1_2 : Sum (page 55291) 32 32 (-13439) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55291x0_2 : Sum (page 55291) 0 64 3226 := join (a:=0) (n:=32) (m:=32) (z:=16665) (w:=(-13439)) p55291x0_1 p55291x1_2
private theorem p55291x2_3 : Sum (page 55291) 64 32 (-17094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55291x3_4 : Sum (page 55291) 96 4 3210 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55291x2_4 : Sum (page 55291) 64 36 (-13884) := join (a:=64) (n:=32) (m:=4) (z:=(-17094)) (w:=3210) p55291x2_3 p55291x3_4
private theorem p55291x0_4 : Sum (page 55291) 0 100 (-10658) := join (a:=0) (n:=64) (m:=36) (z:=3226) (w:=(-13884)) p55291x0_2 p55291x2_4
private theorem r55291 : Mixed 55291 55292 := rect_one (certify (K:=176) (blocks:=100) (s:=275) (t:=(-10658)) (by decide +kernel) s55291x0_1 p55291x0_4 (by decide +kernel))
private theorem g55291 : Mixed 55292 55313 := from_sparse (skip_interval (n:=21) (w:=0x100180826040380812080e808220401808f21b028080604) (by decide +kernel))
private theorem s55313x0_1 : Sum (candidate 55313) 1 176 238 := checked (by decide +kernel)
private theorem p55313x0_1 : Sum (page 55313) 0 32 16684 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55313x1_2 : Sum (page 55313) 32 32 (-13417) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55313x0_2 : Sum (page 55313) 0 64 3267 := join (a:=0) (n:=32) (m:=32) (z:=16684) (w:=(-13417)) p55313x0_1 p55313x1_2
private theorem p55313x2_3 : Sum (page 55313) 64 32 (-17111) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55313x3_4 : Sum (page 55313) 96 4 3223 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55313x2_4 : Sum (page 55313) 64 36 (-13888) := join (a:=64) (n:=32) (m:=4) (z:=(-17111)) (w:=3223) p55313x2_3 p55313x3_4
private theorem p55313x0_4 : Sum (page 55313) 0 100 (-10621) := join (a:=0) (n:=64) (m:=36) (z:=3267) (w:=(-13888)) p55313x0_2 p55313x2_4
private theorem r55313 : Mixed 55313 55314 := rect_one (certify (K:=176) (blocks:=100) (s:=238) (t:=(-10621)) (by decide +kernel) s55313x0_1 p55313x0_4 (by decide +kernel))
private theorem g55313 : Mixed 55314 55331 := from_sparse (skip_interval (n:=17) (w:=0x2018807a020c810a202188201602018100a02) (by decide +kernel))
private theorem s55331x0_1 : Sum (candidate 55331) 1 176 266 := checked (by decide +kernel)
private theorem p55331x0_1 : Sum (page 55331) 0 32 16602 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55331x1_2 : Sum (page 55331) 32 32 (-13376) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55331x0_2 : Sum (page 55331) 0 64 3226 := join (a:=0) (n:=32) (m:=32) (z:=16602) (w:=(-13376)) p55331x0_1 p55331x1_2
private theorem p55331x2_3 : Sum (page 55331) 64 32 (-17087) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55331x3_4 : Sum (page 55331) 96 4 3212 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55331x2_4 : Sum (page 55331) 64 36 (-13875) := join (a:=64) (n:=32) (m:=4) (z:=(-17087)) (w:=3212) p55331x2_3 p55331x3_4
private theorem p55331x0_4 : Sum (page 55331) 0 100 (-10649) := join (a:=0) (n:=64) (m:=36) (z:=3226) (w:=(-13875)) p55331x0_2 p55331x2_4
private theorem r55331 : Mixed 55331 55332 := rect_one (certify (K:=176) (blocks:=100) (s:=266) (t:=(-10649)) (by decide +kernel) s55331x0_1 p55331x0_4 (by decide +kernel))
private theorem g55331 : Mixed 55332 55333 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s55333x0_1 : Sum (candidate 55333) 1 176 255 := checked (by decide +kernel)
private theorem p55333x0_1 : Sum (page 55333) 0 32 16621 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55333x1_2 : Sum (page 55333) 32 32 (-13381) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55333x0_2 : Sum (page 55333) 0 64 3240 := join (a:=0) (n:=32) (m:=32) (z:=16621) (w:=(-13381)) p55333x0_1 p55333x1_2
private theorem p55333x2_3 : Sum (page 55333) 64 32 (-17092) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55333x3_4 : Sum (page 55333) 96 4 3214 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55333x2_4 : Sum (page 55333) 64 36 (-13878) := join (a:=64) (n:=32) (m:=4) (z:=(-17092)) (w:=3214) p55333x2_3 p55333x3_4
private theorem p55333x0_4 : Sum (page 55333) 0 100 (-10638) := join (a:=0) (n:=64) (m:=36) (z:=3240) (w:=(-13878)) p55333x0_2 p55333x2_4
private theorem r55333 : Mixed 55333 55334 := rect_one (certify (K:=176) (blocks:=100) (s:=255) (t:=(-10638)) (by decide +kernel) s55333x0_1 p55333x0_4 (by decide +kernel))
private theorem g55333 : Mixed 55334 55337 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s55337x0_1 : Sum (candidate 55337) 1 176 273 := checked (by decide +kernel)
private theorem p55337x0_1 : Sum (page 55337) 0 32 16602 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55337x1_2 : Sum (page 55337) 32 32 (-13384) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55337x0_2 : Sum (page 55337) 0 64 3218 := join (a:=0) (n:=32) (m:=32) (z:=16602) (w:=(-13384)) p55337x0_1 p55337x1_2
private theorem p55337x2_3 : Sum (page 55337) 64 32 (-17093) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55337x3_4 : Sum (page 55337) 96 4 3219 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55337x2_4 : Sum (page 55337) 64 36 (-13874) := join (a:=64) (n:=32) (m:=4) (z:=(-17093)) (w:=3219) p55337x2_3 p55337x3_4
private theorem p55337x0_4 : Sum (page 55337) 0 100 (-10656) := join (a:=0) (n:=64) (m:=36) (z:=3218) (w:=(-13874)) p55337x0_2 p55337x2_4
private theorem r55337 : Mixed 55337 55338 := rect_one (certify (K:=176) (blocks:=100) (s:=273) (t:=(-10656)) (by decide +kernel) s55337x0_1 p55337x0_4 (by decide +kernel))
private theorem g55337 : Mixed 55338 55339 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s55339x0_1 : Sum (candidate 55339) 1 176 231 := checked (by decide +kernel)
private theorem p55339x0_1 : Sum (page 55339) 0 32 16600 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55339x1_2 : Sum (page 55339) 32 32 (-13373) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55339x0_2 : Sum (page 55339) 0 64 3227 := join (a:=0) (n:=32) (m:=32) (z:=16600) (w:=(-13373)) p55339x0_1 p55339x1_2
private theorem p55339x2_3 : Sum (page 55339) 64 32 (-17065) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55339x3_4 : Sum (page 55339) 96 4 3224 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55339x2_4 : Sum (page 55339) 64 36 (-13841) := join (a:=64) (n:=32) (m:=4) (z:=(-17065)) (w:=3224) p55339x2_3 p55339x3_4
private theorem p55339x0_4 : Sum (page 55339) 0 100 (-10614) := join (a:=0) (n:=64) (m:=36) (z:=3227) (w:=(-13841)) p55339x0_2 p55339x2_4
private theorem r55339 : Mixed 55339 55340 := rect_one (certify (K:=176) (blocks:=100) (s:=231) (t:=(-10614)) (by decide +kernel) s55339x0_1 p55339x0_4 (by decide +kernel))
private theorem g55339 : Mixed 55340 55343 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s55343x0_1 : Sum (candidate 55343) 1 176 234 := checked (by decide +kernel)
private theorem p55343x0_1 : Sum (page 55343) 0 32 16593 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55343x1_2 : Sum (page 55343) 32 32 (-13379) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55343x0_2 : Sum (page 55343) 0 64 3214 := join (a:=0) (n:=32) (m:=32) (z:=16593) (w:=(-13379)) p55343x0_1 p55343x1_2
private theorem p55343x2_3 : Sum (page 55343) 64 32 (-17058) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55343x3_4 : Sum (page 55343) 96 4 3227 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55343x2_4 : Sum (page 55343) 64 36 (-13831) := join (a:=64) (n:=32) (m:=4) (z:=(-17058)) (w:=3227) p55343x2_3 p55343x3_4
private theorem p55343x0_4 : Sum (page 55343) 0 100 (-10617) := join (a:=0) (n:=64) (m:=36) (z:=3214) (w:=(-13831)) p55343x0_2 p55343x2_4
private theorem r55343 : Mixed 55343 55344 := rect_one (certify (K:=176) (blocks:=100) (s:=234) (t:=(-10617)) (by decide +kernel) s55343x0_1 p55343x0_4 (by decide +kernel))
private theorem g55343 : Mixed 55344 55351 := from_sparse (skip_interval (n:=7) (w:=0x80e04018080a10) (by decide +kernel))
private theorem s55351x0_1 : Sum (candidate 55351) 1 176 267 := checked (by decide +kernel)
private theorem p55351x0_1 : Sum (page 55351) 0 32 16609 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55351x1_2 : Sum (page 55351) 32 32 (-13401) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55351x0_2 : Sum (page 55351) 0 64 3208 := join (a:=0) (n:=32) (m:=32) (z:=16609) (w:=(-13401)) p55351x0_1 p55351x1_2
private theorem p55351x2_3 : Sum (page 55351) 64 32 (-17095) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55351x3_4 : Sum (page 55351) 96 4 3237 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55351x2_4 : Sum (page 55351) 64 36 (-13858) := join (a:=64) (n:=32) (m:=4) (z:=(-17095)) (w:=3237) p55351x2_3 p55351x3_4
private theorem p55351x0_4 : Sum (page 55351) 0 100 (-10650) := join (a:=0) (n:=64) (m:=36) (z:=3208) (w:=(-13858)) p55351x0_2 p55351x2_4
private theorem r55351 : Mixed 55351 55352 := rect_one (certify (K:=176) (blocks:=100) (s:=267) (t:=(-10650)) (by decide +kernel) s55351x0_1 p55351x0_4 (by decide +kernel))
private theorem g55351 : Mixed 55352 55373 := from_sparse (skip_interval (n:=21) (w:=0x4018082208068080604038082e40048098a04028080608) (by decide +kernel))
private theorem s55373x0_1 : Sum (candidate 55373) 1 176 229 := checked (by decide +kernel)
private theorem p55373x0_1 : Sum (page 55373) 0 32 16656 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55373x1_2 : Sum (page 55373) 32 32 (-13430) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55373x0_2 : Sum (page 55373) 0 64 3226 := join (a:=0) (n:=32) (m:=32) (z:=16656) (w:=(-13430)) p55373x0_1 p55373x1_2
private theorem p55373x2_3 : Sum (page 55373) 64 32 (-17098) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55373x3_4 : Sum (page 55373) 96 4 3260 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p55373x2_4 : Sum (page 55373) 64 36 (-13838) := join (a:=64) (n:=32) (m:=4) (z:=(-17098)) (w:=3260) p55373x2_3 p55373x3_4
private theorem p55373x0_4 : Sum (page 55373) 0 100 (-10612) := join (a:=0) (n:=64) (m:=36) (z:=3226) (w:=(-13838)) p55373x0_2 p55373x2_4
private theorem r55373 : Mixed 55373 55374 := rect_one (certify (K:=176) (blocks:=100) (s:=229) (t:=(-10612)) (by decide +kernel) s55373x0_1 p55373x0_4 (by decide +kernel))
private theorem g55373 : Mixed 55374 55381 := from_sparse (skip_interval (n:=7) (w:=0x109e020d840fa02) (by decide +kernel))
private theorem h0_1 : Mixed 54833 54834 := r54833
private theorem h1_2 : Mixed 54834 54851 := g54833
private theorem h2_3 : Mixed 54851 54852 := r54851
private theorem h1_3 : Mixed 54834 54852 := mixed_join (b:=54851) h1_2 h2_3
private theorem h0_3 : Mixed 54833 54852 := mixed_join (b:=54834) h0_1 h1_3
private theorem h3_4 : Mixed 54852 54869 := g54851
private theorem h4_5 : Mixed 54869 54870 := r54869
private theorem h5_6 : Mixed 54870 54877 := g54869
private theorem h4_6 : Mixed 54869 54877 := mixed_join (b:=54870) h4_5 h5_6
private theorem h3_6 : Mixed 54852 54877 := mixed_join (b:=54869) h3_4 h4_6
private theorem h0_6 : Mixed 54833 54877 := mixed_join (b:=54852) h0_3 h3_6
private theorem h6_7 : Mixed 54877 54878 := r54877
private theorem h7_8 : Mixed 54878 54881 := g54877
private theorem h8_9 : Mixed 54881 54882 := r54881
private theorem h7_9 : Mixed 54878 54882 := mixed_join (b:=54881) h7_8 h8_9
private theorem h6_9 : Mixed 54877 54882 := mixed_join (b:=54878) h6_7 h7_9
private theorem h9_10 : Mixed 54882 54907 := g54881
private theorem h10_11 : Mixed 54907 54908 := r54907
private theorem h11_12 : Mixed 54908 54917 := g54907
private theorem h10_12 : Mixed 54907 54917 := mixed_join (b:=54908) h10_11 h11_12
private theorem h9_12 : Mixed 54882 54917 := mixed_join (b:=54907) h9_10 h10_12
private theorem h6_12 : Mixed 54877 54917 := mixed_join (b:=54882) h6_9 h9_12
private theorem h0_12 : Mixed 54833 54917 := mixed_join (b:=54877) h0_6 h6_12
private theorem h12_13 : Mixed 54917 54918 := r54917
private theorem h13_14 : Mixed 54918 54919 := g54917
private theorem h14_15 : Mixed 54919 54920 := r54919
private theorem h13_15 : Mixed 54918 54920 := mixed_join (b:=54919) h13_14 h14_15
private theorem h12_15 : Mixed 54917 54920 := mixed_join (b:=54918) h12_13 h13_15
private theorem h15_16 : Mixed 54920 54941 := g54919
private theorem h16_17 : Mixed 54941 54942 := r54941
private theorem h17_18 : Mixed 54942 54949 := g54941
private theorem h16_18 : Mixed 54941 54949 := mixed_join (b:=54942) h16_17 h17_18
private theorem h15_18 : Mixed 54920 54949 := mixed_join (b:=54941) h15_16 h16_18
private theorem h12_18 : Mixed 54917 54949 := mixed_join (b:=54920) h12_15 h15_18
private theorem h18_19 : Mixed 54949 54950 := r54949
private theorem h19_20 : Mixed 54950 54959 := g54949
private theorem h20_21 : Mixed 54959 54960 := r54959
private theorem h19_21 : Mixed 54950 54960 := mixed_join (b:=54959) h19_20 h20_21
private theorem h18_21 : Mixed 54949 54960 := mixed_join (b:=54950) h18_19 h19_21
private theorem h21_22 : Mixed 54960 54973 := g54959
private theorem h22_23 : Mixed 54973 54974 := r54973
private theorem h23_24 : Mixed 54974 54979 := g54973
private theorem h22_24 : Mixed 54973 54979 := mixed_join (b:=54974) h22_23 h23_24
private theorem h21_24 : Mixed 54960 54979 := mixed_join (b:=54973) h21_22 h22_24
private theorem h18_24 : Mixed 54949 54979 := mixed_join (b:=54960) h18_21 h21_24
private theorem h12_24 : Mixed 54917 54979 := mixed_join (b:=54949) h12_18 h18_24
private theorem h0_24 : Mixed 54833 54979 := mixed_join (b:=54917) h0_12 h12_24
private theorem h24_25 : Mixed 54979 54980 := r54979
private theorem h25_26 : Mixed 54980 54983 := g54979
private theorem h26_27 : Mixed 54983 54984 := r54983
private theorem h25_27 : Mixed 54980 54984 := mixed_join (b:=54983) h25_26 h26_27
private theorem h24_27 : Mixed 54979 54984 := mixed_join (b:=54980) h24_25 h25_27
private theorem h27_28 : Mixed 54984 55001 := g54983
private theorem h28_29 : Mixed 55001 55002 := r55001
private theorem h29_30 : Mixed 55002 55009 := g55001
private theorem h28_30 : Mixed 55001 55009 := mixed_join (b:=55002) h28_29 h29_30
private theorem h27_30 : Mixed 54984 55009 := mixed_join (b:=55001) h27_28 h28_30
private theorem h24_30 : Mixed 54979 55009 := mixed_join (b:=54984) h24_27 h27_30
private theorem h30_31 : Mixed 55009 55010 := r55009
private theorem h31_32 : Mixed 55010 55021 := g55009
private theorem h32_33 : Mixed 55021 55022 := r55021
private theorem h31_33 : Mixed 55010 55022 := mixed_join (b:=55021) h31_32 h32_33
private theorem h30_33 : Mixed 55009 55022 := mixed_join (b:=55010) h30_31 h31_33
private theorem h33_34 : Mixed 55022 55049 := g55021
private theorem h34_35 : Mixed 55049 55050 := r55049
private theorem h35_36 : Mixed 55050 55051 := g55049
private theorem h34_36 : Mixed 55049 55051 := mixed_join (b:=55050) h34_35 h35_36
private theorem h33_36 : Mixed 55022 55051 := mixed_join (b:=55049) h33_34 h34_36
private theorem h30_36 : Mixed 55009 55051 := mixed_join (b:=55022) h30_33 h33_36
private theorem h24_36 : Mixed 54979 55051 := mixed_join (b:=55009) h24_30 h30_36
private theorem h36_37 : Mixed 55051 55052 := r55051
private theorem h37_38 : Mixed 55052 55057 := g55051
private theorem h38_39 : Mixed 55057 55058 := r55057
private theorem h37_39 : Mixed 55052 55058 := mixed_join (b:=55057) h37_38 h38_39
private theorem h36_39 : Mixed 55051 55058 := mixed_join (b:=55052) h36_37 h37_39
private theorem h39_40 : Mixed 55058 55061 := g55057
private theorem h40_41 : Mixed 55061 55062 := r55061
private theorem h41_42 : Mixed 55062 55073 := g55061
private theorem h40_42 : Mixed 55061 55073 := mixed_join (b:=55062) h40_41 h41_42
private theorem h39_42 : Mixed 55058 55073 := mixed_join (b:=55061) h39_40 h40_42
private theorem h36_42 : Mixed 55051 55073 := mixed_join (b:=55058) h36_39 h39_42
private theorem h42_43 : Mixed 55073 55074 := r55073
private theorem h43_44 : Mixed 55074 55079 := g55073
private theorem h44_45 : Mixed 55079 55080 := r55079
private theorem h43_45 : Mixed 55074 55080 := mixed_join (b:=55079) h43_44 h44_45
private theorem h42_45 : Mixed 55073 55080 := mixed_join (b:=55074) h42_43 h43_45
private theorem h45_46 : Mixed 55080 55103 := g55079
private theorem h46_47 : Mixed 55103 55104 := r55103
private theorem h47_48 : Mixed 55104 55109 := g55103
private theorem h46_48 : Mixed 55103 55109 := mixed_join (b:=55104) h46_47 h47_48
private theorem h45_48 : Mixed 55080 55109 := mixed_join (b:=55103) h45_46 h46_48
private theorem h42_48 : Mixed 55073 55109 := mixed_join (b:=55080) h42_45 h45_48
private theorem h36_48 : Mixed 55051 55109 := mixed_join (b:=55073) h36_42 h42_48
private theorem h24_48 : Mixed 54979 55109 := mixed_join (b:=55051) h24_36 h36_48
private theorem h0_48 : Mixed 54833 55109 := mixed_join (b:=54979) h0_24 h24_48
private theorem h48_49 : Mixed 55109 55110 := r55109
private theorem h49_50 : Mixed 55110 55117 := g55109
private theorem h50_51 : Mixed 55117 55118 := r55117
private theorem h49_51 : Mixed 55110 55118 := mixed_join (b:=55117) h49_50 h50_51
private theorem h48_51 : Mixed 55109 55118 := mixed_join (b:=55110) h48_49 h49_51
private theorem h51_52 : Mixed 55118 55127 := g55117
private theorem h52_53 : Mixed 55127 55128 := r55127
private theorem h53_54 : Mixed 55128 55147 := g55127
private theorem h52_54 : Mixed 55127 55147 := mixed_join (b:=55128) h52_53 h53_54
private theorem h51_54 : Mixed 55118 55147 := mixed_join (b:=55127) h51_52 h52_54
private theorem h48_54 : Mixed 55109 55147 := mixed_join (b:=55118) h48_51 h51_54
private theorem h54_55 : Mixed 55147 55148 := r55147
private theorem h55_56 : Mixed 55148 55163 := g55147
private theorem h56_57 : Mixed 55163 55164 := r55163
private theorem h55_57 : Mixed 55148 55164 := mixed_join (b:=55163) h55_56 h56_57
private theorem h54_57 : Mixed 55147 55164 := mixed_join (b:=55148) h54_55 h55_57
private theorem h57_58 : Mixed 55164 55171 := g55163
private theorem h58_59 : Mixed 55171 55172 := r55171
private theorem h59_60 : Mixed 55172 55201 := g55171
private theorem h58_60 : Mixed 55171 55201 := mixed_join (b:=55172) h58_59 h59_60
private theorem h57_60 : Mixed 55164 55201 := mixed_join (b:=55171) h57_58 h58_60
private theorem h54_60 : Mixed 55147 55201 := mixed_join (b:=55164) h54_57 h57_60
private theorem h48_60 : Mixed 55109 55201 := mixed_join (b:=55147) h48_54 h54_60
private theorem h60_61 : Mixed 55201 55202 := r55201
private theorem h61_62 : Mixed 55202 55207 := g55201
private theorem h62_63 : Mixed 55207 55208 := r55207
private theorem h61_63 : Mixed 55202 55208 := mixed_join (b:=55207) h61_62 h62_63
private theorem h60_63 : Mixed 55201 55208 := mixed_join (b:=55202) h60_61 h61_63
private theorem h63_64 : Mixed 55208 55213 := g55207
private theorem h64_65 : Mixed 55213 55214 := r55213
private theorem h65_66 : Mixed 55214 55217 := g55213
private theorem h64_66 : Mixed 55213 55217 := mixed_join (b:=55214) h64_65 h65_66
private theorem h63_66 : Mixed 55208 55217 := mixed_join (b:=55213) h63_64 h64_66
private theorem h60_66 : Mixed 55201 55217 := mixed_join (b:=55208) h60_63 h63_66
private theorem h66_67 : Mixed 55217 55218 := r55217
private theorem h67_68 : Mixed 55218 55219 := g55217
private theorem h68_69 : Mixed 55219 55220 := r55219
private theorem h67_69 : Mixed 55218 55220 := mixed_join (b:=55219) h67_68 h68_69
private theorem h66_69 : Mixed 55217 55220 := mixed_join (b:=55218) h66_67 h67_69
private theorem h69_70 : Mixed 55220 55229 := g55219
private theorem h70_71 : Mixed 55229 55230 := r55229
private theorem h71_72 : Mixed 55230 55243 := g55229
private theorem h70_72 : Mixed 55229 55243 := mixed_join (b:=55230) h70_71 h71_72
private theorem h69_72 : Mixed 55220 55243 := mixed_join (b:=55229) h69_70 h70_72
private theorem h66_72 : Mixed 55217 55243 := mixed_join (b:=55220) h66_69 h69_72
private theorem h60_72 : Mixed 55201 55243 := mixed_join (b:=55217) h60_66 h66_72
private theorem h48_72 : Mixed 55109 55243 := mixed_join (b:=55201) h48_60 h60_72
private theorem h72_73 : Mixed 55243 55244 := r55243
private theorem h73_74 : Mixed 55244 55249 := g55243
private theorem h74_75 : Mixed 55249 55250 := r55249
private theorem h73_75 : Mixed 55244 55250 := mixed_join (b:=55249) h73_74 h74_75
private theorem h72_75 : Mixed 55243 55250 := mixed_join (b:=55244) h72_73 h73_75
private theorem h75_76 : Mixed 55250 55259 := g55249
private theorem h76_77 : Mixed 55259 55260 := r55259
private theorem h77_78 : Mixed 55260 55291 := g55259
private theorem h76_78 : Mixed 55259 55291 := mixed_join (b:=55260) h76_77 h77_78
private theorem h75_78 : Mixed 55250 55291 := mixed_join (b:=55259) h75_76 h76_78
private theorem h72_78 : Mixed 55243 55291 := mixed_join (b:=55250) h72_75 h75_78
private theorem h78_79 : Mixed 55291 55292 := r55291
private theorem h79_80 : Mixed 55292 55313 := g55291
private theorem h80_81 : Mixed 55313 55314 := r55313
private theorem h79_81 : Mixed 55292 55314 := mixed_join (b:=55313) h79_80 h80_81
private theorem h78_81 : Mixed 55291 55314 := mixed_join (b:=55292) h78_79 h79_81
private theorem h81_82 : Mixed 55314 55331 := g55313
private theorem h82_83 : Mixed 55331 55332 := r55331
private theorem h83_84 : Mixed 55332 55333 := g55331
private theorem h82_84 : Mixed 55331 55333 := mixed_join (b:=55332) h82_83 h83_84
private theorem h81_84 : Mixed 55314 55333 := mixed_join (b:=55331) h81_82 h82_84
private theorem h78_84 : Mixed 55291 55333 := mixed_join (b:=55314) h78_81 h81_84
private theorem h72_84 : Mixed 55243 55333 := mixed_join (b:=55291) h72_78 h78_84
private theorem h84_85 : Mixed 55333 55334 := r55333
private theorem h85_86 : Mixed 55334 55337 := g55333
private theorem h86_87 : Mixed 55337 55338 := r55337
private theorem h85_87 : Mixed 55334 55338 := mixed_join (b:=55337) h85_86 h86_87
private theorem h84_87 : Mixed 55333 55338 := mixed_join (b:=55334) h84_85 h85_87
private theorem h87_88 : Mixed 55338 55339 := g55337
private theorem h88_89 : Mixed 55339 55340 := r55339
private theorem h89_90 : Mixed 55340 55343 := g55339
private theorem h88_90 : Mixed 55339 55343 := mixed_join (b:=55340) h88_89 h89_90
private theorem h87_90 : Mixed 55338 55343 := mixed_join (b:=55339) h87_88 h88_90
private theorem h84_90 : Mixed 55333 55343 := mixed_join (b:=55338) h84_87 h87_90
private theorem h90_91 : Mixed 55343 55344 := r55343
private theorem h91_92 : Mixed 55344 55351 := g55343
private theorem h92_93 : Mixed 55351 55352 := r55351
private theorem h91_93 : Mixed 55344 55352 := mixed_join (b:=55351) h91_92 h92_93
private theorem h90_93 : Mixed 55343 55352 := mixed_join (b:=55344) h90_91 h91_93
private theorem h93_94 : Mixed 55352 55373 := g55351
private theorem h94_95 : Mixed 55373 55374 := r55373
private theorem h95_96 : Mixed 55374 55381 := g55373
private theorem h94_96 : Mixed 55373 55381 := mixed_join (b:=55374) h94_95 h95_96
private theorem h93_96 : Mixed 55352 55381 := mixed_join (b:=55373) h93_94 h94_96
private theorem h90_96 : Mixed 55343 55381 := mixed_join (b:=55352) h90_93 h93_96
private theorem h84_96 : Mixed 55333 55381 := mixed_join (b:=55343) h84_90 h90_96
private theorem h72_96 : Mixed 55243 55381 := mixed_join (b:=55333) h72_84 h84_96
private theorem h48_96 : Mixed 55109 55381 := mixed_join (b:=55243) h48_72 h72_96
private theorem h0_96 : Mixed 54833 55381 := mixed_join (b:=55109) h0_48 h48_96
public theorem rows : Mixed 54833 55381 := h0_96
end ButheNumeric.Rect.RectGroup118
