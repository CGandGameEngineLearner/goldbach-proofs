module
public import RectOps
import WordEvaluation
import WordPrefix128
namespace ButheNumeric.Rect.RectGroup087
private theorem s38873x0_1 : Sum (candidate 38873) 1 192 (-1409) := checked (by decide +kernel)
private theorem s38873x1_2 : Sum (candidate 38873) 193 19 369 := checked (by decide +kernel)
private theorem s38873x0_2 : Sum (candidate 38873) 1 211 (-1040) := join (a:=1) (n:=192) (m:=19) (z:=(-1409)) (w:=369) s38873x0_1 s38873x1_2
private theorem p38873x0_1 : Sum (page 38873) 0 32 23677 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38873x1_2 : Sum (page 38873) 32 32 (-19048) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38873x0_2 : Sum (page 38873) 0 64 4629 := join (a:=0) (n:=32) (m:=32) (z:=23677) (w:=(-19048)) p38873x0_1 p38873x1_2
private theorem p38873x2_3 : Sum (page 38873) 64 32 (-24334) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38873x3_4 : Sum (page 38873) 96 23 34039 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38873x2_4 : Sum (page 38873) 64 55 9705 := join (a:=64) (n:=32) (m:=23) (z:=(-24334)) (w:=34039) p38873x2_3 p38873x3_4
private theorem p38873x0_4 : Sum (page 38873) 0 119 14334 := join (a:=0) (n:=64) (m:=55) (z:=4629) (w:=9705) p38873x0_2 p38873x2_4
private theorem r38873 : Mixed 38873 38874 := rect_one (certify (K:=211) (blocks:=119) (s:=(-1040)) (t:=14334) (by decide +kernel) s38873x0_2 p38873x0_4 (by decide +kernel))
private theorem g38873 : Mixed 38874 38891 := from_sparse (skip_interval (n:=17) (w:=0x2048204a020281006021d880220201810fa02) (by decide +kernel))
private theorem s38891x0_1 : Sum (candidate 38891) 1 192 (-1330) := checked (by decide +kernel)
private theorem s38891x1_2 : Sum (candidate 38891) 193 19 343 := checked (by decide +kernel)
private theorem s38891x0_2 : Sum (candidate 38891) 1 211 (-987) := join (a:=1) (n:=192) (m:=19) (z:=(-1330)) (w:=343) s38891x0_1 s38891x1_2
private theorem p38891x0_1 : Sum (page 38891) 0 32 23628 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38891x1_2 : Sum (page 38891) 32 32 (-19012) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38891x0_2 : Sum (page 38891) 0 64 4616 := join (a:=0) (n:=32) (m:=32) (z:=23628) (w:=(-19012)) p38891x0_1 p38891x1_2
private theorem p38891x2_3 : Sum (page 38891) 64 32 (-24418) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38891x3_4 : Sum (page 38891) 96 23 34083 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38891x2_4 : Sum (page 38891) 64 55 9665 := join (a:=64) (n:=32) (m:=23) (z:=(-24418)) (w:=34083) p38891x2_3 p38891x3_4
private theorem p38891x0_4 : Sum (page 38891) 0 119 14281 := join (a:=0) (n:=64) (m:=55) (z:=4616) (w:=9665) p38891x0_2 p38891x2_4
private theorem r38891 : Mixed 38891 38892 := rect_one (certify (K:=211) (blocks:=119) (s:=(-987)) (t:=14281) (by decide +kernel) s38891x0_2 p38891x0_4 (by decide +kernel))
private theorem g38891 : Mixed 38892 38903 := from_sparse (skip_interval (n:=11) (w:=0x8060403808c210018082604) (by decide +kernel))
private theorem s38903x0_1 : Sum (candidate 38903) 1 192 (-1359) := checked (by decide +kernel)
private theorem s38903x1_2 : Sum (candidate 38903) 193 18 311 := checked (by decide +kernel)
private theorem s38903x0_2 : Sum (candidate 38903) 1 210 (-1048) := join (a:=1) (n:=192) (m:=18) (z:=(-1359)) (w:=311) s38903x0_1 s38903x1_2
private theorem p38903x0_1 : Sum (page 38903) 0 32 23675 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38903x1_2 : Sum (page 38903) 32 32 (-19086) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38903x0_2 : Sum (page 38903) 0 64 4589 := join (a:=0) (n:=32) (m:=32) (z:=23675) (w:=(-19086)) p38903x0_1 p38903x1_2
private theorem p38903x2_3 : Sum (page 38903) 64 32 (-24363) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38903x3_4 : Sum (page 38903) 96 23 34053 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38903x2_4 : Sum (page 38903) 64 55 9690 := join (a:=64) (n:=32) (m:=23) (z:=(-24363)) (w:=34053) p38903x2_3 p38903x3_4
private theorem p38903x0_4 : Sum (page 38903) 0 119 14279 := join (a:=0) (n:=64) (m:=55) (z:=4589) (w:=9690) p38903x0_2 p38903x2_4
private theorem r38903 : Mixed 38903 38904 := rect_one (certify (K:=210) (blocks:=119) (s:=(-1048)) (t:=14279) (by decide +kernel) s38903x0_2 p38903x0_4 (by decide +kernel))
private theorem g38903 : Mixed 38904 38917 := from_sparse (skip_interval (n:=13) (w:=0x4028080613538081a040d8080a08) (by decide +kernel))
private theorem s38917x0_1 : Sum (candidate 38917) 1 192 (-1314) := checked (by decide +kernel)
private theorem s38917x1_2 : Sum (candidate 38917) 193 18 308 := checked (by decide +kernel)
private theorem s38917x0_2 : Sum (candidate 38917) 1 210 (-1006) := join (a:=1) (n:=192) (m:=18) (z:=(-1314)) (w:=308) s38917x0_1 s38917x1_2
private theorem p38917x0_1 : Sum (page 38917) 0 32 23642 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38917x1_2 : Sum (page 38917) 32 32 (-19018) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38917x0_2 : Sum (page 38917) 0 64 4624 := join (a:=0) (n:=32) (m:=32) (z:=23642) (w:=(-19018)) p38917x0_1 p38917x1_2
private theorem p38917x2_3 : Sum (page 38917) 64 32 (-24408) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38917x3_4 : Sum (page 38917) 96 23 34021 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38917x2_4 : Sum (page 38917) 64 55 9613 := join (a:=64) (n:=32) (m:=23) (z:=(-24408)) (w:=34021) p38917x2_3 p38917x3_4
private theorem p38917x0_4 : Sum (page 38917) 0 119 14237 := join (a:=0) (n:=64) (m:=55) (z:=4624) (w:=9613) p38917x0_2 p38917x2_4
private theorem r38917 : Mixed 38917 38918 := rect_one (certify (K:=210) (blocks:=119) (s:=(-1006)) (t:=14237) (by decide +kernel) s38917x0_2 p38917x0_4 (by decide +kernel))
private theorem g38917 : Mixed 38918 38921 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s38921x0_1 : Sum (candidate 38921) 1 192 (-1312) := checked (by decide +kernel)
private theorem s38921x1_2 : Sum (candidate 38921) 193 18 329 := checked (by decide +kernel)
private theorem s38921x0_2 : Sum (candidate 38921) 1 210 (-983) := join (a:=1) (n:=192) (m:=18) (z:=(-1312)) (w:=329) s38921x0_1 s38921x1_2
private theorem p38921x0_1 : Sum (page 38921) 0 32 23609 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38921x1_2 : Sum (page 38921) 32 32 (-19008) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38921x0_2 : Sum (page 38921) 0 64 4601 := join (a:=0) (n:=32) (m:=32) (z:=23609) (w:=(-19008)) p38921x0_1 p38921x1_2
private theorem p38921x2_3 : Sum (page 38921) 64 32 (-24404) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38921x3_4 : Sum (page 38921) 96 23 34017 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38921x2_4 : Sum (page 38921) 64 55 9613 := join (a:=64) (n:=32) (m:=23) (z:=(-24404)) (w:=34017) p38921x2_3 p38921x3_4
private theorem p38921x0_4 : Sum (page 38921) 0 119 14214 := join (a:=0) (n:=64) (m:=55) (z:=4601) (w:=9613) p38921x0_2 p38921x2_4
private theorem r38921 : Mixed 38921 38922 := rect_one (certify (K:=210) (blocks:=119) (s:=(-983)) (t:=14214) (by decide +kernel) s38921x0_2 p38921x0_4 (by decide +kernel))
private theorem g38921 : Mixed 38922 38923 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s38923x0_1 : Sum (candidate 38923) 1 192 (-1318) := checked (by decide +kernel)
private theorem s38923x1_2 : Sum (candidate 38923) 193 18 325 := checked (by decide +kernel)
private theorem s38923x0_2 : Sum (candidate 38923) 1 210 (-993) := join (a:=1) (n:=192) (m:=18) (z:=(-1318)) (w:=325) s38923x0_1 s38923x1_2
private theorem p38923x0_1 : Sum (page 38923) 0 32 23622 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38923x1_2 : Sum (page 38923) 32 32 (-19018) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38923x0_2 : Sum (page 38923) 0 64 4604 := join (a:=0) (n:=32) (m:=32) (z:=23622) (w:=(-19018)) p38923x0_1 p38923x1_2
private theorem p38923x2_3 : Sum (page 38923) 64 32 (-24400) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38923x3_4 : Sum (page 38923) 96 23 34020 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38923x2_4 : Sum (page 38923) 64 55 9620 := join (a:=64) (n:=32) (m:=23) (z:=(-24400)) (w:=34020) p38923x2_3 p38923x3_4
private theorem p38923x0_4 : Sum (page 38923) 0 119 14224 := join (a:=0) (n:=64) (m:=55) (z:=4604) (w:=9620) p38923x0_2 p38923x2_4
private theorem r38923 : Mixed 38923 38924 := rect_one (certify (K:=210) (blocks:=119) (s:=(-993)) (t:=14224) (by decide +kernel) s38923x0_2 p38923x0_4 (by decide +kernel))
private theorem g38923 : Mixed 38924 38933 := from_sparse (skip_interval (n:=9) (w:=0x4018081610038081204) (by decide +kernel))
private theorem s38933x0_1 : Sum (candidate 38933) 1 192 (-1345) := checked (by decide +kernel)
private theorem s38933x1_2 : Sum (candidate 38933) 193 18 367 := checked (by decide +kernel)
private theorem s38933x0_2 : Sum (candidate 38933) 1 210 (-978) := join (a:=1) (n:=192) (m:=18) (z:=(-1345)) (w:=367) s38933x0_1 s38933x1_2
private theorem p38933x0_1 : Sum (page 38933) 0 32 23681 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38933x1_2 : Sum (page 38933) 32 32 (-19119) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38933x0_2 : Sum (page 38933) 0 64 4562 := join (a:=0) (n:=32) (m:=32) (z:=23681) (w:=(-19119)) p38933x0_1 p38933x1_2
private theorem p38933x2_3 : Sum (page 38933) 64 32 (-24349) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38933x3_4 : Sum (page 38933) 96 23 33996 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38933x2_4 : Sum (page 38933) 64 55 9647 := join (a:=64) (n:=32) (m:=23) (z:=(-24349)) (w:=33996) p38933x2_3 p38933x3_4
private theorem p38933x0_4 : Sum (page 38933) 0 119 14209 := join (a:=0) (n:=64) (m:=55) (z:=4562) (w:=9647) p38933x0_2 p38933x2_4
private theorem r38933 : Mixed 38933 38934 := rect_one (certify (K:=210) (blocks:=119) (s:=(-978)) (t:=14209) (by decide +kernel) s38933x0_2 p38933x0_4 (by decide +kernel))
private theorem g38933 : Mixed 38934 38953 := from_sparse (skip_interval (n:=19) (w:=0x201602018102202028801202038102e02018200a02) (by decide +kernel))
private theorem s38953x0_1 : Sum (candidate 38953) 1 192 (-1375) := checked (by decide +kernel)
private theorem s38953x1_2 : Sum (candidate 38953) 193 18 376 := checked (by decide +kernel)
private theorem s38953x0_2 : Sum (candidate 38953) 1 210 (-999) := join (a:=1) (n:=192) (m:=18) (z:=(-1375)) (w:=376) s38953x0_1 s38953x1_2
private theorem p38953x0_1 : Sum (page 38953) 0 32 23683 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38953x1_2 : Sum (page 38953) 32 32 (-19148) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38953x0_2 : Sum (page 38953) 0 64 4535 := join (a:=0) (n:=32) (m:=32) (z:=23683) (w:=(-19148)) p38953x0_1 p38953x1_2
private theorem p38953x2_3 : Sum (page 38953) 64 32 (-24254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38953x3_4 : Sum (page 38953) 96 23 33949 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38953x2_4 : Sum (page 38953) 64 55 9695 := join (a:=64) (n:=32) (m:=23) (z:=(-24254)) (w:=33949) p38953x2_3 p38953x3_4
private theorem p38953x0_4 : Sum (page 38953) 0 119 14230 := join (a:=0) (n:=64) (m:=55) (z:=4535) (w:=9695) p38953x0_2 p38953x2_4
private theorem r38953 : Mixed 38953 38954 := rect_one (certify (K:=210) (blocks:=119) (s:=(-999)) (t:=14230) (by decide +kernel) s38953x0_2 p38953x0_4 (by decide +kernel))
private theorem g38953 : Mixed 38954 38959 := from_sparse (skip_interval (n:=5) (w:=0x2518100602) (by decide +kernel))
private theorem s38959x0_1 : Sum (candidate 38959) 1 192 (-1381) := checked (by decide +kernel)
private theorem s38959x1_2 : Sum (candidate 38959) 193 18 375 := checked (by decide +kernel)
private theorem s38959x0_2 : Sum (candidate 38959) 1 210 (-1006) := join (a:=1) (n:=192) (m:=18) (z:=(-1381)) (w:=375) s38959x0_1 s38959x1_2
private theorem p38959x0_1 : Sum (page 38959) 0 32 23676 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38959x1_2 : Sum (page 38959) 32 32 (-19139) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38959x0_2 : Sum (page 38959) 0 64 4537 := join (a:=0) (n:=32) (m:=32) (z:=23676) (w:=(-19139)) p38959x0_1 p38959x1_2
private theorem p38959x2_3 : Sum (page 38959) 64 32 (-24238) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38959x3_4 : Sum (page 38959) 96 23 33938 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38959x2_4 : Sum (page 38959) 64 55 9700 := join (a:=64) (n:=32) (m:=23) (z:=(-24238)) (w:=33938) p38959x2_3 p38959x3_4
private theorem p38959x0_4 : Sum (page 38959) 0 119 14237 := join (a:=0) (n:=64) (m:=55) (z:=4537) (w:=9700) p38959x0_2 p38959x2_4
private theorem r38959 : Mixed 38959 38960 := rect_one (certify (K:=210) (blocks:=119) (s:=(-1006)) (t:=14237) (by decide +kernel) s38959x0_2 p38959x0_4 (by decide +kernel))
private theorem g38959 : Mixed 38960 38971 := from_sparse (skip_interval (n:=11) (w:=0x80e08018080a0417808a210) (by decide +kernel))
private theorem s38971x0_1 : Sum (candidate 38971) 1 192 (-1466) := checked (by decide +kernel)
private theorem s38971x1_2 : Sum (candidate 38971) 193 18 378 := checked (by decide +kernel)
private theorem s38971x0_2 : Sum (candidate 38971) 1 210 (-1088) := join (a:=1) (n:=192) (m:=18) (z:=(-1466)) (w:=378) s38971x0_1 s38971x1_2
private theorem p38971x0_1 : Sum (page 38971) 0 32 23610 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38971x1_2 : Sum (page 38971) 32 32 (-18987) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38971x0_2 : Sum (page 38971) 0 64 4623 := join (a:=0) (n:=32) (m:=32) (z:=23610) (w:=(-18987)) p38971x0_1 p38971x1_2
private theorem p38971x2_3 : Sum (page 38971) 64 32 (-24260) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38971x3_4 : Sum (page 38971) 96 23 33956 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38971x2_4 : Sum (page 38971) 64 55 9696 := join (a:=64) (n:=32) (m:=23) (z:=(-24260)) (w:=33956) p38971x2_3 p38971x3_4
private theorem p38971x0_4 : Sum (page 38971) 0 119 14319 := join (a:=0) (n:=64) (m:=55) (z:=4623) (w:=9696) p38971x0_2 p38971x2_4
private theorem r38971 : Mixed 38971 38972 := rect_one (certify (K:=210) (blocks:=119) (s:=(-1088)) (t:=14319) (by decide +kernel) s38971x0_2 p38971x0_4 (by decide +kernel))
private theorem g38971 : Mixed 38972 38977 := from_sparse (skip_interval (n:=5) (w:=0x400c8080604) (by decide +kernel))
private theorem s38977x0_1 : Sum (candidate 38977) 1 192 (-1468) := checked (by decide +kernel)
private theorem s38977x1_2 : Sum (candidate 38977) 193 18 393 := checked (by decide +kernel)
private theorem s38977x0_2 : Sum (candidate 38977) 1 210 (-1075) := join (a:=1) (n:=192) (m:=18) (z:=(-1468)) (w:=393) s38977x0_1 s38977x1_2
private theorem p38977x0_1 : Sum (page 38977) 0 32 23617 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38977x1_2 : Sum (page 38977) 32 32 (-18932) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38977x0_2 : Sum (page 38977) 0 64 4685 := join (a:=0) (n:=32) (m:=32) (z:=23617) (w:=(-18932)) p38977x0_1 p38977x1_2
private theorem p38977x2_3 : Sum (page 38977) 64 32 (-24272) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38977x3_4 : Sum (page 38977) 96 23 33893 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38977x2_4 : Sum (page 38977) 64 55 9621 := join (a:=64) (n:=32) (m:=23) (z:=(-24272)) (w:=33893) p38977x2_3 p38977x3_4
private theorem p38977x0_4 : Sum (page 38977) 0 119 14306 := join (a:=0) (n:=64) (m:=55) (z:=4685) (w:=9621) p38977x0_2 p38977x2_4
private theorem r38977 : Mixed 38977 38978 := rect_one (certify (K:=210) (blocks:=119) (s:=(-1075)) (t:=14306) (by decide +kernel) s38977x0_2 p38977x0_4 (by decide +kernel))
private theorem g38977 : Mixed 38978 38993 := from_sparse (skip_interval (n:=15) (w:=0x4006023f8101a02018200e02088101202) (by decide +kernel))
private theorem s38993x0_1 : Sum (candidate 38993) 1 192 (-1484) := checked (by decide +kernel)
private theorem s38993x1_2 : Sum (candidate 38993) 193 18 406 := checked (by decide +kernel)
private theorem s38993x0_2 : Sum (candidate 38993) 1 210 (-1078) := join (a:=1) (n:=192) (m:=18) (z:=(-1484)) (w:=406) s38993x0_1 s38993x1_2
private theorem p38993x0_1 : Sum (page 38993) 0 32 23596 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38993x1_2 : Sum (page 38993) 32 32 (-18947) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38993x0_2 : Sum (page 38993) 0 64 4649 := join (a:=0) (n:=32) (m:=32) (z:=23596) (w:=(-18947)) p38993x0_1 p38993x1_2
private theorem p38993x2_3 : Sum (page 38993) 64 32 (-24280) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38993x3_4 : Sum (page 38993) 96 23 33940 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p38993x2_4 : Sum (page 38993) 64 55 9660 := join (a:=64) (n:=32) (m:=23) (z:=(-24280)) (w:=33940) p38993x2_3 p38993x3_4
private theorem p38993x0_4 : Sum (page 38993) 0 119 14309 := join (a:=0) (n:=64) (m:=55) (z:=4649) (w:=9660) p38993x0_2 p38993x2_4
private theorem r38993 : Mixed 38993 38994 := rect_one (certify (K:=210) (blocks:=119) (s:=(-1078)) (t:=14309) (by decide +kernel) s38993x0_2 p38993x0_4 (by decide +kernel))
private theorem g38993 : Mixed 38994 39019 := from_sparse (skip_interval (n:=25) (w:=0x2058203602068100e02018802602028100602158207602048100a02) (by decide +kernel))
private theorem s39019x0_1 : Sum (candidate 39019) 1 192 (-1314) := checked (by decide +kernel)
private theorem s39019x1_2 : Sum (candidate 39019) 193 18 415 := checked (by decide +kernel)
private theorem s39019x0_2 : Sum (candidate 39019) 1 210 (-899) := join (a:=1) (n:=192) (m:=18) (z:=(-1314)) (w:=415) s39019x0_1 s39019x1_2
private theorem p39019x0_1 : Sum (page 39019) 0 32 23613 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39019x1_2 : Sum (page 39019) 32 32 (-19067) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39019x0_2 : Sum (page 39019) 0 64 4546 := join (a:=0) (n:=32) (m:=32) (z:=23613) (w:=(-19067)) p39019x0_1 p39019x1_2
private theorem p39019x2_3 : Sum (page 39019) 64 32 (-24334) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39019x3_4 : Sum (page 39019) 96 23 33918 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39019x2_4 : Sum (page 39019) 64 55 9584 := join (a:=64) (n:=32) (m:=23) (z:=(-24334)) (w:=33918) p39019x2_3 p39019x3_4
private theorem p39019x0_4 : Sum (page 39019) 0 119 14130 := join (a:=0) (n:=64) (m:=55) (z:=4546) (w:=9584) p39019x0_2 p39019x2_4
private theorem r39019 : Mixed 39019 39020 := rect_one (certify (K:=210) (blocks:=119) (s:=(-899)) (t:=14130) (by decide +kernel) s39019x0_2 p39019x0_4 (by decide +kernel))
private theorem g39019 : Mixed 39020 39023 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s39023x0_1 : Sum (candidate 39023) 1 192 (-1321) := checked (by decide +kernel)
private theorem s39023x1_2 : Sum (candidate 39023) 193 18 437 := checked (by decide +kernel)
private theorem s39023x0_2 : Sum (candidate 39023) 1 210 (-884) := join (a:=1) (n:=192) (m:=18) (z:=(-1321)) (w:=437) s39023x0_1 s39023x1_2
private theorem p39023x0_1 : Sum (page 39023) 0 32 23600 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39023x1_2 : Sum (page 39023) 32 32 (-19078) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39023x0_2 : Sum (page 39023) 0 64 4522 := join (a:=0) (n:=32) (m:=32) (z:=23600) (w:=(-19078)) p39023x0_1 p39023x1_2
private theorem p39023x2_3 : Sum (page 39023) 64 32 (-24330) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39023x3_4 : Sum (page 39023) 96 23 33923 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39023x2_4 : Sum (page 39023) 64 55 9593 := join (a:=64) (n:=32) (m:=23) (z:=(-24330)) (w:=33923) p39023x2_3 p39023x3_4
private theorem p39023x0_4 : Sum (page 39023) 0 119 14115 := join (a:=0) (n:=64) (m:=55) (z:=4522) (w:=9593) p39023x0_2 p39023x2_4
private theorem r39023 : Mixed 39023 39024 := rect_one (certify (K:=210) (blocks:=119) (s:=(-884)) (t:=14115) (by decide +kernel) s39023x0_2 p39023x0_4 (by decide +kernel))
private theorem g39023 : Mixed 39024 39041 := from_sparse (skip_interval (n:=17) (w:=0x8001808ce040280812080b8083e04018083210) (by decide +kernel))
private theorem s39041x0_1 : Sum (candidate 39041) 1 192 (-1366) := checked (by decide +kernel)
private theorem s39041x1_2 : Sum (candidate 39041) 193 18 418 := checked (by decide +kernel)
private theorem s39041x0_2 : Sum (candidate 39041) 1 210 (-948) := join (a:=1) (n:=192) (m:=18) (z:=(-1366)) (w:=418) s39041x0_1 s39041x1_2
private theorem p39041x0_1 : Sum (page 39041) 0 32 23635 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39041x1_2 : Sum (page 39041) 32 32 (-19062) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39041x0_2 : Sum (page 39041) 0 64 4573 := join (a:=0) (n:=32) (m:=32) (z:=23635) (w:=(-19062)) p39041x0_1 p39041x1_2
private theorem p39041x2_3 : Sum (page 39041) 64 32 (-24286) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39041x3_4 : Sum (page 39041) 96 23 33892 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39041x2_4 : Sum (page 39041) 64 55 9606 := join (a:=64) (n:=32) (m:=23) (z:=(-24286)) (w:=33892) p39041x2_3 p39041x3_4
private theorem p39041x0_4 : Sum (page 39041) 0 119 14179 := join (a:=0) (n:=64) (m:=55) (z:=4573) (w:=9606) p39041x0_2 p39041x2_4
private theorem r39041 : Mixed 39041 39042 := rect_one (certify (K:=210) (blocks:=119) (s:=(-948)) (t:=14179) (by decide +kernel) s39041x0_2 p39041x0_4 (by decide +kernel))
private theorem g39041 : Mixed 39042 39043 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s39043x0_1 : Sum (candidate 39043) 1 192 (-1386) := checked (by decide +kernel)
private theorem s39043x1_2 : Sum (candidate 39043) 193 18 414 := checked (by decide +kernel)
private theorem s39043x0_2 : Sum (candidate 39043) 1 210 (-972) := join (a:=1) (n:=192) (m:=18) (z:=(-1386)) (w:=414) s39043x0_1 s39043x1_2
private theorem p39043x0_1 : Sum (page 39043) 0 32 23608 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39043x1_2 : Sum (page 39043) 32 32 (-19064) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39043x0_2 : Sum (page 39043) 0 64 4544 := join (a:=0) (n:=32) (m:=32) (z:=23608) (w:=(-19064)) p39043x0_1 p39043x1_2
private theorem p39043x2_3 : Sum (page 39043) 64 32 (-24254) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39043x3_4 : Sum (page 39043) 96 23 33913 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39043x2_4 : Sum (page 39043) 64 55 9659 := join (a:=64) (n:=32) (m:=23) (z:=(-24254)) (w:=33913) p39043x2_3 p39043x3_4
private theorem p39043x0_4 : Sum (page 39043) 0 119 14203 := join (a:=0) (n:=64) (m:=55) (z:=4544) (w:=9659) p39043x0_2 p39043x2_4
private theorem r39043 : Mixed 39043 39044 := rect_one (certify (K:=210) (blocks:=119) (s:=(-972)) (t:=14203) (by decide +kernel) s39043x0_2 p39043x0_4 (by decide +kernel))
private theorem g39043 : Mixed 39044 39047 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s39047x0_1 : Sum (candidate 39047) 1 192 (-1334) := checked (by decide +kernel)
private theorem s39047x1_2 : Sum (candidate 39047) 193 18 406 := checked (by decide +kernel)
private theorem s39047x0_2 : Sum (candidate 39047) 1 210 (-928) := join (a:=1) (n:=192) (m:=18) (z:=(-1334)) (w:=406) s39047x0_1 s39047x1_2
private theorem p39047x0_1 : Sum (page 39047) 0 32 23541 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39047x1_2 : Sum (page 39047) 32 32 (-19021) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39047x0_2 : Sum (page 39047) 0 64 4520 := join (a:=0) (n:=32) (m:=32) (z:=23541) (w:=(-19021)) p39047x0_1 p39047x1_2
private theorem p39047x2_3 : Sum (page 39047) 64 32 (-24247) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39047x3_4 : Sum (page 39047) 96 23 33886 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39047x2_4 : Sum (page 39047) 64 55 9639 := join (a:=64) (n:=32) (m:=23) (z:=(-24247)) (w:=33886) p39047x2_3 p39047x3_4
private theorem p39047x0_4 : Sum (page 39047) 0 119 14159 := join (a:=0) (n:=64) (m:=55) (z:=4520) (w:=9639) p39047x0_2 p39047x2_4
private theorem r39047 : Mixed 39047 39048 := rect_one (certify (K:=210) (blocks:=119) (s:=(-928)) (t:=14159) (by decide +kernel) s39047x0_2 p39047x0_4 (by decide +kernel))
private theorem g39047 : Mixed 39048 39079 := from_sparse (skip_interval (n:=31) (w:=0x82e040180852202c8083604038080a08018081604458080610028086204048082208) (by decide +kernel))
private theorem s39079x0_1 : Sum (candidate 39079) 1 192 (-1468) := checked (by decide +kernel)
private theorem s39079x1_2 : Sum (candidate 39079) 193 17 325 := checked (by decide +kernel)
private theorem s39079x0_2 : Sum (candidate 39079) 1 209 (-1143) := join (a:=1) (n:=192) (m:=17) (z:=(-1468)) (w:=325) s39079x0_1 s39079x1_2
private theorem p39079x0_1 : Sum (page 39079) 0 32 23596 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39079x1_2 : Sum (page 39079) 32 32 (-18946) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39079x0_2 : Sum (page 39079) 0 64 4650 := join (a:=0) (n:=32) (m:=32) (z:=23596) (w:=(-18946)) p39079x0_1 p39079x1_2
private theorem p39079x2_3 : Sum (page 39079) 64 32 (-24234) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39079x3_4 : Sum (page 39079) 96 23 33895 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39079x2_4 : Sum (page 39079) 64 55 9661 := join (a:=64) (n:=32) (m:=23) (z:=(-24234)) (w:=33895) p39079x2_3 p39079x3_4
private theorem p39079x0_4 : Sum (page 39079) 0 119 14311 := join (a:=0) (n:=64) (m:=55) (z:=4650) (w:=9661) p39079x0_2 p39079x2_4
private theorem r39079 : Mixed 39079 39080 := rect_one (certify (K:=209) (blocks:=119) (s:=(-1143)) (t:=14311) (by decide +kernel) s39079x0_2 p39079x0_4 (by decide +kernel))
private theorem g39079 : Mixed 39080 39089 := from_sparse (skip_interval (n:=9) (w:=0x10048080a043c8080608) (by decide +kernel))
private theorem s39089x0_1 : Sum (candidate 39089) 1 192 (-1398) := checked (by decide +kernel)
private theorem s39089x1_2 : Sum (candidate 39089) 193 17 328 := checked (by decide +kernel)
private theorem s39089x0_2 : Sum (candidate 39089) 1 209 (-1070) := join (a:=1) (n:=192) (m:=17) (z:=(-1398)) (w:=328) s39089x0_1 s39089x1_2
private theorem p39089x0_1 : Sum (page 39089) 0 32 23549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39089x1_2 : Sum (page 39089) 32 32 (-18929) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39089x0_2 : Sum (page 39089) 0 64 4620 := join (a:=0) (n:=32) (m:=32) (z:=23549) (w:=(-18929)) p39089x0_1 p39089x1_2
private theorem p39089x2_3 : Sum (page 39089) 64 32 (-24245) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39089x3_4 : Sum (page 39089) 96 23 33863 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39089x2_4 : Sum (page 39089) 64 55 9618 := join (a:=64) (n:=32) (m:=23) (z:=(-24245)) (w:=33863) p39089x2_3 p39089x3_4
private theorem p39089x0_4 : Sum (page 39089) 0 119 14238 := join (a:=0) (n:=64) (m:=55) (z:=4620) (w:=9618) p39089x0_2 p39089x2_4
private theorem r39089 : Mixed 39089 39090 := rect_one (certify (K:=209) (blocks:=119) (s:=(-1070)) (t:=14238) (by decide +kernel) s39089x0_2 p39089x0_4 (by decide +kernel))
private theorem g39089 : Mixed 39090 39097 := from_sparse (skip_interval (n:=7) (w:=0x200a02018101a02) (by decide +kernel))
private theorem s39097x0_1 : Sum (candidate 39097) 1 192 (-1421) := checked (by decide +kernel)
private theorem s39097x1_2 : Sum (candidate 39097) 193 17 345 := checked (by decide +kernel)
private theorem s39097x0_2 : Sum (candidate 39097) 1 209 (-1076) := join (a:=1) (n:=192) (m:=17) (z:=(-1421)) (w:=345) s39097x0_1 s39097x1_2
private theorem p39097x0_1 : Sum (page 39097) 0 32 23541 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39097x1_2 : Sum (page 39097) 32 32 (-18993) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39097x0_2 : Sum (page 39097) 0 64 4548 := join (a:=0) (n:=32) (m:=32) (z:=23541) (w:=(-18993)) p39097x0_1 p39097x1_2
private theorem p39097x2_3 : Sum (page 39097) 64 32 (-24184) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39097x3_4 : Sum (page 39097) 96 23 33880 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39097x2_4 : Sum (page 39097) 64 55 9696 := join (a:=64) (n:=32) (m:=23) (z:=(-24184)) (w:=33880) p39097x2_3 p39097x3_4
private theorem p39097x0_4 : Sum (page 39097) 0 119 14244 := join (a:=0) (n:=64) (m:=55) (z:=4548) (w:=9696) p39097x0_2 p39097x2_4
private theorem r39097 : Mixed 39097 39098 := rect_one (certify (K:=209) (blocks:=119) (s:=(-1076)) (t:=14244) (by decide +kernel) s39097x0_2 p39097x0_4 (by decide +kernel))
private theorem g39097 : Mixed 39098 39103 := from_sparse (skip_interval (n:=5) (w:=0x21e8100602) (by decide +kernel))
private theorem s39103x0_1 : Sum (candidate 39103) 1 192 (-1334) := checked (by decide +kernel)
private theorem s39103x1_2 : Sum (candidate 39103) 193 17 353 := checked (by decide +kernel)
private theorem s39103x0_2 : Sum (candidate 39103) 1 209 (-981) := join (a:=1) (n:=192) (m:=17) (z:=(-1334)) (w:=353) s39103x0_1 s39103x1_2
private theorem p39103x0_1 : Sum (page 39103) 0 32 23513 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39103x1_2 : Sum (page 39103) 32 32 (-19079) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39103x0_2 : Sum (page 39103) 0 64 4434 := join (a:=0) (n:=32) (m:=32) (z:=23513) (w:=(-19079)) p39103x0_1 p39103x1_2
private theorem p39103x2_3 : Sum (page 39103) 64 32 (-24156) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39103x3_4 : Sum (page 39103) 96 23 33871 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39103x2_4 : Sum (page 39103) 64 55 9715 := join (a:=64) (n:=32) (m:=23) (z:=(-24156)) (w:=33871) p39103x2_3 p39103x3_4
private theorem p39103x0_4 : Sum (page 39103) 0 119 14149 := join (a:=0) (n:=64) (m:=55) (z:=4434) (w:=9715) p39103x0_2 p39103x2_4
private theorem r39103 : Mixed 39103 39104 := rect_one (certify (K:=209) (blocks:=119) (s:=(-981)) (t:=14149) (by decide +kernel) s39103x0_2 p39103x0_4 (by decide +kernel))
private theorem g39103 : Mixed 39104 39107 := from_sparse (skip_interval (n:=3) (w:=0x81240) (by decide +kernel))
private theorem s39107x0_1 : Sum (candidate 39107) 1 192 (-1372) := checked (by decide +kernel)
private theorem s39107x1_2 : Sum (candidate 39107) 193 17 344 := checked (by decide +kernel)
private theorem s39107x0_2 : Sum (candidate 39107) 1 209 (-1028) := join (a:=1) (n:=192) (m:=17) (z:=(-1372)) (w:=344) s39107x0_1 s39107x1_2
private theorem p39107x0_1 : Sum (page 39107) 0 32 23546 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39107x1_2 : Sum (page 39107) 32 32 (-19085) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39107x0_2 : Sum (page 39107) 0 64 4461 := join (a:=0) (n:=32) (m:=32) (z:=23546) (w:=(-19085)) p39107x0_1 p39107x1_2
private theorem p39107x2_3 : Sum (page 39107) 64 32 (-24151) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39107x3_4 : Sum (page 39107) 96 23 33886 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39107x2_4 : Sum (page 39107) 64 55 9735 := join (a:=64) (n:=32) (m:=23) (z:=(-24151)) (w:=33886) p39107x2_3 p39107x3_4
private theorem p39107x0_4 : Sum (page 39107) 0 119 14196 := join (a:=0) (n:=64) (m:=55) (z:=4461) (w:=9735) p39107x0_2 p39107x2_4
private theorem r39107 : Mixed 39107 39108 := rect_one (certify (K:=209) (blocks:=119) (s:=(-1028)) (t:=14196) (by decide +kernel) s39107x0_2 p39107x0_4 (by decide +kernel))
private theorem g39107 : Mixed 39108 39113 := from_sparse (skip_interval (n:=5) (w:=0x8018080e04) (by decide +kernel))
private theorem s39113x0_1 : Sum (candidate 39113) 1 192 (-1395) := checked (by decide +kernel)
private theorem s39113x1_2 : Sum (candidate 39113) 193 17 361 := checked (by decide +kernel)
private theorem s39113x0_2 : Sum (candidate 39113) 1 209 (-1034) := join (a:=1) (n:=192) (m:=17) (z:=(-1395)) (w:=361) s39113x0_1 s39113x1_2
private theorem p39113x0_1 : Sum (page 39113) 0 32 23602 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39113x1_2 : Sum (page 39113) 32 32 (-19057) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39113x0_2 : Sum (page 39113) 0 64 4545 := join (a:=0) (n:=32) (m:=32) (z:=23602) (w:=(-19057)) p39113x0_1 p39113x1_2
private theorem p39113x2_3 : Sum (page 39113) 64 32 (-24188) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39113x3_4 : Sum (page 39113) 96 23 33845 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39113x2_4 : Sum (page 39113) 64 55 9657 := join (a:=64) (n:=32) (m:=23) (z:=(-24188)) (w:=33845) p39113x2_3 p39113x3_4
private theorem p39113x0_4 : Sum (page 39113) 0 119 14202 := join (a:=0) (n:=64) (m:=55) (z:=4545) (w:=9657) p39113x0_2 p39113x2_4
private theorem r39113 : Mixed 39113 39114 := rect_one (certify (K:=209) (blocks:=119) (s:=(-1034)) (t:=14202) (by decide +kernel) s39113x0_2 p39113x0_4 (by decide +kernel))
private theorem g39113 : Mixed 39114 39119 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s39119x0_1 : Sum (candidate 39119) 1 192 (-1395) := checked (by decide +kernel)
private theorem s39119x1_2 : Sum (candidate 39119) 193 17 382 := checked (by decide +kernel)
private theorem s39119x0_2 : Sum (candidate 39119) 1 209 (-1013) := join (a:=1) (n:=192) (m:=17) (z:=(-1395)) (w:=382) s39119x0_1 s39119x1_2
private theorem p39119x0_1 : Sum (page 39119) 0 32 23529 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39119x1_2 : Sum (page 39119) 32 32 (-18978) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39119x0_2 : Sum (page 39119) 0 64 4551 := join (a:=0) (n:=32) (m:=32) (z:=23529) (w:=(-18978)) p39119x0_1 p39119x1_2
private theorem p39119x2_3 : Sum (page 39119) 64 32 (-24187) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39119x3_4 : Sum (page 39119) 96 23 33817 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39119x2_4 : Sum (page 39119) 64 55 9630 := join (a:=64) (n:=32) (m:=23) (z:=(-24187)) (w:=33817) p39119x2_3 p39119x3_4
private theorem p39119x0_4 : Sum (page 39119) 0 119 14181 := join (a:=0) (n:=64) (m:=55) (z:=4551) (w:=9630) p39119x0_2 p39119x2_4
private theorem r39119 : Mixed 39119 39120 := rect_one (certify (K:=209) (blocks:=119) (s:=(-1013)) (t:=14181) (by decide +kernel) s39119x0_2 p39119x0_4 (by decide +kernel))
private theorem g39119 : Mixed 39120 39133 := from_sparse (skip_interval (n:=13) (w:=0x436808060805808fa04508082610) (by decide +kernel))
private theorem s39133x0_1 : Sum (candidate 39133) 1 192 (-1454) := checked (by decide +kernel)
private theorem s39133x1_2 : Sum (candidate 39133) 193 17 425 := checked (by decide +kernel)
private theorem s39133x0_2 : Sum (candidate 39133) 1 209 (-1029) := join (a:=1) (n:=192) (m:=17) (z:=(-1454)) (w:=425) s39133x0_1 s39133x1_2
private theorem p39133x0_1 : Sum (page 39133) 0 32 23491 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39133x1_2 : Sum (page 39133) 32 32 (-18933) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39133x0_2 : Sum (page 39133) 0 64 4558 := join (a:=0) (n:=32) (m:=32) (z:=23491) (w:=(-18933)) p39133x0_1 p39133x1_2
private theorem p39133x2_3 : Sum (page 39133) 64 32 (-24147) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39133x3_4 : Sum (page 39133) 96 23 33786 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39133x2_4 : Sum (page 39133) 64 55 9639 := join (a:=64) (n:=32) (m:=23) (z:=(-24147)) (w:=33786) p39133x2_3 p39133x3_4
private theorem p39133x0_4 : Sum (page 39133) 0 119 14197 := join (a:=0) (n:=64) (m:=55) (z:=4558) (w:=9639) p39133x0_2 p39133x2_4
private theorem r39133 : Mixed 39133 39134 := rect_one (certify (K:=209) (blocks:=119) (s:=(-1029)) (t:=14197) (by decide +kernel) s39133x0_2 p39133x0_4 (by decide +kernel))
private theorem g39133 : Mixed 39134 39139 := from_sparse (skip_interval (n:=5) (w:=0x2038800602) (by decide +kernel))
private theorem s39139x0_1 : Sum (candidate 39139) 1 192 (-1414) := checked (by decide +kernel)
private theorem s39139x1_2 : Sum (candidate 39139) 193 17 426 := checked (by decide +kernel)
private theorem s39139x0_2 : Sum (candidate 39139) 1 209 (-988) := join (a:=1) (n:=192) (m:=17) (z:=(-1414)) (w:=426) s39139x0_1 s39139x1_2
private theorem p39139x0_1 : Sum (page 39139) 0 32 23513 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39139x1_2 : Sum (page 39139) 32 32 (-18964) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39139x0_2 : Sum (page 39139) 0 64 4549 := join (a:=0) (n:=32) (m:=32) (z:=23513) (w:=(-18964)) p39139x0_1 p39139x1_2
private theorem p39139x2_3 : Sum (page 39139) 64 32 (-24162) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39139x3_4 : Sum (page 39139) 96 23 33769 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39139x2_4 : Sum (page 39139) 64 55 9607 := join (a:=64) (n:=32) (m:=23) (z:=(-24162)) (w:=33769) p39139x2_3 p39139x3_4
private theorem p39139x0_4 : Sum (page 39139) 0 119 14156 := join (a:=0) (n:=64) (m:=55) (z:=4549) (w:=9607) p39139x0_2 p39139x2_4
private theorem r39139 : Mixed 39139 39140 := rect_one (certify (K:=209) (blocks:=119) (s:=(-988)) (t:=14156) (by decide +kernel) s39139x0_2 p39139x0_4 (by decide +kernel))
private theorem g39139 : Mixed 39140 39157 := from_sparse (skip_interval (n:=17) (w:=0x4028080610188081604018080a08068081204) (by decide +kernel))
private theorem s39157x0_1 : Sum (candidate 39157) 1 192 (-1472) := checked (by decide +kernel)
private theorem s39157x1_2 : Sum (candidate 39157) 193 17 413 := checked (by decide +kernel)
private theorem s39157x0_2 : Sum (candidate 39157) 1 209 (-1059) := join (a:=1) (n:=192) (m:=17) (z:=(-1472)) (w:=413) s39157x0_1 s39157x1_2
private theorem p39157x0_1 : Sum (page 39157) 0 32 23494 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39157x1_2 : Sum (page 39157) 32 32 (-18883) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39157x0_2 : Sum (page 39157) 0 64 4611 := join (a:=0) (n:=32) (m:=32) (z:=23494) (w:=(-18883)) p39157x0_1 p39157x1_2
private theorem p39157x2_3 : Sum (page 39157) 64 32 (-24178) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39157x3_4 : Sum (page 39157) 96 23 33794 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39157x2_4 : Sum (page 39157) 64 55 9616 := join (a:=64) (n:=32) (m:=23) (z:=(-24178)) (w:=33794) p39157x2_3 p39157x3_4
private theorem p39157x0_4 : Sum (page 39157) 0 119 14227 := join (a:=0) (n:=64) (m:=55) (z:=4611) (w:=9616) p39157x0_2 p39157x2_4
private theorem r39157 : Mixed 39157 39158 := rect_one (certify (K:=209) (blocks:=119) (s:=(-1059)) (t:=14227) (by decide +kernel) s39157x0_2 p39157x0_4 (by decide +kernel))
private theorem g39157 : Mixed 39158 39161 := from_sparse (skip_interval (n:=3) (w:=0x201202) (by decide +kernel))
private theorem s39161x0_1 : Sum (candidate 39161) 1 192 (-1428) := checked (by decide +kernel)
private theorem s39161x1_2 : Sum (candidate 39161) 193 17 410 := checked (by decide +kernel)
private theorem s39161x0_2 : Sum (candidate 39161) 1 209 (-1018) := join (a:=1) (n:=192) (m:=17) (z:=(-1428)) (w:=410) s39161x0_1 s39161x1_2
private theorem p39161x0_1 : Sum (page 39161) 0 32 23549 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39161x1_2 : Sum (page 39161) 32 32 (-18942) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39161x0_2 : Sum (page 39161) 0 64 4607 := join (a:=0) (n:=32) (m:=32) (z:=23549) (w:=(-18942)) p39161x0_1 p39161x1_2
private theorem p39161x2_3 : Sum (page 39161) 64 32 (-24211) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39161x3_4 : Sum (page 39161) 96 23 33790 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39161x2_4 : Sum (page 39161) 64 55 9579 := join (a:=64) (n:=32) (m:=23) (z:=(-24211)) (w:=33790) p39161x2_3 p39161x3_4
private theorem p39161x0_4 : Sum (page 39161) 0 119 14186 := join (a:=0) (n:=64) (m:=55) (z:=4607) (w:=9579) p39161x0_2 p39161x2_4
private theorem r39161 : Mixed 39161 39162 := rect_one (certify (K:=209) (blocks:=119) (s:=(-1018)) (t:=14186) (by decide +kernel) s39161x0_2 p39161x0_4 (by decide +kernel))
private theorem g39161 : Mixed 39162 39163 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s39163x0_1 : Sum (candidate 39163) 1 192 (-1430) := checked (by decide +kernel)
private theorem s39163x1_2 : Sum (candidate 39163) 193 17 409 := checked (by decide +kernel)
private theorem s39163x0_2 : Sum (candidate 39163) 1 209 (-1021) := join (a:=1) (n:=192) (m:=17) (z:=(-1430)) (w:=409) s39163x0_1 s39163x1_2
private theorem p39163x0_1 : Sum (page 39163) 0 32 23574 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39163x1_2 : Sum (page 39163) 32 32 (-18964) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39163x0_2 : Sum (page 39163) 0 64 4610 := join (a:=0) (n:=32) (m:=32) (z:=23574) (w:=(-18964)) p39163x0_1 p39163x1_2
private theorem p39163x2_3 : Sum (page 39163) 64 32 (-24205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39163x3_4 : Sum (page 39163) 96 23 33784 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39163x2_4 : Sum (page 39163) 64 55 9579 := join (a:=64) (n:=32) (m:=23) (z:=(-24205)) (w:=33784) p39163x2_3 p39163x3_4
private theorem p39163x0_4 : Sum (page 39163) 0 119 14189 := join (a:=0) (n:=64) (m:=55) (z:=4610) (w:=9579) p39163x0_2 p39163x2_4
private theorem r39163 : Mixed 39163 39164 := rect_one (certify (K:=209) (blocks:=119) (s:=(-1021)) (t:=14189) (by decide +kernel) s39163x0_2 p39163x0_4 (by decide +kernel))
private theorem g39163 : Mixed 39164 39181 := from_sparse (skip_interval (n:=17) (w:=0x40380836080c8085604018081a991a8080604) (by decide +kernel))
private theorem s39181x0_1 : Sum (candidate 39181) 1 192 (-1293) := checked (by decide +kernel)
private theorem s39181x1_2 : Sum (candidate 39181) 193 17 438 := checked (by decide +kernel)
private theorem s39181x0_2 : Sum (candidate 39181) 1 209 (-855) := join (a:=1) (n:=192) (m:=17) (z:=(-1293)) (w:=438) s39181x0_1 s39181x1_2
private theorem p39181x0_1 : Sum (page 39181) 0 32 23461 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39181x1_2 : Sum (page 39181) 32 32 (-18967) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39181x0_2 : Sum (page 39181) 0 64 4494 := join (a:=0) (n:=32) (m:=32) (z:=23461) (w:=(-18967)) p39181x0_1 p39181x1_2
private theorem p39181x2_3 : Sum (page 39181) 64 32 (-24229) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39181x3_4 : Sum (page 39181) 96 23 33758 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39181x2_4 : Sum (page 39181) 64 55 9529 := join (a:=64) (n:=32) (m:=23) (z:=(-24229)) (w:=33758) p39181x2_3 p39181x3_4
private theorem p39181x0_4 : Sum (page 39181) 0 119 14023 := join (a:=0) (n:=64) (m:=55) (z:=4494) (w:=9529) p39181x0_2 p39181x2_4
private theorem r39181 : Mixed 39181 39182 := rect_one (certify (K:=209) (blocks:=119) (s:=(-855)) (t:=14023) (by decide +kernel) s39181x0_2 p39181x0_4 (by decide +kernel))
private theorem g39181 : Mixed 39182 39191 := from_sparse (skip_interval (n:=9) (w:=0x2018112a02028400602) (by decide +kernel))
private theorem s39191x0_1 : Sum (candidate 39191) 1 192 (-1350) := checked (by decide +kernel)
private theorem s39191x1_2 : Sum (candidate 39191) 193 17 437 := checked (by decide +kernel)
private theorem s39191x0_2 : Sum (candidate 39191) 1 209 (-913) := join (a:=1) (n:=192) (m:=17) (z:=(-1350)) (w:=437) s39191x0_1 s39191x1_2
private theorem p39191x0_1 : Sum (page 39191) 0 32 23483 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39191x1_2 : Sum (page 39191) 32 32 (-18940) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39191x0_2 : Sum (page 39191) 0 64 4543 := join (a:=0) (n:=32) (m:=32) (z:=23483) (w:=(-18940)) p39191x0_1 p39191x1_2
private theorem p39191x2_3 : Sum (page 39191) 64 32 (-24224) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39191x3_4 : Sum (page 39191) 96 23 33762 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39191x2_4 : Sum (page 39191) 64 55 9538 := join (a:=64) (n:=32) (m:=23) (z:=(-24224)) (w:=33762) p39191x2_3 p39191x3_4
private theorem p39191x0_4 : Sum (page 39191) 0 119 14081 := join (a:=0) (n:=64) (m:=55) (z:=4543) (w:=9538) p39191x0_2 p39191x2_4
private theorem r39191 : Mixed 39191 39192 := rect_one (certify (K:=209) (blocks:=119) (s:=(-913)) (t:=14081) (by decide +kernel) s39191x0_2 p39191x0_4 (by decide +kernel))
private theorem g39191 : Mixed 39192 39199 := from_sparse (skip_interval (n:=7) (w:=0x82604048080e08) (by decide +kernel))
private theorem s39199x0_1 : Sum (candidate 39199) 1 192 (-1383) := checked (by decide +kernel)
private theorem s39199x1_2 : Sum (candidate 39199) 193 17 452 := checked (by decide +kernel)
private theorem s39199x0_2 : Sum (candidate 39199) 1 209 (-931) := join (a:=1) (n:=192) (m:=17) (z:=(-1383)) (w:=452) s39199x0_1 s39199x1_2
private theorem p39199x0_1 : Sum (page 39199) 0 32 23499 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39199x1_2 : Sum (page 39199) 32 32 (-18939) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39199x0_2 : Sum (page 39199) 0 64 4560 := join (a:=0) (n:=32) (m:=32) (z:=23499) (w:=(-18939)) p39199x0_1 p39199x1_2
private theorem p39199x2_3 : Sum (page 39199) 64 32 (-24205) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39199x3_4 : Sum (page 39199) 96 23 33744 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39199x2_4 : Sum (page 39199) 64 55 9539 := join (a:=64) (n:=32) (m:=23) (z:=(-24205)) (w:=33744) p39199x2_3 p39199x3_4
private theorem p39199x0_4 : Sum (page 39199) 0 119 14099 := join (a:=0) (n:=64) (m:=55) (z:=4560) (w:=9539) p39199x0_2 p39199x2_4
private theorem r39199 : Mixed 39199 39200 := rect_one (certify (K:=209) (blocks:=119) (s:=(-931)) (t:=14099) (by decide +kernel) s39199x0_2 p39199x0_4 (by decide +kernel))
private theorem g39199 : Mixed 39200 39209 := from_sparse (skip_interval (n:=9) (w:=0x8018080a04628080620) (by decide +kernel))
private theorem s39209x0_1 : Sum (candidate 39209) 1 192 (-1374) := checked (by decide +kernel)
private theorem s39209x1_2 : Sum (candidate 39209) 193 17 464 := checked (by decide +kernel)
private theorem s39209x0_2 : Sum (candidate 39209) 1 209 (-910) := join (a:=1) (n:=192) (m:=17) (z:=(-1374)) (w:=464) s39209x0_1 s39209x1_2
private theorem p39209x0_1 : Sum (page 39209) 0 32 23486 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39209x1_2 : Sum (page 39209) 32 32 (-18947) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39209x0_2 : Sum (page 39209) 0 64 4539 := join (a:=0) (n:=32) (m:=32) (z:=23486) (w:=(-18947)) p39209x0_1 p39209x1_2
private theorem p39209x2_3 : Sum (page 39209) 64 32 (-24193) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39209x3_4 : Sum (page 39209) 96 23 33732 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39209x2_4 : Sum (page 39209) 64 55 9539 := join (a:=64) (n:=32) (m:=23) (z:=(-24193)) (w:=33732) p39209x2_3 p39209x3_4
private theorem p39209x0_4 : Sum (page 39209) 0 119 14078 := join (a:=0) (n:=64) (m:=55) (z:=4539) (w:=9539) p39209x0_2 p39209x2_4
private theorem r39209 : Mixed 39209 39210 := rect_one (certify (K:=209) (blocks:=119) (s:=(-910)) (t:=14078) (by decide +kernel) s39209x0_2 p39209x0_4 (by decide +kernel))
private theorem g39209 : Mixed 39210 39217 := from_sparse (skip_interval (n:=7) (w:=0x400a0204810e202) (by decide +kernel))
private theorem s39217x0_1 : Sum (candidate 39217) 1 192 (-1431) := checked (by decide +kernel)
private theorem s39217x1_2 : Sum (candidate 39217) 193 17 464 := checked (by decide +kernel)
private theorem s39217x0_2 : Sum (candidate 39217) 1 209 (-967) := join (a:=1) (n:=192) (m:=17) (z:=(-1431)) (w:=464) s39217x0_1 s39217x1_2
private theorem p39217x0_1 : Sum (page 39217) 0 32 23491 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39217x1_2 : Sum (page 39217) 32 32 (-18924) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39217x0_2 : Sum (page 39217) 0 64 4567 := join (a:=0) (n:=32) (m:=32) (z:=23491) (w:=(-18924)) p39217x0_1 p39217x1_2
private theorem p39217x2_3 : Sum (page 39217) 64 32 (-24170) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39217x3_4 : Sum (page 39217) 96 23 33738 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39217x2_4 : Sum (page 39217) 64 55 9568 := join (a:=64) (n:=32) (m:=23) (z:=(-24170)) (w:=33738) p39217x2_3 p39217x3_4
private theorem p39217x0_4 : Sum (page 39217) 0 119 14135 := join (a:=0) (n:=64) (m:=55) (z:=4567) (w:=9568) p39217x0_2 p39217x2_4
private theorem r39217 : Mixed 39217 39218 := rect_one (certify (K:=209) (blocks:=119) (s:=(-967)) (t:=14135) (by decide +kernel) s39217x0_2 p39217x0_4 (by decide +kernel))
private theorem g39217 : Mixed 39218 39227 := from_sparse (skip_interval (n:=9) (w:=0x2018207a02038100602) (by decide +kernel))
private theorem s39227x0_1 : Sum (candidate 39227) 1 192 (-1431) := checked (by decide +kernel)
private theorem s39227x1_2 : Sum (candidate 39227) 193 17 459 := checked (by decide +kernel)
private theorem s39227x0_2 : Sum (candidate 39227) 1 209 (-972) := join (a:=1) (n:=192) (m:=17) (z:=(-1431)) (w:=459) s39227x0_1 s39227x1_2
private theorem p39227x0_1 : Sum (page 39227) 0 32 23468 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39227x1_2 : Sum (page 39227) 32 32 (-18951) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39227x0_2 : Sum (page 39227) 0 64 4517 := join (a:=0) (n:=32) (m:=32) (z:=23468) (w:=(-18951)) p39227x0_1 p39227x1_2
private theorem p39227x2_3 : Sum (page 39227) 64 32 (-24100) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39227x3_4 : Sum (page 39227) 96 23 33723 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39227x2_4 : Sum (page 39227) 64 55 9623 := join (a:=64) (n:=32) (m:=23) (z:=(-24100)) (w:=33723) p39227x2_3 p39227x3_4
private theorem p39227x0_4 : Sum (page 39227) 0 119 14140 := join (a:=0) (n:=64) (m:=55) (z:=4517) (w:=9623) p39227x0_2 p39227x2_4
private theorem r39227 : Mixed 39227 39228 := rect_one (certify (K:=209) (blocks:=119) (s:=(-972)) (t:=14140) (by decide +kernel) s39227x0_2 p39227x0_4 (by decide +kernel))
private theorem g39227 : Mixed 39228 39229 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s39229x0_1 : Sum (candidate 39229) 1 192 (-1445) := checked (by decide +kernel)
private theorem s39229x1_2 : Sum (candidate 39229) 193 17 456 := checked (by decide +kernel)
private theorem s39229x0_2 : Sum (candidate 39229) 1 209 (-989) := join (a:=1) (n:=192) (m:=17) (z:=(-1445)) (w:=456) s39229x0_1 s39229x1_2
private theorem p39229x0_1 : Sum (page 39229) 0 32 23508 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39229x1_2 : Sum (page 39229) 32 32 (-18944) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39229x0_2 : Sum (page 39229) 0 64 4564 := join (a:=0) (n:=32) (m:=32) (z:=23508) (w:=(-18944)) p39229x0_1 p39229x1_2
private theorem p39229x2_3 : Sum (page 39229) 64 32 (-24123) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39229x3_4 : Sum (page 39229) 96 23 33716 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39229x2_4 : Sum (page 39229) 64 55 9593 := join (a:=64) (n:=32) (m:=23) (z:=(-24123)) (w:=33716) p39229x2_3 p39229x3_4
private theorem p39229x0_4 : Sum (page 39229) 0 119 14157 := join (a:=0) (n:=64) (m:=55) (z:=4564) (w:=9593) p39229x0_2 p39229x2_4
private theorem r39229 : Mixed 39229 39230 := rect_one (certify (K:=209) (blocks:=119) (s:=(-989)) (t:=14157) (by decide +kernel) s39229x0_2 p39229x0_4 (by decide +kernel))
private theorem g39229 : Mixed 39230 39233 := from_sparse (skip_interval (n:=3) (w:=0x1003602) (by decide +kernel))
private theorem s39233x0_1 : Sum (candidate 39233) 1 192 (-1447) := checked (by decide +kernel)
private theorem s39233x1_2 : Sum (candidate 39233) 193 17 454 := checked (by decide +kernel)
private theorem s39233x0_2 : Sum (candidate 39233) 1 209 (-993) := join (a:=1) (n:=192) (m:=17) (z:=(-1447)) (w:=454) s39233x0_1 s39233x1_2
private theorem p39233x0_1 : Sum (page 39233) 0 32 23446 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39233x1_2 : Sum (page 39233) 32 32 (-18896) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39233x0_2 : Sum (page 39233) 0 64 4550 := join (a:=0) (n:=32) (m:=32) (z:=23446) (w:=(-18896)) p39233x0_1 p39233x1_2
private theorem p39233x2_3 : Sum (page 39233) 64 32 (-24103) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39233x3_4 : Sum (page 39233) 96 23 33714 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39233x2_4 : Sum (page 39233) 64 55 9611 := join (a:=64) (n:=32) (m:=23) (z:=(-24103)) (w:=33714) p39233x2_3 p39233x3_4
private theorem p39233x0_4 : Sum (page 39233) 0 119 14161 := join (a:=0) (n:=64) (m:=55) (z:=4550) (w:=9611) p39233x0_2 p39233x2_4
private theorem r39233 : Mixed 39233 39234 := rect_one (certify (K:=209) (blocks:=119) (s:=(-993)) (t:=14161) (by decide +kernel) s39233x0_2 p39233x0_4 (by decide +kernel))
private theorem g39233 : Mixed 39234 39239 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s39239x0_1 : Sum (candidate 39239) 1 192 (-1520) := checked (by decide +kernel)
private theorem s39239x1_2 : Sum (candidate 39239) 193 17 444 := checked (by decide +kernel)
private theorem s39239x0_2 : Sum (candidate 39239) 1 209 (-1076) := join (a:=1) (n:=192) (m:=17) (z:=(-1520)) (w:=444) s39239x0_1 s39239x1_2
private theorem p39239x0_1 : Sum (page 39239) 0 32 23432 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39239x1_2 : Sum (page 39239) 32 32 (-18830) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39239x0_2 : Sum (page 39239) 0 64 4602 := join (a:=0) (n:=32) (m:=32) (z:=23432) (w:=(-18830)) p39239x0_1 p39239x1_2
private theorem p39239x2_3 : Sum (page 39239) 64 32 (-24049) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39239x3_4 : Sum (page 39239) 96 23 33691 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39239x2_4 : Sum (page 39239) 64 55 9642 := join (a:=64) (n:=32) (m:=23) (z:=(-24049)) (w:=33691) p39239x2_3 p39239x3_4
private theorem p39239x0_4 : Sum (page 39239) 0 119 14244 := join (a:=0) (n:=64) (m:=55) (z:=4602) (w:=9642) p39239x0_2 p39239x2_4
private theorem r39239 : Mixed 39239 39240 := rect_one (certify (K:=209) (blocks:=119) (s:=(-1076)) (t:=14244) (by decide +kernel) s39239x0_2 p39239x0_4 (by decide +kernel))
private theorem g39239 : Mixed 39240 39241 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s39241x0_1 : Sum (candidate 39241) 1 192 (-1535) := checked (by decide +kernel)
private theorem s39241x1_2 : Sum (candidate 39241) 193 17 439 := checked (by decide +kernel)
private theorem s39241x0_2 : Sum (candidate 39241) 1 209 (-1096) := join (a:=1) (n:=192) (m:=17) (z:=(-1535)) (w:=439) s39241x0_1 s39241x1_2
private theorem p39241x0_1 : Sum (page 39241) 0 32 23459 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39241x1_2 : Sum (page 39241) 32 32 (-18854) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39241x0_2 : Sum (page 39241) 0 64 4605 := join (a:=0) (n:=32) (m:=32) (z:=23459) (w:=(-18854)) p39241x0_1 p39241x1_2
private theorem p39241x2_3 : Sum (page 39241) 64 32 (-24052) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39241x3_4 : Sum (page 39241) 96 23 33711 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39241x2_4 : Sum (page 39241) 64 55 9659 := join (a:=64) (n:=32) (m:=23) (z:=(-24052)) (w:=33711) p39241x2_3 p39241x3_4
private theorem p39241x0_4 : Sum (page 39241) 0 119 14264 := join (a:=0) (n:=64) (m:=55) (z:=4605) (w:=9659) p39241x0_2 p39241x2_4
private theorem r39241 : Mixed 39241 39242 := rect_one (certify (K:=209) (blocks:=119) (s:=(-1096)) (t:=14264) (by decide +kernel) s39241x0_2 p39241x0_4 (by decide +kernel))
private theorem g39241 : Mixed 39242 39251 := from_sparse (skip_interval (n:=9) (w:=0x2048401a02028100602) (by decide +kernel))
private theorem s39251x0_1 : Sum (candidate 39251) 1 192 (-1522) := checked (by decide +kernel)
private theorem s39251x1_2 : Sum (candidate 39251) 193 17 439 := checked (by decide +kernel)
private theorem s39251x0_2 : Sum (candidate 39251) 1 209 (-1083) := join (a:=1) (n:=192) (m:=17) (z:=(-1522)) (w:=439) s39251x0_1 s39251x1_2
private theorem p39251x0_1 : Sum (page 39251) 0 32 23413 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39251x1_2 : Sum (page 39251) 32 32 (-18887) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39251x0_2 : Sum (page 39251) 0 64 4526 := join (a:=0) (n:=32) (m:=32) (z:=23413) (w:=(-18887)) p39251x0_1 p39251x1_2
private theorem p39251x2_3 : Sum (page 39251) 64 32 (-24026) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39251x3_4 : Sum (page 39251) 96 23 33751 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39251x2_4 : Sum (page 39251) 64 55 9725 := join (a:=64) (n:=32) (m:=23) (z:=(-24026)) (w:=33751) p39251x2_3 p39251x3_4
private theorem p39251x0_4 : Sum (page 39251) 0 119 14251 := join (a:=0) (n:=64) (m:=55) (z:=4526) (w:=9725) p39251x0_2 p39251x2_4
private theorem r39251 : Mixed 39251 39252 := rect_one (certify (K:=209) (blocks:=119) (s:=(-1083)) (t:=14251) (by decide +kernel) s39251x0_2 p39251x0_4 (by decide +kernel))
private theorem g39251 : Mixed 39252 39293 := from_sparse (skip_interval (n:=41) (w:=0x401808ca0808808a204518081610018080e040c808060856808d604048080a20038080604058084a08018082204) (by decide +kernel))
private theorem s39293x0_1 : Sum (candidate 39293) 1 192 (-1341) := checked (by decide +kernel)
private theorem s39293x1_2 : Sum (candidate 39293) 193 16 356 := checked (by decide +kernel)
private theorem s39293x0_2 : Sum (candidate 39293) 1 208 (-985) := join (a:=1) (n:=192) (m:=16) (z:=(-1341)) (w:=356) s39293x0_1 s39293x1_2
private theorem p39293x0_1 : Sum (page 39293) 0 32 23421 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39293x1_2 : Sum (page 39293) 32 32 (-18801) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39293x0_2 : Sum (page 39293) 0 64 4620 := join (a:=0) (n:=32) (m:=32) (z:=23421) (w:=(-18801)) p39293x0_1 p39293x1_2
private theorem p39293x2_3 : Sum (page 39293) 64 32 (-24194) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39293x3_4 : Sum (page 39293) 96 23 33664 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39293x2_4 : Sum (page 39293) 64 55 9470 := join (a:=64) (n:=32) (m:=23) (z:=(-24194)) (w:=33664) p39293x2_3 p39293x3_4
private theorem p39293x0_4 : Sum (page 39293) 0 119 14090 := join (a:=0) (n:=64) (m:=55) (z:=4620) (w:=9470) p39293x0_2 p39293x2_4
private theorem r39293 : Mixed 39293 39294 := rect_one (certify (K:=208) (blocks:=119) (s:=(-985)) (t:=14090) (by decide +kernel) s39293x0_2 p39293x0_4 (by decide +kernel))
private theorem g39293 : Mixed 39294 39301 := from_sparse (skip_interval (n:=7) (w:=0x101a0201a000a02) (by decide +kernel))
private theorem s39301x0_1 : Sum (candidate 39301) 1 192 (-1312) := checked (by decide +kernel)
private theorem s39301x1_2 : Sum (candidate 39301) 193 16 351 := checked (by decide +kernel)
private theorem s39301x0_2 : Sum (candidate 39301) 1 208 (-961) := join (a:=1) (n:=192) (m:=16) (z:=(-1312)) (w:=351) s39301x0_1 s39301x1_2
private theorem p39301x0_1 : Sum (page 39301) 0 32 23456 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39301x1_2 : Sum (page 39301) 32 32 (-18876) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39301x0_2 : Sum (page 39301) 0 64 4580 := join (a:=0) (n:=32) (m:=32) (z:=23456) (w:=(-18876)) p39301x0_1 p39301x1_2
private theorem p39301x2_3 : Sum (page 39301) 64 32 (-24212) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39301x3_4 : Sum (page 39301) 96 23 33698 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39301x2_4 : Sum (page 39301) 64 55 9486 := join (a:=64) (n:=32) (m:=23) (z:=(-24212)) (w:=33698) p39301x2_3 p39301x3_4
private theorem p39301x0_4 : Sum (page 39301) 0 119 14066 := join (a:=0) (n:=64) (m:=55) (z:=4580) (w:=9486) p39301x0_2 p39301x2_4
private theorem r39301 : Mixed 39301 39302 := rect_one (certify (K:=208) (blocks:=119) (s:=(-961)) (t:=14066) (by decide +kernel) s39301x0_2 p39301x0_4 (by decide +kernel))
private theorem g39301 : Mixed 39302 39313 := from_sparse (skip_interval (n:=11) (w:=0x402602018102e02028201202) (by decide +kernel))
private theorem s39313x0_1 : Sum (candidate 39313) 1 192 (-1270) := checked (by decide +kernel)
private theorem s39313x1_2 : Sum (candidate 39313) 193 16 373 := checked (by decide +kernel)
private theorem s39313x0_2 : Sum (candidate 39313) 1 208 (-897) := join (a:=1) (n:=192) (m:=16) (z:=(-1270)) (w:=373) s39313x0_1 s39313x1_2
private theorem p39313x0_1 : Sum (page 39313) 0 32 23410 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39313x1_2 : Sum (page 39313) 32 32 (-18838) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39313x0_2 : Sum (page 39313) 0 64 4572 := join (a:=0) (n:=32) (m:=32) (z:=23410) (w:=(-18838)) p39313x0_1 p39313x1_2
private theorem p39313x2_3 : Sum (page 39313) 64 32 (-24235) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39313x3_4 : Sum (page 39313) 96 23 33665 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39313x2_4 : Sum (page 39313) 64 55 9430 := join (a:=64) (n:=32) (m:=23) (z:=(-24235)) (w:=33665) p39313x2_3 p39313x3_4
private theorem p39313x0_4 : Sum (page 39313) 0 119 14002 := join (a:=0) (n:=64) (m:=55) (z:=4572) (w:=9430) p39313x0_2 p39313x2_4
private theorem r39313 : Mixed 39313 39314 := rect_one (certify (K:=208) (blocks:=119) (s:=(-897)) (t:=14002) (by decide +kernel) s39313x0_2 p39313x0_4 (by decide +kernel))
private theorem g39313 : Mixed 39314 39317 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s39317x0_1 : Sum (candidate 39317) 1 192 (-1305) := checked (by decide +kernel)
private theorem s39317x1_2 : Sum (candidate 39317) 193 16 373 := checked (by decide +kernel)
private theorem s39317x0_2 : Sum (candidate 39317) 1 208 (-932) := join (a:=1) (n:=192) (m:=16) (z:=(-1305)) (w:=373) s39317x0_1 s39317x1_2
private theorem p39317x0_1 : Sum (page 39317) 0 32 23406 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39317x1_2 : Sum (page 39317) 32 32 (-18861) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39317x0_2 : Sum (page 39317) 0 64 4545 := join (a:=0) (n:=32) (m:=32) (z:=23406) (w:=(-18861)) p39317x0_1 p39317x1_2
private theorem p39317x2_3 : Sum (page 39317) 64 32 (-24189) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39317x3_4 : Sum (page 39317) 96 23 33681 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39317x2_4 : Sum (page 39317) 64 55 9492 := join (a:=64) (n:=32) (m:=23) (z:=(-24189)) (w:=33681) p39317x2_3 p39317x3_4
private theorem p39317x0_4 : Sum (page 39317) 0 119 14037 := join (a:=0) (n:=64) (m:=55) (z:=4545) (w:=9492) p39317x0_2 p39317x2_4
private theorem r39317 : Mixed 39317 39318 := rect_one (certify (K:=208) (blocks:=119) (s:=(-932)) (t:=14037) (by decide +kernel) s39317x0_2 p39317x0_4 (by decide +kernel))
private theorem g39317 : Mixed 39318 39323 := from_sparse (skip_interval (n:=5) (w:=0x2048200e02) (by decide +kernel))
private theorem s39323x0_1 : Sum (candidate 39323) 1 192 (-1259) := checked (by decide +kernel)
private theorem s39323x1_2 : Sum (candidate 39323) 193 16 410 := checked (by decide +kernel)
private theorem s39323x0_2 : Sum (candidate 39323) 1 208 (-849) := join (a:=1) (n:=192) (m:=16) (z:=(-1259)) (w:=410) s39323x0_1 s39323x1_2
private theorem p39323x0_1 : Sum (page 39323) 0 32 23390 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39323x1_2 : Sum (page 39323) 32 32 (-18926) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39323x0_2 : Sum (page 39323) 0 64 4464 := join (a:=0) (n:=32) (m:=32) (z:=23390) (w:=(-18926)) p39323x0_1 p39323x1_2
private theorem p39323x2_3 : Sum (page 39323) 64 32 (-24137) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39323x3_4 : Sum (page 39323) 96 23 33627 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39323x2_4 : Sum (page 39323) 64 55 9490 := join (a:=64) (n:=32) (m:=23) (z:=(-24137)) (w:=33627) p39323x2_3 p39323x3_4
private theorem p39323x0_4 : Sum (page 39323) 0 119 13954 := join (a:=0) (n:=64) (m:=55) (z:=4464) (w:=9490) p39323x0_2 p39323x2_4
private theorem r39323 : Mixed 39323 39324 := rect_one (certify (K:=208) (blocks:=119) (s:=(-849)) (t:=13954) (by decide +kernel) s39323x0_2 p39323x0_4 (by decide +kernel))
private theorem g39323 : Mixed 39324 39341 := from_sparse (skip_interval (n:=17) (w:=0x40d8091608028080604128088620018083204) (by decide +kernel))
private theorem s39341x0_1 : Sum (candidate 39341) 1 192 (-1373) := checked (by decide +kernel)
private theorem s39341x1_2 : Sum (candidate 39341) 193 16 409 := checked (by decide +kernel)
private theorem s39341x0_2 : Sum (candidate 39341) 1 208 (-964) := join (a:=1) (n:=192) (m:=16) (z:=(-1373)) (w:=409) s39341x0_1 s39341x1_2
private theorem p39341x0_1 : Sum (page 39341) 0 32 23420 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39341x1_2 : Sum (page 39341) 32 32 (-18870) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39341x0_2 : Sum (page 39341) 0 64 4550 := join (a:=0) (n:=32) (m:=32) (z:=23420) (w:=(-18870)) p39341x0_1 p39341x1_2
private theorem p39341x2_3 : Sum (page 39341) 64 32 (-24102) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39341x3_4 : Sum (page 39341) 96 23 33621 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39341x2_4 : Sum (page 39341) 64 55 9519 := join (a:=64) (n:=32) (m:=23) (z:=(-24102)) (w:=33621) p39341x2_3 p39341x3_4
private theorem p39341x0_4 : Sum (page 39341) 0 119 14069 := join (a:=0) (n:=64) (m:=55) (z:=4550) (w:=9519) p39341x0_2 p39341x2_4
private theorem r39341 : Mixed 39341 39342 := rect_one (certify (K:=208) (blocks:=119) (s:=(-964)) (t:=14069) (by decide +kernel) s39341x0_2 p39341x0_4 (by decide +kernel))
private theorem g39341 : Mixed 39342 39343 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s39343x0_1 : Sum (candidate 39343) 1 192 (-1376) := checked (by decide +kernel)
private theorem s39343x1_2 : Sum (candidate 39343) 193 16 414 := checked (by decide +kernel)
private theorem s39343x0_2 : Sum (candidate 39343) 1 208 (-962) := join (a:=1) (n:=192) (m:=16) (z:=(-1376)) (w:=414) s39343x0_1 s39343x1_2
private theorem p39343x0_1 : Sum (page 39343) 0 32 23359 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39343x1_2 : Sum (page 39343) 32 32 (-18832) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39343x0_2 : Sum (page 39343) 0 64 4527 := join (a:=0) (n:=32) (m:=32) (z:=23359) (w:=(-18832)) p39343x0_1 p39343x1_2
private theorem p39343x2_3 : Sum (page 39343) 64 32 (-24094) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39343x3_4 : Sum (page 39343) 96 23 33634 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39343x2_4 : Sum (page 39343) 64 55 9540 := join (a:=64) (n:=32) (m:=23) (z:=(-24094)) (w:=33634) p39343x2_3 p39343x3_4
private theorem p39343x0_4 : Sum (page 39343) 0 119 14067 := join (a:=0) (n:=64) (m:=55) (z:=4527) (w:=9540) p39343x0_2 p39343x2_4
private theorem r39343 : Mixed 39343 39344 := rect_one (certify (K:=208) (blocks:=119) (s:=(-962)) (t:=14067) (by decide +kernel) s39343x0_2 p39343x0_4 (by decide +kernel))
private theorem g39343 : Mixed 39344 39359 := from_sparse (skip_interval (n:=15) (w:=0x81204028082e0801808da04188080610) (by decide +kernel))
private theorem s39359x0_1 : Sum (candidate 39359) 1 192 (-1419) := checked (by decide +kernel)
private theorem s39359x1_2 : Sum (candidate 39359) 193 16 409 := checked (by decide +kernel)
private theorem s39359x0_2 : Sum (candidate 39359) 1 208 (-1010) := join (a:=1) (n:=192) (m:=16) (z:=(-1419)) (w:=409) s39359x0_1 s39359x1_2
private theorem p39359x0_1 : Sum (page 39359) 0 32 23430 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39359x1_2 : Sum (page 39359) 32 32 (-18899) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39359x0_2 : Sum (page 39359) 0 64 4531 := join (a:=0) (n:=32) (m:=32) (z:=23430) (w:=(-18899)) p39359x0_1 p39359x1_2
private theorem p39359x2_3 : Sum (page 39359) 64 32 (-24010) := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39359x3_4 : Sum (page 39359) 96 23 33594 := page_batch Pack.Prefix128.uWord_ok Pack.Prefix128.vWord_ok Pack.Prefix128.mask_ok (by decide) (by decide +kernel)
private theorem p39359x2_4 : Sum (page 39359) 64 55 9584 := join (a:=64) (n:=32) (m:=23) (z:=(-24010)) (w:=33594) p39359x2_3 p39359x3_4
private theorem p39359x0_4 : Sum (page 39359) 0 119 14115 := join (a:=0) (n:=64) (m:=55) (z:=4531) (w:=9584) p39359x0_2 p39359x2_4
private theorem r39359 : Mixed 39359 39360 := rect_one (certify (K:=208) (blocks:=119) (s:=(-1010)) (t:=14115) (by decide +kernel) s39359x0_2 p39359x0_4 (by decide +kernel))
private theorem g39359 : Mixed 39360 39367 := from_sparse (skip_interval (n:=7) (w:=0x80a04018080e40) (by decide +kernel))
private theorem h0_1 : Mixed 38873 38874 := r38873
private theorem h1_2 : Mixed 38874 38891 := g38873
private theorem h2_3 : Mixed 38891 38892 := r38891
private theorem h1_3 : Mixed 38874 38892 := mixed_join (b:=38891) h1_2 h2_3
private theorem h0_3 : Mixed 38873 38892 := mixed_join (b:=38874) h0_1 h1_3
private theorem h3_4 : Mixed 38892 38903 := g38891
private theorem h4_5 : Mixed 38903 38904 := r38903
private theorem h5_6 : Mixed 38904 38917 := g38903
private theorem h4_6 : Mixed 38903 38917 := mixed_join (b:=38904) h4_5 h5_6
private theorem h3_6 : Mixed 38892 38917 := mixed_join (b:=38903) h3_4 h4_6
private theorem h0_6 : Mixed 38873 38917 := mixed_join (b:=38892) h0_3 h3_6
private theorem h6_7 : Mixed 38917 38918 := r38917
private theorem h7_8 : Mixed 38918 38921 := g38917
private theorem h8_9 : Mixed 38921 38922 := r38921
private theorem h7_9 : Mixed 38918 38922 := mixed_join (b:=38921) h7_8 h8_9
private theorem h6_9 : Mixed 38917 38922 := mixed_join (b:=38918) h6_7 h7_9
private theorem h9_10 : Mixed 38922 38923 := g38921
private theorem h10_11 : Mixed 38923 38924 := r38923
private theorem h11_12 : Mixed 38924 38933 := g38923
private theorem h10_12 : Mixed 38923 38933 := mixed_join (b:=38924) h10_11 h11_12
private theorem h9_12 : Mixed 38922 38933 := mixed_join (b:=38923) h9_10 h10_12
private theorem h6_12 : Mixed 38917 38933 := mixed_join (b:=38922) h6_9 h9_12
private theorem h0_12 : Mixed 38873 38933 := mixed_join (b:=38917) h0_6 h6_12
private theorem h12_13 : Mixed 38933 38934 := r38933
private theorem h13_14 : Mixed 38934 38953 := g38933
private theorem h14_15 : Mixed 38953 38954 := r38953
private theorem h13_15 : Mixed 38934 38954 := mixed_join (b:=38953) h13_14 h14_15
private theorem h12_15 : Mixed 38933 38954 := mixed_join (b:=38934) h12_13 h13_15
private theorem h15_16 : Mixed 38954 38959 := g38953
private theorem h16_17 : Mixed 38959 38960 := r38959
private theorem h17_18 : Mixed 38960 38971 := g38959
private theorem h16_18 : Mixed 38959 38971 := mixed_join (b:=38960) h16_17 h17_18
private theorem h15_18 : Mixed 38954 38971 := mixed_join (b:=38959) h15_16 h16_18
private theorem h12_18 : Mixed 38933 38971 := mixed_join (b:=38954) h12_15 h15_18
private theorem h18_19 : Mixed 38971 38972 := r38971
private theorem h19_20 : Mixed 38972 38977 := g38971
private theorem h20_21 : Mixed 38977 38978 := r38977
private theorem h19_21 : Mixed 38972 38978 := mixed_join (b:=38977) h19_20 h20_21
private theorem h18_21 : Mixed 38971 38978 := mixed_join (b:=38972) h18_19 h19_21
private theorem h21_22 : Mixed 38978 38993 := g38977
private theorem h22_23 : Mixed 38993 38994 := r38993
private theorem h23_24 : Mixed 38994 39019 := g38993
private theorem h22_24 : Mixed 38993 39019 := mixed_join (b:=38994) h22_23 h23_24
private theorem h21_24 : Mixed 38978 39019 := mixed_join (b:=38993) h21_22 h22_24
private theorem h18_24 : Mixed 38971 39019 := mixed_join (b:=38978) h18_21 h21_24
private theorem h12_24 : Mixed 38933 39019 := mixed_join (b:=38971) h12_18 h18_24
private theorem h0_24 : Mixed 38873 39019 := mixed_join (b:=38933) h0_12 h12_24
private theorem h24_25 : Mixed 39019 39020 := r39019
private theorem h25_26 : Mixed 39020 39023 := g39019
private theorem h26_27 : Mixed 39023 39024 := r39023
private theorem h25_27 : Mixed 39020 39024 := mixed_join (b:=39023) h25_26 h26_27
private theorem h24_27 : Mixed 39019 39024 := mixed_join (b:=39020) h24_25 h25_27
private theorem h27_28 : Mixed 39024 39041 := g39023
private theorem h28_29 : Mixed 39041 39042 := r39041
private theorem h29_30 : Mixed 39042 39043 := g39041
private theorem h28_30 : Mixed 39041 39043 := mixed_join (b:=39042) h28_29 h29_30
private theorem h27_30 : Mixed 39024 39043 := mixed_join (b:=39041) h27_28 h28_30
private theorem h24_30 : Mixed 39019 39043 := mixed_join (b:=39024) h24_27 h27_30
private theorem h30_31 : Mixed 39043 39044 := r39043
private theorem h31_32 : Mixed 39044 39047 := g39043
private theorem h32_33 : Mixed 39047 39048 := r39047
private theorem h31_33 : Mixed 39044 39048 := mixed_join (b:=39047) h31_32 h32_33
private theorem h30_33 : Mixed 39043 39048 := mixed_join (b:=39044) h30_31 h31_33
private theorem h33_34 : Mixed 39048 39079 := g39047
private theorem h34_35 : Mixed 39079 39080 := r39079
private theorem h35_36 : Mixed 39080 39089 := g39079
private theorem h34_36 : Mixed 39079 39089 := mixed_join (b:=39080) h34_35 h35_36
private theorem h33_36 : Mixed 39048 39089 := mixed_join (b:=39079) h33_34 h34_36
private theorem h30_36 : Mixed 39043 39089 := mixed_join (b:=39048) h30_33 h33_36
private theorem h24_36 : Mixed 39019 39089 := mixed_join (b:=39043) h24_30 h30_36
private theorem h36_37 : Mixed 39089 39090 := r39089
private theorem h37_38 : Mixed 39090 39097 := g39089
private theorem h38_39 : Mixed 39097 39098 := r39097
private theorem h37_39 : Mixed 39090 39098 := mixed_join (b:=39097) h37_38 h38_39
private theorem h36_39 : Mixed 39089 39098 := mixed_join (b:=39090) h36_37 h37_39
private theorem h39_40 : Mixed 39098 39103 := g39097
private theorem h40_41 : Mixed 39103 39104 := r39103
private theorem h41_42 : Mixed 39104 39107 := g39103
private theorem h40_42 : Mixed 39103 39107 := mixed_join (b:=39104) h40_41 h41_42
private theorem h39_42 : Mixed 39098 39107 := mixed_join (b:=39103) h39_40 h40_42
private theorem h36_42 : Mixed 39089 39107 := mixed_join (b:=39098) h36_39 h39_42
private theorem h42_43 : Mixed 39107 39108 := r39107
private theorem h43_44 : Mixed 39108 39113 := g39107
private theorem h44_45 : Mixed 39113 39114 := r39113
private theorem h43_45 : Mixed 39108 39114 := mixed_join (b:=39113) h43_44 h44_45
private theorem h42_45 : Mixed 39107 39114 := mixed_join (b:=39108) h42_43 h43_45
private theorem h45_46 : Mixed 39114 39119 := g39113
private theorem h46_47 : Mixed 39119 39120 := r39119
private theorem h47_48 : Mixed 39120 39133 := g39119
private theorem h46_48 : Mixed 39119 39133 := mixed_join (b:=39120) h46_47 h47_48
private theorem h45_48 : Mixed 39114 39133 := mixed_join (b:=39119) h45_46 h46_48
private theorem h42_48 : Mixed 39107 39133 := mixed_join (b:=39114) h42_45 h45_48
private theorem h36_48 : Mixed 39089 39133 := mixed_join (b:=39107) h36_42 h42_48
private theorem h24_48 : Mixed 39019 39133 := mixed_join (b:=39089) h24_36 h36_48
private theorem h0_48 : Mixed 38873 39133 := mixed_join (b:=39019) h0_24 h24_48
private theorem h48_49 : Mixed 39133 39134 := r39133
private theorem h49_50 : Mixed 39134 39139 := g39133
private theorem h50_51 : Mixed 39139 39140 := r39139
private theorem h49_51 : Mixed 39134 39140 := mixed_join (b:=39139) h49_50 h50_51
private theorem h48_51 : Mixed 39133 39140 := mixed_join (b:=39134) h48_49 h49_51
private theorem h51_52 : Mixed 39140 39157 := g39139
private theorem h52_53 : Mixed 39157 39158 := r39157
private theorem h53_54 : Mixed 39158 39161 := g39157
private theorem h52_54 : Mixed 39157 39161 := mixed_join (b:=39158) h52_53 h53_54
private theorem h51_54 : Mixed 39140 39161 := mixed_join (b:=39157) h51_52 h52_54
private theorem h48_54 : Mixed 39133 39161 := mixed_join (b:=39140) h48_51 h51_54
private theorem h54_55 : Mixed 39161 39162 := r39161
private theorem h55_56 : Mixed 39162 39163 := g39161
private theorem h56_57 : Mixed 39163 39164 := r39163
private theorem h55_57 : Mixed 39162 39164 := mixed_join (b:=39163) h55_56 h56_57
private theorem h54_57 : Mixed 39161 39164 := mixed_join (b:=39162) h54_55 h55_57
private theorem h57_58 : Mixed 39164 39181 := g39163
private theorem h58_59 : Mixed 39181 39182 := r39181
private theorem h59_60 : Mixed 39182 39191 := g39181
private theorem h58_60 : Mixed 39181 39191 := mixed_join (b:=39182) h58_59 h59_60
private theorem h57_60 : Mixed 39164 39191 := mixed_join (b:=39181) h57_58 h58_60
private theorem h54_60 : Mixed 39161 39191 := mixed_join (b:=39164) h54_57 h57_60
private theorem h48_60 : Mixed 39133 39191 := mixed_join (b:=39161) h48_54 h54_60
private theorem h60_61 : Mixed 39191 39192 := r39191
private theorem h61_62 : Mixed 39192 39199 := g39191
private theorem h62_63 : Mixed 39199 39200 := r39199
private theorem h61_63 : Mixed 39192 39200 := mixed_join (b:=39199) h61_62 h62_63
private theorem h60_63 : Mixed 39191 39200 := mixed_join (b:=39192) h60_61 h61_63
private theorem h63_64 : Mixed 39200 39209 := g39199
private theorem h64_65 : Mixed 39209 39210 := r39209
private theorem h65_66 : Mixed 39210 39217 := g39209
private theorem h64_66 : Mixed 39209 39217 := mixed_join (b:=39210) h64_65 h65_66
private theorem h63_66 : Mixed 39200 39217 := mixed_join (b:=39209) h63_64 h64_66
private theorem h60_66 : Mixed 39191 39217 := mixed_join (b:=39200) h60_63 h63_66
private theorem h66_67 : Mixed 39217 39218 := r39217
private theorem h67_68 : Mixed 39218 39227 := g39217
private theorem h68_69 : Mixed 39227 39228 := r39227
private theorem h67_69 : Mixed 39218 39228 := mixed_join (b:=39227) h67_68 h68_69
private theorem h66_69 : Mixed 39217 39228 := mixed_join (b:=39218) h66_67 h67_69
private theorem h69_70 : Mixed 39228 39229 := g39227
private theorem h70_71 : Mixed 39229 39230 := r39229
private theorem h71_72 : Mixed 39230 39233 := g39229
private theorem h70_72 : Mixed 39229 39233 := mixed_join (b:=39230) h70_71 h71_72
private theorem h69_72 : Mixed 39228 39233 := mixed_join (b:=39229) h69_70 h70_72
private theorem h66_72 : Mixed 39217 39233 := mixed_join (b:=39228) h66_69 h69_72
private theorem h60_72 : Mixed 39191 39233 := mixed_join (b:=39217) h60_66 h66_72
private theorem h48_72 : Mixed 39133 39233 := mixed_join (b:=39191) h48_60 h60_72
private theorem h72_73 : Mixed 39233 39234 := r39233
private theorem h73_74 : Mixed 39234 39239 := g39233
private theorem h74_75 : Mixed 39239 39240 := r39239
private theorem h73_75 : Mixed 39234 39240 := mixed_join (b:=39239) h73_74 h74_75
private theorem h72_75 : Mixed 39233 39240 := mixed_join (b:=39234) h72_73 h73_75
private theorem h75_76 : Mixed 39240 39241 := g39239
private theorem h76_77 : Mixed 39241 39242 := r39241
private theorem h77_78 : Mixed 39242 39251 := g39241
private theorem h76_78 : Mixed 39241 39251 := mixed_join (b:=39242) h76_77 h77_78
private theorem h75_78 : Mixed 39240 39251 := mixed_join (b:=39241) h75_76 h76_78
private theorem h72_78 : Mixed 39233 39251 := mixed_join (b:=39240) h72_75 h75_78
private theorem h78_79 : Mixed 39251 39252 := r39251
private theorem h79_80 : Mixed 39252 39293 := g39251
private theorem h80_81 : Mixed 39293 39294 := r39293
private theorem h79_81 : Mixed 39252 39294 := mixed_join (b:=39293) h79_80 h80_81
private theorem h78_81 : Mixed 39251 39294 := mixed_join (b:=39252) h78_79 h79_81
private theorem h81_82 : Mixed 39294 39301 := g39293
private theorem h82_83 : Mixed 39301 39302 := r39301
private theorem h83_84 : Mixed 39302 39313 := g39301
private theorem h82_84 : Mixed 39301 39313 := mixed_join (b:=39302) h82_83 h83_84
private theorem h81_84 : Mixed 39294 39313 := mixed_join (b:=39301) h81_82 h82_84
private theorem h78_84 : Mixed 39251 39313 := mixed_join (b:=39294) h78_81 h81_84
private theorem h72_84 : Mixed 39233 39313 := mixed_join (b:=39251) h72_78 h78_84
private theorem h84_85 : Mixed 39313 39314 := r39313
private theorem h85_86 : Mixed 39314 39317 := g39313
private theorem h86_87 : Mixed 39317 39318 := r39317
private theorem h85_87 : Mixed 39314 39318 := mixed_join (b:=39317) h85_86 h86_87
private theorem h84_87 : Mixed 39313 39318 := mixed_join (b:=39314) h84_85 h85_87
private theorem h87_88 : Mixed 39318 39323 := g39317
private theorem h88_89 : Mixed 39323 39324 := r39323
private theorem h89_90 : Mixed 39324 39341 := g39323
private theorem h88_90 : Mixed 39323 39341 := mixed_join (b:=39324) h88_89 h89_90
private theorem h87_90 : Mixed 39318 39341 := mixed_join (b:=39323) h87_88 h88_90
private theorem h84_90 : Mixed 39313 39341 := mixed_join (b:=39318) h84_87 h87_90
private theorem h90_91 : Mixed 39341 39342 := r39341
private theorem h91_92 : Mixed 39342 39343 := g39341
private theorem h92_93 : Mixed 39343 39344 := r39343
private theorem h91_93 : Mixed 39342 39344 := mixed_join (b:=39343) h91_92 h92_93
private theorem h90_93 : Mixed 39341 39344 := mixed_join (b:=39342) h90_91 h91_93
private theorem h93_94 : Mixed 39344 39359 := g39343
private theorem h94_95 : Mixed 39359 39360 := r39359
private theorem h95_96 : Mixed 39360 39367 := g39359
private theorem h94_96 : Mixed 39359 39367 := mixed_join (b:=39360) h94_95 h95_96
private theorem h93_96 : Mixed 39344 39367 := mixed_join (b:=39359) h93_94 h94_96
private theorem h90_96 : Mixed 39341 39367 := mixed_join (b:=39344) h90_93 h93_96
private theorem h84_96 : Mixed 39313 39367 := mixed_join (b:=39341) h84_90 h90_96
private theorem h72_96 : Mixed 39233 39367 := mixed_join (b:=39313) h72_84 h84_96
private theorem h48_96 : Mixed 39133 39367 := mixed_join (b:=39233) h48_72 h72_96
private theorem h0_96 : Mixed 38873 39367 := mixed_join (b:=39133) h0_48 h48_96
public theorem rows : Mixed 38873 39367 := h0_96
end ButheNumeric.Rect.RectGroup087
