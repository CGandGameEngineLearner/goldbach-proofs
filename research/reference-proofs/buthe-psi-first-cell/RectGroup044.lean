module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup044
private theorem s17891x0_1 : Sum (candidate 17891) 1 192 208 := checked (by decide +kernel)
private theorem s17891x1_2 : Sum (candidate 17891) 193 118 (-745) := checked (by decide +kernel)
private theorem s17891x0_2 : Sum (candidate 17891) 1 310 (-537) := join (a:=1) (n:=192) (m:=118) (z:=208) (w:=(-745)) s17891x0_1 s17891x1_2
private theorem p17891x0_1 : Sum (page 17891) 0 32 51442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17891x1_2 : Sum (page 17891) 32 32 (-41479) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17891x2_3 : Sum (page 17891) 64 32 (-53004) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17891x1_3 : Sum (page 17891) 32 64 (-94483) := join (a:=32) (n:=32) (m:=32) (z:=(-41479)) (w:=(-53004)) p17891x1_2 p17891x2_3
private theorem p17891x0_3 : Sum (page 17891) 0 96 (-43041) := join (a:=0) (n:=32) (m:=64) (z:=51442) (w:=(-94483)) p17891x0_1 p17891x1_3
private theorem p17891x3_4 : Sum (page 17891) 96 32 37631 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17891x4_5 : Sum (page 17891) 128 32 5545 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17891x5_6 : Sum (page 17891) 160 16 20243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17891x4_6 : Sum (page 17891) 128 48 25788 := join (a:=128) (n:=32) (m:=16) (z:=5545) (w:=20243) p17891x4_5 p17891x5_6
private theorem p17891x3_6 : Sum (page 17891) 96 80 63419 := join (a:=96) (n:=32) (m:=48) (z:=37631) (w:=25788) p17891x3_4 p17891x4_6
private theorem p17891x0_6 : Sum (page 17891) 0 176 20378 := join (a:=0) (n:=96) (m:=80) (z:=(-43041)) (w:=63419) p17891x0_3 p17891x3_6
private theorem r17891 : Mixed 17891 17892 := rect_one (certify (K:=310) (blocks:=176) (s:=(-537)) (t:=20378) (by decide +kernel) s17891x0_2 p17891x0_6 (by decide +kernel))
private theorem g17891 : Mixed 17892 17903 := from_sparse (skip_interval (n:=11) (w:=0x8a204038081608018083a04) (by decide +kernel))
private theorem s17903x0_1 : Sum (candidate 17903) 1 192 117 := checked (by decide +kernel)
private theorem s17903x1_2 : Sum (candidate 17903) 193 117 (-845) := checked (by decide +kernel)
private theorem s17903x0_2 : Sum (candidate 17903) 1 309 (-728) := join (a:=1) (n:=192) (m:=117) (z:=117) (w:=(-845)) s17903x0_1 s17903x1_2
private theorem p17903x0_1 : Sum (page 17903) 0 32 51415 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17903x1_2 : Sum (page 17903) 32 32 (-41387) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17903x2_3 : Sum (page 17903) 64 32 (-52948) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17903x1_3 : Sum (page 17903) 32 64 (-94335) := join (a:=32) (n:=32) (m:=32) (z:=(-41387)) (w:=(-52948)) p17903x1_2 p17903x2_3
private theorem p17903x0_3 : Sum (page 17903) 0 96 (-42920) := join (a:=0) (n:=32) (m:=64) (z:=51415) (w:=(-94335)) p17903x0_1 p17903x1_3
private theorem p17903x3_4 : Sum (page 17903) 96 32 37514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17903x4_5 : Sum (page 17903) 128 32 5594 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17903x5_6 : Sum (page 17903) 160 16 20317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17903x4_6 : Sum (page 17903) 128 48 25911 := join (a:=128) (n:=32) (m:=16) (z:=5594) (w:=20317) p17903x4_5 p17903x5_6
private theorem p17903x3_6 : Sum (page 17903) 96 80 63425 := join (a:=96) (n:=32) (m:=48) (z:=37514) (w:=25911) p17903x3_4 p17903x4_6
private theorem p17903x0_6 : Sum (page 17903) 0 176 20505 := join (a:=0) (n:=96) (m:=80) (z:=(-42920)) (w:=63425) p17903x0_3 p17903x3_6
private theorem r17903 : Mixed 17903 17904 := rect_one (certify (K:=309) (blocks:=176) (s:=(-728)) (t:=20505) (by decide +kernel) s17903x0_2 p17903x0_6 (by decide +kernel))
private theorem g17903 : Mixed 17904 17909 := from_sparse (skip_interval (n:=5) (w:=0x4018080a10) (by decide +kernel))
private theorem s17909x0_1 : Sum (candidate 17909) 1 192 199 := checked (by decide +kernel)
private theorem s17909x1_2 : Sum (candidate 17909) 193 117 (-805) := checked (by decide +kernel)
private theorem s17909x0_2 : Sum (candidate 17909) 1 309 (-606) := join (a:=1) (n:=192) (m:=117) (z:=199) (w:=(-805)) s17909x0_1 s17909x1_2
private theorem p17909x0_1 : Sum (page 17909) 0 32 51397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17909x1_2 : Sum (page 17909) 32 32 (-41488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17909x2_3 : Sum (page 17909) 64 32 (-52859) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17909x1_3 : Sum (page 17909) 32 64 (-94347) := join (a:=32) (n:=32) (m:=32) (z:=(-41488)) (w:=(-52859)) p17909x1_2 p17909x2_3
private theorem p17909x0_3 : Sum (page 17909) 0 96 (-42950) := join (a:=0) (n:=32) (m:=64) (z:=51397) (w:=(-94347)) p17909x0_1 p17909x1_3
private theorem p17909x3_4 : Sum (page 17909) 96 32 37517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17909x4_5 : Sum (page 17909) 128 32 5522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17909x5_6 : Sum (page 17909) 160 16 20294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17909x4_6 : Sum (page 17909) 128 48 25816 := join (a:=128) (n:=32) (m:=16) (z:=5522) (w:=20294) p17909x4_5 p17909x5_6
private theorem p17909x3_6 : Sum (page 17909) 96 80 63333 := join (a:=96) (n:=32) (m:=48) (z:=37517) (w:=25816) p17909x3_4 p17909x4_6
private theorem p17909x0_6 : Sum (page 17909) 0 176 20383 := join (a:=0) (n:=96) (m:=80) (z:=(-42950)) (w:=63333) p17909x0_3 p17909x3_6
private theorem r17909 : Mixed 17909 17910 := rect_one (certify (K:=309) (blocks:=176) (s:=(-606)) (t:=20383) (by decide +kernel) s17909x0_2 p17909x0_6 (by decide +kernel))
private theorem g17909 : Mixed 17910 17911 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s17911x0_1 : Sum (candidate 17911) 1 192 205 := checked (by decide +kernel)
private theorem s17911x1_2 : Sum (candidate 17911) 193 117 (-825) := checked (by decide +kernel)
private theorem s17911x0_2 : Sum (candidate 17911) 1 309 (-620) := join (a:=1) (n:=192) (m:=117) (z:=205) (w:=(-825)) s17911x0_1 s17911x1_2
private theorem p17911x0_1 : Sum (page 17911) 0 32 51383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17911x1_2 : Sum (page 17911) 32 32 (-41397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17911x2_3 : Sum (page 17911) 64 32 (-52832) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17911x1_3 : Sum (page 17911) 32 64 (-94229) := join (a:=32) (n:=32) (m:=32) (z:=(-41397)) (w:=(-52832)) p17911x1_2 p17911x2_3
private theorem p17911x0_3 : Sum (page 17911) 0 96 (-42846) := join (a:=0) (n:=32) (m:=64) (z:=51383) (w:=(-94229)) p17911x0_1 p17911x1_3
private theorem p17911x3_4 : Sum (page 17911) 96 32 37463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17911x4_5 : Sum (page 17911) 128 32 5515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17911x5_6 : Sum (page 17911) 160 16 20265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17911x4_6 : Sum (page 17911) 128 48 25780 := join (a:=128) (n:=32) (m:=16) (z:=5515) (w:=20265) p17911x4_5 p17911x5_6
private theorem p17911x3_6 : Sum (page 17911) 96 80 63243 := join (a:=96) (n:=32) (m:=48) (z:=37463) (w:=25780) p17911x3_4 p17911x4_6
private theorem p17911x0_6 : Sum (page 17911) 0 176 20397 := join (a:=0) (n:=96) (m:=80) (z:=(-42846)) (w:=63243) p17911x0_3 p17911x3_6
private theorem r17911 : Mixed 17911 17912 := rect_one (certify (K:=309) (blocks:=176) (s:=(-620)) (t:=20397) (by decide +kernel) s17911x0_2 p17911x0_6 (by decide +kernel))
private theorem g17911 : Mixed 17912 17921 := from_sparse (skip_interval (n:=9) (w:=0x23048082604028080608) (by decide +kernel))
private theorem s17921x0_1 : Sum (candidate 17921) 1 192 219 := checked (by decide +kernel)
private theorem s17921x1_2 : Sum (candidate 17921) 193 117 (-794) := checked (by decide +kernel)
private theorem s17921x0_2 : Sum (candidate 17921) 1 309 (-575) := join (a:=1) (n:=192) (m:=117) (z:=219) (w:=(-794)) s17921x0_1 s17921x1_2
private theorem p17921x0_1 : Sum (page 17921) 0 32 51381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17921x1_2 : Sum (page 17921) 32 32 (-41487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17921x2_3 : Sum (page 17921) 64 32 (-52889) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17921x1_3 : Sum (page 17921) 32 64 (-94376) := join (a:=32) (n:=32) (m:=32) (z:=(-41487)) (w:=(-52889)) p17921x1_2 p17921x2_3
private theorem p17921x0_3 : Sum (page 17921) 0 96 (-42995) := join (a:=0) (n:=32) (m:=64) (z:=51381) (w:=(-94376)) p17921x0_1 p17921x1_3
private theorem p17921x3_4 : Sum (page 17921) 96 32 37532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17921x4_5 : Sum (page 17921) 128 32 5568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17921x5_6 : Sum (page 17921) 160 16 20247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17921x4_6 : Sum (page 17921) 128 48 25815 := join (a:=128) (n:=32) (m:=16) (z:=5568) (w:=20247) p17921x4_5 p17921x5_6
private theorem p17921x3_6 : Sum (page 17921) 96 80 63347 := join (a:=96) (n:=32) (m:=48) (z:=37532) (w:=25815) p17921x3_4 p17921x4_6
private theorem p17921x0_6 : Sum (page 17921) 0 176 20352 := join (a:=0) (n:=96) (m:=80) (z:=(-42995)) (w:=63347) p17921x0_3 p17921x3_6
private theorem r17921 : Mixed 17921 17922 := rect_one (certify (K:=309) (blocks:=176) (s:=(-575)) (t:=20352) (by decide +kernel) s17921x0_2 p17921x0_6 (by decide +kernel))
private theorem g17921 : Mixed 17922 17923 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s17923x0_1 : Sum (candidate 17923) 1 192 229 := checked (by decide +kernel)
private theorem s17923x1_2 : Sum (candidate 17923) 193 117 (-868) := checked (by decide +kernel)
private theorem s17923x0_2 : Sum (candidate 17923) 1 309 (-639) := join (a:=1) (n:=192) (m:=117) (z:=229) (w:=(-868)) s17923x0_1 s17923x1_2
private theorem p17923x0_1 : Sum (page 17923) 0 32 51369 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17923x1_2 : Sum (page 17923) 32 32 (-41437) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17923x2_3 : Sum (page 17923) 64 32 (-52926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17923x1_3 : Sum (page 17923) 32 64 (-94363) := join (a:=32) (n:=32) (m:=32) (z:=(-41437)) (w:=(-52926)) p17923x1_2 p17923x2_3
private theorem p17923x0_3 : Sum (page 17923) 0 96 (-42994) := join (a:=0) (n:=32) (m:=64) (z:=51369) (w:=(-94363)) p17923x0_1 p17923x1_3
private theorem p17923x3_4 : Sum (page 17923) 96 32 37517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17923x4_5 : Sum (page 17923) 128 32 5619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17923x5_6 : Sum (page 17923) 160 16 20274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17923x4_6 : Sum (page 17923) 128 48 25893 := join (a:=128) (n:=32) (m:=16) (z:=5619) (w:=20274) p17923x4_5 p17923x5_6
private theorem p17923x3_6 : Sum (page 17923) 96 80 63410 := join (a:=96) (n:=32) (m:=48) (z:=37517) (w:=25893) p17923x3_4 p17923x4_6
private theorem p17923x0_6 : Sum (page 17923) 0 176 20416 := join (a:=0) (n:=96) (m:=80) (z:=(-42994)) (w:=63410) p17923x0_3 p17923x3_6
private theorem r17923 : Mixed 17923 17924 := rect_one (certify (K:=309) (blocks:=176) (s:=(-639)) (t:=20416) (by decide +kernel) s17923x0_2 p17923x0_6 (by decide +kernel))
private theorem g17923 : Mixed 17924 17929 := from_sparse (skip_interval (n:=5) (w:=0x8038080604) (by decide +kernel))
private theorem s17929x0_1 : Sum (candidate 17929) 1 192 298 := checked (by decide +kernel)
private theorem s17929x1_2 : Sum (candidate 17929) 193 117 (-950) := checked (by decide +kernel)
private theorem s17929x0_2 : Sum (candidate 17929) 1 309 (-652) := join (a:=1) (n:=192) (m:=117) (z:=298) (w:=(-950)) s17929x0_1 s17929x1_2
private theorem p17929x0_1 : Sum (page 17929) 0 32 51412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17929x1_2 : Sum (page 17929) 32 32 (-41383) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17929x2_3 : Sum (page 17929) 64 32 (-52930) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17929x1_3 : Sum (page 17929) 32 64 (-94313) := join (a:=32) (n:=32) (m:=32) (z:=(-41383)) (w:=(-52930)) p17929x1_2 p17929x2_3
private theorem p17929x0_3 : Sum (page 17929) 0 96 (-42901) := join (a:=0) (n:=32) (m:=64) (z:=51412) (w:=(-94313)) p17929x0_1 p17929x1_3
private theorem p17929x3_4 : Sum (page 17929) 96 32 37484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17929x4_5 : Sum (page 17929) 128 32 5596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17929x5_6 : Sum (page 17929) 160 16 20250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17929x4_6 : Sum (page 17929) 128 48 25846 := join (a:=128) (n:=32) (m:=16) (z:=5596) (w:=20250) p17929x4_5 p17929x5_6
private theorem p17929x3_6 : Sum (page 17929) 96 80 63330 := join (a:=96) (n:=32) (m:=48) (z:=37484) (w:=25846) p17929x3_4 p17929x4_6
private theorem p17929x0_6 : Sum (page 17929) 0 176 20429 := join (a:=0) (n:=96) (m:=80) (z:=(-42901)) (w:=63330) p17929x0_3 p17929x3_6
private theorem r17929 : Mixed 17929 17930 := rect_one (certify (K:=309) (blocks:=176) (s:=(-652)) (t:=20429) (by decide +kernel) s17929x0_2 p17929x0_6 (by decide +kernel))
private theorem g17929 : Mixed 17930 17939 := from_sparse (skip_interval (n:=9) (w:=0x2048400a02278100602) (by decide +kernel))
private theorem s17939x0_1 : Sum (candidate 17939) 1 192 294 := checked (by decide +kernel)
private theorem s17939x1_2 : Sum (candidate 17939) 193 119 (-759) := checked (by decide +kernel)
private theorem s17939x0_2 : Sum (candidate 17939) 1 311 (-465) := join (a:=1) (n:=192) (m:=119) (z:=294) (w:=(-759)) s17939x0_1 s17939x1_2
private theorem p17939x0_1 : Sum (page 17939) 0 32 51303 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17939x1_2 : Sum (page 17939) 32 32 (-41285) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17939x2_3 : Sum (page 17939) 64 32 (-52863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17939x1_3 : Sum (page 17939) 32 64 (-94148) := join (a:=32) (n:=32) (m:=32) (z:=(-41285)) (w:=(-52863)) p17939x1_2 p17939x2_3
private theorem p17939x0_3 : Sum (page 17939) 0 96 (-42845) := join (a:=0) (n:=32) (m:=64) (z:=51303) (w:=(-94148)) p17939x0_1 p17939x1_3
private theorem p17939x3_4 : Sum (page 17939) 96 32 37444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17939x4_5 : Sum (page 17939) 128 32 5563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17939x5_6 : Sum (page 17939) 160 15 25495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17939x4_6 : Sum (page 17939) 128 47 31058 := join (a:=128) (n:=32) (m:=15) (z:=5563) (w:=25495) p17939x4_5 p17939x5_6
private theorem p17939x3_6 : Sum (page 17939) 96 79 68502 := join (a:=96) (n:=32) (m:=47) (z:=37444) (w:=31058) p17939x3_4 p17939x4_6
private theorem p17939x0_6 : Sum (page 17939) 0 175 25657 := join (a:=0) (n:=96) (m:=79) (z:=(-42845)) (w:=68502) p17939x0_3 p17939x3_6
private theorem r17939 : Mixed 17939 17940 := rect_one (certify (K:=311) (blocks:=175) (s:=(-465)) (t:=25657) (by decide +kernel) s17939x0_2 p17939x0_6 (by decide +kernel))
private theorem g17939 : Mixed 17940 17957 := from_sparse (skip_interval (n:=17) (w:=0x40d8081a200e8080604418080a08018080e04) (by decide +kernel))
private theorem s17957x0_1 : Sum (candidate 17957) 1 192 244 := checked (by decide +kernel)
private theorem s17957x1_2 : Sum (candidate 17957) 193 118 (-771) := checked (by decide +kernel)
private theorem s17957x0_2 : Sum (candidate 17957) 1 310 (-527) := join (a:=1) (n:=192) (m:=118) (z:=244) (w:=(-771)) s17957x0_1 s17957x1_2
private theorem p17957x0_1 : Sum (page 17957) 0 32 51276 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17957x1_2 : Sum (page 17957) 32 32 (-41306) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17957x2_3 : Sum (page 17957) 64 32 (-52883) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17957x1_3 : Sum (page 17957) 32 64 (-94189) := join (a:=32) (n:=32) (m:=32) (z:=(-41306)) (w:=(-52883)) p17957x1_2 p17957x2_3
private theorem p17957x0_3 : Sum (page 17957) 0 96 (-42913) := join (a:=0) (n:=32) (m:=64) (z:=51276) (w:=(-94189)) p17957x0_1 p17957x1_3
private theorem p17957x3_4 : Sum (page 17957) 96 32 37469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17957x4_5 : Sum (page 17957) 128 32 5540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17957x5_6 : Sum (page 17957) 160 15 25542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17957x4_6 : Sum (page 17957) 128 47 31082 := join (a:=128) (n:=32) (m:=15) (z:=5540) (w:=25542) p17957x4_5 p17957x5_6
private theorem p17957x3_6 : Sum (page 17957) 96 79 68551 := join (a:=96) (n:=32) (m:=47) (z:=37469) (w:=31082) p17957x3_4 p17957x4_6
private theorem p17957x0_6 : Sum (page 17957) 0 175 25638 := join (a:=0) (n:=96) (m:=79) (z:=(-42913)) (w:=68551) p17957x0_3 p17957x3_6
private theorem r17957 : Mixed 17957 17958 := rect_one (certify (K:=310) (blocks:=175) (s:=(-527)) (t:=25638) (by decide +kernel) s17957x0_2 p17957x0_6 (by decide +kernel))
private theorem g17957 : Mixed 17958 17959 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s17959x0_1 : Sum (candidate 17959) 1 192 203 := checked (by decide +kernel)
private theorem s17959x1_2 : Sum (candidate 17959) 193 118 (-740) := checked (by decide +kernel)
private theorem s17959x0_2 : Sum (candidate 17959) 1 310 (-537) := join (a:=1) (n:=192) (m:=118) (z:=203) (w:=(-740)) s17959x0_1 s17959x1_2
private theorem p17959x0_1 : Sum (page 17959) 0 32 51280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17959x1_2 : Sum (page 17959) 32 32 (-41336) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17959x2_3 : Sum (page 17959) 64 32 (-52817) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17959x1_3 : Sum (page 17959) 32 64 (-94153) := join (a:=32) (n:=32) (m:=32) (z:=(-41336)) (w:=(-52817)) p17959x1_2 p17959x2_3
private theorem p17959x0_3 : Sum (page 17959) 0 96 (-42873) := join (a:=0) (n:=32) (m:=64) (z:=51280) (w:=(-94153)) p17959x0_1 p17959x1_3
private theorem p17959x3_4 : Sum (page 17959) 96 32 37469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17959x4_5 : Sum (page 17959) 128 32 5523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17959x5_6 : Sum (page 17959) 160 15 25529 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17959x4_6 : Sum (page 17959) 128 47 31052 := join (a:=128) (n:=32) (m:=15) (z:=5523) (w:=25529) p17959x4_5 p17959x5_6
private theorem p17959x3_6 : Sum (page 17959) 96 79 68521 := join (a:=96) (n:=32) (m:=47) (z:=37469) (w:=31052) p17959x3_4 p17959x4_6
private theorem p17959x0_6 : Sum (page 17959) 0 175 25648 := join (a:=0) (n:=96) (m:=79) (z:=(-42873)) (w:=68521) p17959x0_3 p17959x3_6
private theorem r17959 : Mixed 17959 17960 := rect_one (certify (K:=310) (blocks:=175) (s:=(-537)) (t:=25648) (by decide +kernel) s17959x0_2 p17959x0_6 (by decide +kernel))
private theorem g17959 : Mixed 17960 17971 := from_sparse (skip_interval (n:=11) (w:=0x80e10018080a04058080608) (by decide +kernel))
private theorem s17971x0_1 : Sum (candidate 17971) 1 192 194 := checked (by decide +kernel)
private theorem s17971x1_2 : Sum (candidate 17971) 193 118 (-816) := checked (by decide +kernel)
private theorem s17971x0_2 : Sum (candidate 17971) 1 310 (-622) := join (a:=1) (n:=192) (m:=118) (z:=194) (w:=(-816)) s17971x0_1 s17971x1_2
private theorem p17971x0_1 : Sum (page 17971) 0 32 51245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17971x1_2 : Sum (page 17971) 32 32 (-41225) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17971x2_3 : Sum (page 17971) 64 32 (-52688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17971x1_3 : Sum (page 17971) 32 64 (-93913) := join (a:=32) (n:=32) (m:=32) (z:=(-41225)) (w:=(-52688)) p17971x1_2 p17971x2_3
private theorem p17971x0_3 : Sum (page 17971) 0 96 (-42668) := join (a:=0) (n:=32) (m:=64) (z:=51245) (w:=(-93913)) p17971x0_1 p17971x1_3
private theorem p17971x3_4 : Sum (page 17971) 96 32 37406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17971x4_5 : Sum (page 17971) 128 32 5531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17971x5_6 : Sum (page 17971) 160 15 25464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17971x4_6 : Sum (page 17971) 128 47 30995 := join (a:=128) (n:=32) (m:=15) (z:=5531) (w:=25464) p17971x4_5 p17971x5_6
private theorem p17971x3_6 : Sum (page 17971) 96 79 68401 := join (a:=96) (n:=32) (m:=47) (z:=37406) (w:=30995) p17971x3_4 p17971x4_6
private theorem p17971x0_6 : Sum (page 17971) 0 175 25733 := join (a:=0) (n:=96) (m:=79) (z:=(-42668)) (w:=68401) p17971x0_3 p17971x3_6
private theorem r17971 : Mixed 17971 17972 := rect_one (certify (K:=310) (blocks:=175) (s:=(-622)) (t:=25733) (by decide +kernel) s17971x0_2 p17971x0_6 (by decide +kernel))
private theorem g17971 : Mixed 17972 17977 := from_sparse (skip_interval (n:=5) (w:=0x80c8081204) (by decide +kernel))
private theorem s17977x0_1 : Sum (candidate 17977) 1 192 106 := checked (by decide +kernel)
private theorem s17977x1_2 : Sum (candidate 17977) 193 118 (-688) := checked (by decide +kernel)
private theorem s17977x0_2 : Sum (candidate 17977) 1 310 (-582) := join (a:=1) (n:=192) (m:=118) (z:=106) (w:=(-688)) s17977x0_1 s17977x1_2
private theorem p17977x0_1 : Sum (page 17977) 0 32 51244 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17977x1_2 : Sum (page 17977) 32 32 (-41319) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17977x2_3 : Sum (page 17977) 64 32 (-52682) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17977x1_3 : Sum (page 17977) 32 64 (-94001) := join (a:=32) (n:=32) (m:=32) (z:=(-41319)) (w:=(-52682)) p17977x1_2 p17977x2_3
private theorem p17977x0_3 : Sum (page 17977) 0 96 (-42757) := join (a:=0) (n:=32) (m:=64) (z:=51244) (w:=(-94001)) p17977x0_1 p17977x1_3
private theorem p17977x3_4 : Sum (page 17977) 96 32 37354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17977x4_5 : Sum (page 17977) 128 32 5602 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17977x5_6 : Sum (page 17977) 160 15 25494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17977x4_6 : Sum (page 17977) 128 47 31096 := join (a:=128) (n:=32) (m:=15) (z:=5602) (w:=25494) p17977x4_5 p17977x5_6
private theorem p17977x3_6 : Sum (page 17977) 96 79 68450 := join (a:=96) (n:=32) (m:=47) (z:=37354) (w:=31096) p17977x3_4 p17977x4_6
private theorem p17977x0_6 : Sum (page 17977) 0 175 25693 := join (a:=0) (n:=96) (m:=79) (z:=(-42757)) (w:=68450) p17977x0_3 p17977x3_6
private theorem r17977 : Mixed 17977 17978 := rect_one (certify (K:=310) (blocks:=175) (s:=(-582)) (t:=25693) (by decide +kernel) s17977x0_2 p17977x0_6 (by decide +kernel))
private theorem g17977 : Mixed 17978 17981 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s17981x0_1 : Sum (candidate 17981) 1 192 131 := checked (by decide +kernel)
private theorem s17981x1_2 : Sum (candidate 17981) 193 118 (-632) := checked (by decide +kernel)
private theorem s17981x0_2 : Sum (candidate 17981) 1 310 (-501) := join (a:=1) (n:=192) (m:=118) (z:=131) (w:=(-632)) s17981x0_1 s17981x1_2
private theorem p17981x0_1 : Sum (page 17981) 0 32 51241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17981x1_2 : Sum (page 17981) 32 32 (-41330) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17981x2_3 : Sum (page 17981) 64 32 (-52760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17981x1_3 : Sum (page 17981) 32 64 (-94090) := join (a:=32) (n:=32) (m:=32) (z:=(-41330)) (w:=(-52760)) p17981x1_2 p17981x2_3
private theorem p17981x0_3 : Sum (page 17981) 0 96 (-42849) := join (a:=0) (n:=32) (m:=64) (z:=51241) (w:=(-94090)) p17981x0_1 p17981x1_3
private theorem p17981x3_4 : Sum (page 17981) 96 32 37383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17981x4_5 : Sum (page 17981) 128 32 5586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17981x5_6 : Sum (page 17981) 160 15 25492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17981x4_6 : Sum (page 17981) 128 47 31078 := join (a:=128) (n:=32) (m:=15) (z:=5586) (w:=25492) p17981x4_5 p17981x5_6
private theorem p17981x3_6 : Sum (page 17981) 96 79 68461 := join (a:=96) (n:=32) (m:=47) (z:=37383) (w:=31078) p17981x3_4 p17981x4_6
private theorem p17981x0_6 : Sum (page 17981) 0 175 25612 := join (a:=0) (n:=96) (m:=79) (z:=(-42849)) (w:=68461) p17981x0_3 p17981x3_6
private theorem r17981 : Mixed 17981 17982 := rect_one (certify (K:=310) (blocks:=175) (s:=(-501)) (t:=25612) (by decide +kernel) s17981x0_2 p17981x0_6 (by decide +kernel))
private theorem g17981 : Mixed 17982 17987 := from_sparse (skip_interval (n:=5) (w:=0x2019006202) (by decide +kernel))
private theorem s17987x0_1 : Sum (candidate 17987) 1 192 209 := checked (by decide +kernel)
private theorem s17987x1_2 : Sum (candidate 17987) 193 118 (-707) := checked (by decide +kernel)
private theorem s17987x0_2 : Sum (candidate 17987) 1 310 (-498) := join (a:=1) (n:=192) (m:=118) (z:=209) (w:=(-707)) s17987x0_1 s17987x1_2
private theorem p17987x0_1 : Sum (page 17987) 0 32 51199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17987x1_2 : Sum (page 17987) 32 32 (-41210) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17987x2_3 : Sum (page 17987) 64 32 (-52747) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17987x1_3 : Sum (page 17987) 32 64 (-93957) := join (a:=32) (n:=32) (m:=32) (z:=(-41210)) (w:=(-52747)) p17987x1_2 p17987x2_3
private theorem p17987x0_3 : Sum (page 17987) 0 96 (-42758) := join (a:=0) (n:=32) (m:=64) (z:=51199) (w:=(-93957)) p17987x0_1 p17987x1_3
private theorem p17987x3_4 : Sum (page 17987) 96 32 37380 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17987x4_5 : Sum (page 17987) 128 32 5536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17987x5_6 : Sum (page 17987) 160 15 25451 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17987x4_6 : Sum (page 17987) 128 47 30987 := join (a:=128) (n:=32) (m:=15) (z:=5536) (w:=25451) p17987x4_5 p17987x5_6
private theorem p17987x3_6 : Sum (page 17987) 96 79 68367 := join (a:=96) (n:=32) (m:=47) (z:=37380) (w:=30987) p17987x3_4 p17987x4_6
private theorem p17987x0_6 : Sum (page 17987) 0 175 25609 := join (a:=0) (n:=96) (m:=79) (z:=(-42758)) (w:=68367) p17987x0_3 p17987x3_6
private theorem r17987 : Mixed 17987 17988 := rect_one (certify (K:=310) (blocks:=175) (s:=(-498)) (t:=25609) (by decide +kernel) s17987x0_2 p17987x0_6 (by decide +kernel))
private theorem g17987 : Mixed 17988 17989 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s17989x0_1 : Sum (candidate 17989) 1 192 241 := checked (by decide +kernel)
private theorem s17989x1_2 : Sum (candidate 17989) 193 118 (-769) := checked (by decide +kernel)
private theorem s17989x0_2 : Sum (candidate 17989) 1 310 (-528) := join (a:=1) (n:=192) (m:=118) (z:=241) (w:=(-769)) s17989x0_1 s17989x1_2
private theorem p17989x0_1 : Sum (page 17989) 0 32 51189 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17989x1_2 : Sum (page 17989) 32 32 (-41196) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17989x2_3 : Sum (page 17989) 64 32 (-52716) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17989x1_3 : Sum (page 17989) 32 64 (-93912) := join (a:=32) (n:=32) (m:=32) (z:=(-41196)) (w:=(-52716)) p17989x1_2 p17989x2_3
private theorem p17989x0_3 : Sum (page 17989) 0 96 (-42723) := join (a:=0) (n:=32) (m:=64) (z:=51189) (w:=(-93912)) p17989x0_1 p17989x1_3
private theorem p17989x3_4 : Sum (page 17989) 96 32 37385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17989x4_5 : Sum (page 17989) 128 32 5518 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17989x5_6 : Sum (page 17989) 160 15 25459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p17989x4_6 : Sum (page 17989) 128 47 30977 := join (a:=128) (n:=32) (m:=15) (z:=5518) (w:=25459) p17989x4_5 p17989x5_6
private theorem p17989x3_6 : Sum (page 17989) 96 79 68362 := join (a:=96) (n:=32) (m:=47) (z:=37385) (w:=30977) p17989x3_4 p17989x4_6
private theorem p17989x0_6 : Sum (page 17989) 0 175 25639 := join (a:=0) (n:=96) (m:=79) (z:=(-42723)) (w:=68362) p17989x0_3 p17989x3_6
private theorem r17989 : Mixed 17989 17990 := rect_one (certify (K:=310) (blocks:=175) (s:=(-528)) (t:=25639) (by decide +kernel) s17989x0_2 p17989x0_6 (by decide +kernel))
private theorem g17989 : Mixed 17990 18013 := from_sparse (skip_interval (n:=23) (w:=0x100e020d8201602028100602178405202018100a02098201202) (by decide +kernel))
private theorem s18013x0_1 : Sum (candidate 18013) 1 192 426 := checked (by decide +kernel)
private theorem s18013x1_2 : Sum (candidate 18013) 193 117 (-925) := checked (by decide +kernel)
private theorem s18013x0_2 : Sum (candidate 18013) 1 309 (-499) := join (a:=1) (n:=192) (m:=117) (z:=426) (w:=(-925)) s18013x0_1 s18013x1_2
private theorem p18013x0_1 : Sum (page 18013) 0 32 51179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18013x1_2 : Sum (page 18013) 32 32 (-41311) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18013x2_3 : Sum (page 18013) 64 32 (-52690) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18013x1_3 : Sum (page 18013) 32 64 (-94001) := join (a:=32) (n:=32) (m:=32) (z:=(-41311)) (w:=(-52690)) p18013x1_2 p18013x2_3
private theorem p18013x0_3 : Sum (page 18013) 0 96 (-42822) := join (a:=0) (n:=32) (m:=64) (z:=51179) (w:=(-94001)) p18013x0_1 p18013x1_3
private theorem p18013x3_4 : Sum (page 18013) 96 32 37331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18013x4_5 : Sum (page 18013) 128 32 5571 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18013x5_6 : Sum (page 18013) 160 15 25449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18013x4_6 : Sum (page 18013) 128 47 31020 := join (a:=128) (n:=32) (m:=15) (z:=5571) (w:=25449) p18013x4_5 p18013x5_6
private theorem p18013x3_6 : Sum (page 18013) 96 79 68351 := join (a:=96) (n:=32) (m:=47) (z:=37331) (w:=31020) p18013x3_4 p18013x4_6
private theorem p18013x0_6 : Sum (page 18013) 0 175 25529 := join (a:=0) (n:=96) (m:=79) (z:=(-42822)) (w:=68351) p18013x0_3 p18013x3_6
private theorem r18013 : Mixed 18013 18014 := rect_one (certify (K:=309) (blocks:=175) (s:=(-499)) (t:=25529) (by decide +kernel) s18013x0_2 p18013x0_6 (by decide +kernel))
private theorem g18013 : Mixed 18014 18041 := from_sparse (skip_interval (n:=27) (w:=0x200602088100a02018401a023c81012020c8208602018104a02158800602) (by decide +kernel))
private theorem s18041x0_1 : Sum (candidate 18041) 1 192 369 := checked (by decide +kernel)
private theorem s18041x1_2 : Sum (candidate 18041) 193 117 (-814) := checked (by decide +kernel)
private theorem s18041x0_2 : Sum (candidate 18041) 1 309 (-445) := join (a:=1) (n:=192) (m:=117) (z:=369) (w:=(-814)) s18041x0_1 s18041x1_2
private theorem p18041x0_1 : Sum (page 18041) 0 32 51049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18041x1_2 : Sum (page 18041) 32 32 (-41148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18041x2_3 : Sum (page 18041) 64 32 (-52557) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18041x1_3 : Sum (page 18041) 32 64 (-93705) := join (a:=32) (n:=32) (m:=32) (z:=(-41148)) (w:=(-52557)) p18041x1_2 p18041x2_3
private theorem p18041x0_3 : Sum (page 18041) 0 96 (-42656) := join (a:=0) (n:=32) (m:=64) (z:=51049) (w:=(-93705)) p18041x0_1 p18041x1_3
private theorem p18041x3_4 : Sum (page 18041) 96 32 37279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18041x4_5 : Sum (page 18041) 128 32 5463 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18041x5_6 : Sum (page 18041) 160 15 25389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18041x4_6 : Sum (page 18041) 128 47 30852 := join (a:=128) (n:=32) (m:=15) (z:=5463) (w:=25389) p18041x4_5 p18041x5_6
private theorem p18041x3_6 : Sum (page 18041) 96 79 68131 := join (a:=96) (n:=32) (m:=47) (z:=37279) (w:=30852) p18041x3_4 p18041x4_6
private theorem p18041x0_6 : Sum (page 18041) 0 175 25475 := join (a:=0) (n:=96) (m:=79) (z:=(-42656)) (w:=68131) p18041x0_3 p18041x3_6
private theorem r18041 : Mixed 18041 18042 := rect_one (certify (K:=309) (blocks:=175) (s:=(-445)) (t:=25475) (by decide +kernel) s18041x0_2 p18041x0_6 (by decide +kernel))
private theorem g18041 : Mixed 18042 18043 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s18043x0_1 : Sum (candidate 18043) 1 192 339 := checked (by decide +kernel)
private theorem s18043x1_2 : Sum (candidate 18043) 193 117 (-756) := checked (by decide +kernel)
private theorem s18043x0_2 : Sum (candidate 18043) 1 309 (-417) := join (a:=1) (n:=192) (m:=117) (z:=339) (w:=(-756)) s18043x0_1 s18043x1_2
private theorem p18043x0_1 : Sum (page 18043) 0 32 51092 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18043x1_2 : Sum (page 18043) 32 32 (-41162) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18043x2_3 : Sum (page 18043) 64 32 (-52547) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18043x1_3 : Sum (page 18043) 32 64 (-93709) := join (a:=32) (n:=32) (m:=32) (z:=(-41162)) (w:=(-52547)) p18043x1_2 p18043x2_3
private theorem p18043x0_3 : Sum (page 18043) 0 96 (-42617) := join (a:=0) (n:=32) (m:=64) (z:=51092) (w:=(-93709)) p18043x0_1 p18043x1_3
private theorem p18043x3_4 : Sum (page 18043) 96 32 37212 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18043x4_5 : Sum (page 18043) 128 32 5452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18043x5_6 : Sum (page 18043) 160 15 25400 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18043x4_6 : Sum (page 18043) 128 47 30852 := join (a:=128) (n:=32) (m:=15) (z:=5452) (w:=25400) p18043x4_5 p18043x5_6
private theorem p18043x3_6 : Sum (page 18043) 96 79 68064 := join (a:=96) (n:=32) (m:=47) (z:=37212) (w:=30852) p18043x3_4 p18043x4_6
private theorem p18043x0_6 : Sum (page 18043) 0 175 25447 := join (a:=0) (n:=96) (m:=79) (z:=(-42617)) (w:=68064) p18043x0_3 p18043x3_6
private theorem r18043 : Mixed 18043 18044 := rect_one (certify (K:=309) (blocks:=175) (s:=(-417)) (t:=25447) (by decide +kernel) s18043x0_2 p18043x0_6 (by decide +kernel))
private theorem g18043 : Mixed 18044 18047 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s18047x0_1 : Sum (candidate 18047) 1 192 439 := checked (by decide +kernel)
private theorem s18047x1_2 : Sum (candidate 18047) 193 117 (-822) := checked (by decide +kernel)
private theorem s18047x0_2 : Sum (candidate 18047) 1 309 (-383) := join (a:=1) (n:=192) (m:=117) (z:=439) (w:=(-822)) s18047x0_1 s18047x1_2
private theorem p18047x0_1 : Sum (page 18047) 0 32 51030 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18047x1_2 : Sum (page 18047) 32 32 (-41149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18047x2_3 : Sum (page 18047) 64 32 (-52543) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18047x1_3 : Sum (page 18047) 32 64 (-93692) := join (a:=32) (n:=32) (m:=32) (z:=(-41149)) (w:=(-52543)) p18047x1_2 p18047x2_3
private theorem p18047x0_3 : Sum (page 18047) 0 96 (-42662) := join (a:=0) (n:=32) (m:=64) (z:=51030) (w:=(-93692)) p18047x0_1 p18047x1_3
private theorem p18047x3_4 : Sum (page 18047) 96 32 37247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18047x4_5 : Sum (page 18047) 128 32 5490 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18047x5_6 : Sum (page 18047) 160 15 25338 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18047x4_6 : Sum (page 18047) 128 47 30828 := join (a:=128) (n:=32) (m:=15) (z:=5490) (w:=25338) p18047x4_5 p18047x5_6
private theorem p18047x3_6 : Sum (page 18047) 96 79 68075 := join (a:=96) (n:=32) (m:=47) (z:=37247) (w:=30828) p18047x3_4 p18047x4_6
private theorem p18047x0_6 : Sum (page 18047) 0 175 25413 := join (a:=0) (n:=96) (m:=79) (z:=(-42662)) (w:=68075) p18047x0_3 p18047x3_6
private theorem r18047 : Mixed 18047 18048 := rect_one (certify (K:=309) (blocks:=175) (s:=(-383)) (t:=25413) (by decide +kernel) s18047x0_2 p18047x0_6 (by decide +kernel))
private theorem g18047 : Mixed 18048 18049 := from_sparse (skip_interval (n:=1) (w:=0x80) (by decide +kernel))
private theorem s18049x0_1 : Sum (candidate 18049) 1 192 358 := checked (by decide +kernel)
private theorem s18049x1_2 : Sum (candidate 18049) 193 117 (-780) := checked (by decide +kernel)
private theorem s18049x0_2 : Sum (candidate 18049) 1 309 (-422) := join (a:=1) (n:=192) (m:=117) (z:=358) (w:=(-780)) s18049x0_1 s18049x1_2
private theorem p18049x0_1 : Sum (page 18049) 0 32 51043 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18049x1_2 : Sum (page 18049) 32 32 (-41103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18049x2_3 : Sum (page 18049) 64 32 (-52612) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18049x1_3 : Sum (page 18049) 32 64 (-93715) := join (a:=32) (n:=32) (m:=32) (z:=(-41103)) (w:=(-52612)) p18049x1_2 p18049x2_3
private theorem p18049x0_3 : Sum (page 18049) 0 96 (-42672) := join (a:=0) (n:=32) (m:=64) (z:=51043) (w:=(-93715)) p18049x0_1 p18049x1_3
private theorem p18049x3_4 : Sum (page 18049) 96 32 37236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18049x4_5 : Sum (page 18049) 128 32 5554 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18049x5_6 : Sum (page 18049) 160 15 25334 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18049x4_6 : Sum (page 18049) 128 47 30888 := join (a:=128) (n:=32) (m:=15) (z:=5554) (w:=25334) p18049x4_5 p18049x5_6
private theorem p18049x3_6 : Sum (page 18049) 96 79 68124 := join (a:=96) (n:=32) (m:=47) (z:=37236) (w:=30888) p18049x3_4 p18049x4_6
private theorem p18049x0_6 : Sum (page 18049) 0 175 25452 := join (a:=0) (n:=96) (m:=79) (z:=(-42672)) (w:=68124) p18049x0_3 p18049x3_6
private theorem r18049 : Mixed 18049 18050 := rect_one (certify (K:=309) (blocks:=175) (s:=(-422)) (t:=25452) (by decide +kernel) s18049x0_2 p18049x0_6 (by decide +kernel))
private theorem g18049 : Mixed 18050 18059 := from_sparse (skip_interval (n:=9) (w:=0x2018200a02038100602) (by decide +kernel))
private theorem s18059x0_1 : Sum (candidate 18059) 1 192 455 := checked (by decide +kernel)
private theorem s18059x1_2 : Sum (candidate 18059) 193 117 (-919) := checked (by decide +kernel)
private theorem s18059x0_2 : Sum (candidate 18059) 1 309 (-464) := join (a:=1) (n:=192) (m:=117) (z:=455) (w:=(-919)) s18059x0_1 s18059x1_2
private theorem p18059x0_1 : Sum (page 18059) 0 32 50919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18059x1_2 : Sum (page 18059) 32 32 (-41053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18059x2_3 : Sum (page 18059) 64 32 (-52450) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18059x1_3 : Sum (page 18059) 32 64 (-93503) := join (a:=32) (n:=32) (m:=32) (z:=(-41053)) (w:=(-52450)) p18059x1_2 p18059x2_3
private theorem p18059x0_3 : Sum (page 18059) 0 96 (-42584) := join (a:=0) (n:=32) (m:=64) (z:=50919) (w:=(-93503)) p18059x0_1 p18059x1_3
private theorem p18059x3_4 : Sum (page 18059) 96 32 37211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18059x4_5 : Sum (page 18059) 128 32 5555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18059x5_6 : Sum (page 18059) 160 15 25312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18059x4_6 : Sum (page 18059) 128 47 30867 := join (a:=128) (n:=32) (m:=15) (z:=5555) (w:=25312) p18059x4_5 p18059x5_6
private theorem p18059x3_6 : Sum (page 18059) 96 79 68078 := join (a:=96) (n:=32) (m:=47) (z:=37211) (w:=30867) p18059x3_4 p18059x4_6
private theorem p18059x0_6 : Sum (page 18059) 0 175 25494 := join (a:=0) (n:=96) (m:=79) (z:=(-42584)) (w:=68078) p18059x0_3 p18059x3_6
private theorem r18059 : Mixed 18059 18060 := rect_one (certify (K:=309) (blocks:=175) (s:=(-464)) (t:=25494) (by decide +kernel) s18059x0_2 p18059x0_6 (by decide +kernel))
private theorem g18059 : Mixed 18060 18061 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s18061x0_1 : Sum (candidate 18061) 1 192 423 := checked (by decide +kernel)
private theorem s18061x1_2 : Sum (candidate 18061) 193 116 (-959) := checked (by decide +kernel)
private theorem s18061x0_2 : Sum (candidate 18061) 1 308 (-536) := join (a:=1) (n:=192) (m:=116) (z:=423) (w:=(-959)) s18061x0_1 s18061x1_2
private theorem p18061x0_1 : Sum (page 18061) 0 32 51009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18061x1_2 : Sum (page 18061) 32 32 (-41137) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18061x2_3 : Sum (page 18061) 64 32 (-52455) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18061x1_3 : Sum (page 18061) 32 64 (-93592) := join (a:=32) (n:=32) (m:=32) (z:=(-41137)) (w:=(-52455)) p18061x1_2 p18061x2_3
private theorem p18061x0_3 : Sum (page 18061) 0 96 (-42583) := join (a:=0) (n:=32) (m:=64) (z:=51009) (w:=(-93592)) p18061x0_1 p18061x1_3
private theorem p18061x3_4 : Sum (page 18061) 96 32 37208 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18061x4_5 : Sum (page 18061) 128 32 5541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18061x5_6 : Sum (page 18061) 160 15 25319 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18061x4_6 : Sum (page 18061) 128 47 30860 := join (a:=128) (n:=32) (m:=15) (z:=5541) (w:=25319) p18061x4_5 p18061x5_6
private theorem p18061x3_6 : Sum (page 18061) 96 79 68068 := join (a:=96) (n:=32) (m:=47) (z:=37208) (w:=30860) p18061x3_4 p18061x4_6
private theorem p18061x0_6 : Sum (page 18061) 0 175 25485 := join (a:=0) (n:=96) (m:=79) (z:=(-42583)) (w:=68068) p18061x0_3 p18061x3_6
private theorem r18061 : Mixed 18061 18062 := rect_one (certify (K:=308) (blocks:=175) (s:=(-536)) (t:=25485) (by decide +kernel) s18061x0_2 p18061x0_6 (by decide +kernel))
private theorem g18061 : Mixed 18062 18077 := from_sparse (skip_interval (n:=15) (w:=0x100602058202202018100e0202840a202) (by decide +kernel))
private theorem s18077x0_1 : Sum (candidate 18077) 1 192 358 := checked (by decide +kernel)
private theorem s18077x1_2 : Sum (candidate 18077) 193 116 (-994) := checked (by decide +kernel)
private theorem s18077x0_2 : Sum (candidate 18077) 1 308 (-636) := join (a:=1) (n:=192) (m:=116) (z:=358) (w:=(-994)) s18077x0_1 s18077x1_2
private theorem p18077x0_1 : Sum (page 18077) 0 32 50894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18077x1_2 : Sum (page 18077) 32 32 (-41016) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18077x2_3 : Sum (page 18077) 64 32 (-52403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18077x1_3 : Sum (page 18077) 32 64 (-93419) := join (a:=32) (n:=32) (m:=32) (z:=(-41016)) (w:=(-52403)) p18077x1_2 p18077x2_3
private theorem p18077x0_3 : Sum (page 18077) 0 96 (-42525) := join (a:=0) (n:=32) (m:=64) (z:=50894) (w:=(-93419)) p18077x0_1 p18077x1_3
private theorem p18077x3_4 : Sum (page 18077) 96 32 37210 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18077x4_5 : Sum (page 18077) 128 32 5535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18077x5_6 : Sum (page 18077) 160 15 25365 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18077x4_6 : Sum (page 18077) 128 47 30900 := join (a:=128) (n:=32) (m:=15) (z:=5535) (w:=25365) p18077x4_5 p18077x5_6
private theorem p18077x3_6 : Sum (page 18077) 96 79 68110 := join (a:=96) (n:=32) (m:=47) (z:=37210) (w:=30900) p18077x3_4 p18077x4_6
private theorem p18077x0_6 : Sum (page 18077) 0 175 25585 := join (a:=0) (n:=96) (m:=79) (z:=(-42525)) (w:=68110) p18077x0_3 p18077x3_6
private theorem r18077 : Mixed 18077 18078 := rect_one (certify (K:=308) (blocks:=175) (s:=(-636)) (t:=25585) (by decide +kernel) s18077x0_2 p18077x0_6 (by decide +kernel))
private theorem g18077 : Mixed 18078 18089 := from_sparse (skip_interval (n:=11) (w:=0x20060202810d60204880ca02) (by decide +kernel))
private theorem s18089x0_1 : Sum (candidate 18089) 1 192 429 := checked (by decide +kernel)
private theorem s18089x1_2 : Sum (candidate 18089) 193 116 (-925) := checked (by decide +kernel)
private theorem s18089x0_2 : Sum (candidate 18089) 1 308 (-496) := join (a:=1) (n:=192) (m:=116) (z:=429) (w:=(-925)) s18089x0_1 s18089x1_2
private theorem p18089x0_1 : Sum (page 18089) 0 32 50902 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18089x1_2 : Sum (page 18089) 32 32 (-40983) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18089x2_3 : Sum (page 18089) 64 32 (-52403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18089x1_3 : Sum (page 18089) 32 64 (-93386) := join (a:=32) (n:=32) (m:=32) (z:=(-40983)) (w:=(-52403)) p18089x1_2 p18089x2_3
private theorem p18089x0_3 : Sum (page 18089) 0 96 (-42484) := join (a:=0) (n:=32) (m:=64) (z:=50902) (w:=(-93386)) p18089x0_1 p18089x1_3
private theorem p18089x3_4 : Sum (page 18089) 96 32 37079 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18089x4_5 : Sum (page 18089) 128 32 5515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18089x5_6 : Sum (page 18089) 160 15 25335 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18089x4_6 : Sum (page 18089) 128 47 30850 := join (a:=128) (n:=32) (m:=15) (z:=5515) (w:=25335) p18089x4_5 p18089x5_6
private theorem p18089x3_6 : Sum (page 18089) 96 79 67929 := join (a:=96) (n:=32) (m:=47) (z:=37079) (w:=30850) p18089x3_4 p18089x4_6
private theorem p18089x0_6 : Sum (page 18089) 0 175 25445 := join (a:=0) (n:=96) (m:=79) (z:=(-42484)) (w:=67929) p18089x0_3 p18089x3_6
private theorem r18089 : Mixed 18089 18090 := rect_one (certify (K:=308) (blocks:=175) (s:=(-496)) (t:=25445) (by decide +kernel) s18089x0_2 p18089x0_6 (by decide +kernel))
private theorem g18089 : Mixed 18090 18097 := from_sparse (skip_interval (n:=7) (w:=0x400a02018109e02) (by decide +kernel))
private theorem s18097x0_1 : Sum (candidate 18097) 1 192 384 := checked (by decide +kernel)
private theorem s18097x1_2 : Sum (candidate 18097) 193 116 (-793) := checked (by decide +kernel)
private theorem s18097x0_2 : Sum (candidate 18097) 1 308 (-409) := join (a:=1) (n:=192) (m:=116) (z:=384) (w:=(-793)) s18097x0_1 s18097x1_2
private theorem p18097x0_1 : Sum (page 18097) 0 32 50880 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18097x1_2 : Sum (page 18097) 32 32 (-41050) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18097x2_3 : Sum (page 18097) 64 32 (-52434) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18097x1_3 : Sum (page 18097) 32 64 (-93484) := join (a:=32) (n:=32) (m:=32) (z:=(-41050)) (w:=(-52434)) p18097x1_2 p18097x2_3
private theorem p18097x0_3 : Sum (page 18097) 0 96 (-42604) := join (a:=0) (n:=32) (m:=64) (z:=50880) (w:=(-93484)) p18097x0_1 p18097x1_3
private theorem p18097x3_4 : Sum (page 18097) 96 32 37165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18097x4_5 : Sum (page 18097) 128 32 5508 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18097x5_6 : Sum (page 18097) 160 15 25289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18097x4_6 : Sum (page 18097) 128 47 30797 := join (a:=128) (n:=32) (m:=15) (z:=5508) (w:=25289) p18097x4_5 p18097x5_6
private theorem p18097x3_6 : Sum (page 18097) 96 79 67962 := join (a:=96) (n:=32) (m:=47) (z:=37165) (w:=30797) p18097x3_4 p18097x4_6
private theorem p18097x0_6 : Sum (page 18097) 0 175 25358 := join (a:=0) (n:=96) (m:=79) (z:=(-42604)) (w:=67962) p18097x0_3 p18097x3_6
private theorem r18097 : Mixed 18097 18098 := rect_one (certify (K:=308) (blocks:=175) (s:=(-409)) (t:=25358) (by decide +kernel) s18097x0_2 p18097x0_6 (by decide +kernel))
private theorem g18097 : Mixed 18098 18119 := from_sparse (skip_interval (n:=21) (w:=0x20d8100a021d90006020381026020182056020b8101202) (by decide +kernel))
private theorem s18119x0_1 : Sum (candidate 18119) 1 192 467 := checked (by decide +kernel)
private theorem s18119x1_2 : Sum (candidate 18119) 193 115 (-999) := checked (by decide +kernel)
private theorem s18119x0_2 : Sum (candidate 18119) 1 307 (-532) := join (a:=1) (n:=192) (m:=115) (z:=467) (w:=(-999)) s18119x0_1 s18119x1_2
private theorem p18119x0_1 : Sum (page 18119) 0 32 50826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18119x1_2 : Sum (page 18119) 32 32 (-40908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18119x2_3 : Sum (page 18119) 64 32 (-52283) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18119x1_3 : Sum (page 18119) 32 64 (-93191) := join (a:=32) (n:=32) (m:=32) (z:=(-40908)) (w:=(-52283)) p18119x1_2 p18119x2_3
private theorem p18119x0_3 : Sum (page 18119) 0 96 (-42365) := join (a:=0) (n:=32) (m:=64) (z:=50826) (w:=(-93191)) p18119x0_1 p18119x1_3
private theorem p18119x3_4 : Sum (page 18119) 96 32 37094 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18119x4_5 : Sum (page 18119) 128 32 5425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18119x5_6 : Sum (page 18119) 160 15 25246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18119x4_6 : Sum (page 18119) 128 47 30671 := join (a:=128) (n:=32) (m:=15) (z:=5425) (w:=25246) p18119x4_5 p18119x5_6
private theorem p18119x3_6 : Sum (page 18119) 96 79 67765 := join (a:=96) (n:=32) (m:=47) (z:=37094) (w:=30671) p18119x3_4 p18119x4_6
private theorem p18119x0_6 : Sum (page 18119) 0 175 25400 := join (a:=0) (n:=96) (m:=79) (z:=(-42365)) (w:=67765) p18119x0_3 p18119x3_6
private theorem r18119 : Mixed 18119 18120 := rect_one (certify (K:=307) (blocks:=175) (s:=(-532)) (t:=25400) (by decide +kernel) s18119x0_2 p18119x0_6 (by decide +kernel))
private theorem g18119 : Mixed 18120 18121 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s18121x0_1 : Sum (candidate 18121) 1 192 536 := checked (by decide +kernel)
private theorem s18121x1_2 : Sum (candidate 18121) 193 115 (-1017) := checked (by decide +kernel)
private theorem s18121x0_2 : Sum (candidate 18121) 1 307 (-481) := join (a:=1) (n:=192) (m:=115) (z:=536) (w:=(-1017)) s18121x0_1 s18121x1_2
private theorem p18121x0_1 : Sum (page 18121) 0 32 50807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18121x1_2 : Sum (page 18121) 32 32 (-40965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18121x2_3 : Sum (page 18121) 64 32 (-52279) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18121x1_3 : Sum (page 18121) 32 64 (-93244) := join (a:=32) (n:=32) (m:=32) (z:=(-40965)) (w:=(-52279)) p18121x1_2 p18121x2_3
private theorem p18121x0_3 : Sum (page 18121) 0 96 (-42437) := join (a:=0) (n:=32) (m:=64) (z:=50807) (w:=(-93244)) p18121x0_1 p18121x1_3
private theorem p18121x3_4 : Sum (page 18121) 96 32 37089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18121x4_5 : Sum (page 18121) 128 32 5426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18121x5_6 : Sum (page 18121) 160 15 25271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18121x4_6 : Sum (page 18121) 128 47 30697 := join (a:=128) (n:=32) (m:=15) (z:=5426) (w:=25271) p18121x4_5 p18121x5_6
private theorem p18121x3_6 : Sum (page 18121) 96 79 67786 := join (a:=96) (n:=32) (m:=47) (z:=37089) (w:=30697) p18121x3_4 p18121x4_6
private theorem p18121x0_6 : Sum (page 18121) 0 175 25349 := join (a:=0) (n:=96) (m:=79) (z:=(-42437)) (w:=67786) p18121x0_3 p18121x3_6
private theorem r18121 : Mixed 18121 18122 := rect_one (certify (K:=307) (blocks:=175) (s:=(-481)) (t:=25349) (by decide +kernel) s18121x0_2 p18121x0_6 (by decide +kernel))
private theorem g18121 : Mixed 18122 18127 := from_sparse (skip_interval (n:=5) (w:=0x20e8100602) (by decide +kernel))
private theorem s18127x0_1 : Sum (candidate 18127) 1 192 545 := checked (by decide +kernel)
private theorem s18127x1_2 : Sum (candidate 18127) 193 115 (-947) := checked (by decide +kernel)
private theorem s18127x0_2 : Sum (candidate 18127) 1 307 (-402) := join (a:=1) (n:=192) (m:=115) (z:=545) (w:=(-947)) s18127x0_1 s18127x1_2
private theorem p18127x0_1 : Sum (page 18127) 0 32 50825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18127x1_2 : Sum (page 18127) 32 32 (-41011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18127x2_3 : Sum (page 18127) 64 32 (-52331) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18127x1_3 : Sum (page 18127) 32 64 (-93342) := join (a:=32) (n:=32) (m:=32) (z:=(-41011)) (w:=(-52331)) p18127x1_2 p18127x2_3
private theorem p18127x0_3 : Sum (page 18127) 0 96 (-42517) := join (a:=0) (n:=32) (m:=64) (z:=50825) (w:=(-93342)) p18127x0_1 p18127x1_3
private theorem p18127x3_4 : Sum (page 18127) 96 32 37026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18127x4_5 : Sum (page 18127) 128 32 5468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18127x5_6 : Sum (page 18127) 160 15 25293 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18127x4_6 : Sum (page 18127) 128 47 30761 := join (a:=128) (n:=32) (m:=15) (z:=5468) (w:=25293) p18127x4_5 p18127x5_6
private theorem p18127x3_6 : Sum (page 18127) 96 79 67787 := join (a:=96) (n:=32) (m:=47) (z:=37026) (w:=30761) p18127x3_4 p18127x4_6
private theorem p18127x0_6 : Sum (page 18127) 0 175 25270 := join (a:=0) (n:=96) (m:=79) (z:=(-42517)) (w:=67787) p18127x0_3 p18127x3_6
private theorem r18127 : Mixed 18127 18128 := rect_one (certify (K:=307) (blocks:=175) (s:=(-402)) (t:=25270) (by decide +kernel) s18127x0_2 p18127x0_6 (by decide +kernel))
private theorem g18127 : Mixed 18128 18131 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s18131x0_1 : Sum (candidate 18131) 1 192 477 := checked (by decide +kernel)
private theorem s18131x1_2 : Sum (candidate 18131) 193 115 (-947) := checked (by decide +kernel)
private theorem s18131x0_2 : Sum (candidate 18131) 1 307 (-470) := join (a:=1) (n:=192) (m:=115) (z:=477) (w:=(-947)) s18131x0_1 s18131x1_2
private theorem p18131x0_1 : Sum (page 18131) 0 32 50747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18131x1_2 : Sum (page 18131) 32 32 (-40976) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18131x2_3 : Sum (page 18131) 64 32 (-52292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18131x1_3 : Sum (page 18131) 32 64 (-93268) := join (a:=32) (n:=32) (m:=32) (z:=(-40976)) (w:=(-52292)) p18131x1_2 p18131x2_3
private theorem p18131x0_3 : Sum (page 18131) 0 96 (-42521) := join (a:=0) (n:=32) (m:=64) (z:=50747) (w:=(-93268)) p18131x0_1 p18131x1_3
private theorem p18131x3_4 : Sum (page 18131) 96 32 37044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18131x4_5 : Sum (page 18131) 128 32 5517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18131x5_6 : Sum (page 18131) 160 15 25298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18131x4_6 : Sum (page 18131) 128 47 30815 := join (a:=128) (n:=32) (m:=15) (z:=5517) (w:=25298) p18131x4_5 p18131x5_6
private theorem p18131x3_6 : Sum (page 18131) 96 79 67859 := join (a:=96) (n:=32) (m:=47) (z:=37044) (w:=30815) p18131x3_4 p18131x4_6
private theorem p18131x0_6 : Sum (page 18131) 0 175 25338 := join (a:=0) (n:=96) (m:=79) (z:=(-42521)) (w:=67859) p18131x0_3 p18131x3_6
private theorem r18131 : Mixed 18131 18132 := rect_one (certify (K:=307) (blocks:=175) (s:=(-470)) (t:=25338) (by decide +kernel) s18131x0_2 p18131x0_6 (by decide +kernel))
private theorem g18131 : Mixed 18132 18133 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s18133x0_1 : Sum (candidate 18133) 1 192 536 := checked (by decide +kernel)
private theorem s18133x1_2 : Sum (candidate 18133) 193 115 (-1023) := checked (by decide +kernel)
private theorem s18133x0_2 : Sum (candidate 18133) 1 307 (-487) := join (a:=1) (n:=192) (m:=115) (z:=536) (w:=(-1023)) s18133x0_1 s18133x1_2
private theorem p18133x0_1 : Sum (page 18133) 0 32 50757 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18133x1_2 : Sum (page 18133) 32 32 (-40937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18133x2_3 : Sum (page 18133) 64 32 (-52297) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18133x1_3 : Sum (page 18133) 32 64 (-93234) := join (a:=32) (n:=32) (m:=32) (z:=(-40937)) (w:=(-52297)) p18133x1_2 p18133x2_3
private theorem p18133x0_3 : Sum (page 18133) 0 96 (-42477) := join (a:=0) (n:=32) (m:=64) (z:=50757) (w:=(-93234)) p18133x0_1 p18133x1_3
private theorem p18133x3_4 : Sum (page 18133) 96 32 37038 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18133x4_5 : Sum (page 18133) 128 32 5519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18133x5_6 : Sum (page 18133) 160 15 25275 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18133x4_6 : Sum (page 18133) 128 47 30794 := join (a:=128) (n:=32) (m:=15) (z:=5519) (w:=25275) p18133x4_5 p18133x5_6
private theorem p18133x3_6 : Sum (page 18133) 96 79 67832 := join (a:=96) (n:=32) (m:=47) (z:=37038) (w:=30794) p18133x3_4 p18133x4_6
private theorem p18133x0_6 : Sum (page 18133) 0 175 25355 := join (a:=0) (n:=96) (m:=79) (z:=(-42477)) (w:=67832) p18133x0_3 p18133x3_6
private theorem r18133 : Mixed 18133 18134 := rect_one (certify (K:=307) (blocks:=175) (s:=(-487)) (t:=25355) (by decide +kernel) s18133x0_2 p18133x0_6 (by decide +kernel))
private theorem g18133 : Mixed 18134 18143 := from_sparse (skip_interval (n:=9) (w:=0x2018101602038201202) (by decide +kernel))
private theorem s18143x0_1 : Sum (candidate 18143) 1 192 456 := checked (by decide +kernel)
private theorem s18143x1_2 : Sum (candidate 18143) 193 117 (-868) := checked (by decide +kernel)
private theorem s18143x0_2 : Sum (candidate 18143) 1 309 (-412) := join (a:=1) (n:=192) (m:=117) (z:=456) (w:=(-868)) s18143x0_1 s18143x1_2
private theorem p18143x0_1 : Sum (page 18143) 0 32 50753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18143x1_2 : Sum (page 18143) 32 32 (-40933) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18143x2_3 : Sum (page 18143) 64 32 (-52215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18143x1_3 : Sum (page 18143) 32 64 (-93148) := join (a:=32) (n:=32) (m:=32) (z:=(-40933)) (w:=(-52215)) p18143x1_2 p18143x2_3
private theorem p18143x0_3 : Sum (page 18143) 0 96 (-42395) := join (a:=0) (n:=32) (m:=64) (z:=50753) (w:=(-93148)) p18143x0_1 p18143x1_3
private theorem p18143x3_4 : Sum (page 18143) 96 32 37121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18143x4_5 : Sum (page 18143) 128 32 5471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18143x5_6 : Sum (page 18143) 160 14 28026 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18143x4_6 : Sum (page 18143) 128 46 33497 := join (a:=128) (n:=32) (m:=14) (z:=5471) (w:=28026) p18143x4_5 p18143x5_6
private theorem p18143x3_6 : Sum (page 18143) 96 78 70618 := join (a:=96) (n:=32) (m:=46) (z:=37121) (w:=33497) p18143x3_4 p18143x4_6
private theorem p18143x0_6 : Sum (page 18143) 0 174 28223 := join (a:=0) (n:=96) (m:=78) (z:=(-42395)) (w:=70618) p18143x0_3 p18143x3_6
private theorem r18143 : Mixed 18143 18144 := rect_one (certify (K:=309) (blocks:=174) (s:=(-412)) (t:=28223) (by decide +kernel) s18143x0_2 p18143x0_6 (by decide +kernel))
private theorem g18143 : Mixed 18144 18149 := from_sparse (skip_interval (n:=5) (w:=0x4018080a20) (by decide +kernel))
private theorem s18149x0_1 : Sum (candidate 18149) 1 192 432 := checked (by decide +kernel)
private theorem s18149x1_2 : Sum (candidate 18149) 193 117 (-852) := checked (by decide +kernel)
private theorem s18149x0_2 : Sum (candidate 18149) 1 309 (-420) := join (a:=1) (n:=192) (m:=117) (z:=432) (w:=(-852)) s18149x0_1 s18149x1_2
private theorem p18149x0_1 : Sum (page 18149) 0 32 50743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18149x1_2 : Sum (page 18149) 32 32 (-40913) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18149x2_3 : Sum (page 18149) 64 32 (-52200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18149x1_3 : Sum (page 18149) 32 64 (-93113) := join (a:=32) (n:=32) (m:=32) (z:=(-40913)) (w:=(-52200)) p18149x1_2 p18149x2_3
private theorem p18149x0_3 : Sum (page 18149) 0 96 (-42370) := join (a:=0) (n:=32) (m:=64) (z:=50743) (w:=(-93113)) p18149x0_1 p18149x1_3
private theorem p18149x3_4 : Sum (page 18149) 96 32 37103 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18149x4_5 : Sum (page 18149) 128 32 5489 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18149x5_6 : Sum (page 18149) 160 14 28009 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18149x4_6 : Sum (page 18149) 128 46 33498 := join (a:=128) (n:=32) (m:=14) (z:=5489) (w:=28009) p18149x4_5 p18149x5_6
private theorem p18149x3_6 : Sum (page 18149) 96 78 70601 := join (a:=96) (n:=32) (m:=46) (z:=37103) (w:=33498) p18149x3_4 p18149x4_6
private theorem p18149x0_6 : Sum (page 18149) 0 174 28231 := join (a:=0) (n:=96) (m:=78) (z:=(-42370)) (w:=70601) p18149x0_3 p18149x3_6
private theorem r18149 : Mixed 18149 18150 := rect_one (certify (K:=309) (blocks:=174) (s:=(-420)) (t:=28231) (by decide +kernel) s18149x0_2 p18149x0_6 (by decide +kernel))
private theorem g18149 : Mixed 18150 18169 := from_sparse (skip_interval (n:=19) (w:=0x204a02018105202058400602218100a02048200e02) (by decide +kernel))
private theorem s18169x0_1 : Sum (candidate 18169) 1 192 503 := checked (by decide +kernel)
private theorem s18169x1_2 : Sum (candidate 18169) 193 116 (-859) := checked (by decide +kernel)
private theorem s18169x0_2 : Sum (candidate 18169) 1 308 (-356) := join (a:=1) (n:=192) (m:=116) (z:=503) (w:=(-859)) s18169x0_1 s18169x1_2
private theorem p18169x0_1 : Sum (page 18169) 0 32 50707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18169x1_2 : Sum (page 18169) 32 32 (-40863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18169x2_3 : Sum (page 18169) 64 32 (-52118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18169x1_3 : Sum (page 18169) 32 64 (-92981) := join (a:=32) (n:=32) (m:=32) (z:=(-40863)) (w:=(-52118)) p18169x1_2 p18169x2_3
private theorem p18169x0_3 : Sum (page 18169) 0 96 (-42274) := join (a:=0) (n:=32) (m:=64) (z:=50707) (w:=(-92981)) p18169x0_1 p18169x1_3
private theorem p18169x3_4 : Sum (page 18169) 96 32 36917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18169x4_5 : Sum (page 18169) 128 32 5487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18169x5_6 : Sum (page 18169) 160 14 27947 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18169x4_6 : Sum (page 18169) 128 46 33434 := join (a:=128) (n:=32) (m:=14) (z:=5487) (w:=27947) p18169x4_5 p18169x5_6
private theorem p18169x3_6 : Sum (page 18169) 96 78 70351 := join (a:=96) (n:=32) (m:=46) (z:=36917) (w:=33434) p18169x3_4 p18169x4_6
private theorem p18169x0_6 : Sum (page 18169) 0 174 28077 := join (a:=0) (n:=96) (m:=78) (z:=(-42274)) (w:=70351) p18169x0_3 p18169x3_6
private theorem r18169 : Mixed 18169 18170 := rect_one (certify (K:=308) (blocks:=174) (s:=(-356)) (t:=28077) (by decide +kernel) s18169x0_2 p18169x0_6 (by decide +kernel))
private theorem g18169 : Mixed 18170 18181 := from_sparse (skip_interval (n:=11) (w:=0x106a020191c3202088103602) (by decide +kernel))
private theorem s18181x0_1 : Sum (candidate 18181) 1 192 489 := checked (by decide +kernel)
private theorem s18181x1_2 : Sum (candidate 18181) 193 116 (-882) := checked (by decide +kernel)
private theorem s18181x0_2 : Sum (candidate 18181) 1 308 (-393) := join (a:=1) (n:=192) (m:=116) (z:=489) (w:=(-882)) s18181x0_1 s18181x1_2
private theorem p18181x0_1 : Sum (page 18181) 0 32 50650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18181x1_2 : Sum (page 18181) 32 32 (-40863) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18181x2_3 : Sum (page 18181) 64 32 (-52214) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18181x1_3 : Sum (page 18181) 32 64 (-93077) := join (a:=32) (n:=32) (m:=32) (z:=(-40863)) (w:=(-52214)) p18181x1_2 p18181x2_3
private theorem p18181x0_3 : Sum (page 18181) 0 96 (-42427) := join (a:=0) (n:=32) (m:=64) (z:=50650) (w:=(-93077)) p18181x0_1 p18181x1_3
private theorem p18181x3_4 : Sum (page 18181) 96 32 37050 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18181x4_5 : Sum (page 18181) 128 32 5527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18181x5_6 : Sum (page 18181) 160 14 27964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18181x4_6 : Sum (page 18181) 128 46 33491 := join (a:=128) (n:=32) (m:=14) (z:=5527) (w:=27964) p18181x4_5 p18181x5_6
private theorem p18181x3_6 : Sum (page 18181) 96 78 70541 := join (a:=96) (n:=32) (m:=46) (z:=37050) (w:=33491) p18181x3_4 p18181x4_6
private theorem p18181x0_6 : Sum (page 18181) 0 174 28114 := join (a:=0) (n:=96) (m:=78) (z:=(-42427)) (w:=70541) p18181x0_3 p18181x3_6
private theorem r18181 : Mixed 18181 18182 := rect_one (certify (K:=308) (blocks:=174) (s:=(-393)) (t:=28114) (by decide +kernel) s18181x0_2 p18181x0_6 (by decide +kernel))
private theorem g18181 : Mixed 18182 18191 := from_sparse (skip_interval (n:=9) (w:=0x2048101a02028200602) (by decide +kernel))
private theorem s18191x0_1 : Sum (candidate 18191) 1 192 476 := checked (by decide +kernel)
private theorem s18191x1_2 : Sum (candidate 18191) 193 116 (-842) := checked (by decide +kernel)
private theorem s18191x0_2 : Sum (candidate 18191) 1 308 (-366) := join (a:=1) (n:=192) (m:=116) (z:=476) (w:=(-842)) s18191x0_1 s18191x1_2
private theorem p18191x0_1 : Sum (page 18191) 0 32 50665 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18191x1_2 : Sum (page 18191) 32 32 (-40822) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18191x2_3 : Sum (page 18191) 64 32 (-52146) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18191x1_3 : Sum (page 18191) 32 64 (-92968) := join (a:=32) (n:=32) (m:=32) (z:=(-40822)) (w:=(-52146)) p18191x1_2 p18191x2_3
private theorem p18191x0_3 : Sum (page 18191) 0 96 (-42303) := join (a:=0) (n:=32) (m:=64) (z:=50665) (w:=(-92968)) p18191x0_1 p18191x1_3
private theorem p18191x3_4 : Sum (page 18191) 96 32 36945 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18191x4_5 : Sum (page 18191) 128 32 5476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18191x5_6 : Sum (page 18191) 160 14 27969 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18191x4_6 : Sum (page 18191) 128 46 33445 := join (a:=128) (n:=32) (m:=14) (z:=5476) (w:=27969) p18191x4_5 p18191x5_6
private theorem p18191x3_6 : Sum (page 18191) 96 78 70390 := join (a:=96) (n:=32) (m:=46) (z:=36945) (w:=33445) p18191x3_4 p18191x4_6
private theorem p18191x0_6 : Sum (page 18191) 0 174 28087 := join (a:=0) (n:=96) (m:=78) (z:=(-42303)) (w:=70390) p18191x0_3 p18191x3_6
private theorem r18191 : Mixed 18191 18192 := rect_one (certify (K:=308) (blocks:=174) (s:=(-366)) (t:=28087) (by decide +kernel) s18191x0_2 p18191x0_6 (by decide +kernel))
private theorem g18191 : Mixed 18192 18199 := from_sparse (skip_interval (n:=7) (w:=0x83e04018080e10) (by decide +kernel))
private theorem s18199x0_1 : Sum (candidate 18199) 1 192 437 := checked (by decide +kernel)
private theorem s18199x1_2 : Sum (candidate 18199) 193 116 (-946) := checked (by decide +kernel)
private theorem s18199x0_2 : Sum (candidate 18199) 1 308 (-509) := join (a:=1) (n:=192) (m:=116) (z:=437) (w:=(-946)) s18199x0_1 s18199x1_2
private theorem p18199x0_1 : Sum (page 18199) 0 32 50537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18199x1_2 : Sum (page 18199) 32 32 (-40713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18199x2_3 : Sum (page 18199) 64 32 (-52002) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18199x1_3 : Sum (page 18199) 32 64 (-92715) := join (a:=32) (n:=32) (m:=32) (z:=(-40713)) (w:=(-52002)) p18199x1_2 p18199x2_3
private theorem p18199x0_3 : Sum (page 18199) 0 96 (-42178) := join (a:=0) (n:=32) (m:=64) (z:=50537) (w:=(-92715)) p18199x0_1 p18199x1_3
private theorem p18199x3_4 : Sum (page 18199) 96 32 36937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18199x4_5 : Sum (page 18199) 128 32 5537 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18199x5_6 : Sum (page 18199) 160 14 27934 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18199x4_6 : Sum (page 18199) 128 46 33471 := join (a:=128) (n:=32) (m:=14) (z:=5537) (w:=27934) p18199x4_5 p18199x5_6
private theorem p18199x3_6 : Sum (page 18199) 96 78 70408 := join (a:=96) (n:=32) (m:=46) (z:=36937) (w:=33471) p18199x3_4 p18199x4_6
private theorem p18199x0_6 : Sum (page 18199) 0 174 28230 := join (a:=0) (n:=96) (m:=78) (z:=(-42178)) (w:=70408) p18199x0_3 p18199x3_6
private theorem r18199 : Mixed 18199 18200 := rect_one (certify (K:=308) (blocks:=174) (s:=(-509)) (t:=28230) (by decide +kernel) s18199x0_2 p18199x0_6 (by decide +kernel))
private theorem g18199 : Mixed 18200 18211 := from_sparse (skip_interval (n:=11) (w:=0x90620048080a04368080608) (by decide +kernel))
private theorem s18211x0_1 : Sum (candidate 18211) 1 192 582 := checked (by decide +kernel)
private theorem s18211x1_2 : Sum (candidate 18211) 193 116 (-898) := checked (by decide +kernel)
private theorem s18211x0_2 : Sum (candidate 18211) 1 308 (-316) := join (a:=1) (n:=192) (m:=116) (z:=582) (w:=(-898)) s18211x0_1 s18211x1_2
private theorem p18211x0_1 : Sum (page 18211) 0 32 50583 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18211x1_2 : Sum (page 18211) 32 32 (-40706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18211x2_3 : Sum (page 18211) 64 32 (-52088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18211x1_3 : Sum (page 18211) 32 64 (-92794) := join (a:=32) (n:=32) (m:=32) (z:=(-40706)) (w:=(-52088)) p18211x1_2 p18211x2_3
private theorem p18211x0_3 : Sum (page 18211) 0 96 (-42211) := join (a:=0) (n:=32) (m:=64) (z:=50583) (w:=(-92794)) p18211x0_1 p18211x1_3
private theorem p18211x3_4 : Sum (page 18211) 96 32 36881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18211x4_5 : Sum (page 18211) 128 32 5488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18211x5_6 : Sum (page 18211) 160 14 27879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18211x4_6 : Sum (page 18211) 128 46 33367 := join (a:=128) (n:=32) (m:=14) (z:=5488) (w:=27879) p18211x4_5 p18211x5_6
private theorem p18211x3_6 : Sum (page 18211) 96 78 70248 := join (a:=96) (n:=32) (m:=46) (z:=36881) (w:=33367) p18211x3_4 p18211x4_6
private theorem p18211x0_6 : Sum (page 18211) 0 174 28037 := join (a:=0) (n:=96) (m:=78) (z:=(-42211)) (w:=70248) p18211x0_3 p18211x3_6
private theorem r18211 : Mixed 18211 18212 := rect_one (certify (K:=308) (blocks:=174) (s:=(-316)) (t:=28037) (by decide +kernel) s18211x0_2 p18211x0_6 (by decide +kernel))
private theorem g18211 : Mixed 18212 18217 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s18217x0_1 : Sum (candidate 18217) 1 192 643 := checked (by decide +kernel)
private theorem s18217x1_2 : Sum (candidate 18217) 193 116 (-840) := checked (by decide +kernel)
private theorem s18217x0_2 : Sum (candidate 18217) 1 308 (-197) := join (a:=1) (n:=192) (m:=116) (z:=643) (w:=(-840)) s18217x0_1 s18217x1_2
private theorem p18217x0_1 : Sum (page 18217) 0 32 50547 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18217x1_2 : Sum (page 18217) 32 32 (-40766) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18217x2_3 : Sum (page 18217) 64 32 (-52048) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18217x1_3 : Sum (page 18217) 32 64 (-92814) := join (a:=32) (n:=32) (m:=32) (z:=(-40766)) (w:=(-52048)) p18217x1_2 p18217x2_3
private theorem p18217x0_3 : Sum (page 18217) 0 96 (-42267) := join (a:=0) (n:=32) (m:=64) (z:=50547) (w:=(-92814)) p18217x0_1 p18217x1_3
private theorem p18217x3_4 : Sum (page 18217) 96 32 36866 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18217x4_5 : Sum (page 18217) 128 32 5427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18217x5_6 : Sum (page 18217) 160 14 27892 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18217x4_6 : Sum (page 18217) 128 46 33319 := join (a:=128) (n:=32) (m:=14) (z:=5427) (w:=27892) p18217x4_5 p18217x5_6
private theorem p18217x3_6 : Sum (page 18217) 96 78 70185 := join (a:=96) (n:=32) (m:=46) (z:=36866) (w:=33319) p18217x3_4 p18217x4_6
private theorem p18217x0_6 : Sum (page 18217) 0 174 27918 := join (a:=0) (n:=96) (m:=78) (z:=(-42267)) (w:=70185) p18217x0_3 p18217x3_6
private theorem r18217 : Mixed 18217 18218 := rect_one (certify (K:=308) (blocks:=174) (s:=(-197)) (t:=27918) (by decide +kernel) s18217x0_2 p18217x0_6 (by decide +kernel))
private theorem g18217 : Mixed 18218 18223 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s18223x0_1 : Sum (candidate 18223) 1 192 561 := checked (by decide +kernel)
private theorem s18223x1_2 : Sum (candidate 18223) 193 115 (-973) := checked (by decide +kernel)
private theorem s18223x0_2 : Sum (candidate 18223) 1 307 (-412) := join (a:=1) (n:=192) (m:=115) (z:=561) (w:=(-973)) s18223x0_1 s18223x1_2
private theorem p18223x0_1 : Sum (page 18223) 0 32 50491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18223x1_2 : Sum (page 18223) 32 32 (-40685) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18223x2_3 : Sum (page 18223) 64 32 (-51995) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18223x1_3 : Sum (page 18223) 32 64 (-92680) := join (a:=32) (n:=32) (m:=32) (z:=(-40685)) (w:=(-51995)) p18223x1_2 p18223x2_3
private theorem p18223x0_3 : Sum (page 18223) 0 96 (-42189) := join (a:=0) (n:=32) (m:=64) (z:=50491) (w:=(-92680)) p18223x0_1 p18223x1_3
private theorem p18223x3_4 : Sum (page 18223) 96 32 36919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18223x4_5 : Sum (page 18223) 128 32 5442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18223x5_6 : Sum (page 18223) 160 14 27871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18223x4_6 : Sum (page 18223) 128 46 33313 := join (a:=128) (n:=32) (m:=14) (z:=5442) (w:=27871) p18223x4_5 p18223x5_6
private theorem p18223x3_6 : Sum (page 18223) 96 78 70232 := join (a:=96) (n:=32) (m:=46) (z:=36919) (w:=33313) p18223x3_4 p18223x4_6
private theorem p18223x0_6 : Sum (page 18223) 0 174 28043 := join (a:=0) (n:=96) (m:=78) (z:=(-42189)) (w:=70232) p18223x0_3 p18223x3_6
private theorem r18223 : Mixed 18223 18224 := rect_one (certify (K:=307) (blocks:=174) (s:=(-412)) (t:=28043) (by decide +kernel) s18223x0_2 p18223x0_6 (by decide +kernel))
private theorem g18223 : Mixed 18224 18229 := from_sparse (skip_interval (n:=5) (w:=0x4058083210) (by decide +kernel))
private theorem s18229x0_1 : Sum (candidate 18229) 1 192 480 := checked (by decide +kernel)
private theorem s18229x1_2 : Sum (candidate 18229) 193 115 (-949) := checked (by decide +kernel)
private theorem s18229x0_2 : Sum (candidate 18229) 1 307 (-469) := join (a:=1) (n:=192) (m:=115) (z:=480) (w:=(-949)) s18229x0_1 s18229x1_2
private theorem p18229x0_1 : Sum (page 18229) 0 32 50524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18229x1_2 : Sum (page 18229) 32 32 (-40713) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18229x2_3 : Sum (page 18229) 64 32 (-51992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18229x1_3 : Sum (page 18229) 32 64 (-92705) := join (a:=32) (n:=32) (m:=32) (z:=(-40713)) (w:=(-51992)) p18229x1_2 p18229x2_3
private theorem p18229x0_3 : Sum (page 18229) 0 96 (-42181) := join (a:=0) (n:=32) (m:=64) (z:=50524) (w:=(-92705)) p18229x0_1 p18229x1_3
private theorem p18229x3_4 : Sum (page 18229) 96 32 36914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18229x4_5 : Sum (page 18229) 128 32 5503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18229x5_6 : Sum (page 18229) 160 14 27864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18229x4_6 : Sum (page 18229) 128 46 33367 := join (a:=128) (n:=32) (m:=14) (z:=5503) (w:=27864) p18229x4_5 p18229x5_6
private theorem p18229x3_6 : Sum (page 18229) 96 78 70281 := join (a:=96) (n:=32) (m:=46) (z:=36914) (w:=33367) p18229x3_4 p18229x4_6
private theorem p18229x0_6 : Sum (page 18229) 0 174 28100 := join (a:=0) (n:=96) (m:=78) (z:=(-42181)) (w:=70281) p18229x0_3 p18229x3_6
private theorem r18229 : Mixed 18229 18230 := rect_one (certify (K:=307) (blocks:=174) (s:=(-469)) (t:=28100) (by decide +kernel) s18229x0_2 p18229x0_6 (by decide +kernel))
private theorem g18229 : Mixed 18230 18233 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s18233x0_1 : Sum (candidate 18233) 1 192 596 := checked (by decide +kernel)
private theorem s18233x1_2 : Sum (candidate 18233) 193 115 (-959) := checked (by decide +kernel)
private theorem s18233x0_2 : Sum (candidate 18233) 1 307 (-363) := join (a:=1) (n:=192) (m:=115) (z:=596) (w:=(-959)) s18233x0_1 s18233x1_2
private theorem p18233x0_1 : Sum (page 18233) 0 32 50500 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18233x1_2 : Sum (page 18233) 32 32 (-40702) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18233x2_3 : Sum (page 18233) 64 32 (-51961) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18233x1_3 : Sum (page 18233) 32 64 (-92663) := join (a:=32) (n:=32) (m:=32) (z:=(-40702)) (w:=(-51961)) p18233x1_2 p18233x2_3
private theorem p18233x0_3 : Sum (page 18233) 0 96 (-42163) := join (a:=0) (n:=32) (m:=64) (z:=50500) (w:=(-92663)) p18233x0_1 p18233x1_3
private theorem p18233x3_4 : Sum (page 18233) 96 32 36925 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18233x4_5 : Sum (page 18233) 128 32 5403 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18233x5_6 : Sum (page 18233) 160 14 27829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18233x4_6 : Sum (page 18233) 128 46 33232 := join (a:=128) (n:=32) (m:=14) (z:=5403) (w:=27829) p18233x4_5 p18233x5_6
private theorem p18233x3_6 : Sum (page 18233) 96 78 70157 := join (a:=96) (n:=32) (m:=46) (z:=36925) (w:=33232) p18233x3_4 p18233x4_6
private theorem p18233x0_6 : Sum (page 18233) 0 174 27994 := join (a:=0) (n:=96) (m:=78) (z:=(-42163)) (w:=70157) p18233x0_3 p18233x3_6
private theorem r18233 : Mixed 18233 18234 := rect_one (certify (K:=307) (blocks:=174) (s:=(-363)) (t:=27994) (by decide +kernel) s18233x0_2 p18233x0_6 (by decide +kernel))
private theorem g18233 : Mixed 18234 18251 := from_sparse (skip_interval (n:=17) (w:=0x2018208e02028101202089001a02018100a02) (by decide +kernel))
private theorem s18251x0_1 : Sum (candidate 18251) 1 192 434 := checked (by decide +kernel)
private theorem s18251x1_2 : Sum (candidate 18251) 193 115 (-856) := checked (by decide +kernel)
private theorem s18251x0_2 : Sum (candidate 18251) 1 307 (-422) := join (a:=1) (n:=192) (m:=115) (z:=434) (w:=(-856)) s18251x0_1 s18251x1_2
private theorem p18251x0_1 : Sum (page 18251) 0 32 50450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18251x1_2 : Sum (page 18251) 32 32 (-40694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18251x2_3 : Sum (page 18251) 64 32 (-51985) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18251x1_3 : Sum (page 18251) 32 64 (-92679) := join (a:=32) (n:=32) (m:=32) (z:=(-40694)) (w:=(-51985)) p18251x1_2 p18251x2_3
private theorem p18251x0_3 : Sum (page 18251) 0 96 (-42229) := join (a:=0) (n:=32) (m:=64) (z:=50450) (w:=(-92679)) p18251x0_1 p18251x1_3
private theorem p18251x3_4 : Sum (page 18251) 96 32 36856 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18251x4_5 : Sum (page 18251) 128 32 5524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18251x5_6 : Sum (page 18251) 160 14 27902 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18251x4_6 : Sum (page 18251) 128 46 33426 := join (a:=128) (n:=32) (m:=14) (z:=5524) (w:=27902) p18251x4_5 p18251x5_6
private theorem p18251x3_6 : Sum (page 18251) 96 78 70282 := join (a:=96) (n:=32) (m:=46) (z:=36856) (w:=33426) p18251x3_4 p18251x4_6
private theorem p18251x0_6 : Sum (page 18251) 0 174 28053 := join (a:=0) (n:=96) (m:=78) (z:=(-42229)) (w:=70282) p18251x0_3 p18251x3_6
private theorem r18251 : Mixed 18251 18252 := rect_one (certify (K:=307) (blocks:=174) (s:=(-422)) (t:=28053) (by decide +kernel) s18251x0_2 p18251x0_6 (by decide +kernel))
private theorem g18251 : Mixed 18252 18253 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s18253x0_1 : Sum (candidate 18253) 1 192 465 := checked (by decide +kernel)
private theorem s18253x1_2 : Sum (candidate 18253) 193 115 (-913) := checked (by decide +kernel)
private theorem s18253x0_2 : Sum (candidate 18253) 1 307 (-448) := join (a:=1) (n:=192) (m:=115) (z:=465) (w:=(-913)) s18253x0_1 s18253x1_2
private theorem p18253x0_1 : Sum (page 18253) 0 32 50495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18253x1_2 : Sum (page 18253) 32 32 (-40685) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18253x2_3 : Sum (page 18253) 64 32 (-51974) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18253x1_3 : Sum (page 18253) 32 64 (-92659) := join (a:=32) (n:=32) (m:=32) (z:=(-40685)) (w:=(-51974)) p18253x1_2 p18253x2_3
private theorem p18253x0_3 : Sum (page 18253) 0 96 (-42164) := join (a:=0) (n:=32) (m:=64) (z:=50495) (w:=(-92659)) p18253x0_1 p18253x1_3
private theorem p18253x3_4 : Sum (page 18253) 96 32 36811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18253x4_5 : Sum (page 18253) 128 32 5535 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18253x5_6 : Sum (page 18253) 160 14 27897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18253x4_6 : Sum (page 18253) 128 46 33432 := join (a:=128) (n:=32) (m:=14) (z:=5535) (w:=27897) p18253x4_5 p18253x5_6
private theorem p18253x3_6 : Sum (page 18253) 96 78 70243 := join (a:=96) (n:=32) (m:=46) (z:=36811) (w:=33432) p18253x3_4 p18253x4_6
private theorem p18253x0_6 : Sum (page 18253) 0 174 28079 := join (a:=0) (n:=96) (m:=78) (z:=(-42164)) (w:=70243) p18253x0_3 p18253x3_6
private theorem r18253 : Mixed 18253 18254 := rect_one (certify (K:=307) (blocks:=174) (s:=(-448)) (t:=28079) (by decide +kernel) s18253x0_2 p18253x0_6 (by decide +kernel))
private theorem g18253 : Mixed 18254 18257 := from_sparse (skip_interval (n:=3) (w:=0x400602) (by decide +kernel))
private theorem s18257x0_1 : Sum (candidate 18257) 1 192 504 := checked (by decide +kernel)
private theorem s18257x1_2 : Sum (candidate 18257) 193 115 (-946) := checked (by decide +kernel)
private theorem s18257x0_2 : Sum (candidate 18257) 1 307 (-442) := join (a:=1) (n:=192) (m:=115) (z:=504) (w:=(-946)) s18257x0_1 s18257x1_2
private theorem p18257x0_1 : Sum (page 18257) 0 32 50476 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18257x1_2 : Sum (page 18257) 32 32 (-40641) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18257x2_3 : Sum (page 18257) 64 32 (-51891) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18257x1_3 : Sum (page 18257) 32 64 (-92532) := join (a:=32) (n:=32) (m:=32) (z:=(-40641)) (w:=(-51891)) p18257x1_2 p18257x2_3
private theorem p18257x0_3 : Sum (page 18257) 0 96 (-42056) := join (a:=0) (n:=32) (m:=64) (z:=50476) (w:=(-92532)) p18257x0_1 p18257x1_3
private theorem p18257x3_4 : Sum (page 18257) 96 32 36760 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18257x4_5 : Sum (page 18257) 128 32 5520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18257x5_6 : Sum (page 18257) 160 14 27849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18257x4_6 : Sum (page 18257) 128 46 33369 := join (a:=128) (n:=32) (m:=14) (z:=5520) (w:=27849) p18257x4_5 p18257x5_6
private theorem p18257x3_6 : Sum (page 18257) 96 78 70129 := join (a:=96) (n:=32) (m:=46) (z:=36760) (w:=33369) p18257x3_4 p18257x4_6
private theorem p18257x0_6 : Sum (page 18257) 0 174 28073 := join (a:=0) (n:=96) (m:=78) (z:=(-42056)) (w:=70129) p18257x0_3 p18257x3_6
private theorem r18257 : Mixed 18257 18258 := rect_one (certify (K:=307) (blocks:=174) (s:=(-442)) (t:=28073) (by decide +kernel) s18257x0_2 p18257x0_6 (by decide +kernel))
private theorem g18257 : Mixed 18258 18269 := from_sparse (skip_interval (n:=11) (w:=0x100602028200e02048102602) (by decide +kernel))
private theorem s18269x0_1 : Sum (candidate 18269) 1 192 583 := checked (by decide +kernel)
private theorem s18269x1_2 : Sum (candidate 18269) 193 115 (-945) := checked (by decide +kernel)
private theorem s18269x0_2 : Sum (candidate 18269) 1 307 (-362) := join (a:=1) (n:=192) (m:=115) (z:=583) (w:=(-945)) s18269x0_1 s18269x1_2
private theorem p18269x0_1 : Sum (page 18269) 0 32 50467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18269x1_2 : Sum (page 18269) 32 32 (-40657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18269x2_3 : Sum (page 18269) 64 32 (-51877) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18269x1_3 : Sum (page 18269) 32 64 (-92534) := join (a:=32) (n:=32) (m:=32) (z:=(-40657)) (w:=(-51877)) p18269x1_2 p18269x2_3
private theorem p18269x0_3 : Sum (page 18269) 0 96 (-42067) := join (a:=0) (n:=32) (m:=64) (z:=50467) (w:=(-92534)) p18269x0_1 p18269x1_3
private theorem p18269x3_4 : Sum (page 18269) 96 32 36844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18269x4_5 : Sum (page 18269) 128 32 5426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18269x5_6 : Sum (page 18269) 160 14 27790 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18269x4_6 : Sum (page 18269) 128 46 33216 := join (a:=128) (n:=32) (m:=14) (z:=5426) (w:=27790) p18269x4_5 p18269x5_6
private theorem p18269x3_6 : Sum (page 18269) 96 78 70060 := join (a:=96) (n:=32) (m:=46) (z:=36844) (w:=33216) p18269x3_4 p18269x4_6
private theorem p18269x0_6 : Sum (page 18269) 0 174 27993 := join (a:=0) (n:=96) (m:=78) (z:=(-42067)) (w:=70060) p18269x0_3 p18269x3_6
private theorem r18269 : Mixed 18269 18270 := rect_one (certify (K:=307) (blocks:=174) (s:=(-362)) (t:=27993) (by decide +kernel) s18269x0_2 p18269x0_6 (by decide +kernel))
private theorem g18269 : Mixed 18270 18287 := from_sparse (skip_interval (n:=17) (w:=0x2018105e0232820360218810320201880f202) (by decide +kernel))
private theorem s18287x0_1 : Sum (candidate 18287) 1 192 571 := checked (by decide +kernel)
private theorem s18287x1_2 : Sum (candidate 18287) 193 114 (-1024) := checked (by decide +kernel)
private theorem s18287x0_2 : Sum (candidate 18287) 1 306 (-453) := join (a:=1) (n:=192) (m:=114) (z:=571) (w:=(-1024)) s18287x0_1 s18287x1_2
private theorem p18287x0_1 : Sum (page 18287) 0 32 50396 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18287x1_2 : Sum (page 18287) 32 32 (-40681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18287x2_3 : Sum (page 18287) 64 32 (-51768) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18287x1_3 : Sum (page 18287) 32 64 (-92449) := join (a:=32) (n:=32) (m:=32) (z:=(-40681)) (w:=(-51768)) p18287x1_2 p18287x2_3
private theorem p18287x0_3 : Sum (page 18287) 0 96 (-42053) := join (a:=0) (n:=32) (m:=64) (z:=50396) (w:=(-92449)) p18287x0_1 p18287x1_3
private theorem p18287x3_4 : Sum (page 18287) 96 32 36784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18287x4_5 : Sum (page 18287) 128 32 5487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18287x5_6 : Sum (page 18287) 160 14 27776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18287x4_6 : Sum (page 18287) 128 46 33263 := join (a:=128) (n:=32) (m:=14) (z:=5487) (w:=27776) p18287x4_5 p18287x5_6
private theorem p18287x3_6 : Sum (page 18287) 96 78 70047 := join (a:=96) (n:=32) (m:=46) (z:=36784) (w:=33263) p18287x3_4 p18287x4_6
private theorem p18287x0_6 : Sum (page 18287) 0 174 27994 := join (a:=0) (n:=96) (m:=78) (z:=(-42053)) (w:=70047) p18287x0_3 p18287x3_6
private theorem r18287 : Mixed 18287 18288 := rect_one (certify (K:=306) (blocks:=174) (s:=(-453)) (t:=27994) (by decide +kernel) s18287x0_2 p18287x0_6 (by decide +kernel))
private theorem g18287 : Mixed 18288 18289 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s18289x0_1 : Sum (candidate 18289) 1 192 656 := checked (by decide +kernel)
private theorem s18289x1_2 : Sum (candidate 18289) 193 114 (-1047) := checked (by decide +kernel)
private theorem s18289x0_2 : Sum (candidate 18289) 1 306 (-391) := join (a:=1) (n:=192) (m:=114) (z:=656) (w:=(-1047)) s18289x0_1 s18289x1_2
private theorem p18289x0_1 : Sum (page 18289) 0 32 50328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18289x1_2 : Sum (page 18289) 32 32 (-40616) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18289x2_3 : Sum (page 18289) 64 32 (-51775) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18289x1_3 : Sum (page 18289) 32 64 (-92391) := join (a:=32) (n:=32) (m:=32) (z:=(-40616)) (w:=(-51775)) p18289x1_2 p18289x2_3
private theorem p18289x0_3 : Sum (page 18289) 0 96 (-42063) := join (a:=0) (n:=32) (m:=64) (z:=50328) (w:=(-92391)) p18289x0_1 p18289x1_3
private theorem p18289x3_4 : Sum (page 18289) 96 32 36765 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18289x4_5 : Sum (page 18289) 128 32 5461 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18289x5_6 : Sum (page 18289) 160 14 27769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18289x4_6 : Sum (page 18289) 128 46 33230 := join (a:=128) (n:=32) (m:=14) (z:=5461) (w:=27769) p18289x4_5 p18289x5_6
private theorem p18289x3_6 : Sum (page 18289) 96 78 69995 := join (a:=96) (n:=32) (m:=46) (z:=36765) (w:=33230) p18289x3_4 p18289x4_6
private theorem p18289x0_6 : Sum (page 18289) 0 174 27932 := join (a:=0) (n:=96) (m:=78) (z:=(-42063)) (w:=69995) p18289x0_3 p18289x3_6
private theorem r18289 : Mixed 18289 18290 := rect_one (certify (K:=306) (blocks:=174) (s:=(-391)) (t:=27932) (by decide +kernel) s18289x0_2 p18289x0_6 (by decide +kernel))
private theorem g18289 : Mixed 18290 18301 := from_sparse (skip_interval (n:=11) (w:=0x103a02048200a02058100602) (by decide +kernel))
private theorem s18301x0_1 : Sum (candidate 18301) 1 192 557 := checked (by decide +kernel)
private theorem s18301x1_2 : Sum (candidate 18301) 193 114 (-1059) := checked (by decide +kernel)
private theorem s18301x0_2 : Sum (candidate 18301) 1 306 (-502) := join (a:=1) (n:=192) (m:=114) (z:=557) (w:=(-1059)) s18301x0_1 s18301x1_2
private theorem p18301x0_1 : Sum (page 18301) 0 32 50332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18301x1_2 : Sum (page 18301) 32 32 (-40546) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18301x2_3 : Sum (page 18301) 64 32 (-51772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18301x1_3 : Sum (page 18301) 32 64 (-92318) := join (a:=32) (n:=32) (m:=32) (z:=(-40546)) (w:=(-51772)) p18301x1_2 p18301x2_3
private theorem p18301x0_3 : Sum (page 18301) 0 96 (-41986) := join (a:=0) (n:=32) (m:=64) (z:=50332) (w:=(-92318)) p18301x0_1 p18301x1_3
private theorem p18301x3_4 : Sum (page 18301) 96 32 36717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18301x4_5 : Sum (page 18301) 128 32 5505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18301x5_6 : Sum (page 18301) 160 14 27807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p18301x4_6 : Sum (page 18301) 128 46 33312 := join (a:=128) (n:=32) (m:=14) (z:=5505) (w:=27807) p18301x4_5 p18301x5_6
private theorem p18301x3_6 : Sum (page 18301) 96 78 70029 := join (a:=96) (n:=32) (m:=46) (z:=36717) (w:=33312) p18301x3_4 p18301x4_6
private theorem p18301x0_6 : Sum (page 18301) 0 174 28043 := join (a:=0) (n:=96) (m:=78) (z:=(-41986)) (w:=70029) p18301x0_3 p18301x3_6
private theorem r18301 : Mixed 18301 18302 := rect_one (certify (K:=306) (blocks:=174) (s:=(-502)) (t:=28043) (by decide +kernel) s18301x0_2 p18301x0_6 (by decide +kernel))
private theorem g18301 : Mixed 18302 18307 := from_sparse (skip_interval (n:=5) (w:=0x202a000602) (by decide +kernel))
private theorem h0_1 : Mixed 17891 17892 := r17891
private theorem h1_2 : Mixed 17892 17903 := g17891
private theorem h2_3 : Mixed 17903 17904 := r17903
private theorem h1_3 : Mixed 17892 17904 := mixed_join (b:=17903) h1_2 h2_3
private theorem h0_3 : Mixed 17891 17904 := mixed_join (b:=17892) h0_1 h1_3
private theorem h3_4 : Mixed 17904 17909 := g17903
private theorem h4_5 : Mixed 17909 17910 := r17909
private theorem h5_6 : Mixed 17910 17911 := g17909
private theorem h4_6 : Mixed 17909 17911 := mixed_join (b:=17910) h4_5 h5_6
private theorem h3_6 : Mixed 17904 17911 := mixed_join (b:=17909) h3_4 h4_6
private theorem h0_6 : Mixed 17891 17911 := mixed_join (b:=17904) h0_3 h3_6
private theorem h6_7 : Mixed 17911 17912 := r17911
private theorem h7_8 : Mixed 17912 17921 := g17911
private theorem h8_9 : Mixed 17921 17922 := r17921
private theorem h7_9 : Mixed 17912 17922 := mixed_join (b:=17921) h7_8 h8_9
private theorem h6_9 : Mixed 17911 17922 := mixed_join (b:=17912) h6_7 h7_9
private theorem h9_10 : Mixed 17922 17923 := g17921
private theorem h10_11 : Mixed 17923 17924 := r17923
private theorem h11_12 : Mixed 17924 17929 := g17923
private theorem h10_12 : Mixed 17923 17929 := mixed_join (b:=17924) h10_11 h11_12
private theorem h9_12 : Mixed 17922 17929 := mixed_join (b:=17923) h9_10 h10_12
private theorem h6_12 : Mixed 17911 17929 := mixed_join (b:=17922) h6_9 h9_12
private theorem h0_12 : Mixed 17891 17929 := mixed_join (b:=17911) h0_6 h6_12
private theorem h12_13 : Mixed 17929 17930 := r17929
private theorem h13_14 : Mixed 17930 17939 := g17929
private theorem h14_15 : Mixed 17939 17940 := r17939
private theorem h13_15 : Mixed 17930 17940 := mixed_join (b:=17939) h13_14 h14_15
private theorem h12_15 : Mixed 17929 17940 := mixed_join (b:=17930) h12_13 h13_15
private theorem h15_16 : Mixed 17940 17957 := g17939
private theorem h16_17 : Mixed 17957 17958 := r17957
private theorem h17_18 : Mixed 17958 17959 := g17957
private theorem h16_18 : Mixed 17957 17959 := mixed_join (b:=17958) h16_17 h17_18
private theorem h15_18 : Mixed 17940 17959 := mixed_join (b:=17957) h15_16 h16_18
private theorem h12_18 : Mixed 17929 17959 := mixed_join (b:=17940) h12_15 h15_18
private theorem h18_19 : Mixed 17959 17960 := r17959
private theorem h19_20 : Mixed 17960 17971 := g17959
private theorem h20_21 : Mixed 17971 17972 := r17971
private theorem h19_21 : Mixed 17960 17972 := mixed_join (b:=17971) h19_20 h20_21
private theorem h18_21 : Mixed 17959 17972 := mixed_join (b:=17960) h18_19 h19_21
private theorem h21_22 : Mixed 17972 17977 := g17971
private theorem h22_23 : Mixed 17977 17978 := r17977
private theorem h23_24 : Mixed 17978 17981 := g17977
private theorem h22_24 : Mixed 17977 17981 := mixed_join (b:=17978) h22_23 h23_24
private theorem h21_24 : Mixed 17972 17981 := mixed_join (b:=17977) h21_22 h22_24
private theorem h18_24 : Mixed 17959 17981 := mixed_join (b:=17972) h18_21 h21_24
private theorem h12_24 : Mixed 17929 17981 := mixed_join (b:=17959) h12_18 h18_24
private theorem h0_24 : Mixed 17891 17981 := mixed_join (b:=17929) h0_12 h12_24
private theorem h24_25 : Mixed 17981 17982 := r17981
private theorem h25_26 : Mixed 17982 17987 := g17981
private theorem h26_27 : Mixed 17987 17988 := r17987
private theorem h25_27 : Mixed 17982 17988 := mixed_join (b:=17987) h25_26 h26_27
private theorem h24_27 : Mixed 17981 17988 := mixed_join (b:=17982) h24_25 h25_27
private theorem h27_28 : Mixed 17988 17989 := g17987
private theorem h28_29 : Mixed 17989 17990 := r17989
private theorem h29_30 : Mixed 17990 18013 := g17989
private theorem h28_30 : Mixed 17989 18013 := mixed_join (b:=17990) h28_29 h29_30
private theorem h27_30 : Mixed 17988 18013 := mixed_join (b:=17989) h27_28 h28_30
private theorem h24_30 : Mixed 17981 18013 := mixed_join (b:=17988) h24_27 h27_30
private theorem h30_31 : Mixed 18013 18014 := r18013
private theorem h31_32 : Mixed 18014 18041 := g18013
private theorem h32_33 : Mixed 18041 18042 := r18041
private theorem h31_33 : Mixed 18014 18042 := mixed_join (b:=18041) h31_32 h32_33
private theorem h30_33 : Mixed 18013 18042 := mixed_join (b:=18014) h30_31 h31_33
private theorem h33_34 : Mixed 18042 18043 := g18041
private theorem h34_35 : Mixed 18043 18044 := r18043
private theorem h35_36 : Mixed 18044 18047 := g18043
private theorem h34_36 : Mixed 18043 18047 := mixed_join (b:=18044) h34_35 h35_36
private theorem h33_36 : Mixed 18042 18047 := mixed_join (b:=18043) h33_34 h34_36
private theorem h30_36 : Mixed 18013 18047 := mixed_join (b:=18042) h30_33 h33_36
private theorem h24_36 : Mixed 17981 18047 := mixed_join (b:=18013) h24_30 h30_36
private theorem h36_37 : Mixed 18047 18048 := r18047
private theorem h37_38 : Mixed 18048 18049 := g18047
private theorem h38_39 : Mixed 18049 18050 := r18049
private theorem h37_39 : Mixed 18048 18050 := mixed_join (b:=18049) h37_38 h38_39
private theorem h36_39 : Mixed 18047 18050 := mixed_join (b:=18048) h36_37 h37_39
private theorem h39_40 : Mixed 18050 18059 := g18049
private theorem h40_41 : Mixed 18059 18060 := r18059
private theorem h41_42 : Mixed 18060 18061 := g18059
private theorem h40_42 : Mixed 18059 18061 := mixed_join (b:=18060) h40_41 h41_42
private theorem h39_42 : Mixed 18050 18061 := mixed_join (b:=18059) h39_40 h40_42
private theorem h36_42 : Mixed 18047 18061 := mixed_join (b:=18050) h36_39 h39_42
private theorem h42_43 : Mixed 18061 18062 := r18061
private theorem h43_44 : Mixed 18062 18077 := g18061
private theorem h44_45 : Mixed 18077 18078 := r18077
private theorem h43_45 : Mixed 18062 18078 := mixed_join (b:=18077) h43_44 h44_45
private theorem h42_45 : Mixed 18061 18078 := mixed_join (b:=18062) h42_43 h43_45
private theorem h45_46 : Mixed 18078 18089 := g18077
private theorem h46_47 : Mixed 18089 18090 := r18089
private theorem h47_48 : Mixed 18090 18097 := g18089
private theorem h46_48 : Mixed 18089 18097 := mixed_join (b:=18090) h46_47 h47_48
private theorem h45_48 : Mixed 18078 18097 := mixed_join (b:=18089) h45_46 h46_48
private theorem h42_48 : Mixed 18061 18097 := mixed_join (b:=18078) h42_45 h45_48
private theorem h36_48 : Mixed 18047 18097 := mixed_join (b:=18061) h36_42 h42_48
private theorem h24_48 : Mixed 17981 18097 := mixed_join (b:=18047) h24_36 h36_48
private theorem h0_48 : Mixed 17891 18097 := mixed_join (b:=17981) h0_24 h24_48
private theorem h48_49 : Mixed 18097 18098 := r18097
private theorem h49_50 : Mixed 18098 18119 := g18097
private theorem h50_51 : Mixed 18119 18120 := r18119
private theorem h49_51 : Mixed 18098 18120 := mixed_join (b:=18119) h49_50 h50_51
private theorem h48_51 : Mixed 18097 18120 := mixed_join (b:=18098) h48_49 h49_51
private theorem h51_52 : Mixed 18120 18121 := g18119
private theorem h52_53 : Mixed 18121 18122 := r18121
private theorem h53_54 : Mixed 18122 18127 := g18121
private theorem h52_54 : Mixed 18121 18127 := mixed_join (b:=18122) h52_53 h53_54
private theorem h51_54 : Mixed 18120 18127 := mixed_join (b:=18121) h51_52 h52_54
private theorem h48_54 : Mixed 18097 18127 := mixed_join (b:=18120) h48_51 h51_54
private theorem h54_55 : Mixed 18127 18128 := r18127
private theorem h55_56 : Mixed 18128 18131 := g18127
private theorem h56_57 : Mixed 18131 18132 := r18131
private theorem h55_57 : Mixed 18128 18132 := mixed_join (b:=18131) h55_56 h56_57
private theorem h54_57 : Mixed 18127 18132 := mixed_join (b:=18128) h54_55 h55_57
private theorem h57_58 : Mixed 18132 18133 := g18131
private theorem h58_59 : Mixed 18133 18134 := r18133
private theorem h59_60 : Mixed 18134 18143 := g18133
private theorem h58_60 : Mixed 18133 18143 := mixed_join (b:=18134) h58_59 h59_60
private theorem h57_60 : Mixed 18132 18143 := mixed_join (b:=18133) h57_58 h58_60
private theorem h54_60 : Mixed 18127 18143 := mixed_join (b:=18132) h54_57 h57_60
private theorem h48_60 : Mixed 18097 18143 := mixed_join (b:=18127) h48_54 h54_60
private theorem h60_61 : Mixed 18143 18144 := r18143
private theorem h61_62 : Mixed 18144 18149 := g18143
private theorem h62_63 : Mixed 18149 18150 := r18149
private theorem h61_63 : Mixed 18144 18150 := mixed_join (b:=18149) h61_62 h62_63
private theorem h60_63 : Mixed 18143 18150 := mixed_join (b:=18144) h60_61 h61_63
private theorem h63_64 : Mixed 18150 18169 := g18149
private theorem h64_65 : Mixed 18169 18170 := r18169
private theorem h65_66 : Mixed 18170 18181 := g18169
private theorem h64_66 : Mixed 18169 18181 := mixed_join (b:=18170) h64_65 h65_66
private theorem h63_66 : Mixed 18150 18181 := mixed_join (b:=18169) h63_64 h64_66
private theorem h60_66 : Mixed 18143 18181 := mixed_join (b:=18150) h60_63 h63_66
private theorem h66_67 : Mixed 18181 18182 := r18181
private theorem h67_68 : Mixed 18182 18191 := g18181
private theorem h68_69 : Mixed 18191 18192 := r18191
private theorem h67_69 : Mixed 18182 18192 := mixed_join (b:=18191) h67_68 h68_69
private theorem h66_69 : Mixed 18181 18192 := mixed_join (b:=18182) h66_67 h67_69
private theorem h69_70 : Mixed 18192 18199 := g18191
private theorem h70_71 : Mixed 18199 18200 := r18199
private theorem h71_72 : Mixed 18200 18211 := g18199
private theorem h70_72 : Mixed 18199 18211 := mixed_join (b:=18200) h70_71 h71_72
private theorem h69_72 : Mixed 18192 18211 := mixed_join (b:=18199) h69_70 h70_72
private theorem h66_72 : Mixed 18181 18211 := mixed_join (b:=18192) h66_69 h69_72
private theorem h60_72 : Mixed 18143 18211 := mixed_join (b:=18181) h60_66 h66_72
private theorem h48_72 : Mixed 18097 18211 := mixed_join (b:=18143) h48_60 h60_72
private theorem h72_73 : Mixed 18211 18212 := r18211
private theorem h73_74 : Mixed 18212 18217 := g18211
private theorem h74_75 : Mixed 18217 18218 := r18217
private theorem h73_75 : Mixed 18212 18218 := mixed_join (b:=18217) h73_74 h74_75
private theorem h72_75 : Mixed 18211 18218 := mixed_join (b:=18212) h72_73 h73_75
private theorem h75_76 : Mixed 18218 18223 := g18217
private theorem h76_77 : Mixed 18223 18224 := r18223
private theorem h77_78 : Mixed 18224 18229 := g18223
private theorem h76_78 : Mixed 18223 18229 := mixed_join (b:=18224) h76_77 h77_78
private theorem h75_78 : Mixed 18218 18229 := mixed_join (b:=18223) h75_76 h76_78
private theorem h72_78 : Mixed 18211 18229 := mixed_join (b:=18218) h72_75 h75_78
private theorem h78_79 : Mixed 18229 18230 := r18229
private theorem h79_80 : Mixed 18230 18233 := g18229
private theorem h80_81 : Mixed 18233 18234 := r18233
private theorem h79_81 : Mixed 18230 18234 := mixed_join (b:=18233) h79_80 h80_81
private theorem h78_81 : Mixed 18229 18234 := mixed_join (b:=18230) h78_79 h79_81
private theorem h81_82 : Mixed 18234 18251 := g18233
private theorem h82_83 : Mixed 18251 18252 := r18251
private theorem h83_84 : Mixed 18252 18253 := g18251
private theorem h82_84 : Mixed 18251 18253 := mixed_join (b:=18252) h82_83 h83_84
private theorem h81_84 : Mixed 18234 18253 := mixed_join (b:=18251) h81_82 h82_84
private theorem h78_84 : Mixed 18229 18253 := mixed_join (b:=18234) h78_81 h81_84
private theorem h72_84 : Mixed 18211 18253 := mixed_join (b:=18229) h72_78 h78_84
private theorem h84_85 : Mixed 18253 18254 := r18253
private theorem h85_86 : Mixed 18254 18257 := g18253
private theorem h86_87 : Mixed 18257 18258 := r18257
private theorem h85_87 : Mixed 18254 18258 := mixed_join (b:=18257) h85_86 h86_87
private theorem h84_87 : Mixed 18253 18258 := mixed_join (b:=18254) h84_85 h85_87
private theorem h87_88 : Mixed 18258 18269 := g18257
private theorem h88_89 : Mixed 18269 18270 := r18269
private theorem h89_90 : Mixed 18270 18287 := g18269
private theorem h88_90 : Mixed 18269 18287 := mixed_join (b:=18270) h88_89 h89_90
private theorem h87_90 : Mixed 18258 18287 := mixed_join (b:=18269) h87_88 h88_90
private theorem h84_90 : Mixed 18253 18287 := mixed_join (b:=18258) h84_87 h87_90
private theorem h90_91 : Mixed 18287 18288 := r18287
private theorem h91_92 : Mixed 18288 18289 := g18287
private theorem h92_93 : Mixed 18289 18290 := r18289
private theorem h91_93 : Mixed 18288 18290 := mixed_join (b:=18289) h91_92 h92_93
private theorem h90_93 : Mixed 18287 18290 := mixed_join (b:=18288) h90_91 h91_93
private theorem h93_94 : Mixed 18290 18301 := g18289
private theorem h94_95 : Mixed 18301 18302 := r18301
private theorem h95_96 : Mixed 18302 18307 := g18301
private theorem h94_96 : Mixed 18301 18307 := mixed_join (b:=18302) h94_95 h95_96
private theorem h93_96 : Mixed 18290 18307 := mixed_join (b:=18301) h93_94 h94_96
private theorem h90_96 : Mixed 18287 18307 := mixed_join (b:=18290) h90_93 h93_96
private theorem h84_96 : Mixed 18253 18307 := mixed_join (b:=18287) h84_90 h90_96
private theorem h72_96 : Mixed 18211 18307 := mixed_join (b:=18253) h72_84 h84_96
private theorem h48_96 : Mixed 18097 18307 := mixed_join (b:=18211) h48_72 h72_96
private theorem h0_96 : Mixed 17891 18307 := mixed_join (b:=18097) h0_48 h48_96
public theorem rows : Mixed 17891 18307 := h0_96
end ButheNumeric.Rect.RectGroup044
