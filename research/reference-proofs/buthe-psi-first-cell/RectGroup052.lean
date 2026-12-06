module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup052
private theorem s21649x0_1 : Sum (candidate 21649) 1 192 155 := checked (by decide +kernel)
private theorem s21649x1_2 : Sum (candidate 21649) 193 89 1201 := checked (by decide +kernel)
private theorem s21649x0_2 : Sum (candidate 21649) 1 281 1356 := join (a:=1) (n:=192) (m:=89) (z:=155) (w:=1201) s21649x0_1 s21649x1_2
private theorem p21649x0_1 : Sum (page 21649) 0 32 42514 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21649x1_2 : Sum (page 21649) 32 32 (-34300) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21649x0_2 : Sum (page 21649) 0 64 8214 := join (a:=0) (n:=32) (m:=32) (z:=42514) (w:=(-34300)) p21649x0_1 p21649x1_2
private theorem p21649x2_3 : Sum (page 21649) 64 32 (-43788) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21649x3_4 : Sum (page 21649) 96 32 31046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21649x4_5 : Sum (page 21649) 128 32 4578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21649x3_5 : Sum (page 21649) 96 64 35624 := join (a:=96) (n:=32) (m:=32) (z:=31046) (w:=4578) p21649x3_4 p21649x4_5
private theorem p21649x2_5 : Sum (page 21649) 64 96 (-8164) := join (a:=64) (n:=32) (m:=64) (z:=(-43788)) (w:=35624) p21649x2_3 p21649x3_5
private theorem p21649x0_5 : Sum (page 21649) 0 160 50 := join (a:=0) (n:=64) (m:=96) (z:=8214) (w:=(-8164)) p21649x0_2 p21649x2_5
private theorem r21649 : Mixed 21649 21650 := rect_one (certify (K:=281) (blocks:=160) (s:=1356) (t:=50) (by decide +kernel) s21649x0_2 p21649x0_5 (by decide +kernel))
private theorem g21649 : Mixed 21650 21661 := from_sparse (skip_interval (n:=11) (w:=0x10f202018200a021d8100602) (by decide +kernel))
private theorem s21661x0_1 : Sum (candidate 21661) 1 192 69 := checked (by decide +kernel)
private theorem s21661x1_2 : Sum (candidate 21661) 193 89 1227 := checked (by decide +kernel)
private theorem s21661x0_2 : Sum (candidate 21661) 1 281 1296 := join (a:=1) (n:=192) (m:=89) (z:=69) (w:=1227) s21661x0_1 s21661x1_2
private theorem p21661x0_1 : Sum (page 21661) 0 32 42466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21661x1_2 : Sum (page 21661) 32 32 (-34239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21661x0_2 : Sum (page 21661) 0 64 8227 := join (a:=0) (n:=32) (m:=32) (z:=42466) (w:=(-34239)) p21661x0_1 p21661x1_2
private theorem p21661x2_3 : Sum (page 21661) 64 32 (-43715) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21661x3_4 : Sum (page 21661) 96 32 31067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21661x4_5 : Sum (page 21661) 128 32 4531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21661x3_5 : Sum (page 21661) 96 64 35598 := join (a:=96) (n:=32) (m:=32) (z:=31067) (w:=4531) p21661x3_4 p21661x4_5
private theorem p21661x2_5 : Sum (page 21661) 64 96 (-8117) := join (a:=64) (n:=32) (m:=64) (z:=(-43715)) (w:=35598) p21661x2_3 p21661x3_5
private theorem p21661x0_5 : Sum (page 21661) 0 160 110 := join (a:=0) (n:=64) (m:=96) (z:=8227) (w:=(-8117)) p21661x0_2 p21661x2_5
private theorem r21661 : Mixed 21661 21662 := rect_one (certify (K:=281) (blocks:=160) (s:=1296) (t:=110) (by decide +kernel) s21661x0_2 p21661x0_5 (by decide +kernel))
private theorem g21661 : Mixed 21662 21673 := from_sparse (skip_interval (n:=11) (w:=0x201a02018105e02028801202) (by decide +kernel))
private theorem s21673x0_1 : Sum (candidate 21673) 1 192 181 := checked (by decide +kernel)
private theorem s21673x1_2 : Sum (candidate 21673) 193 89 1310 := checked (by decide +kernel)
private theorem s21673x0_2 : Sum (candidate 21673) 1 281 1491 := join (a:=1) (n:=192) (m:=89) (z:=181) (w:=1310) s21673x0_1 s21673x1_2
private theorem p21673x0_1 : Sum (page 21673) 0 32 42445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21673x1_2 : Sum (page 21673) 32 32 (-34277) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21673x0_2 : Sum (page 21673) 0 64 8168 := join (a:=0) (n:=32) (m:=32) (z:=42445) (w:=(-34277)) p21673x0_1 p21673x1_2
private theorem p21673x2_3 : Sum (page 21673) 64 32 (-43771) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21673x3_4 : Sum (page 21673) 96 32 30985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21673x4_5 : Sum (page 21673) 128 32 4533 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21673x3_5 : Sum (page 21673) 96 64 35518 := join (a:=96) (n:=32) (m:=32) (z:=30985) (w:=4533) p21673x3_4 p21673x4_5
private theorem p21673x2_5 : Sum (page 21673) 64 96 (-8253) := join (a:=64) (n:=32) (m:=64) (z:=(-43771)) (w:=35518) p21673x2_3 p21673x3_5
private theorem p21673x0_5 : Sum (page 21673) 0 160 (-85) := join (a:=0) (n:=64) (m:=96) (z:=8168) (w:=(-8253)) p21673x0_2 p21673x2_5
private theorem r21673 : Mixed 21673 21674 := rect_one (certify (K:=281) (blocks:=160) (s:=1491) (t:=(-85)) (by decide +kernel) s21673x0_2 p21673x0_5 (by decide +kernel))
private theorem g21673 : Mixed 21674 21683 := from_sparse (skip_interval (n:=9) (w:=0x20d8400e021a8100602) (by decide +kernel))
private theorem s21683x0_1 : Sum (candidate 21683) 1 192 34 := checked (by decide +kernel)
private theorem s21683x1_2 : Sum (candidate 21683) 193 89 1128 := checked (by decide +kernel)
private theorem s21683x0_2 : Sum (candidate 21683) 1 281 1162 := join (a:=1) (n:=192) (m:=89) (z:=34) (w:=1128) s21683x0_1 s21683x1_2
private theorem p21683x0_1 : Sum (page 21683) 0 32 42466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21683x1_2 : Sum (page 21683) 32 32 (-34176) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21683x0_2 : Sum (page 21683) 0 64 8290 := join (a:=0) (n:=32) (m:=32) (z:=42466) (w:=(-34176)) p21683x0_1 p21683x1_2
private theorem p21683x2_3 : Sum (page 21683) 64 32 (-43706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21683x3_4 : Sum (page 21683) 96 32 31014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21683x4_5 : Sum (page 21683) 128 32 4646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21683x3_5 : Sum (page 21683) 96 64 35660 := join (a:=96) (n:=32) (m:=32) (z:=31014) (w:=4646) p21683x3_4 p21683x4_5
private theorem p21683x2_5 : Sum (page 21683) 64 96 (-8046) := join (a:=64) (n:=32) (m:=64) (z:=(-43706)) (w:=35660) p21683x2_3 p21683x3_5
private theorem p21683x0_5 : Sum (page 21683) 0 160 244 := join (a:=0) (n:=64) (m:=96) (z:=8290) (w:=(-8046)) p21683x0_2 p21683x2_5
private theorem r21683 : Mixed 21683 21684 := rect_one (certify (K:=281) (blocks:=160) (s:=1162) (t:=244) (by decide +kernel) s21683x0_2 p21683x0_5 (by decide +kernel))
private theorem g21683 : Mixed 21684 21701 := from_sparse (skip_interval (n:=17) (w:=0x4048081a40028080604368085208018080a04) (by decide +kernel))
private theorem s21701x0_1 : Sum (candidate 21701) 1 192 208 := checked (by decide +kernel)
private theorem s21701x1_2 : Sum (candidate 21701) 193 89 954 := checked (by decide +kernel)
private theorem s21701x0_2 : Sum (candidate 21701) 1 281 1162 := join (a:=1) (n:=192) (m:=89) (z:=208) (w:=954) s21701x0_1 s21701x1_2
private theorem p21701x0_1 : Sum (page 21701) 0 32 42447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21701x1_2 : Sum (page 21701) 32 32 (-34206) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21701x0_2 : Sum (page 21701) 0 64 8241 := join (a:=0) (n:=32) (m:=32) (z:=42447) (w:=(-34206)) p21701x0_1 p21701x1_2
private theorem p21701x2_3 : Sum (page 21701) 64 32 (-43651) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21701x3_4 : Sum (page 21701) 96 32 30978 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21701x4_5 : Sum (page 21701) 128 32 4676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21701x3_5 : Sum (page 21701) 96 64 35654 := join (a:=96) (n:=32) (m:=32) (z:=30978) (w:=4676) p21701x3_4 p21701x4_5
private theorem p21701x2_5 : Sum (page 21701) 64 96 (-7997) := join (a:=64) (n:=32) (m:=64) (z:=(-43651)) (w:=35654) p21701x2_3 p21701x3_5
private theorem p21701x0_5 : Sum (page 21701) 0 160 244 := join (a:=0) (n:=64) (m:=96) (z:=8241) (w:=(-7997)) p21701x0_2 p21701x2_5
private theorem r21701 : Mixed 21701 21702 := rect_one (certify (K:=281) (blocks:=160) (s:=1162) (t:=244) (by decide +kernel) s21701x0_2 p21701x0_5 (by decide +kernel))
private theorem g21701 : Mixed 21702 21713 := from_sparse (skip_interval (n:=11) (w:=0x400602088106202018201602) (by decide +kernel))
private theorem s21713x0_1 : Sum (candidate 21713) 1 192 264 := checked (by decide +kernel)
private theorem s21713x1_2 : Sum (candidate 21713) 193 89 978 := checked (by decide +kernel)
private theorem s21713x0_2 : Sum (candidate 21713) 1 281 1242 := join (a:=1) (n:=192) (m:=89) (z:=264) (w:=978) s21713x0_1 s21713x1_2
private theorem p21713x0_1 : Sum (page 21713) 0 32 42427 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21713x1_2 : Sum (page 21713) 32 32 (-34155) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21713x0_2 : Sum (page 21713) 0 64 8272 := join (a:=0) (n:=32) (m:=32) (z:=42427) (w:=(-34155)) p21713x0_1 p21713x1_2
private theorem p21713x2_3 : Sum (page 21713) 64 32 (-43651) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21713x3_4 : Sum (page 21713) 96 32 30931 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21713x4_5 : Sum (page 21713) 128 32 4612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21713x3_5 : Sum (page 21713) 96 64 35543 := join (a:=96) (n:=32) (m:=32) (z:=30931) (w:=4612) p21713x3_4 p21713x4_5
private theorem p21713x2_5 : Sum (page 21713) 64 96 (-8108) := join (a:=64) (n:=32) (m:=64) (z:=(-43651)) (w:=35543) p21713x2_3 p21713x3_5
private theorem p21713x0_5 : Sum (page 21713) 0 160 164 := join (a:=0) (n:=64) (m:=96) (z:=8272) (w:=(-8108)) p21713x0_2 p21713x2_5
private theorem r21713 : Mixed 21713 21714 := rect_one (certify (K:=281) (blocks:=160) (s:=1242) (t:=164) (by decide +kernel) s21713x0_2 p21713x0_5 (by decide +kernel))
private theorem g21713 : Mixed 21714 21727 := from_sparse (skip_interval (n:=13) (w:=0x20c8100602038204a02048100a02) (by decide +kernel))
private theorem s21727x0_1 : Sum (candidate 21727) 1 192 218 := checked (by decide +kernel)
private theorem s21727x1_2 : Sum (candidate 21727) 193 90 1060 := checked (by decide +kernel)
private theorem s21727x0_2 : Sum (candidate 21727) 1 282 1278 := join (a:=1) (n:=192) (m:=90) (z:=218) (w:=1060) s21727x0_1 s21727x1_2
private theorem p21727x0_1 : Sum (page 21727) 0 32 42381 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21727x1_2 : Sum (page 21727) 32 32 (-34211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21727x0_2 : Sum (page 21727) 0 64 8170 := join (a:=0) (n:=32) (m:=32) (z:=42381) (w:=(-34211)) p21727x0_1 p21727x1_2
private theorem p21727x2_3 : Sum (page 21727) 64 32 (-43533) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21727x3_4 : Sum (page 21727) 96 32 30939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21727x4_5 : Sum (page 21727) 128 31 (-4185) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21727x3_5 : Sum (page 21727) 96 63 26754 := join (a:=96) (n:=32) (m:=31) (z:=30939) (w:=(-4185)) p21727x3_4 p21727x4_5
private theorem p21727x2_5 : Sum (page 21727) 64 95 (-16779) := join (a:=64) (n:=32) (m:=63) (z:=(-43533)) (w:=26754) p21727x2_3 p21727x3_5
private theorem p21727x0_5 : Sum (page 21727) 0 159 (-8609) := join (a:=0) (n:=64) (m:=95) (z:=8170) (w:=(-16779)) p21727x0_2 p21727x2_5
private theorem r21727 : Mixed 21727 21728 := rect_one (certify (K:=282) (blocks:=159) (s:=1278) (t:=(-8609)) (by decide +kernel) s21727x0_2 p21727x0_5 (by decide +kernel))
private theorem g21727 : Mixed 21728 21737 := from_sparse (skip_interval (n:=9) (w:=0x80d808ce040f8080620) (by decide +kernel))
private theorem s21737x0_1 : Sum (candidate 21737) 1 192 191 := checked (by decide +kernel)
private theorem s21737x1_2 : Sum (candidate 21737) 193 90 1221 := checked (by decide +kernel)
private theorem s21737x0_2 : Sum (candidate 21737) 1 282 1412 := join (a:=1) (n:=192) (m:=90) (z:=191) (w:=1221) s21737x0_1 s21737x1_2
private theorem p21737x0_1 : Sum (page 21737) 0 32 42342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21737x1_2 : Sum (page 21737) 32 32 (-34150) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21737x0_2 : Sum (page 21737) 0 64 8192 := join (a:=0) (n:=32) (m:=32) (z:=42342) (w:=(-34150)) p21737x0_1 p21737x1_2
private theorem p21737x2_3 : Sum (page 21737) 64 32 (-43668) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21737x3_4 : Sum (page 21737) 96 32 30937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21737x4_5 : Sum (page 21737) 128 31 (-4204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21737x3_5 : Sum (page 21737) 96 63 26733 := join (a:=96) (n:=32) (m:=31) (z:=30937) (w:=(-4204)) p21737x3_4 p21737x4_5
private theorem p21737x2_5 : Sum (page 21737) 64 95 (-16935) := join (a:=64) (n:=32) (m:=63) (z:=(-43668)) (w:=26733) p21737x2_3 p21737x3_5
private theorem p21737x0_5 : Sum (page 21737) 0 159 (-8743) := join (a:=0) (n:=64) (m:=95) (z:=8192) (w:=(-16935)) p21737x0_2 p21737x2_5
private theorem r21737 : Mixed 21737 21738 := rect_one (certify (K:=282) (blocks:=159) (s:=1412) (t:=(-8743)) (by decide +kernel) s21737x0_2 p21737x0_5 (by decide +kernel))
private theorem g21737 : Mixed 21738 21739 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s21739x0_1 : Sum (candidate 21739) 1 192 151 := checked (by decide +kernel)
private theorem s21739x1_2 : Sum (candidate 21739) 193 90 1187 := checked (by decide +kernel)
private theorem s21739x0_2 : Sum (candidate 21739) 1 282 1338 := join (a:=1) (n:=192) (m:=90) (z:=151) (w:=1187) s21739x0_1 s21739x1_2
private theorem p21739x0_1 : Sum (page 21739) 0 32 42383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21739x1_2 : Sum (page 21739) 32 32 (-34148) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21739x0_2 : Sum (page 21739) 0 64 8235 := join (a:=0) (n:=32) (m:=32) (z:=42383) (w:=(-34148)) p21739x0_1 p21739x1_2
private theorem p21739x2_3 : Sum (page 21739) 64 32 (-43635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21739x3_4 : Sum (page 21739) 96 32 30950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21739x4_5 : Sum (page 21739) 128 31 (-4219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21739x3_5 : Sum (page 21739) 96 63 26731 := join (a:=96) (n:=32) (m:=31) (z:=30950) (w:=(-4219)) p21739x3_4 p21739x4_5
private theorem p21739x2_5 : Sum (page 21739) 64 95 (-16904) := join (a:=64) (n:=32) (m:=63) (z:=(-43635)) (w:=26731) p21739x2_3 p21739x3_5
private theorem p21739x0_5 : Sum (page 21739) 0 159 (-8669) := join (a:=0) (n:=64) (m:=95) (z:=8235) (w:=(-16904)) p21739x0_2 p21739x2_5
private theorem r21739 : Mixed 21739 21740 := rect_one (certify (K:=282) (blocks:=159) (s:=1338) (t:=(-8669)) (by decide +kernel) s21739x0_2 p21739x0_5 (by decide +kernel))
private theorem g21739 : Mixed 21740 21751 := from_sparse (skip_interval (n:=11) (w:=0x80e04018080a10088080604) (by decide +kernel))
private theorem s21751x0_1 : Sum (candidate 21751) 1 192 (-9) := checked (by decide +kernel)
private theorem s21751x1_2 : Sum (candidate 21751) 193 90 1255 := checked (by decide +kernel)
private theorem s21751x0_2 : Sum (candidate 21751) 1 282 1246 := join (a:=1) (n:=192) (m:=90) (z:=(-9)) (w:=1255) s21751x0_1 s21751x1_2
private theorem p21751x0_1 : Sum (page 21751) 0 32 42357 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21751x1_2 : Sum (page 21751) 32 32 (-34108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21751x0_2 : Sum (page 21751) 0 64 8249 := join (a:=0) (n:=32) (m:=32) (z:=42357) (w:=(-34108)) p21751x0_1 p21751x1_2
private theorem p21751x2_3 : Sum (page 21751) 64 32 (-43639) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21751x3_4 : Sum (page 21751) 96 32 30936 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21751x4_5 : Sum (page 21751) 128 31 (-4123) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21751x3_5 : Sum (page 21751) 96 63 26813 := join (a:=96) (n:=32) (m:=31) (z:=30936) (w:=(-4123)) p21751x3_4 p21751x4_5
private theorem p21751x2_5 : Sum (page 21751) 64 95 (-16826) := join (a:=64) (n:=32) (m:=63) (z:=(-43639)) (w:=26813) p21751x2_3 p21751x3_5
private theorem p21751x0_5 : Sum (page 21751) 0 159 (-8577) := join (a:=0) (n:=64) (m:=95) (z:=8249) (w:=(-16826)) p21751x0_2 p21751x2_5
private theorem r21751 : Mixed 21751 21752 := rect_one (certify (K:=282) (blocks:=159) (s:=1246) (t:=(-8577)) (by decide +kernel) s21751x0_2 p21751x0_5 (by decide +kernel))
private theorem g21751 : Mixed 21752 21757 := from_sparse (skip_interval (n:=5) (w:=0x4028081208) (by decide +kernel))
private theorem s21757x0_1 : Sum (candidate 21757) 1 192 (-67) := checked (by decide +kernel)
private theorem s21757x1_2 : Sum (candidate 21757) 193 90 1256 := checked (by decide +kernel)
private theorem s21757x0_2 : Sum (candidate 21757) 1 282 1189 := join (a:=1) (n:=192) (m:=90) (z:=(-67)) (w:=1256) s21757x0_1 s21757x1_2
private theorem p21757x0_1 : Sum (page 21757) 0 32 42351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21757x1_2 : Sum (page 21757) 32 32 (-34121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21757x0_2 : Sum (page 21757) 0 64 8230 := join (a:=0) (n:=32) (m:=32) (z:=42351) (w:=(-34121)) p21757x0_1 p21757x1_2
private theorem p21757x2_3 : Sum (page 21757) 64 32 (-43567) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21757x3_4 : Sum (page 21757) 96 32 30916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21757x4_5 : Sum (page 21757) 128 31 (-4099) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21757x3_5 : Sum (page 21757) 96 63 26817 := join (a:=96) (n:=32) (m:=31) (z:=30916) (w:=(-4099)) p21757x3_4 p21757x4_5
private theorem p21757x2_5 : Sum (page 21757) 64 95 (-16750) := join (a:=64) (n:=32) (m:=63) (z:=(-43567)) (w:=26817) p21757x2_3 p21757x3_5
private theorem p21757x0_5 : Sum (page 21757) 0 159 (-8520) := join (a:=0) (n:=64) (m:=95) (z:=8230) (w:=(-16750)) p21757x0_2 p21757x2_5
private theorem r21757 : Mixed 21757 21758 := rect_one (certify (K:=282) (blocks:=159) (s:=1189) (t:=(-8520)) (by decide +kernel) s21757x0_2 p21757x0_5 (by decide +kernel))
private theorem g21757 : Mixed 21758 21767 := from_sparse (skip_interval (n:=9) (w:=0x2018100e02179540602) (by decide +kernel))
private theorem s21767x0_1 : Sum (candidate 21767) 1 192 (-68) := checked (by decide +kernel)
private theorem s21767x1_2 : Sum (candidate 21767) 193 90 1257 := checked (by decide +kernel)
private theorem s21767x0_2 : Sum (candidate 21767) 1 282 1189 := join (a:=1) (n:=192) (m:=90) (z:=(-68)) (w:=1257) s21767x0_1 s21767x1_2
private theorem p21767x0_1 : Sum (page 21767) 0 32 42291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21767x1_2 : Sum (page 21767) 32 32 (-34126) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21767x0_2 : Sum (page 21767) 0 64 8165 := join (a:=0) (n:=32) (m:=32) (z:=42291) (w:=(-34126)) p21767x0_1 p21767x1_2
private theorem p21767x2_3 : Sum (page 21767) 64 32 (-43474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21767x3_4 : Sum (page 21767) 96 32 30905 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21767x4_5 : Sum (page 21767) 128 31 (-4116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21767x3_5 : Sum (page 21767) 96 63 26789 := join (a:=96) (n:=32) (m:=31) (z:=30905) (w:=(-4116)) p21767x3_4 p21767x4_5
private theorem p21767x2_5 : Sum (page 21767) 64 95 (-16685) := join (a:=64) (n:=32) (m:=63) (z:=(-43474)) (w:=26789) p21767x2_3 p21767x3_5
private theorem p21767x0_5 : Sum (page 21767) 0 159 (-8520) := join (a:=0) (n:=64) (m:=95) (z:=8165) (w:=(-16685)) p21767x0_2 p21767x2_5
private theorem r21767 : Mixed 21767 21768 := rect_one (certify (K:=282) (blocks:=159) (s:=1189) (t:=(-8520)) (by decide +kernel) s21767x0_2 p21767x0_5 (by decide +kernel))
private theorem g21767 : Mixed 21768 21773 := from_sparse (skip_interval (n:=5) (w:=0x4048081608) (by decide +kernel))
private theorem s21773x0_1 : Sum (candidate 21773) 1 192 (-62) := checked (by decide +kernel)
private theorem s21773x1_2 : Sum (candidate 21773) 193 90 1255 := checked (by decide +kernel)
private theorem s21773x0_2 : Sum (candidate 21773) 1 282 1193 := join (a:=1) (n:=192) (m:=90) (z:=(-62)) (w:=1255) s21773x0_1 s21773x1_2
private theorem p21773x0_1 : Sum (page 21773) 0 32 42294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21773x1_2 : Sum (page 21773) 32 32 (-33992) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21773x0_2 : Sum (page 21773) 0 64 8302 := join (a:=0) (n:=32) (m:=32) (z:=42294) (w:=(-33992)) p21773x0_1 p21773x1_2
private theorem p21773x2_3 : Sum (page 21773) 64 32 (-43551) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21773x3_4 : Sum (page 21773) 96 32 30807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21773x4_5 : Sum (page 21773) 128 31 (-4082) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21773x3_5 : Sum (page 21773) 96 63 26725 := join (a:=96) (n:=32) (m:=31) (z:=30807) (w:=(-4082)) p21773x3_4 p21773x4_5
private theorem p21773x2_5 : Sum (page 21773) 64 95 (-16826) := join (a:=64) (n:=32) (m:=63) (z:=(-43551)) (w:=26725) p21773x2_3 p21773x3_5
private theorem p21773x0_5 : Sum (page 21773) 0 159 (-8524) := join (a:=0) (n:=64) (m:=95) (z:=8302) (w:=(-16826)) p21773x0_2 p21773x2_5
private theorem r21773 : Mixed 21773 21774 := rect_one (certify (K:=282) (blocks:=159) (s:=1193) (t:=(-8524)) (by decide +kernel) s21773x0_2 p21773x0_5 (by decide +kernel))
private theorem g21773 : Mixed 21774 21787 := from_sparse (skip_interval (n:=13) (w:=0x20282006020b8103a02018403202) (by decide +kernel))
private theorem s21787x0_1 : Sum (candidate 21787) 1 192 114 := checked (by decide +kernel)
private theorem s21787x1_2 : Sum (candidate 21787) 193 89 1136 := checked (by decide +kernel)
private theorem s21787x0_2 : Sum (candidate 21787) 1 281 1250 := join (a:=1) (n:=192) (m:=89) (z:=114) (w:=1136) s21787x0_1 s21787x1_2
private theorem p21787x0_1 : Sum (page 21787) 0 32 42267 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21787x1_2 : Sum (page 21787) 32 32 (-34079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21787x0_2 : Sum (page 21787) 0 64 8188 := join (a:=0) (n:=32) (m:=32) (z:=42267) (w:=(-34079)) p21787x0_1 p21787x1_2
private theorem p21787x2_3 : Sum (page 21787) 64 32 (-43490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21787x3_4 : Sum (page 21787) 96 32 30872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21787x4_5 : Sum (page 21787) 128 31 (-4125) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21787x3_5 : Sum (page 21787) 96 63 26747 := join (a:=96) (n:=32) (m:=31) (z:=30872) (w:=(-4125)) p21787x3_4 p21787x4_5
private theorem p21787x2_5 : Sum (page 21787) 64 95 (-16743) := join (a:=64) (n:=32) (m:=63) (z:=(-43490)) (w:=26747) p21787x2_3 p21787x3_5
private theorem p21787x0_5 : Sum (page 21787) 0 159 (-8555) := join (a:=0) (n:=64) (m:=95) (z:=8188) (w:=(-16743)) p21787x0_2 p21787x2_5
private theorem r21787 : Mixed 21787 21788 := rect_one (certify (K:=281) (blocks:=159) (s:=1250) (t:=(-8555)) (by decide +kernel) s21787x0_2 p21787x0_5 (by decide +kernel))
private theorem g21787 : Mixed 21788 21799 := from_sparse (skip_interval (n:=11) (w:=0x88e0401808262003808a204) (by decide +kernel))
private theorem s21799x0_1 : Sum (candidate 21799) 1 192 182 := checked (by decide +kernel)
private theorem s21799x1_2 : Sum (candidate 21799) 193 89 1012 := checked (by decide +kernel)
private theorem s21799x0_2 : Sum (candidate 21799) 1 281 1194 := join (a:=1) (n:=192) (m:=89) (z:=182) (w:=1012) s21799x0_1 s21799x1_2
private theorem p21799x0_1 : Sum (page 21799) 0 32 42286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21799x1_2 : Sum (page 21799) 32 32 (-34060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21799x0_2 : Sum (page 21799) 0 64 8226 := join (a:=0) (n:=32) (m:=32) (z:=42286) (w:=(-34060)) p21799x0_1 p21799x1_2
private theorem p21799x2_3 : Sum (page 21799) 64 32 (-43461) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21799x3_4 : Sum (page 21799) 96 32 30842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21799x4_5 : Sum (page 21799) 128 31 (-4106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21799x3_5 : Sum (page 21799) 96 63 26736 := join (a:=96) (n:=32) (m:=31) (z:=30842) (w:=(-4106)) p21799x3_4 p21799x4_5
private theorem p21799x2_5 : Sum (page 21799) 64 95 (-16725) := join (a:=64) (n:=32) (m:=63) (z:=(-43461)) (w:=26736) p21799x2_3 p21799x3_5
private theorem p21799x0_5 : Sum (page 21799) 0 159 (-8499) := join (a:=0) (n:=64) (m:=95) (z:=8226) (w:=(-16725)) p21799x0_2 p21799x2_5
private theorem r21799 : Mixed 21799 21800 := rect_one (certify (K:=281) (blocks:=159) (s:=1194) (t:=(-8499)) (by decide +kernel) s21799x0_2 p21799x0_5 (by decide +kernel))
private theorem g21799 : Mixed 21800 21803 := from_sparse (skip_interval (n:=3) (w:=0x80608) (by decide +kernel))
private theorem s21803x0_1 : Sum (candidate 21803) 1 192 167 := checked (by decide +kernel)
private theorem s21803x1_2 : Sum (candidate 21803) 193 89 1031 := checked (by decide +kernel)
private theorem s21803x0_2 : Sum (candidate 21803) 1 281 1198 := join (a:=1) (n:=192) (m:=89) (z:=167) (w:=1031) s21803x0_1 s21803x1_2
private theorem p21803x0_1 : Sum (page 21803) 0 32 42216 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21803x1_2 : Sum (page 21803) 32 32 (-33922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21803x0_2 : Sum (page 21803) 0 64 8294 := join (a:=0) (n:=32) (m:=32) (z:=42216) (w:=(-33922)) p21803x0_1 p21803x1_2
private theorem p21803x2_3 : Sum (page 21803) 64 32 (-43461) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21803x3_4 : Sum (page 21803) 96 32 30830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21803x4_5 : Sum (page 21803) 128 31 (-4166) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21803x3_5 : Sum (page 21803) 96 63 26664 := join (a:=96) (n:=32) (m:=31) (z:=30830) (w:=(-4166)) p21803x3_4 p21803x4_5
private theorem p21803x2_5 : Sum (page 21803) 64 95 (-16797) := join (a:=64) (n:=32) (m:=63) (z:=(-43461)) (w:=26664) p21803x2_3 p21803x3_5
private theorem p21803x0_5 : Sum (page 21803) 0 159 (-8503) := join (a:=0) (n:=64) (m:=95) (z:=8294) (w:=(-16797)) p21803x0_2 p21803x2_5
private theorem r21803 : Mixed 21803 21804 := rect_one (certify (K:=281) (blocks:=159) (s:=1198) (t:=(-8503)) (by decide +kernel) s21803x0_2 p21803x0_5 (by decide +kernel))
private theorem g21803 : Mixed 21804 21817 := from_sparse (skip_interval (n:=13) (w:=0x802808060408808e210048080a04) (by decide +kernel))
private theorem s21817x0_1 : Sum (candidate 21817) 1 192 244 := checked (by decide +kernel)
private theorem s21817x1_2 : Sum (candidate 21817) 193 89 1074 := checked (by decide +kernel)
private theorem s21817x0_2 : Sum (candidate 21817) 1 281 1318 := join (a:=1) (n:=192) (m:=89) (z:=244) (w:=1074) s21817x0_1 s21817x1_2
private theorem p21817x0_1 : Sum (page 21817) 0 32 42179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21817x1_2 : Sum (page 21817) 32 32 (-34035) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21817x0_2 : Sum (page 21817) 0 64 8144 := join (a:=0) (n:=32) (m:=32) (z:=42179) (w:=(-34035)) p21817x0_1 p21817x1_2
private theorem p21817x2_3 : Sum (page 21817) 64 32 (-43441) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21817x3_4 : Sum (page 21817) 96 32 30819 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21817x4_5 : Sum (page 21817) 128 31 (-4145) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21817x3_5 : Sum (page 21817) 96 63 26674 := join (a:=96) (n:=32) (m:=31) (z:=30819) (w:=(-4145)) p21817x3_4 p21817x4_5
private theorem p21817x2_5 : Sum (page 21817) 64 95 (-16767) := join (a:=64) (n:=32) (m:=63) (z:=(-43441)) (w:=26674) p21817x2_3 p21817x3_5
private theorem p21817x0_5 : Sum (page 21817) 0 159 (-8623) := join (a:=0) (n:=64) (m:=95) (z:=8144) (w:=(-16767)) p21817x0_2 p21817x2_5
private theorem r21817 : Mixed 21817 21818 := rect_one (certify (K:=281) (blocks:=159) (s:=1318) (t:=(-8623)) (by decide +kernel) s21817x0_2 p21817x0_5 (by decide +kernel))
private theorem g21817 : Mixed 21818 21821 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s21821x0_1 : Sum (candidate 21821) 1 192 170 := checked (by decide +kernel)
private theorem s21821x1_2 : Sum (candidate 21821) 193 89 1106 := checked (by decide +kernel)
private theorem s21821x0_2 : Sum (candidate 21821) 1 281 1276 := join (a:=1) (n:=192) (m:=89) (z:=170) (w:=1106) s21821x0_1 s21821x1_2
private theorem p21821x0_1 : Sum (page 21821) 0 32 42243 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21821x1_2 : Sum (page 21821) 32 32 (-34020) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21821x0_2 : Sum (page 21821) 0 64 8223 := join (a:=0) (n:=32) (m:=32) (z:=42243) (w:=(-34020)) p21821x0_1 p21821x1_2
private theorem p21821x2_3 : Sum (page 21821) 64 32 (-43472) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21821x3_4 : Sum (page 21821) 96 32 30812 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21821x4_5 : Sum (page 21821) 128 31 (-4144) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21821x3_5 : Sum (page 21821) 96 63 26668 := join (a:=96) (n:=32) (m:=31) (z:=30812) (w:=(-4144)) p21821x3_4 p21821x4_5
private theorem p21821x2_5 : Sum (page 21821) 64 95 (-16804) := join (a:=64) (n:=32) (m:=63) (z:=(-43472)) (w:=26668) p21821x2_3 p21821x3_5
private theorem p21821x0_5 : Sum (page 21821) 0 159 (-8581) := join (a:=0) (n:=64) (m:=95) (z:=8223) (w:=(-16804)) p21821x0_2 p21821x2_5
private theorem r21821 : Mixed 21821 21822 := rect_one (certify (K:=281) (blocks:=159) (s:=1276) (t:=(-8581)) (by decide +kernel) s21821x0_2 p21821x0_5 (by decide +kernel))
private theorem g21821 : Mixed 21822 21839 := from_sparse (skip_interval (n:=17) (w:=0x2018100a02038200602298101a02049011602) (by decide +kernel))
private theorem s21839x0_1 : Sum (candidate 21839) 1 192 30 := checked (by decide +kernel)
private theorem s21839x1_2 : Sum (candidate 21839) 193 89 1205 := checked (by decide +kernel)
private theorem s21839x0_2 : Sum (candidate 21839) 1 281 1235 := join (a:=1) (n:=192) (m:=89) (z:=30) (w:=1205) s21839x0_1 s21839x1_2
private theorem p21839x0_1 : Sum (page 21839) 0 32 42135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21839x1_2 : Sum (page 21839) 32 32 (-33904) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21839x0_2 : Sum (page 21839) 0 64 8231 := join (a:=0) (n:=32) (m:=32) (z:=42135) (w:=(-33904)) p21839x0_1 p21839x1_2
private theorem p21839x2_3 : Sum (page 21839) 64 32 (-43403) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21839x3_4 : Sum (page 21839) 96 32 30722 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21839x4_5 : Sum (page 21839) 128 31 (-4090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21839x3_5 : Sum (page 21839) 96 63 26632 := join (a:=96) (n:=32) (m:=31) (z:=30722) (w:=(-4090)) p21839x3_4 p21839x4_5
private theorem p21839x2_5 : Sum (page 21839) 64 95 (-16771) := join (a:=64) (n:=32) (m:=63) (z:=(-43403)) (w:=26632) p21839x2_3 p21839x3_5
private theorem p21839x0_5 : Sum (page 21839) 0 159 (-8540) := join (a:=0) (n:=64) (m:=95) (z:=8231) (w:=(-16771)) p21839x0_2 p21839x2_5
private theorem r21839 : Mixed 21839 21840 := rect_one (certify (K:=281) (blocks:=159) (s:=1235) (t:=(-8540)) (by decide +kernel) s21839x0_2 p21839x0_5 (by decide +kernel))
private theorem g21839 : Mixed 21840 21841 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s21841x0_1 : Sum (candidate 21841) 1 192 (-6) := checked (by decide +kernel)
private theorem s21841x1_2 : Sum (candidate 21841) 193 89 1246 := checked (by decide +kernel)
private theorem s21841x0_2 : Sum (candidate 21841) 1 281 1240 := join (a:=1) (n:=192) (m:=89) (z:=(-6)) (w:=1246) s21841x0_1 s21841x1_2
private theorem p21841x0_1 : Sum (page 21841) 0 32 42123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21841x1_2 : Sum (page 21841) 32 32 (-33910) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21841x0_2 : Sum (page 21841) 0 64 8213 := join (a:=0) (n:=32) (m:=32) (z:=42123) (w:=(-33910)) p21841x0_1 p21841x1_2
private theorem p21841x2_3 : Sum (page 21841) 64 32 (-43398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21841x3_4 : Sum (page 21841) 96 32 30731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21841x4_5 : Sum (page 21841) 128 31 (-4091) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21841x3_5 : Sum (page 21841) 96 63 26640 := join (a:=96) (n:=32) (m:=31) (z:=30731) (w:=(-4091)) p21841x3_4 p21841x4_5
private theorem p21841x2_5 : Sum (page 21841) 64 95 (-16758) := join (a:=64) (n:=32) (m:=63) (z:=(-43398)) (w:=26640) p21841x2_3 p21841x3_5
private theorem p21841x0_5 : Sum (page 21841) 0 159 (-8545) := join (a:=0) (n:=64) (m:=95) (z:=8213) (w:=(-16758)) p21841x0_2 p21841x2_5
private theorem r21841 : Mixed 21841 21842 := rect_one (certify (K:=281) (blocks:=159) (s:=1240) (t:=(-8545)) (by decide +kernel) s21841x0_2 p21841x0_5 (by decide +kernel))
private theorem g21841 : Mixed 21842 21851 := from_sparse (skip_interval (n:=9) (w:=0x2018200e02028103602) (by decide +kernel))
private theorem s21851x0_1 : Sum (candidate 21851) 1 192 (-58) := checked (by decide +kernel)
private theorem s21851x1_2 : Sum (candidate 21851) 193 89 1275 := checked (by decide +kernel)
private theorem s21851x0_2 : Sum (candidate 21851) 1 281 1217 := join (a:=1) (n:=192) (m:=89) (z:=(-58)) (w:=1275) s21851x0_1 s21851x1_2
private theorem p21851x0_1 : Sum (page 21851) 0 32 42159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21851x1_2 : Sum (page 21851) 32 32 (-34034) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21851x0_2 : Sum (page 21851) 0 64 8125 := join (a:=0) (n:=32) (m:=32) (z:=42159) (w:=(-34034)) p21851x0_1 p21851x1_2
private theorem p21851x2_3 : Sum (page 21851) 64 32 (-43362) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21851x3_4 : Sum (page 21851) 96 32 30801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21851x4_5 : Sum (page 21851) 128 31 (-4086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21851x3_5 : Sum (page 21851) 96 63 26715 := join (a:=96) (n:=32) (m:=31) (z:=30801) (w:=(-4086)) p21851x3_4 p21851x4_5
private theorem p21851x2_5 : Sum (page 21851) 64 95 (-16647) := join (a:=64) (n:=32) (m:=63) (z:=(-43362)) (w:=26715) p21851x2_3 p21851x3_5
private theorem p21851x0_5 : Sum (page 21851) 0 159 (-8522) := join (a:=0) (n:=64) (m:=95) (z:=8125) (w:=(-16647)) p21851x0_2 p21851x2_5
private theorem r21851 : Mixed 21851 21852 := rect_one (certify (K:=281) (blocks:=159) (s:=1217) (t:=(-8522)) (by decide +kernel) s21851x0_2 p21851x0_5 (by decide +kernel))
private theorem g21851 : Mixed 21852 21859 := from_sparse (skip_interval (n:=7) (w:=0x81620018081a04) (by decide +kernel))
private theorem s21859x0_1 : Sum (candidate 21859) 1 192 (-46) := checked (by decide +kernel)
private theorem s21859x1_2 : Sum (candidate 21859) 193 88 1316 := checked (by decide +kernel)
private theorem s21859x0_2 : Sum (candidate 21859) 1 280 1270 := join (a:=1) (n:=192) (m:=88) (z:=(-46)) (w:=1316) s21859x0_1 s21859x1_2
private theorem p21859x0_1 : Sum (page 21859) 0 32 42105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21859x1_2 : Sum (page 21859) 32 32 (-33913) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21859x0_2 : Sum (page 21859) 0 64 8192 := join (a:=0) (n:=32) (m:=32) (z:=42105) (w:=(-33913)) p21859x0_1 p21859x1_2
private theorem p21859x2_3 : Sum (page 21859) 64 32 (-43375) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21859x3_4 : Sum (page 21859) 96 32 30712 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21859x4_5 : Sum (page 21859) 128 31 (-4078) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21859x3_5 : Sum (page 21859) 96 63 26634 := join (a:=96) (n:=32) (m:=31) (z:=30712) (w:=(-4078)) p21859x3_4 p21859x4_5
private theorem p21859x2_5 : Sum (page 21859) 64 95 (-16741) := join (a:=64) (n:=32) (m:=63) (z:=(-43375)) (w:=26634) p21859x2_3 p21859x3_5
private theorem p21859x0_5 : Sum (page 21859) 0 159 (-8549) := join (a:=0) (n:=64) (m:=95) (z:=8192) (w:=(-16741)) p21859x0_2 p21859x2_5
private theorem r21859 : Mixed 21859 21860 := rect_one (certify (K:=280) (blocks:=159) (s:=1270) (t:=(-8549)) (by decide +kernel) s21859x0_2 p21859x0_5 (by decide +kernel))
private theorem g21859 : Mixed 21860 21863 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s21863x0_1 : Sum (candidate 21863) 1 192 23 := checked (by decide +kernel)
private theorem s21863x1_2 : Sum (candidate 21863) 193 88 1243 := checked (by decide +kernel)
private theorem s21863x0_2 : Sum (candidate 21863) 1 280 1266 := join (a:=1) (n:=192) (m:=88) (z:=23) (w:=1243) s21863x0_1 s21863x1_2
private theorem p21863x0_1 : Sum (page 21863) 0 32 42135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21863x1_2 : Sum (page 21863) 32 32 (-33964) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21863x0_2 : Sum (page 21863) 0 64 8171 := join (a:=0) (n:=32) (m:=32) (z:=42135) (w:=(-33964)) p21863x0_1 p21863x1_2
private theorem p21863x2_3 : Sum (page 21863) 64 32 (-43351) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21863x3_4 : Sum (page 21863) 96 32 30751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21863x4_5 : Sum (page 21863) 128 31 (-4116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21863x3_5 : Sum (page 21863) 96 63 26635 := join (a:=96) (n:=32) (m:=31) (z:=30751) (w:=(-4116)) p21863x3_4 p21863x4_5
private theorem p21863x2_5 : Sum (page 21863) 64 95 (-16716) := join (a:=64) (n:=32) (m:=63) (z:=(-43351)) (w:=26635) p21863x2_3 p21863x3_5
private theorem p21863x0_5 : Sum (page 21863) 0 159 (-8545) := join (a:=0) (n:=64) (m:=95) (z:=8171) (w:=(-16716)) p21863x0_2 p21863x2_5
private theorem r21863 : Mixed 21863 21864 := rect_one (certify (K:=280) (blocks:=159) (s:=1266) (t:=(-8545)) (by decide +kernel) s21863x0_2 p21863x0_5 (by decide +kernel))
private theorem g21863 : Mixed 21864 21871 := from_sparse (skip_interval (n:=7) (w:=0x82604018080a08) (by decide +kernel))
private theorem s21871x0_1 : Sum (candidate 21871) 1 192 (-27) := checked (by decide +kernel)
private theorem s21871x1_2 : Sum (candidate 21871) 193 88 1239 := checked (by decide +kernel)
private theorem s21871x0_2 : Sum (candidate 21871) 1 280 1212 := join (a:=1) (n:=192) (m:=88) (z:=(-27)) (w:=1239) s21871x0_1 s21871x1_2
private theorem p21871x0_1 : Sum (page 21871) 0 32 42121 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21871x1_2 : Sum (page 21871) 32 32 (-33905) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21871x0_2 : Sum (page 21871) 0 64 8216 := join (a:=0) (n:=32) (m:=32) (z:=42121) (w:=(-33905)) p21871x0_1 p21871x1_2
private theorem p21871x2_3 : Sum (page 21871) 64 32 (-43334) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21871x3_4 : Sum (page 21871) 96 32 30767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21871x4_5 : Sum (page 21871) 128 31 (-4140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21871x3_5 : Sum (page 21871) 96 63 26627 := join (a:=96) (n:=32) (m:=31) (z:=30767) (w:=(-4140)) p21871x3_4 p21871x4_5
private theorem p21871x2_5 : Sum (page 21871) 64 95 (-16707) := join (a:=64) (n:=32) (m:=63) (z:=(-43334)) (w:=26627) p21871x2_3 p21871x3_5
private theorem p21871x0_5 : Sum (page 21871) 0 159 (-8491) := join (a:=0) (n:=64) (m:=95) (z:=8216) (w:=(-16707)) p21871x0_2 p21871x2_5
private theorem r21871 : Mixed 21871 21872 := rect_one (certify (K:=280) (blocks:=159) (s:=1212) (t:=(-8491)) (by decide +kernel) s21871x0_2 p21871x0_5 (by decide +kernel))
private theorem g21871 : Mixed 21872 21881 := from_sparse (skip_interval (n:=9) (w:=0x8048090604038080610) (by decide +kernel))
private theorem s21881x0_1 : Sum (candidate 21881) 1 192 121 := checked (by decide +kernel)
private theorem s21881x1_2 : Sum (candidate 21881) 193 88 1165 := checked (by decide +kernel)
private theorem s21881x0_2 : Sum (candidate 21881) 1 280 1286 := join (a:=1) (n:=192) (m:=88) (z:=121) (w:=1165) s21881x0_1 s21881x1_2
private theorem p21881x0_1 : Sum (page 21881) 0 32 42131 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21881x1_2 : Sum (page 21881) 32 32 (-34000) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21881x0_2 : Sum (page 21881) 0 64 8131 := join (a:=0) (n:=32) (m:=32) (z:=42131) (w:=(-34000)) p21881x0_1 p21881x1_2
private theorem p21881x2_3 : Sum (page 21881) 64 32 (-43323) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21881x3_4 : Sum (page 21881) 96 32 30731 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21881x4_5 : Sum (page 21881) 128 31 (-4104) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21881x3_5 : Sum (page 21881) 96 63 26627 := join (a:=96) (n:=32) (m:=31) (z:=30731) (w:=(-4104)) p21881x3_4 p21881x4_5
private theorem p21881x2_5 : Sum (page 21881) 64 95 (-16696) := join (a:=64) (n:=32) (m:=63) (z:=(-43323)) (w:=26627) p21881x2_3 p21881x3_5
private theorem p21881x0_5 : Sum (page 21881) 0 159 (-8565) := join (a:=0) (n:=64) (m:=95) (z:=8131) (w:=(-16696)) p21881x0_2 p21881x2_5
private theorem r21881 : Mixed 21881 21882 := rect_one (certify (K:=280) (blocks:=159) (s:=1286) (t:=(-8565)) (by decide +kernel) s21881x0_2 p21881x0_5 (by decide +kernel))
private theorem g21881 : Mixed 21882 21893 := from_sparse (skip_interval (n:=11) (w:=0x10060203a005602018109e02) (by decide +kernel))
private theorem s21893x0_1 : Sum (candidate 21893) 1 192 245 := checked (by decide +kernel)
private theorem s21893x1_2 : Sum (candidate 21893) 193 88 1039 := checked (by decide +kernel)
private theorem s21893x0_2 : Sum (candidate 21893) 1 280 1284 := join (a:=1) (n:=192) (m:=88) (z:=245) (w:=1039) s21893x0_1 s21893x1_2
private theorem p21893x0_1 : Sum (page 21893) 0 32 42129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21893x1_2 : Sum (page 21893) 32 32 (-33871) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21893x0_2 : Sum (page 21893) 0 64 8258 := join (a:=0) (n:=32) (m:=32) (z:=42129) (w:=(-33871)) p21893x0_1 p21893x1_2
private theorem p21893x2_3 : Sum (page 21893) 64 32 (-43267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21893x3_4 : Sum (page 21893) 96 32 30646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21893x4_5 : Sum (page 21893) 128 31 (-4200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21893x3_5 : Sum (page 21893) 96 63 26446 := join (a:=96) (n:=32) (m:=31) (z:=30646) (w:=(-4200)) p21893x3_4 p21893x4_5
private theorem p21893x2_5 : Sum (page 21893) 64 95 (-16821) := join (a:=64) (n:=32) (m:=63) (z:=(-43267)) (w:=26446) p21893x2_3 p21893x3_5
private theorem p21893x0_5 : Sum (page 21893) 0 159 (-8563) := join (a:=0) (n:=64) (m:=95) (z:=8258) (w:=(-16821)) p21893x0_2 p21893x2_5
private theorem r21893 : Mixed 21893 21894 := rect_one (certify (K:=280) (blocks:=159) (s:=1284) (t:=(-8563)) (by decide +kernel) s21893x0_2 p21893x0_5 (by decide +kernel))
private theorem g21893 : Mixed 21894 21911 := from_sparse (skip_interval (n:=17) (w:=0x20181026020284006023c8107a020d8200a02) (by decide +kernel))
private theorem s21911x0_1 : Sum (candidate 21911) 1 192 181 := checked (by decide +kernel)
private theorem s21911x1_2 : Sum (candidate 21911) 193 88 1131 := checked (by decide +kernel)
private theorem s21911x0_2 : Sum (candidate 21911) 1 280 1312 := join (a:=1) (n:=192) (m:=88) (z:=181) (w:=1131) s21911x0_1 s21911x1_2
private theorem p21911x0_1 : Sum (page 21911) 0 32 42034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21911x1_2 : Sum (page 21911) 32 32 (-33928) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21911x0_2 : Sum (page 21911) 0 64 8106 := join (a:=0) (n:=32) (m:=32) (z:=42034) (w:=(-33928)) p21911x0_1 p21911x1_2
private theorem p21911x2_3 : Sum (page 21911) 64 32 (-43250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21911x3_4 : Sum (page 21911) 96 32 30681 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21911x4_5 : Sum (page 21911) 128 31 (-4128) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21911x3_5 : Sum (page 21911) 96 63 26553 := join (a:=96) (n:=32) (m:=31) (z:=30681) (w:=(-4128)) p21911x3_4 p21911x4_5
private theorem p21911x2_5 : Sum (page 21911) 64 95 (-16697) := join (a:=64) (n:=32) (m:=63) (z:=(-43250)) (w:=26553) p21911x2_3 p21911x3_5
private theorem p21911x0_5 : Sum (page 21911) 0 159 (-8591) := join (a:=0) (n:=64) (m:=95) (z:=8106) (w:=(-16697)) p21911x0_2 p21911x2_5
private theorem r21911 : Mixed 21911 21912 := rect_one (certify (K:=280) (blocks:=159) (s:=1312) (t:=(-8591)) (by decide +kernel) s21911x0_2 p21911x0_5 (by decide +kernel))
private theorem g21911 : Mixed 21912 21929 := from_sparse (skip_interval (n:=17) (w:=0x80180832040580806200b8080e04048082208) (by decide +kernel))
private theorem s21929x0_1 : Sum (candidate 21929) 1 192 (-92) := checked (by decide +kernel)
private theorem s21929x1_2 : Sum (candidate 21929) 193 88 1194 := checked (by decide +kernel)
private theorem s21929x0_2 : Sum (candidate 21929) 1 280 1102 := join (a:=1) (n:=192) (m:=88) (z:=(-92)) (w:=1194) s21929x0_1 s21929x1_2
private theorem p21929x0_1 : Sum (page 21929) 0 32 41971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21929x1_2 : Sum (page 21929) 32 32 (-33838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21929x0_2 : Sum (page 21929) 0 64 8133 := join (a:=0) (n:=32) (m:=32) (z:=41971) (w:=(-33838)) p21929x0_1 p21929x1_2
private theorem p21929x2_3 : Sum (page 21929) 64 32 (-43202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21929x3_4 : Sum (page 21929) 96 32 30724 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21929x4_5 : Sum (page 21929) 128 31 (-4036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21929x3_5 : Sum (page 21929) 96 63 26688 := join (a:=96) (n:=32) (m:=31) (z:=30724) (w:=(-4036)) p21929x3_4 p21929x4_5
private theorem p21929x2_5 : Sum (page 21929) 64 95 (-16514) := join (a:=64) (n:=32) (m:=63) (z:=(-43202)) (w:=26688) p21929x2_3 p21929x3_5
private theorem p21929x0_5 : Sum (page 21929) 0 159 (-8381) := join (a:=0) (n:=64) (m:=95) (z:=8133) (w:=(-16514)) p21929x0_2 p21929x2_5
private theorem r21929 : Mixed 21929 21930 := rect_one (certify (K:=280) (blocks:=159) (s:=1102) (t:=(-8381)) (by decide +kernel) s21929x0_2 p21929x0_5 (by decide +kernel))
private theorem g21929 : Mixed 21930 21937 := from_sparse (skip_interval (n:=7) (w:=0x400a02048100e02) (by decide +kernel))
private theorem s21937x0_1 : Sum (candidate 21937) 1 192 (-64) := checked (by decide +kernel)
private theorem s21937x1_2 : Sum (candidate 21937) 193 87 1264 := checked (by decide +kernel)
private theorem s21937x0_2 : Sum (candidate 21937) 1 279 1200 := join (a:=1) (n:=192) (m:=87) (z:=(-64)) (w:=1264) s21937x0_1 s21937x1_2
private theorem p21937x0_1 : Sum (page 21937) 0 32 41983 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21937x1_2 : Sum (page 21937) 32 32 (-33837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21937x0_2 : Sum (page 21937) 0 64 8146 := join (a:=0) (n:=32) (m:=32) (z:=41983) (w:=(-33837)) p21937x0_1 p21937x1_2
private theorem p21937x2_3 : Sum (page 21937) 64 32 (-43208) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21937x3_4 : Sum (page 21937) 96 32 30705 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21937x4_5 : Sum (page 21937) 128 31 (-4096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21937x3_5 : Sum (page 21937) 96 63 26609 := join (a:=96) (n:=32) (m:=31) (z:=30705) (w:=(-4096)) p21937x3_4 p21937x4_5
private theorem p21937x2_5 : Sum (page 21937) 64 95 (-16599) := join (a:=64) (n:=32) (m:=63) (z:=(-43208)) (w:=26609) p21937x2_3 p21937x3_5
private theorem p21937x0_5 : Sum (page 21937) 0 159 (-8453) := join (a:=0) (n:=64) (m:=95) (z:=8146) (w:=(-16599)) p21937x0_2 p21937x2_5
private theorem r21937 : Mixed 21937 21938 := rect_one (certify (K:=279) (blocks:=159) (s:=1200) (t:=(-8453)) (by decide +kernel) s21937x0_2 p21937x0_5 (by decide +kernel))
private theorem g21937 : Mixed 21938 21943 := from_sparse (skip_interval (n:=5) (w:=0x2128100602) (by decide +kernel))
private theorem s21943x0_1 : Sum (candidate 21943) 1 192 108 := checked (by decide +kernel)
private theorem s21943x1_2 : Sum (candidate 21943) 193 87 1248 := checked (by decide +kernel)
private theorem s21943x0_2 : Sum (candidate 21943) 1 279 1356 := join (a:=1) (n:=192) (m:=87) (z:=108) (w:=1248) s21943x0_1 s21943x1_2
private theorem p21943x0_1 : Sum (page 21943) 0 32 41979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21943x1_2 : Sum (page 21943) 32 32 (-33884) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21943x0_2 : Sum (page 21943) 0 64 8095 := join (a:=0) (n:=32) (m:=32) (z:=41979) (w:=(-33884)) p21943x0_1 p21943x1_2
private theorem p21943x2_3 : Sum (page 21943) 64 32 (-43250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21943x3_4 : Sum (page 21943) 96 32 30614 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21943x4_5 : Sum (page 21943) 128 31 (-4068) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21943x3_5 : Sum (page 21943) 96 63 26546 := join (a:=96) (n:=32) (m:=31) (z:=30614) (w:=(-4068)) p21943x3_4 p21943x4_5
private theorem p21943x2_5 : Sum (page 21943) 64 95 (-16704) := join (a:=64) (n:=32) (m:=63) (z:=(-43250)) (w:=26546) p21943x2_3 p21943x3_5
private theorem p21943x0_5 : Sum (page 21943) 0 159 (-8609) := join (a:=0) (n:=64) (m:=95) (z:=8095) (w:=(-16704)) p21943x0_2 p21943x2_5
private theorem r21943 : Mixed 21943 21944 := rect_one (certify (K:=279) (blocks:=159) (s:=1356) (t:=(-8609)) (by decide +kernel) s21943x0_2 p21943x0_5 (by decide +kernel))
private theorem g21943 : Mixed 21944 21961 := from_sparse (skip_interval (n:=17) (w:=0x8038080604028083a40288085e04088080608) (by decide +kernel))
private theorem s21961x0_1 : Sum (candidate 21961) 1 192 (-39) := checked (by decide +kernel)
private theorem s21961x1_2 : Sum (candidate 21961) 193 87 1273 := checked (by decide +kernel)
private theorem s21961x0_2 : Sum (candidate 21961) 1 279 1234 := join (a:=1) (n:=192) (m:=87) (z:=(-39)) (w:=1273) s21961x0_1 s21961x1_2
private theorem p21961x0_1 : Sum (page 21961) 0 32 41951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21961x1_2 : Sum (page 21961) 32 32 (-33754) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21961x0_2 : Sum (page 21961) 0 64 8197 := join (a:=0) (n:=32) (m:=32) (z:=41951) (w:=(-33754)) p21961x0_1 p21961x1_2
private theorem p21961x2_3 : Sum (page 21961) 64 32 (-43103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21961x3_4 : Sum (page 21961) 96 32 30527 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21961x4_5 : Sum (page 21961) 128 31 (-4108) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21961x3_5 : Sum (page 21961) 96 63 26419 := join (a:=96) (n:=32) (m:=31) (z:=30527) (w:=(-4108)) p21961x3_4 p21961x4_5
private theorem p21961x2_5 : Sum (page 21961) 64 95 (-16684) := join (a:=64) (n:=32) (m:=63) (z:=(-43103)) (w:=26419) p21961x2_3 p21961x3_5
private theorem p21961x0_5 : Sum (page 21961) 0 159 (-8487) := join (a:=0) (n:=64) (m:=95) (z:=8197) (w:=(-16684)) p21961x0_2 p21961x2_5
private theorem r21961 : Mixed 21961 21962 := rect_one (certify (K:=279) (blocks:=159) (s:=1234) (t:=(-8487)) (by decide +kernel) s21961x0_2 p21961x0_5 (by decide +kernel))
private theorem g21961 : Mixed 21962 21977 := from_sparse (skip_interval (n:=15) (w:=0x20060203810fe02048401602028100602) (by decide +kernel))
private theorem s21977x0_1 : Sum (candidate 21977) 1 192 130 := checked (by decide +kernel)
private theorem s21977x1_2 : Sum (candidate 21977) 193 87 1196 := checked (by decide +kernel)
private theorem s21977x0_2 : Sum (candidate 21977) 1 279 1326 := join (a:=1) (n:=192) (m:=87) (z:=130) (w:=1196) s21977x0_1 s21977x1_2
private theorem p21977x0_1 : Sum (page 21977) 0 32 41894 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21977x1_2 : Sum (page 21977) 32 32 (-33762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21977x0_2 : Sum (page 21977) 0 64 8132 := join (a:=0) (n:=32) (m:=32) (z:=41894) (w:=(-33762)) p21977x0_1 p21977x1_2
private theorem p21977x2_3 : Sum (page 21977) 64 32 (-43185) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21977x3_4 : Sum (page 21977) 96 32 30592 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21977x4_5 : Sum (page 21977) 128 31 (-4118) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21977x3_5 : Sum (page 21977) 96 63 26474 := join (a:=96) (n:=32) (m:=31) (z:=30592) (w:=(-4118)) p21977x3_4 p21977x4_5
private theorem p21977x2_5 : Sum (page 21977) 64 95 (-16711) := join (a:=64) (n:=32) (m:=63) (z:=(-43185)) (w:=26474) p21977x2_3 p21977x3_5
private theorem p21977x0_5 : Sum (page 21977) 0 159 (-8579) := join (a:=0) (n:=64) (m:=95) (z:=8132) (w:=(-16711)) p21977x0_2 p21977x2_5
private theorem r21977 : Mixed 21977 21978 := rect_one (certify (K:=279) (blocks:=159) (s:=1326) (t:=(-8579)) (by decide +kernel) s21977x0_2 p21977x0_5 (by decide +kernel))
private theorem g21977 : Mixed 21978 21991 := from_sparse (skip_interval (n:=13) (w:=0x2058101202028801a02018103e02) (by decide +kernel))
private theorem s21991x0_1 : Sum (candidate 21991) 1 192 (-59) := checked (by decide +kernel)
private theorem s21991x1_2 : Sum (candidate 21991) 193 87 1161 := checked (by decide +kernel)
private theorem s21991x0_2 : Sum (candidate 21991) 1 279 1102 := join (a:=1) (n:=192) (m:=87) (z:=(-59)) (w:=1161) s21991x0_1 s21991x1_2
private theorem p21991x0_1 : Sum (page 21991) 0 32 41895 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21991x1_2 : Sum (page 21991) 32 32 (-33744) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21991x0_2 : Sum (page 21991) 0 64 8151 := join (a:=0) (n:=32) (m:=32) (z:=41895) (w:=(-33744)) p21991x0_1 p21991x1_2
private theorem p21991x2_3 : Sum (page 21991) 64 32 (-43089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21991x3_4 : Sum (page 21991) 96 32 30646 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21991x4_5 : Sum (page 21991) 128 31 (-4063) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21991x3_5 : Sum (page 21991) 96 63 26583 := join (a:=96) (n:=32) (m:=31) (z:=30646) (w:=(-4063)) p21991x3_4 p21991x4_5
private theorem p21991x2_5 : Sum (page 21991) 64 95 (-16506) := join (a:=64) (n:=32) (m:=63) (z:=(-43089)) (w:=26583) p21991x2_3 p21991x3_5
private theorem p21991x0_5 : Sum (page 21991) 0 159 (-8355) := join (a:=0) (n:=64) (m:=95) (z:=8151) (w:=(-16506)) p21991x0_2 p21991x2_5
private theorem r21991 : Mixed 21991 21992 := rect_one (certify (K:=279) (blocks:=159) (s:=1102) (t:=(-8355)) (by decide +kernel) s21991x0_2 p21991x0_5 (by decide +kernel))
private theorem g21991 : Mixed 21992 21997 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s21997x0_1 : Sum (candidate 21997) 1 192 (-32) := checked (by decide +kernel)
private theorem s21997x1_2 : Sum (candidate 21997) 193 87 1127 := checked (by decide +kernel)
private theorem s21997x0_2 : Sum (candidate 21997) 1 279 1095 := join (a:=1) (n:=192) (m:=87) (z:=(-32)) (w:=1127) s21997x0_1 s21997x1_2
private theorem p21997x0_1 : Sum (page 21997) 0 32 41867 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21997x1_2 : Sum (page 21997) 32 32 (-33745) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21997x0_2 : Sum (page 21997) 0 64 8122 := join (a:=0) (n:=32) (m:=32) (z:=41867) (w:=(-33745)) p21997x0_1 p21997x1_2
private theorem p21997x2_3 : Sum (page 21997) 64 32 (-43053) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21997x3_4 : Sum (page 21997) 96 32 30620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21997x4_5 : Sum (page 21997) 128 31 (-4037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p21997x3_5 : Sum (page 21997) 96 63 26583 := join (a:=96) (n:=32) (m:=31) (z:=30620) (w:=(-4037)) p21997x3_4 p21997x4_5
private theorem p21997x2_5 : Sum (page 21997) 64 95 (-16470) := join (a:=64) (n:=32) (m:=63) (z:=(-43053)) (w:=26583) p21997x2_3 p21997x3_5
private theorem p21997x0_5 : Sum (page 21997) 0 159 (-8348) := join (a:=0) (n:=64) (m:=95) (z:=8122) (w:=(-16470)) p21997x0_2 p21997x2_5
private theorem r21997 : Mixed 21997 21998 := rect_one (certify (K:=279) (blocks:=159) (s:=1095) (t:=(-8348)) (by decide +kernel) s21997x0_2 p21997x0_5 (by decide +kernel))
private theorem g21997 : Mixed 21998 22003 := from_sparse (skip_interval (n:=5) (w:=0x2188400602) (by decide +kernel))
private theorem s22003x0_1 : Sum (candidate 22003) 1 192 50 := checked (by decide +kernel)
private theorem s22003x1_2 : Sum (candidate 22003) 193 88 1118 := checked (by decide +kernel)
private theorem s22003x0_2 : Sum (candidate 22003) 1 280 1168 := join (a:=1) (n:=192) (m:=88) (z:=50) (w:=1118) s22003x0_1 s22003x1_2
private theorem p22003x0_1 : Sum (page 22003) 0 32 41855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22003x1_2 : Sum (page 22003) 32 32 (-33697) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22003x0_2 : Sum (page 22003) 0 64 8158 := join (a:=0) (n:=32) (m:=32) (z:=41855) (w:=(-33697)) p22003x0_1 p22003x1_2
private theorem p22003x2_3 : Sum (page 22003) 64 32 (-43014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22003x3_4 : Sum (page 22003) 96 32 30485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22003x4_5 : Sum (page 22003) 128 30 (-9676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22003x3_5 : Sum (page 22003) 96 62 20809 := join (a:=96) (n:=32) (m:=30) (z:=30485) (w:=(-9676)) p22003x3_4 p22003x4_5
private theorem p22003x2_5 : Sum (page 22003) 64 94 (-22205) := join (a:=64) (n:=32) (m:=62) (z:=(-43014)) (w:=20809) p22003x2_3 p22003x3_5
private theorem p22003x0_5 : Sum (page 22003) 0 158 (-14047) := join (a:=0) (n:=64) (m:=94) (z:=8158) (w:=(-22205)) p22003x0_2 p22003x2_5
private theorem r22003 : Mixed 22003 22004 := rect_one (certify (K:=280) (blocks:=158) (s:=1168) (t:=(-14047)) (by decide +kernel) s22003x0_2 p22003x0_5 (by decide +kernel))
private theorem g22003 : Mixed 22004 22013 := from_sparse (skip_interval (n:=9) (w:=0x4018081a081d8083604) (by decide +kernel))
private theorem s22013x0_1 : Sum (candidate 22013) 1 192 168 := checked (by decide +kernel)
private theorem s22013x1_2 : Sum (candidate 22013) 193 88 1172 := checked (by decide +kernel)
private theorem s22013x0_2 : Sum (candidate 22013) 1 280 1340 := join (a:=1) (n:=192) (m:=88) (z:=168) (w:=1172) s22013x0_1 s22013x1_2
private theorem p22013x0_1 : Sum (page 22013) 0 32 41747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22013x1_2 : Sum (page 22013) 32 32 (-33745) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22013x0_2 : Sum (page 22013) 0 64 8002 := join (a:=0) (n:=32) (m:=32) (z:=41747) (w:=(-33745)) p22013x0_1 p22013x1_2
private theorem p22013x2_3 : Sum (page 22013) 64 32 (-43028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22013x3_4 : Sum (page 22013) 96 32 30512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22013x4_5 : Sum (page 22013) 128 30 (-9705) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22013x3_5 : Sum (page 22013) 96 62 20807 := join (a:=96) (n:=32) (m:=30) (z:=30512) (w:=(-9705)) p22013x3_4 p22013x4_5
private theorem p22013x2_5 : Sum (page 22013) 64 94 (-22221) := join (a:=64) (n:=32) (m:=62) (z:=(-43028)) (w:=20807) p22013x2_3 p22013x3_5
private theorem p22013x0_5 : Sum (page 22013) 0 158 (-14219) := join (a:=0) (n:=64) (m:=94) (z:=8002) (w:=(-22221)) p22013x0_2 p22013x2_5
private theorem r22013 : Mixed 22013 22014 := rect_one (certify (K:=280) (blocks:=158) (s:=1340) (t:=(-14219)) (by decide +kernel) s22013x0_2 p22013x0_5 (by decide +kernel))
private theorem g22013 : Mixed 22014 22027 := from_sparse (skip_interval (n:=13) (w:=0x20c82012021e810c202018ac0a02) (by decide +kernel))
private theorem s22027x0_1 : Sum (candidate 22027) 1 192 110 := checked (by decide +kernel)
private theorem s22027x1_2 : Sum (candidate 22027) 193 88 1135 := checked (by decide +kernel)
private theorem s22027x0_2 : Sum (candidate 22027) 1 280 1245 := join (a:=1) (n:=192) (m:=88) (z:=110) (w:=1135) s22027x0_1 s22027x1_2
private theorem p22027x0_1 : Sum (page 22027) 0 32 41786 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22027x1_2 : Sum (page 22027) 32 32 (-33726) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22027x0_2 : Sum (page 22027) 0 64 8060 := join (a:=0) (n:=32) (m:=32) (z:=41786) (w:=(-33726)) p22027x0_1 p22027x1_2
private theorem p22027x2_3 : Sum (page 22027) 64 32 (-43026) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22027x3_4 : Sum (page 22027) 96 32 30512 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22027x4_5 : Sum (page 22027) 128 30 (-9670) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22027x3_5 : Sum (page 22027) 96 62 20842 := join (a:=96) (n:=32) (m:=30) (z:=30512) (w:=(-9670)) p22027x3_4 p22027x4_5
private theorem p22027x2_5 : Sum (page 22027) 64 94 (-22184) := join (a:=64) (n:=32) (m:=62) (z:=(-43026)) (w:=20842) p22027x2_3 p22027x3_5
private theorem p22027x0_5 : Sum (page 22027) 0 158 (-14124) := join (a:=0) (n:=64) (m:=94) (z:=8060) (w:=(-22184)) p22027x0_2 p22027x2_5
private theorem r22027 : Mixed 22027 22028 := rect_one (certify (K:=280) (blocks:=158) (s:=1245) (t:=(-14124)) (by decide +kernel) s22027x0_2 p22027x0_5 (by decide +kernel))
private theorem g22027 : Mixed 22028 22031 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s22031x0_1 : Sum (candidate 22031) 1 192 160 := checked (by decide +kernel)
private theorem s22031x1_2 : Sum (candidate 22031) 193 88 1160 := checked (by decide +kernel)
private theorem s22031x0_2 : Sum (candidate 22031) 1 280 1320 := join (a:=1) (n:=192) (m:=88) (z:=160) (w:=1160) s22031x0_1 s22031x1_2
private theorem p22031x0_1 : Sum (page 22031) 0 32 41810 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22031x1_2 : Sum (page 22031) 32 32 (-33772) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22031x0_2 : Sum (page 22031) 0 64 8038 := join (a:=0) (n:=32) (m:=32) (z:=41810) (w:=(-33772)) p22031x0_1 p22031x1_2
private theorem p22031x2_3 : Sum (page 22031) 64 32 (-43017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22031x3_4 : Sum (page 22031) 96 32 30494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22031x4_5 : Sum (page 22031) 128 30 (-9714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22031x3_5 : Sum (page 22031) 96 62 20780 := join (a:=96) (n:=32) (m:=30) (z:=30494) (w:=(-9714)) p22031x3_4 p22031x4_5
private theorem p22031x2_5 : Sum (page 22031) 64 94 (-22237) := join (a:=64) (n:=32) (m:=62) (z:=(-43017)) (w:=20780) p22031x2_3 p22031x3_5
private theorem p22031x0_5 : Sum (page 22031) 0 158 (-14199) := join (a:=0) (n:=64) (m:=94) (z:=8038) (w:=(-22237)) p22031x0_2 p22031x2_5
private theorem r22031 : Mixed 22031 22032 := rect_one (certify (K:=280) (blocks:=158) (s:=1320) (t:=(-14199)) (by decide +kernel) s22031x0_2 p22031x0_5 (by decide +kernel))
private theorem g22031 : Mixed 22032 22037 := from_sparse (skip_interval (n:=5) (w:=0x4018081610) (by decide +kernel))
private theorem s22037x0_1 : Sum (candidate 22037) 1 192 74 := checked (by decide +kernel)
private theorem s22037x1_2 : Sum (candidate 22037) 193 88 1179 := checked (by decide +kernel)
private theorem s22037x0_2 : Sum (candidate 22037) 1 280 1253 := join (a:=1) (n:=192) (m:=88) (z:=74) (w:=1179) s22037x0_1 s22037x1_2
private theorem p22037x0_1 : Sum (page 22037) 0 32 41842 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22037x1_2 : Sum (page 22037) 32 32 (-33687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22037x0_2 : Sum (page 22037) 0 64 8155 := join (a:=0) (n:=32) (m:=32) (z:=41842) (w:=(-33687)) p22037x0_1 p22037x1_2
private theorem p22037x2_3 : Sum (page 22037) 64 32 (-43040) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22037x3_4 : Sum (page 22037) 96 32 30520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22037x4_5 : Sum (page 22037) 128 30 (-9767) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22037x3_5 : Sum (page 22037) 96 62 20753 := join (a:=96) (n:=32) (m:=30) (z:=30520) (w:=(-9767)) p22037x3_4 p22037x4_5
private theorem p22037x2_5 : Sum (page 22037) 64 94 (-22287) := join (a:=64) (n:=32) (m:=62) (z:=(-43040)) (w:=20753) p22037x2_3 p22037x3_5
private theorem p22037x0_5 : Sum (page 22037) 0 158 (-14132) := join (a:=0) (n:=64) (m:=94) (z:=8155) (w:=(-22287)) p22037x0_2 p22037x2_5
private theorem r22037 : Mixed 22037 22038 := rect_one (certify (K:=280) (blocks:=158) (s:=1253) (t:=(-14132)) (by decide +kernel) s22037x0_2 p22037x0_5 (by decide +kernel))
private theorem g22037 : Mixed 22038 22039 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s22039x0_1 : Sum (candidate 22039) 1 192 29 := checked (by decide +kernel)
private theorem s22039x1_2 : Sum (candidate 22039) 193 88 1206 := checked (by decide +kernel)
private theorem s22039x0_2 : Sum (candidate 22039) 1 280 1235 := join (a:=1) (n:=192) (m:=88) (z:=29) (w:=1206) s22039x0_1 s22039x1_2
private theorem p22039x0_1 : Sum (page 22039) 0 32 41774 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22039x1_2 : Sum (page 22039) 32 32 (-33682) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22039x0_2 : Sum (page 22039) 0 64 8092 := join (a:=0) (n:=32) (m:=32) (z:=41774) (w:=(-33682)) p22039x0_1 p22039x1_2
private theorem p22039x2_3 : Sum (page 22039) 64 32 (-42973) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22039x3_4 : Sum (page 22039) 96 32 30560 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22039x4_5 : Sum (page 22039) 128 30 (-9793) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22039x3_5 : Sum (page 22039) 96 62 20767 := join (a:=96) (n:=32) (m:=30) (z:=30560) (w:=(-9793)) p22039x3_4 p22039x4_5
private theorem p22039x2_5 : Sum (page 22039) 64 94 (-22206) := join (a:=64) (n:=32) (m:=62) (z:=(-42973)) (w:=20767) p22039x2_3 p22039x3_5
private theorem p22039x0_5 : Sum (page 22039) 0 158 (-14114) := join (a:=0) (n:=64) (m:=94) (z:=8092) (w:=(-22206)) p22039x0_2 p22039x2_5
private theorem r22039 : Mixed 22039 22040 := rect_one (certify (K:=280) (blocks:=158) (s:=1235) (t:=(-14114)) (by decide +kernel) s22039x0_2 p22039x0_5 (by decide +kernel))
private theorem g22039 : Mixed 22040 22051 := from_sparse (skip_interval (n:=11) (w:=0x82220018080a04038081208) (by decide +kernel))
private theorem s22051x0_1 : Sum (candidate 22051) 1 192 (-24) := checked (by decide +kernel)
private theorem s22051x1_2 : Sum (candidate 22051) 193 88 1198 := checked (by decide +kernel)
private theorem s22051x0_2 : Sum (candidate 22051) 1 280 1174 := join (a:=1) (n:=192) (m:=88) (z:=(-24)) (w:=1198) s22051x0_1 s22051x1_2
private theorem p22051x0_1 : Sum (page 22051) 0 32 41792 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22051x1_2 : Sum (page 22051) 32 32 (-33698) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22051x0_2 : Sum (page 22051) 0 64 8094 := join (a:=0) (n:=32) (m:=32) (z:=41792) (w:=(-33698)) p22051x0_1 p22051x1_2
private theorem p22051x2_3 : Sum (page 22051) 64 32 (-42945) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22051x3_4 : Sum (page 22051) 96 32 30502 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22051x4_5 : Sum (page 22051) 128 30 (-9704) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22051x3_5 : Sum (page 22051) 96 62 20798 := join (a:=96) (n:=32) (m:=30) (z:=30502) (w:=(-9704)) p22051x3_4 p22051x4_5
private theorem p22051x2_5 : Sum (page 22051) 64 94 (-22147) := join (a:=64) (n:=32) (m:=62) (z:=(-42945)) (w:=20798) p22051x2_3 p22051x3_5
private theorem p22051x0_5 : Sum (page 22051) 0 158 (-14053) := join (a:=0) (n:=64) (m:=94) (z:=8094) (w:=(-22147)) p22051x0_2 p22051x2_5
private theorem r22051 : Mixed 22051 22052 := rect_one (certify (K:=280) (blocks:=158) (s:=1174) (t:=(-14053)) (by decide +kernel) s22051x0_2 p22051x0_5 (by decide +kernel))
private theorem g22051 : Mixed 22052 22063 := from_sparse (skip_interval (n:=11) (w:=0x81a040d8080e08028080604) (by decide +kernel))
private theorem s22063x0_1 : Sum (candidate 22063) 1 192 (-30) := checked (by decide +kernel)
private theorem s22063x1_2 : Sum (candidate 22063) 193 88 1251 := checked (by decide +kernel)
private theorem s22063x0_2 : Sum (candidate 22063) 1 280 1221 := join (a:=1) (n:=192) (m:=88) (z:=(-30)) (w:=1251) s22063x0_1 s22063x1_2
private theorem p22063x0_1 : Sum (page 22063) 0 32 41759 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22063x1_2 : Sum (page 22063) 32 32 (-33624) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22063x0_2 : Sum (page 22063) 0 64 8135 := join (a:=0) (n:=32) (m:=32) (z:=41759) (w:=(-33624)) p22063x0_1 p22063x1_2
private theorem p22063x2_3 : Sum (page 22063) 64 32 (-43041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22063x3_4 : Sum (page 22063) 96 32 30460 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22063x4_5 : Sum (page 22063) 128 30 (-9654) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22063x3_5 : Sum (page 22063) 96 62 20806 := join (a:=96) (n:=32) (m:=30) (z:=30460) (w:=(-9654)) p22063x3_4 p22063x4_5
private theorem p22063x2_5 : Sum (page 22063) 64 94 (-22235) := join (a:=64) (n:=32) (m:=62) (z:=(-43041)) (w:=20806) p22063x2_3 p22063x3_5
private theorem p22063x0_5 : Sum (page 22063) 0 158 (-14100) := join (a:=0) (n:=64) (m:=94) (z:=8135) (w:=(-22235)) p22063x0_2 p22063x2_5
private theorem r22063 : Mixed 22063 22064 := rect_one (certify (K:=280) (blocks:=158) (s:=1221) (t:=(-14100)) (by decide +kernel) s22063x0_2 p22063x0_5 (by decide +kernel))
private theorem g22063 : Mixed 22064 22067 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s22067x0_1 : Sum (candidate 22067) 1 192 (-18) := checked (by decide +kernel)
private theorem s22067x1_2 : Sum (candidate 22067) 193 88 1267 := checked (by decide +kernel)
private theorem s22067x0_2 : Sum (candidate 22067) 1 280 1249 := join (a:=1) (n:=192) (m:=88) (z:=(-18)) (w:=1267) s22067x0_1 s22067x1_2
private theorem p22067x0_1 : Sum (page 22067) 0 32 41729 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22067x1_2 : Sum (page 22067) 32 32 (-33739) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22067x0_2 : Sum (page 22067) 0 64 7990 := join (a:=0) (n:=32) (m:=32) (z:=41729) (w:=(-33739)) p22067x0_1 p22067x1_2
private theorem p22067x2_3 : Sum (page 22067) 64 32 (-42946) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22067x3_4 : Sum (page 22067) 96 32 30485 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22067x4_5 : Sum (page 22067) 128 30 (-9657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22067x3_5 : Sum (page 22067) 96 62 20828 := join (a:=96) (n:=32) (m:=30) (z:=30485) (w:=(-9657)) p22067x3_4 p22067x4_5
private theorem p22067x2_5 : Sum (page 22067) 64 94 (-22118) := join (a:=64) (n:=32) (m:=62) (z:=(-42946)) (w:=20828) p22067x2_3 p22067x3_5
private theorem p22067x0_5 : Sum (page 22067) 0 158 (-14128) := join (a:=0) (n:=64) (m:=94) (z:=7990) (w:=(-22118)) p22067x0_2 p22067x2_5
private theorem r22067 : Mixed 22067 22068 := rect_one (certify (K:=280) (blocks:=158) (s:=1249) (t:=(-14128)) (by decide +kernel) s22067x0_2 p22067x0_5 (by decide +kernel))
private theorem g22067 : Mixed 22068 22073 := from_sparse (skip_interval (n:=5) (w:=0x8018083a04) (by decide +kernel))
private theorem s22073x0_1 : Sum (candidate 22073) 1 192 (-69) := checked (by decide +kernel)
private theorem s22073x1_2 : Sum (candidate 22073) 193 88 1232 := checked (by decide +kernel)
private theorem s22073x0_2 : Sum (candidate 22073) 1 280 1163 := join (a:=1) (n:=192) (m:=88) (z:=(-69)) (w:=1232) s22073x0_1 s22073x1_2
private theorem p22073x0_1 : Sum (page 22073) 0 32 41717 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22073x1_2 : Sum (page 22073) 32 32 (-33657) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22073x0_2 : Sum (page 22073) 0 64 8060 := join (a:=0) (n:=32) (m:=32) (z:=41717) (w:=(-33657)) p22073x0_1 p22073x1_2
private theorem p22073x2_3 : Sum (page 22073) 64 32 (-42902) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22073x3_4 : Sum (page 22073) 96 32 30429 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22073x4_5 : Sum (page 22073) 128 30 (-9629) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22073x3_5 : Sum (page 22073) 96 62 20800 := join (a:=96) (n:=32) (m:=30) (z:=30429) (w:=(-9629)) p22073x3_4 p22073x4_5
private theorem p22073x2_5 : Sum (page 22073) 64 94 (-22102) := join (a:=64) (n:=32) (m:=62) (z:=(-42902)) (w:=20800) p22073x2_3 p22073x3_5
private theorem p22073x0_5 : Sum (page 22073) 0 158 (-14042) := join (a:=0) (n:=64) (m:=94) (z:=8060) (w:=(-22102)) p22073x0_2 p22073x2_5
private theorem r22073 : Mixed 22073 22074 := rect_one (certify (K:=280) (blocks:=158) (s:=1163) (t:=(-14042)) (by decide +kernel) s22073x0_2 p22073x0_5 (by decide +kernel))
private theorem g22073 : Mixed 22074 22079 := from_sparse (skip_interval (n:=5) (w:=0x2048103202) (by decide +kernel))
private theorem s22079x0_1 : Sum (candidate 22079) 1 192 (-66) := checked (by decide +kernel)
private theorem s22079x1_2 : Sum (candidate 22079) 193 87 1212 := checked (by decide +kernel)
private theorem s22079x0_2 : Sum (candidate 22079) 1 279 1146 := join (a:=1) (n:=192) (m:=87) (z:=(-66)) (w:=1212) s22079x0_1 s22079x1_2
private theorem p22079x0_1 : Sum (page 22079) 0 32 41716 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22079x1_2 : Sum (page 22079) 32 32 (-33515) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22079x0_2 : Sum (page 22079) 0 64 8201 := join (a:=0) (n:=32) (m:=32) (z:=41716) (w:=(-33515)) p22079x0_1 p22079x1_2
private theorem p22079x2_3 : Sum (page 22079) 64 32 (-42929) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22079x3_4 : Sum (page 22079) 96 32 30389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22079x4_5 : Sum (page 22079) 128 30 (-9640) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22079x3_5 : Sum (page 22079) 96 62 20749 := join (a:=96) (n:=32) (m:=30) (z:=30389) (w:=(-9640)) p22079x3_4 p22079x4_5
private theorem p22079x2_5 : Sum (page 22079) 64 94 (-22180) := join (a:=64) (n:=32) (m:=62) (z:=(-42929)) (w:=20749) p22079x2_3 p22079x3_5
private theorem p22079x0_5 : Sum (page 22079) 0 158 (-13979) := join (a:=0) (n:=64) (m:=94) (z:=8201) (w:=(-22180)) p22079x0_2 p22079x2_5
private theorem r22079 : Mixed 22079 22080 := rect_one (certify (K:=279) (blocks:=158) (s:=1146) (t:=(-13979)) (by decide +kernel) s22079x0_2 p22079x0_5 (by decide +kernel))
private theorem g22079 : Mixed 22080 22091 := from_sparse (skip_interval (n:=11) (w:=0x80608068080a04018088e40) (by decide +kernel))
private theorem s22091x0_1 : Sum (candidate 22091) 1 192 (-47) := checked (by decide +kernel)
private theorem s22091x1_2 : Sum (candidate 22091) 193 87 1249 := checked (by decide +kernel)
private theorem s22091x0_2 : Sum (candidate 22091) 1 279 1202 := join (a:=1) (n:=192) (m:=87) (z:=(-47)) (w:=1249) s22091x0_1 s22091x1_2
private theorem p22091x0_1 : Sum (page 22091) 0 32 41651 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22091x1_2 : Sum (page 22091) 32 32 (-33642) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22091x0_2 : Sum (page 22091) 0 64 8009 := join (a:=0) (n:=32) (m:=32) (z:=41651) (w:=(-33642)) p22091x0_1 p22091x1_2
private theorem p22091x2_3 : Sum (page 22091) 64 32 (-42862) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22091x3_4 : Sum (page 22091) 96 32 30421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22091x4_5 : Sum (page 22091) 128 30 (-9603) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22091x3_5 : Sum (page 22091) 96 62 20818 := join (a:=96) (n:=32) (m:=30) (z:=30421) (w:=(-9603)) p22091x3_4 p22091x4_5
private theorem p22091x2_5 : Sum (page 22091) 64 94 (-22044) := join (a:=64) (n:=32) (m:=62) (z:=(-42862)) (w:=20818) p22091x2_3 p22091x3_5
private theorem p22091x0_5 : Sum (page 22091) 0 158 (-14035) := join (a:=0) (n:=64) (m:=94) (z:=8009) (w:=(-22044)) p22091x0_2 p22091x2_5
private theorem r22091 : Mixed 22091 22092 := rect_one (certify (K:=279) (blocks:=158) (s:=1202) (t:=(-14035)) (by decide +kernel) s22091x0_2 p22091x0_5 (by decide +kernel))
private theorem g22091 : Mixed 22092 22093 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s22093x0_1 : Sum (candidate 22093) 1 192 (-42) := checked (by decide +kernel)
private theorem s22093x1_2 : Sum (candidate 22093) 193 87 1255 := checked (by decide +kernel)
private theorem s22093x0_2 : Sum (candidate 22093) 1 279 1213 := join (a:=1) (n:=192) (m:=87) (z:=(-42)) (w:=1255) s22093x0_1 s22093x1_2
private theorem p22093x0_1 : Sum (page 22093) 0 32 41633 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22093x1_2 : Sum (page 22093) 32 32 (-33605) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22093x0_2 : Sum (page 22093) 0 64 8028 := join (a:=0) (n:=32) (m:=32) (z:=41633) (w:=(-33605)) p22093x0_1 p22093x1_2
private theorem p22093x2_3 : Sum (page 22093) 64 32 (-42879) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22093x3_4 : Sum (page 22093) 96 32 30423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22093x4_5 : Sum (page 22093) 128 30 (-9618) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22093x3_5 : Sum (page 22093) 96 62 20805 := join (a:=96) (n:=32) (m:=30) (z:=30423) (w:=(-9618)) p22093x3_4 p22093x4_5
private theorem p22093x2_5 : Sum (page 22093) 64 94 (-22074) := join (a:=64) (n:=32) (m:=62) (z:=(-42879)) (w:=20805) p22093x2_3 p22093x3_5
private theorem p22093x0_5 : Sum (page 22093) 0 158 (-14046) := join (a:=0) (n:=64) (m:=94) (z:=8028) (w:=(-22074)) p22093x0_2 p22093x2_5
private theorem r22093 : Mixed 22093 22094 := rect_one (certify (K:=279) (blocks:=158) (s:=1213) (t:=(-14046)) (by decide +kernel) s22093x0_2 p22093x0_5 (by decide +kernel))
private theorem g22093 : Mixed 22094 22109 := from_sparse (skip_interval (n:=15) (w:=0x100602028202e02018106202098401202) (by decide +kernel))
private theorem s22109x0_1 : Sum (candidate 22109) 1 192 110 := checked (by decide +kernel)
private theorem s22109x1_2 : Sum (candidate 22109) 193 87 1112 := checked (by decide +kernel)
private theorem s22109x0_2 : Sum (candidate 22109) 1 279 1222 := join (a:=1) (n:=192) (m:=87) (z:=110) (w:=1112) s22109x0_1 s22109x1_2
private theorem p22109x0_1 : Sum (page 22109) 0 32 41600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22109x1_2 : Sum (page 22109) 32 32 (-33537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22109x0_2 : Sum (page 22109) 0 64 8063 := join (a:=0) (n:=32) (m:=32) (z:=41600) (w:=(-33537)) p22109x0_1 p22109x1_2
private theorem p22109x2_3 : Sum (page 22109) 64 32 (-42852) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22109x3_4 : Sum (page 22109) 96 32 30421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22109x4_5 : Sum (page 22109) 128 30 (-9687) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p22109x3_5 : Sum (page 22109) 96 62 20734 := join (a:=96) (n:=32) (m:=30) (z:=30421) (w:=(-9687)) p22109x3_4 p22109x4_5
private theorem p22109x2_5 : Sum (page 22109) 64 94 (-22118) := join (a:=64) (n:=32) (m:=62) (z:=(-42852)) (w:=20734) p22109x2_3 p22109x3_5
private theorem p22109x0_5 : Sum (page 22109) 0 158 (-14055) := join (a:=0) (n:=64) (m:=94) (z:=8063) (w:=(-22118)) p22109x0_2 p22109x2_5
private theorem r22109 : Mixed 22109 22110 := rect_one (certify (K:=279) (blocks:=158) (s:=1222) (t:=(-14055)) (by decide +kernel) s22109x0_2 p22109x0_5 (by decide +kernel))
private theorem g22109 : Mixed 22110 22111 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem h0_1 : Mixed 21649 21650 := r21649
private theorem h1_2 : Mixed 21650 21661 := g21649
private theorem h2_3 : Mixed 21661 21662 := r21661
private theorem h1_3 : Mixed 21650 21662 := mixed_join (b:=21661) h1_2 h2_3
private theorem h0_3 : Mixed 21649 21662 := mixed_join (b:=21650) h0_1 h1_3
private theorem h3_4 : Mixed 21662 21673 := g21661
private theorem h4_5 : Mixed 21673 21674 := r21673
private theorem h5_6 : Mixed 21674 21683 := g21673
private theorem h4_6 : Mixed 21673 21683 := mixed_join (b:=21674) h4_5 h5_6
private theorem h3_6 : Mixed 21662 21683 := mixed_join (b:=21673) h3_4 h4_6
private theorem h0_6 : Mixed 21649 21683 := mixed_join (b:=21662) h0_3 h3_6
private theorem h6_7 : Mixed 21683 21684 := r21683
private theorem h7_8 : Mixed 21684 21701 := g21683
private theorem h8_9 : Mixed 21701 21702 := r21701
private theorem h7_9 : Mixed 21684 21702 := mixed_join (b:=21701) h7_8 h8_9
private theorem h6_9 : Mixed 21683 21702 := mixed_join (b:=21684) h6_7 h7_9
private theorem h9_10 : Mixed 21702 21713 := g21701
private theorem h10_11 : Mixed 21713 21714 := r21713
private theorem h11_12 : Mixed 21714 21727 := g21713
private theorem h10_12 : Mixed 21713 21727 := mixed_join (b:=21714) h10_11 h11_12
private theorem h9_12 : Mixed 21702 21727 := mixed_join (b:=21713) h9_10 h10_12
private theorem h6_12 : Mixed 21683 21727 := mixed_join (b:=21702) h6_9 h9_12
private theorem h0_12 : Mixed 21649 21727 := mixed_join (b:=21683) h0_6 h6_12
private theorem h12_13 : Mixed 21727 21728 := r21727
private theorem h13_14 : Mixed 21728 21737 := g21727
private theorem h14_15 : Mixed 21737 21738 := r21737
private theorem h13_15 : Mixed 21728 21738 := mixed_join (b:=21737) h13_14 h14_15
private theorem h12_15 : Mixed 21727 21738 := mixed_join (b:=21728) h12_13 h13_15
private theorem h15_16 : Mixed 21738 21739 := g21737
private theorem h16_17 : Mixed 21739 21740 := r21739
private theorem h17_18 : Mixed 21740 21751 := g21739
private theorem h16_18 : Mixed 21739 21751 := mixed_join (b:=21740) h16_17 h17_18
private theorem h15_18 : Mixed 21738 21751 := mixed_join (b:=21739) h15_16 h16_18
private theorem h12_18 : Mixed 21727 21751 := mixed_join (b:=21738) h12_15 h15_18
private theorem h18_19 : Mixed 21751 21752 := r21751
private theorem h19_20 : Mixed 21752 21757 := g21751
private theorem h20_21 : Mixed 21757 21758 := r21757
private theorem h19_21 : Mixed 21752 21758 := mixed_join (b:=21757) h19_20 h20_21
private theorem h18_21 : Mixed 21751 21758 := mixed_join (b:=21752) h18_19 h19_21
private theorem h21_22 : Mixed 21758 21767 := g21757
private theorem h22_23 : Mixed 21767 21768 := r21767
private theorem h23_24 : Mixed 21768 21773 := g21767
private theorem h22_24 : Mixed 21767 21773 := mixed_join (b:=21768) h22_23 h23_24
private theorem h21_24 : Mixed 21758 21773 := mixed_join (b:=21767) h21_22 h22_24
private theorem h18_24 : Mixed 21751 21773 := mixed_join (b:=21758) h18_21 h21_24
private theorem h12_24 : Mixed 21727 21773 := mixed_join (b:=21751) h12_18 h18_24
private theorem h0_24 : Mixed 21649 21773 := mixed_join (b:=21727) h0_12 h12_24
private theorem h24_25 : Mixed 21773 21774 := r21773
private theorem h25_26 : Mixed 21774 21787 := g21773
private theorem h26_27 : Mixed 21787 21788 := r21787
private theorem h25_27 : Mixed 21774 21788 := mixed_join (b:=21787) h25_26 h26_27
private theorem h24_27 : Mixed 21773 21788 := mixed_join (b:=21774) h24_25 h25_27
private theorem h27_28 : Mixed 21788 21799 := g21787
private theorem h28_29 : Mixed 21799 21800 := r21799
private theorem h29_30 : Mixed 21800 21803 := g21799
private theorem h28_30 : Mixed 21799 21803 := mixed_join (b:=21800) h28_29 h29_30
private theorem h27_30 : Mixed 21788 21803 := mixed_join (b:=21799) h27_28 h28_30
private theorem h24_30 : Mixed 21773 21803 := mixed_join (b:=21788) h24_27 h27_30
private theorem h30_31 : Mixed 21803 21804 := r21803
private theorem h31_32 : Mixed 21804 21817 := g21803
private theorem h32_33 : Mixed 21817 21818 := r21817
private theorem h31_33 : Mixed 21804 21818 := mixed_join (b:=21817) h31_32 h32_33
private theorem h30_33 : Mixed 21803 21818 := mixed_join (b:=21804) h30_31 h31_33
private theorem h33_34 : Mixed 21818 21821 := g21817
private theorem h34_35 : Mixed 21821 21822 := r21821
private theorem h35_36 : Mixed 21822 21839 := g21821
private theorem h34_36 : Mixed 21821 21839 := mixed_join (b:=21822) h34_35 h35_36
private theorem h33_36 : Mixed 21818 21839 := mixed_join (b:=21821) h33_34 h34_36
private theorem h30_36 : Mixed 21803 21839 := mixed_join (b:=21818) h30_33 h33_36
private theorem h24_36 : Mixed 21773 21839 := mixed_join (b:=21803) h24_30 h30_36
private theorem h36_37 : Mixed 21839 21840 := r21839
private theorem h37_38 : Mixed 21840 21841 := g21839
private theorem h38_39 : Mixed 21841 21842 := r21841
private theorem h37_39 : Mixed 21840 21842 := mixed_join (b:=21841) h37_38 h38_39
private theorem h36_39 : Mixed 21839 21842 := mixed_join (b:=21840) h36_37 h37_39
private theorem h39_40 : Mixed 21842 21851 := g21841
private theorem h40_41 : Mixed 21851 21852 := r21851
private theorem h41_42 : Mixed 21852 21859 := g21851
private theorem h40_42 : Mixed 21851 21859 := mixed_join (b:=21852) h40_41 h41_42
private theorem h39_42 : Mixed 21842 21859 := mixed_join (b:=21851) h39_40 h40_42
private theorem h36_42 : Mixed 21839 21859 := mixed_join (b:=21842) h36_39 h39_42
private theorem h42_43 : Mixed 21859 21860 := r21859
private theorem h43_44 : Mixed 21860 21863 := g21859
private theorem h44_45 : Mixed 21863 21864 := r21863
private theorem h43_45 : Mixed 21860 21864 := mixed_join (b:=21863) h43_44 h44_45
private theorem h42_45 : Mixed 21859 21864 := mixed_join (b:=21860) h42_43 h43_45
private theorem h45_46 : Mixed 21864 21871 := g21863
private theorem h46_47 : Mixed 21871 21872 := r21871
private theorem h47_48 : Mixed 21872 21881 := g21871
private theorem h46_48 : Mixed 21871 21881 := mixed_join (b:=21872) h46_47 h47_48
private theorem h45_48 : Mixed 21864 21881 := mixed_join (b:=21871) h45_46 h46_48
private theorem h42_48 : Mixed 21859 21881 := mixed_join (b:=21864) h42_45 h45_48
private theorem h36_48 : Mixed 21839 21881 := mixed_join (b:=21859) h36_42 h42_48
private theorem h24_48 : Mixed 21773 21881 := mixed_join (b:=21839) h24_36 h36_48
private theorem h0_48 : Mixed 21649 21881 := mixed_join (b:=21773) h0_24 h24_48
private theorem h48_49 : Mixed 21881 21882 := r21881
private theorem h49_50 : Mixed 21882 21893 := g21881
private theorem h50_51 : Mixed 21893 21894 := r21893
private theorem h49_51 : Mixed 21882 21894 := mixed_join (b:=21893) h49_50 h50_51
private theorem h48_51 : Mixed 21881 21894 := mixed_join (b:=21882) h48_49 h49_51
private theorem h51_52 : Mixed 21894 21911 := g21893
private theorem h52_53 : Mixed 21911 21912 := r21911
private theorem h53_54 : Mixed 21912 21929 := g21911
private theorem h52_54 : Mixed 21911 21929 := mixed_join (b:=21912) h52_53 h53_54
private theorem h51_54 : Mixed 21894 21929 := mixed_join (b:=21911) h51_52 h52_54
private theorem h48_54 : Mixed 21881 21929 := mixed_join (b:=21894) h48_51 h51_54
private theorem h54_55 : Mixed 21929 21930 := r21929
private theorem h55_56 : Mixed 21930 21937 := g21929
private theorem h56_57 : Mixed 21937 21938 := r21937
private theorem h55_57 : Mixed 21930 21938 := mixed_join (b:=21937) h55_56 h56_57
private theorem h54_57 : Mixed 21929 21938 := mixed_join (b:=21930) h54_55 h55_57
private theorem h57_58 : Mixed 21938 21943 := g21937
private theorem h58_59 : Mixed 21943 21944 := r21943
private theorem h59_60 : Mixed 21944 21961 := g21943
private theorem h58_60 : Mixed 21943 21961 := mixed_join (b:=21944) h58_59 h59_60
private theorem h57_60 : Mixed 21938 21961 := mixed_join (b:=21943) h57_58 h58_60
private theorem h54_60 : Mixed 21929 21961 := mixed_join (b:=21938) h54_57 h57_60
private theorem h48_60 : Mixed 21881 21961 := mixed_join (b:=21929) h48_54 h54_60
private theorem h60_61 : Mixed 21961 21962 := r21961
private theorem h61_62 : Mixed 21962 21977 := g21961
private theorem h62_63 : Mixed 21977 21978 := r21977
private theorem h61_63 : Mixed 21962 21978 := mixed_join (b:=21977) h61_62 h62_63
private theorem h60_63 : Mixed 21961 21978 := mixed_join (b:=21962) h60_61 h61_63
private theorem h63_64 : Mixed 21978 21991 := g21977
private theorem h64_65 : Mixed 21991 21992 := r21991
private theorem h65_66 : Mixed 21992 21997 := g21991
private theorem h64_66 : Mixed 21991 21997 := mixed_join (b:=21992) h64_65 h65_66
private theorem h63_66 : Mixed 21978 21997 := mixed_join (b:=21991) h63_64 h64_66
private theorem h60_66 : Mixed 21961 21997 := mixed_join (b:=21978) h60_63 h63_66
private theorem h66_67 : Mixed 21997 21998 := r21997
private theorem h67_68 : Mixed 21998 22003 := g21997
private theorem h68_69 : Mixed 22003 22004 := r22003
private theorem h67_69 : Mixed 21998 22004 := mixed_join (b:=22003) h67_68 h68_69
private theorem h66_69 : Mixed 21997 22004 := mixed_join (b:=21998) h66_67 h67_69
private theorem h69_70 : Mixed 22004 22013 := g22003
private theorem h70_71 : Mixed 22013 22014 := r22013
private theorem h71_72 : Mixed 22014 22027 := g22013
private theorem h70_72 : Mixed 22013 22027 := mixed_join (b:=22014) h70_71 h71_72
private theorem h69_72 : Mixed 22004 22027 := mixed_join (b:=22013) h69_70 h70_72
private theorem h66_72 : Mixed 21997 22027 := mixed_join (b:=22004) h66_69 h69_72
private theorem h60_72 : Mixed 21961 22027 := mixed_join (b:=21997) h60_66 h66_72
private theorem h48_72 : Mixed 21881 22027 := mixed_join (b:=21961) h48_60 h60_72
private theorem h72_73 : Mixed 22027 22028 := r22027
private theorem h73_74 : Mixed 22028 22031 := g22027
private theorem h74_75 : Mixed 22031 22032 := r22031
private theorem h73_75 : Mixed 22028 22032 := mixed_join (b:=22031) h73_74 h74_75
private theorem h72_75 : Mixed 22027 22032 := mixed_join (b:=22028) h72_73 h73_75
private theorem h75_76 : Mixed 22032 22037 := g22031
private theorem h76_77 : Mixed 22037 22038 := r22037
private theorem h77_78 : Mixed 22038 22039 := g22037
private theorem h76_78 : Mixed 22037 22039 := mixed_join (b:=22038) h76_77 h77_78
private theorem h75_78 : Mixed 22032 22039 := mixed_join (b:=22037) h75_76 h76_78
private theorem h72_78 : Mixed 22027 22039 := mixed_join (b:=22032) h72_75 h75_78
private theorem h78_79 : Mixed 22039 22040 := r22039
private theorem h79_80 : Mixed 22040 22051 := g22039
private theorem h80_81 : Mixed 22051 22052 := r22051
private theorem h79_81 : Mixed 22040 22052 := mixed_join (b:=22051) h79_80 h80_81
private theorem h78_81 : Mixed 22039 22052 := mixed_join (b:=22040) h78_79 h79_81
private theorem h81_82 : Mixed 22052 22063 := g22051
private theorem h82_83 : Mixed 22063 22064 := r22063
private theorem h83_84 : Mixed 22064 22067 := g22063
private theorem h82_84 : Mixed 22063 22067 := mixed_join (b:=22064) h82_83 h83_84
private theorem h81_84 : Mixed 22052 22067 := mixed_join (b:=22063) h81_82 h82_84
private theorem h78_84 : Mixed 22039 22067 := mixed_join (b:=22052) h78_81 h81_84
private theorem h72_84 : Mixed 22027 22067 := mixed_join (b:=22039) h72_78 h78_84
private theorem h84_85 : Mixed 22067 22068 := r22067
private theorem h85_86 : Mixed 22068 22073 := g22067
private theorem h86_87 : Mixed 22073 22074 := r22073
private theorem h85_87 : Mixed 22068 22074 := mixed_join (b:=22073) h85_86 h86_87
private theorem h84_87 : Mixed 22067 22074 := mixed_join (b:=22068) h84_85 h85_87
private theorem h87_88 : Mixed 22074 22079 := g22073
private theorem h88_89 : Mixed 22079 22080 := r22079
private theorem h89_90 : Mixed 22080 22091 := g22079
private theorem h88_90 : Mixed 22079 22091 := mixed_join (b:=22080) h88_89 h89_90
private theorem h87_90 : Mixed 22074 22091 := mixed_join (b:=22079) h87_88 h88_90
private theorem h84_90 : Mixed 22067 22091 := mixed_join (b:=22074) h84_87 h87_90
private theorem h90_91 : Mixed 22091 22092 := r22091
private theorem h91_92 : Mixed 22092 22093 := g22091
private theorem h92_93 : Mixed 22093 22094 := r22093
private theorem h91_93 : Mixed 22092 22094 := mixed_join (b:=22093) h91_92 h92_93
private theorem h90_93 : Mixed 22091 22094 := mixed_join (b:=22092) h90_91 h91_93
private theorem h93_94 : Mixed 22094 22109 := g22093
private theorem h94_95 : Mixed 22109 22110 := r22109
private theorem h95_96 : Mixed 22110 22111 := g22109
private theorem h94_96 : Mixed 22109 22111 := mixed_join (b:=22110) h94_95 h95_96
private theorem h93_96 : Mixed 22094 22111 := mixed_join (b:=22109) h93_94 h94_96
private theorem h90_96 : Mixed 22091 22111 := mixed_join (b:=22094) h90_93 h93_96
private theorem h84_96 : Mixed 22067 22111 := mixed_join (b:=22091) h84_90 h90_96
private theorem h72_96 : Mixed 22027 22111 := mixed_join (b:=22067) h72_84 h84_96
private theorem h48_96 : Mixed 21881 22111 := mixed_join (b:=22027) h48_72 h72_96
private theorem h0_96 : Mixed 21649 22111 := mixed_join (b:=21881) h0_48 h48_96
public theorem rows : Mixed 21649 22111 := h0_96
end ButheNumeric.Rect.RectGroup052
