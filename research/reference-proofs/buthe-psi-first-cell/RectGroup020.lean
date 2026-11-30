module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup020
private theorem s7127x0_1 : Sum (candidate 7127) 1 192 (-1682) := checked (by decide +kernel)
private theorem s7127x1_2 : Sum (candidate 7127) 193 192 3315 := checked (by decide +kernel)
private theorem s7127x2_3 : Sum (candidate 7127) 385 108 (-351) := checked (by decide +kernel)
private theorem s7127x1_3 : Sum (candidate 7127) 193 300 2964 := join (a:=193) (n:=192) (m:=108) (z:=3315) (w:=(-351)) s7127x1_2 s7127x2_3
private theorem s7127x0_3 : Sum (candidate 7127) 1 492 1282 := join (a:=1) (n:=192) (m:=300) (z:=(-1682)) (w:=2964) s7127x0_1 s7127x1_3
private theorem p7127x0_1 : Sum (page 7127) 0 32 129254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7127x1_2 : Sum (page 7127) 32 32 (-104127) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7127x0_2 : Sum (page 7127) 0 64 25127 := join (a:=0) (n:=32) (m:=32) (z:=129254) (w:=(-104127)) p7127x0_1 p7127x1_2
private theorem p7127x2_3 : Sum (page 7127) 64 32 (-133046) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7127x3_4 : Sum (page 7127) 96 32 94349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7127x2_4 : Sum (page 7127) 64 64 (-38697) := join (a:=64) (n:=32) (m:=32) (z:=(-133046)) (w:=94349) p7127x2_3 p7127x3_4
private theorem p7127x0_4 : Sum (page 7127) 0 128 (-13570) := join (a:=0) (n:=64) (m:=64) (z:=25127) (w:=(-38697)) p7127x0_2 p7127x2_4
private theorem p7127x4_5 : Sum (page 7127) 128 32 14078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7127x5_6 : Sum (page 7127) 160 32 4575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7127x4_6 : Sum (page 7127) 128 64 18653 := join (a:=128) (n:=32) (m:=32) (z:=14078) (w:=4575) p7127x4_5 p7127x5_6
private theorem p7127x6_7 : Sum (page 7127) 192 32 (-61508) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7127x7_8 : Sum (page 7127) 224 32 67834 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7127x8_9 : Sum (page 7127) 256 22 25194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7127x7_9 : Sum (page 7127) 224 54 93028 := join (a:=224) (n:=32) (m:=22) (z:=67834) (w:=25194) p7127x7_8 p7127x8_9
private theorem p7127x6_9 : Sum (page 7127) 192 86 31520 := join (a:=192) (n:=32) (m:=54) (z:=(-61508)) (w:=93028) p7127x6_7 p7127x7_9
private theorem p7127x4_9 : Sum (page 7127) 128 150 50173 := join (a:=128) (n:=64) (m:=86) (z:=18653) (w:=31520) p7127x4_6 p7127x6_9
private theorem p7127x0_9 : Sum (page 7127) 0 278 36603 := join (a:=0) (n:=128) (m:=150) (z:=(-13570)) (w:=50173) p7127x0_4 p7127x4_9
private theorem r7127 : Mixed 7127 7128 := rect_one (certify (K:=492) (blocks:=278) (s:=1282) (t:=36603) (by decide +kernel) s7127x0_3 p7127x0_9 (by decide +kernel))
private theorem g7127 : Mixed 7128 7129 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s7129x0_1 : Sum (candidate 7129) 1 192 (-1595) := checked (by decide +kernel)
private theorem s7129x1_2 : Sum (candidate 7129) 193 192 3568 := checked (by decide +kernel)
private theorem s7129x2_3 : Sum (candidate 7129) 385 108 (-440) := checked (by decide +kernel)
private theorem s7129x1_3 : Sum (candidate 7129) 193 300 3128 := join (a:=193) (n:=192) (m:=108) (z:=3568) (w:=(-440)) s7129x1_2 s7129x2_3
private theorem s7129x0_3 : Sum (candidate 7129) 1 492 1533 := join (a:=1) (n:=192) (m:=300) (z:=(-1595)) (w:=3128) s7129x0_1 s7129x1_3
private theorem p7129x0_1 : Sum (page 7129) 0 32 129187 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7129x1_2 : Sum (page 7129) 32 32 (-104076) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7129x0_2 : Sum (page 7129) 0 64 25111 := join (a:=0) (n:=32) (m:=32) (z:=129187) (w:=(-104076)) p7129x0_1 p7129x1_2
private theorem p7129x2_3 : Sum (page 7129) 64 32 (-133073) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7129x3_4 : Sum (page 7129) 96 32 94295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7129x2_4 : Sum (page 7129) 64 64 (-38778) := join (a:=64) (n:=32) (m:=32) (z:=(-133073)) (w:=94295) p7129x2_3 p7129x3_4
private theorem p7129x0_4 : Sum (page 7129) 0 128 (-13667) := join (a:=0) (n:=64) (m:=64) (z:=25111) (w:=(-38778)) p7129x0_2 p7129x2_4
private theorem p7129x4_5 : Sum (page 7129) 128 32 13908 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7129x5_6 : Sum (page 7129) 160 32 4484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7129x4_6 : Sum (page 7129) 128 64 18392 := join (a:=128) (n:=32) (m:=32) (z:=13908) (w:=4484) p7129x4_5 p7129x5_6
private theorem p7129x6_7 : Sum (page 7129) 192 32 (-61478) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7129x7_8 : Sum (page 7129) 224 32 67857 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7129x8_9 : Sum (page 7129) 256 22 25248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7129x7_9 : Sum (page 7129) 224 54 93105 := join (a:=224) (n:=32) (m:=22) (z:=67857) (w:=25248) p7129x7_8 p7129x8_9
private theorem p7129x6_9 : Sum (page 7129) 192 86 31627 := join (a:=192) (n:=32) (m:=54) (z:=(-61478)) (w:=93105) p7129x6_7 p7129x7_9
private theorem p7129x4_9 : Sum (page 7129) 128 150 50019 := join (a:=128) (n:=64) (m:=86) (z:=18392) (w:=31627) p7129x4_6 p7129x6_9
private theorem p7129x0_9 : Sum (page 7129) 0 278 36352 := join (a:=0) (n:=128) (m:=150) (z:=(-13667)) (w:=50019) p7129x0_4 p7129x4_9
private theorem r7129 : Mixed 7129 7130 := rect_one (certify (K:=492) (blocks:=278) (s:=1533) (t:=36352) (by decide +kernel) s7129x0_3 p7129x0_9 (by decide +kernel))
private theorem g7129 : Mixed 7130 7151 := from_sparse (skip_interval (n:=21) (w:=0x2018100e02028200602128107602048800a02038100602) (by decide +kernel))
private theorem s7151x0_1 : Sum (candidate 7151) 1 192 (-1491) := checked (by decide +kernel)
private theorem s7151x1_2 : Sum (candidate 7151) 193 192 2953 := checked (by decide +kernel)
private theorem s7151x2_3 : Sum (candidate 7151) 385 107 (-67) := checked (by decide +kernel)
private theorem s7151x1_3 : Sum (candidate 7151) 193 299 2886 := join (a:=193) (n:=192) (m:=107) (z:=2953) (w:=(-67)) s7151x1_2 s7151x2_3
private theorem s7151x0_3 : Sum (candidate 7151) 1 491 1395 := join (a:=1) (n:=192) (m:=299) (z:=(-1491)) (w:=2886) s7151x0_1 s7151x1_3
private theorem p7151x0_1 : Sum (page 7151) 0 32 128841 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7151x1_2 : Sum (page 7151) 32 32 (-103752) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7151x0_2 : Sum (page 7151) 0 64 25089 := join (a:=0) (n:=32) (m:=32) (z:=128841) (w:=(-103752)) p7151x0_1 p7151x1_2
private theorem p7151x2_3 : Sum (page 7151) 64 32 (-132628) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7151x3_4 : Sum (page 7151) 96 32 94082 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7151x2_4 : Sum (page 7151) 64 64 (-38546) := join (a:=64) (n:=32) (m:=32) (z:=(-132628)) (w:=94082) p7151x2_3 p7151x3_4
private theorem p7151x0_4 : Sum (page 7151) 0 128 (-13457) := join (a:=0) (n:=64) (m:=64) (z:=25089) (w:=(-38546)) p7151x0_2 p7151x2_4
private theorem p7151x4_5 : Sum (page 7151) 128 32 13916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7151x5_6 : Sum (page 7151) 160 32 4488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7151x4_6 : Sum (page 7151) 128 64 18404 := join (a:=128) (n:=32) (m:=32) (z:=13916) (w:=4488) p7151x4_5 p7151x5_6
private theorem p7151x6_7 : Sum (page 7151) 192 32 (-61222) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7151x7_8 : Sum (page 7151) 224 32 67611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7151x8_9 : Sum (page 7151) 256 22 25077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7151x7_9 : Sum (page 7151) 224 54 92688 := join (a:=224) (n:=32) (m:=22) (z:=67611) (w:=25077) p7151x7_8 p7151x8_9
private theorem p7151x6_9 : Sum (page 7151) 192 86 31466 := join (a:=192) (n:=32) (m:=54) (z:=(-61222)) (w:=92688) p7151x6_7 p7151x7_9
private theorem p7151x4_9 : Sum (page 7151) 128 150 49870 := join (a:=128) (n:=64) (m:=86) (z:=18404) (w:=31466) p7151x4_6 p7151x6_9
private theorem p7151x0_9 : Sum (page 7151) 0 278 36413 := join (a:=0) (n:=128) (m:=150) (z:=(-13457)) (w:=49870) p7151x0_4 p7151x4_9
private theorem r7151 : Mixed 7151 7152 := rect_one (certify (K:=491) (blocks:=278) (s:=1395) (t:=36413) (by decide +kernel) s7151x0_3 p7151x0_9 (by decide +kernel))
private theorem g7151 : Mixed 7152 7159 := from_sparse (skip_interval (n:=7) (w:=0x822040d8082e10) (by decide +kernel))
private theorem s7159x0_1 : Sum (candidate 7159) 1 192 (-1678) := checked (by decide +kernel)
private theorem s7159x1_2 : Sum (candidate 7159) 193 192 3140 := checked (by decide +kernel)
private theorem s7159x2_3 : Sum (candidate 7159) 385 108 151 := checked (by decide +kernel)
private theorem s7159x1_3 : Sum (candidate 7159) 193 300 3291 := join (a:=193) (n:=192) (m:=108) (z:=3140) (w:=151) s7159x1_2 s7159x2_3
private theorem s7159x0_3 : Sum (candidate 7159) 1 492 1613 := join (a:=1) (n:=192) (m:=300) (z:=(-1678)) (w:=3291) s7159x0_1 s7159x1_3
private theorem p7159x0_1 : Sum (page 7159) 0 32 128651 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7159x1_2 : Sum (page 7159) 32 32 (-103733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7159x0_2 : Sum (page 7159) 0 64 24918 := join (a:=0) (n:=32) (m:=32) (z:=128651) (w:=(-103733)) p7159x0_1 p7159x1_2
private theorem p7159x2_3 : Sum (page 7159) 64 32 (-132459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7159x3_4 : Sum (page 7159) 96 32 93971 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7159x2_4 : Sum (page 7159) 64 64 (-38488) := join (a:=64) (n:=32) (m:=32) (z:=(-132459)) (w:=93971) p7159x2_3 p7159x3_4
private theorem p7159x0_4 : Sum (page 7159) 0 128 (-13570) := join (a:=0) (n:=64) (m:=64) (z:=24918) (w:=(-38488)) p7159x0_2 p7159x2_4
private theorem p7159x4_5 : Sum (page 7159) 128 32 13932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7159x5_6 : Sum (page 7159) 160 32 4522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7159x4_6 : Sum (page 7159) 128 64 18454 := join (a:=128) (n:=32) (m:=32) (z:=13932) (w:=4522) p7159x4_5 p7159x5_6
private theorem p7159x6_7 : Sum (page 7159) 192 32 (-61198) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7159x7_8 : Sum (page 7159) 224 32 67498 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7159x8_9 : Sum (page 7159) 256 21 32468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7159x7_9 : Sum (page 7159) 224 53 99966 := join (a:=224) (n:=32) (m:=21) (z:=67498) (w:=32468) p7159x7_8 p7159x8_9
private theorem p7159x6_9 : Sum (page 7159) 192 85 38768 := join (a:=192) (n:=32) (m:=53) (z:=(-61198)) (w:=99966) p7159x6_7 p7159x7_9
private theorem p7159x4_9 : Sum (page 7159) 128 149 57222 := join (a:=128) (n:=64) (m:=85) (z:=18454) (w:=38768) p7159x4_6 p7159x6_9
private theorem p7159x0_9 : Sum (page 7159) 0 277 43652 := join (a:=0) (n:=128) (m:=149) (z:=(-13570)) (w:=57222) p7159x0_4 p7159x4_9
private theorem r7159 : Mixed 7159 7160 := rect_one (certify (K:=492) (blocks:=277) (s:=1613) (t:=43652) (by decide +kernel) s7159x0_3 p7159x0_9 (by decide +kernel))
private theorem g7159 : Mixed 7160 7177 := from_sparse (skip_interval (n:=17) (w:=0x80c8081204238088607018080a04068080608) (by decide +kernel))
private theorem s7177x0_1 : Sum (candidate 7177) 1 192 (-1488) := checked (by decide +kernel)
private theorem s7177x1_2 : Sum (candidate 7177) 193 192 2648 := checked (by decide +kernel)
private theorem s7177x2_3 : Sum (candidate 7177) 385 107 271 := checked (by decide +kernel)
private theorem s7177x1_3 : Sum (candidate 7177) 193 299 2919 := join (a:=193) (n:=192) (m:=107) (z:=2648) (w:=271) s7177x1_2 s7177x2_3
private theorem s7177x0_3 : Sum (candidate 7177) 1 491 1431 := join (a:=1) (n:=192) (m:=299) (z:=(-1488)) (w:=2919) s7177x0_1 s7177x1_3
private theorem p7177x0_1 : Sum (page 7177) 0 32 128341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7177x1_2 : Sum (page 7177) 32 32 (-103400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7177x0_2 : Sum (page 7177) 0 64 24941 := join (a:=0) (n:=32) (m:=32) (z:=128341) (w:=(-103400)) p7177x0_1 p7177x1_2
private theorem p7177x2_3 : Sum (page 7177) 64 32 (-132121) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7177x3_4 : Sum (page 7177) 96 32 93803 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7177x2_4 : Sum (page 7177) 64 64 (-38318) := join (a:=64) (n:=32) (m:=32) (z:=(-132121)) (w:=93803) p7177x2_3 p7177x3_4
private theorem p7177x0_4 : Sum (page 7177) 0 128 (-13377) := join (a:=0) (n:=64) (m:=64) (z:=24941) (w:=(-38318)) p7177x0_2 p7177x2_4
private theorem p7177x4_5 : Sum (page 7177) 128 32 13984 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7177x5_6 : Sum (page 7177) 160 32 4503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7177x4_6 : Sum (page 7177) 128 64 18487 := join (a:=128) (n:=32) (m:=32) (z:=13984) (w:=4503) p7177x4_5 p7177x5_6
private theorem p7177x6_7 : Sum (page 7177) 192 32 (-61024) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7177x7_8 : Sum (page 7177) 224 32 67330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7177x8_9 : Sum (page 7177) 256 21 32326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7177x7_9 : Sum (page 7177) 224 53 99656 := join (a:=224) (n:=32) (m:=21) (z:=67330) (w:=32326) p7177x7_8 p7177x8_9
private theorem p7177x6_9 : Sum (page 7177) 192 85 38632 := join (a:=192) (n:=32) (m:=53) (z:=(-61024)) (w:=99656) p7177x6_7 p7177x7_9
private theorem p7177x4_9 : Sum (page 7177) 128 149 57119 := join (a:=128) (n:=64) (m:=85) (z:=18487) (w:=38632) p7177x4_6 p7177x6_9
private theorem p7177x0_9 : Sum (page 7177) 0 277 43742 := join (a:=0) (n:=128) (m:=149) (z:=(-13377)) (w:=57119) p7177x0_4 p7177x4_9
private theorem r7177 : Mixed 7177 7178 := rect_one (certify (K:=491) (blocks:=277) (s:=1431) (t:=43742) (by decide +kernel) s7177x0_3 p7177x0_9 (by decide +kernel))
private theorem g7177 : Mixed 7178 7187 := from_sparse (skip_interval (n:=9) (w:=0x2018401602158100602) (by decide +kernel))
private theorem s7187x0_1 : Sum (candidate 7187) 1 192 (-1298) := checked (by decide +kernel)
private theorem s7187x1_2 : Sum (candidate 7187) 193 192 2540 := checked (by decide +kernel)
private theorem s7187x2_3 : Sum (candidate 7187) 385 106 248 := checked (by decide +kernel)
private theorem s7187x1_3 : Sum (candidate 7187) 193 298 2788 := join (a:=193) (n:=192) (m:=106) (z:=2540) (w:=248) s7187x1_2 s7187x2_3
private theorem s7187x0_3 : Sum (candidate 7187) 1 490 1490 := join (a:=1) (n:=192) (m:=298) (z:=(-1298)) (w:=2788) s7187x0_1 s7187x1_3
private theorem p7187x0_1 : Sum (page 7187) 0 32 128171 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7187x1_2 : Sum (page 7187) 32 32 (-103271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7187x0_2 : Sum (page 7187) 0 64 24900 := join (a:=0) (n:=32) (m:=32) (z:=128171) (w:=(-103271)) p7187x0_1 p7187x1_2
private theorem p7187x2_3 : Sum (page 7187) 64 32 (-131987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7187x3_4 : Sum (page 7187) 96 32 93611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7187x2_4 : Sum (page 7187) 64 64 (-38376) := join (a:=64) (n:=32) (m:=32) (z:=(-131987)) (w:=93611) p7187x2_3 p7187x3_4
private theorem p7187x0_4 : Sum (page 7187) 0 128 (-13476) := join (a:=0) (n:=64) (m:=64) (z:=24900) (w:=(-38376)) p7187x0_2 p7187x2_4
private theorem p7187x4_5 : Sum (page 7187) 128 32 13899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7187x5_6 : Sum (page 7187) 160 32 4558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7187x4_6 : Sum (page 7187) 128 64 18457 := join (a:=128) (n:=32) (m:=32) (z:=13899) (w:=4558) p7187x4_5 p7187x5_6
private theorem p7187x6_7 : Sum (page 7187) 192 32 (-60993) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7187x7_8 : Sum (page 7187) 224 32 67263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7187x8_9 : Sum (page 7187) 256 21 32340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7187x7_9 : Sum (page 7187) 224 53 99603 := join (a:=224) (n:=32) (m:=21) (z:=67263) (w:=32340) p7187x7_8 p7187x8_9
private theorem p7187x6_9 : Sum (page 7187) 192 85 38610 := join (a:=192) (n:=32) (m:=53) (z:=(-60993)) (w:=99603) p7187x6_7 p7187x7_9
private theorem p7187x4_9 : Sum (page 7187) 128 149 57067 := join (a:=128) (n:=64) (m:=85) (z:=18457) (w:=38610) p7187x4_6 p7187x6_9
private theorem p7187x0_9 : Sum (page 7187) 0 277 43591 := join (a:=0) (n:=128) (m:=149) (z:=(-13476)) (w:=57067) p7187x0_4 p7187x4_9
private theorem r7187 : Mixed 7187 7188 := rect_one (certify (K:=490) (blocks:=277) (s:=1490) (t:=43591) (by decide +kernel) s7187x0_3 p7187x0_9 (by decide +kernel))
private theorem g7187 : Mixed 7188 7193 := from_sparse (skip_interval (n:=5) (w:=0x8048080e04) (by decide +kernel))
private theorem s7193x0_1 : Sum (candidate 7193) 1 192 (-1706) := checked (by decide +kernel)
private theorem s7193x1_2 : Sum (candidate 7193) 193 192 2777 := checked (by decide +kernel)
private theorem s7193x2_3 : Sum (candidate 7193) 385 106 472 := checked (by decide +kernel)
private theorem s7193x1_3 : Sum (candidate 7193) 193 298 3249 := join (a:=193) (n:=192) (m:=106) (z:=2777) (w:=472) s7193x1_2 s7193x2_3
private theorem s7193x0_3 : Sum (candidate 7193) 1 490 1543 := join (a:=1) (n:=192) (m:=298) (z:=(-1706)) (w:=3249) s7193x0_1 s7193x1_3
private theorem p7193x0_1 : Sum (page 7193) 0 32 128051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7193x1_2 : Sum (page 7193) 32 32 (-103242) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7193x0_2 : Sum (page 7193) 0 64 24809 := join (a:=0) (n:=32) (m:=32) (z:=128051) (w:=(-103242)) p7193x0_1 p7193x1_2
private theorem p7193x2_3 : Sum (page 7193) 64 32 (-131839) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7193x3_4 : Sum (page 7193) 96 32 93530 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7193x2_4 : Sum (page 7193) 64 64 (-38309) := join (a:=64) (n:=32) (m:=32) (z:=(-131839)) (w:=93530) p7193x2_3 p7193x3_4
private theorem p7193x0_4 : Sum (page 7193) 0 128 (-13500) := join (a:=0) (n:=64) (m:=64) (z:=24809) (w:=(-38309)) p7193x0_2 p7193x2_4
private theorem p7193x4_5 : Sum (page 7193) 128 32 13943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7193x5_6 : Sum (page 7193) 160 32 4503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7193x4_6 : Sum (page 7193) 128 64 18446 := join (a:=128) (n:=32) (m:=32) (z:=13943) (w:=4503) p7193x4_5 p7193x5_6
private theorem p7193x6_7 : Sum (page 7193) 192 32 (-60900) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7193x7_8 : Sum (page 7193) 224 32 67209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7193x8_9 : Sum (page 7193) 256 21 32283 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7193x7_9 : Sum (page 7193) 224 53 99492 := join (a:=224) (n:=32) (m:=21) (z:=67209) (w:=32283) p7193x7_8 p7193x8_9
private theorem p7193x6_9 : Sum (page 7193) 192 85 38592 := join (a:=192) (n:=32) (m:=53) (z:=(-60900)) (w:=99492) p7193x6_7 p7193x7_9
private theorem p7193x4_9 : Sum (page 7193) 128 149 57038 := join (a:=128) (n:=64) (m:=85) (z:=18446) (w:=38592) p7193x4_6 p7193x6_9
private theorem p7193x0_9 : Sum (page 7193) 0 277 43538 := join (a:=0) (n:=128) (m:=149) (z:=(-13500)) (w:=57038) p7193x0_4 p7193x4_9
private theorem r7193 : Mixed 7193 7194 := rect_one (certify (K:=490) (blocks:=277) (s:=1543) (t:=43538) (by decide +kernel) s7193x0_3 p7193x0_9 (by decide +kernel))
private theorem g7193 : Mixed 7194 7207 := from_sparse (skip_interval (n:=13) (w:=0x2028100602098802e02018100a02) (by decide +kernel))
private theorem s7207x0_1 : Sum (candidate 7207) 1 192 (-1570) := checked (by decide +kernel)
private theorem s7207x1_2 : Sum (candidate 7207) 193 192 2586 := checked (by decide +kernel)
private theorem s7207x2_3 : Sum (candidate 7207) 385 105 547 := checked (by decide +kernel)
private theorem s7207x1_3 : Sum (candidate 7207) 193 297 3133 := join (a:=193) (n:=192) (m:=105) (z:=2586) (w:=547) s7207x1_2 s7207x2_3
private theorem s7207x0_3 : Sum (candidate 7207) 1 489 1563 := join (a:=1) (n:=192) (m:=297) (z:=(-1570)) (w:=3133) s7207x0_1 s7207x1_3
private theorem p7207x0_1 : Sum (page 7207) 0 32 127784 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7207x1_2 : Sum (page 7207) 32 32 (-103037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7207x0_2 : Sum (page 7207) 0 64 24747 := join (a:=0) (n:=32) (m:=32) (z:=127784) (w:=(-103037)) p7207x0_1 p7207x1_2
private theorem p7207x2_3 : Sum (page 7207) 64 32 (-131631) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7207x3_4 : Sum (page 7207) 96 32 93327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7207x2_4 : Sum (page 7207) 64 64 (-38304) := join (a:=64) (n:=32) (m:=32) (z:=(-131631)) (w:=93327) p7207x2_3 p7207x3_4
private theorem p7207x0_4 : Sum (page 7207) 0 128 (-13557) := join (a:=0) (n:=64) (m:=64) (z:=24747) (w:=(-38304)) p7207x0_2 p7207x2_4
private theorem p7207x4_5 : Sum (page 7207) 128 32 13871 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7207x5_6 : Sum (page 7207) 160 32 4580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7207x4_6 : Sum (page 7207) 128 64 18451 := join (a:=128) (n:=32) (m:=32) (z:=13871) (w:=4580) p7207x4_5 p7207x5_6
private theorem p7207x6_7 : Sum (page 7207) 192 32 (-60721) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7207x7_8 : Sum (page 7207) 224 32 67042 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7207x8_9 : Sum (page 7207) 256 21 32211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7207x7_9 : Sum (page 7207) 224 53 99253 := join (a:=224) (n:=32) (m:=21) (z:=67042) (w:=32211) p7207x7_8 p7207x8_9
private theorem p7207x6_9 : Sum (page 7207) 192 85 38532 := join (a:=192) (n:=32) (m:=53) (z:=(-60721)) (w:=99253) p7207x6_7 p7207x7_9
private theorem p7207x4_9 : Sum (page 7207) 128 149 56983 := join (a:=128) (n:=64) (m:=85) (z:=18451) (w:=38532) p7207x4_6 p7207x6_9
private theorem p7207x0_9 : Sum (page 7207) 0 277 43426 := join (a:=0) (n:=128) (m:=149) (z:=(-13557)) (w:=56983) p7207x0_4 p7207x4_9
private theorem r7207 : Mixed 7207 7208 := rect_one (certify (K:=489) (blocks:=277) (s:=1563) (t:=43426) (by decide +kernel) s7207x0_3 p7207x0_9 (by decide +kernel))
private theorem g7207 : Mixed 7208 7211 := from_sparse (skip_interval (n:=3) (w:=0x8a208) (by decide +kernel))
private theorem s7211x0_1 : Sum (candidate 7211) 1 192 (-1436) := checked (by decide +kernel)
private theorem s7211x1_2 : Sum (candidate 7211) 193 192 2461 := checked (by decide +kernel)
private theorem s7211x2_3 : Sum (candidate 7211) 385 106 640 := checked (by decide +kernel)
private theorem s7211x1_3 : Sum (candidate 7211) 193 298 3101 := join (a:=193) (n:=192) (m:=106) (z:=2461) (w:=640) s7211x1_2 s7211x2_3
private theorem s7211x0_3 : Sum (candidate 7211) 1 490 1665 := join (a:=1) (n:=192) (m:=298) (z:=(-1436)) (w:=3101) s7211x0_1 s7211x1_3
private theorem p7211x0_1 : Sum (page 7211) 0 32 127780 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7211x1_2 : Sum (page 7211) 32 32 (-102998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7211x0_2 : Sum (page 7211) 0 64 24782 := join (a:=0) (n:=32) (m:=32) (z:=127780) (w:=(-102998)) p7211x0_1 p7211x1_2
private theorem p7211x2_3 : Sum (page 7211) 64 32 (-131542) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7211x3_4 : Sum (page 7211) 96 32 93326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7211x2_4 : Sum (page 7211) 64 64 (-38216) := join (a:=64) (n:=32) (m:=32) (z:=(-131542)) (w:=93326) p7211x2_3 p7211x3_4
private theorem p7211x0_4 : Sum (page 7211) 0 128 (-13434) := join (a:=0) (n:=64) (m:=64) (z:=24782) (w:=(-38216)) p7211x0_2 p7211x2_4
private theorem p7211x4_5 : Sum (page 7211) 128 32 13845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7211x5_6 : Sum (page 7211) 160 32 4471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7211x4_6 : Sum (page 7211) 128 64 18316 := join (a:=128) (n:=32) (m:=32) (z:=13845) (w:=4471) p7211x4_5 p7211x5_6
private theorem p7211x6_7 : Sum (page 7211) 192 32 (-60733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7211x7_8 : Sum (page 7211) 224 32 67045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7211x8_9 : Sum (page 7211) 256 20 10662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7211x7_9 : Sum (page 7211) 224 52 77707 := join (a:=224) (n:=32) (m:=20) (z:=67045) (w:=10662) p7211x7_8 p7211x8_9
private theorem p7211x6_9 : Sum (page 7211) 192 84 16974 := join (a:=192) (n:=32) (m:=52) (z:=(-60733)) (w:=77707) p7211x6_7 p7211x7_9
private theorem p7211x4_9 : Sum (page 7211) 128 148 35290 := join (a:=128) (n:=64) (m:=84) (z:=18316) (w:=16974) p7211x4_6 p7211x6_9
private theorem p7211x0_9 : Sum (page 7211) 0 276 21856 := join (a:=0) (n:=128) (m:=148) (z:=(-13434)) (w:=35290) p7211x0_4 p7211x4_9
private theorem r7211 : Mixed 7211 7212 := rect_one (certify (K:=490) (blocks:=276) (s:=1665) (t:=21856) (by decide +kernel) s7211x0_3 p7211x0_9 (by decide +kernel))
private theorem g7211 : Mixed 7212 7213 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s7213x0_1 : Sum (candidate 7213) 1 192 (-1495) := checked (by decide +kernel)
private theorem s7213x1_2 : Sum (candidate 7213) 193 192 2388 := checked (by decide +kernel)
private theorem s7213x2_3 : Sum (candidate 7213) 385 106 695 := checked (by decide +kernel)
private theorem s7213x1_3 : Sum (candidate 7213) 193 298 3083 := join (a:=193) (n:=192) (m:=106) (z:=2388) (w:=695) s7213x1_2 s7213x2_3
private theorem s7213x0_3 : Sum (candidate 7213) 1 490 1588 := join (a:=1) (n:=192) (m:=298) (z:=(-1495)) (w:=3083) s7213x0_1 s7213x1_3
private theorem p7213x0_1 : Sum (page 7213) 0 32 127737 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7213x1_2 : Sum (page 7213) 32 32 (-102981) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7213x0_2 : Sum (page 7213) 0 64 24756 := join (a:=0) (n:=32) (m:=32) (z:=127737) (w:=(-102981)) p7213x0_1 p7213x1_2
private theorem p7213x2_3 : Sum (page 7213) 64 32 (-131445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7213x3_4 : Sum (page 7213) 96 32 93245 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7213x2_4 : Sum (page 7213) 64 64 (-38200) := join (a:=64) (n:=32) (m:=32) (z:=(-131445)) (w:=93245) p7213x2_3 p7213x3_4
private theorem p7213x0_4 : Sum (page 7213) 0 128 (-13444) := join (a:=0) (n:=64) (m:=64) (z:=24756) (w:=(-38200)) p7213x0_2 p7213x2_4
private theorem p7213x4_5 : Sum (page 7213) 128 32 13829 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7213x5_6 : Sum (page 7213) 160 32 4482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7213x4_6 : Sum (page 7213) 128 64 18311 := join (a:=128) (n:=32) (m:=32) (z:=13829) (w:=4482) p7213x4_5 p7213x5_6
private theorem p7213x6_7 : Sum (page 7213) 192 32 (-60706) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7213x7_8 : Sum (page 7213) 224 32 67064 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7213x8_9 : Sum (page 7213) 256 20 10708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7213x7_9 : Sum (page 7213) 224 52 77772 := join (a:=224) (n:=32) (m:=20) (z:=67064) (w:=10708) p7213x7_8 p7213x8_9
private theorem p7213x6_9 : Sum (page 7213) 192 84 17066 := join (a:=192) (n:=32) (m:=52) (z:=(-60706)) (w:=77772) p7213x6_7 p7213x7_9
private theorem p7213x4_9 : Sum (page 7213) 128 148 35377 := join (a:=128) (n:=64) (m:=84) (z:=18311) (w:=17066) p7213x4_6 p7213x6_9
private theorem p7213x0_9 : Sum (page 7213) 0 276 21933 := join (a:=0) (n:=128) (m:=148) (z:=(-13444)) (w:=35377) p7213x0_4 p7213x4_9
private theorem r7213 : Mixed 7213 7214 := rect_one (certify (K:=490) (blocks:=276) (s:=1588) (t:=21933) (by decide +kernel) s7213x0_3 p7213x0_9 (by decide +kernel))
private theorem g7213 : Mixed 7214 7219 := from_sparse (skip_interval (n:=5) (w:=0x2038400602) (by decide +kernel))
private theorem s7219x0_1 : Sum (candidate 7219) 1 192 (-1155) := checked (by decide +kernel)
private theorem s7219x1_2 : Sum (candidate 7219) 193 192 2293 := checked (by decide +kernel)
private theorem s7219x2_3 : Sum (candidate 7219) 385 106 599 := checked (by decide +kernel)
private theorem s7219x1_3 : Sum (candidate 7219) 193 298 2892 := join (a:=193) (n:=192) (m:=106) (z:=2293) (w:=599) s7219x1_2 s7219x2_3
private theorem s7219x0_3 : Sum (candidate 7219) 1 490 1737 := join (a:=1) (n:=192) (m:=298) (z:=(-1155)) (w:=2892) s7219x0_1 s7219x1_3
private theorem p7219x0_1 : Sum (page 7219) 0 32 127612 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7219x1_2 : Sum (page 7219) 32 32 (-102859) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7219x0_2 : Sum (page 7219) 0 64 24753 := join (a:=0) (n:=32) (m:=32) (z:=127612) (w:=(-102859)) p7219x0_1 p7219x1_2
private theorem p7219x2_3 : Sum (page 7219) 64 32 (-131255) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7219x3_4 : Sum (page 7219) 96 32 93105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7219x2_4 : Sum (page 7219) 64 64 (-38150) := join (a:=64) (n:=32) (m:=32) (z:=(-131255)) (w:=93105) p7219x2_3 p7219x3_4
private theorem p7219x0_4 : Sum (page 7219) 0 128 (-13397) := join (a:=0) (n:=64) (m:=64) (z:=24753) (w:=(-38150)) p7219x0_2 p7219x2_4
private theorem p7219x4_5 : Sum (page 7219) 128 32 13824 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7219x5_6 : Sum (page 7219) 160 32 4467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7219x4_6 : Sum (page 7219) 128 64 18291 := join (a:=128) (n:=32) (m:=32) (z:=13824) (w:=4467) p7219x4_5 p7219x5_6
private theorem p7219x6_7 : Sum (page 7219) 192 32 (-60710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7219x7_8 : Sum (page 7219) 224 32 66963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7219x8_9 : Sum (page 7219) 256 20 10637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7219x7_9 : Sum (page 7219) 224 52 77600 := join (a:=224) (n:=32) (m:=20) (z:=66963) (w:=10637) p7219x7_8 p7219x8_9
private theorem p7219x6_9 : Sum (page 7219) 192 84 16890 := join (a:=192) (n:=32) (m:=52) (z:=(-60710)) (w:=77600) p7219x6_7 p7219x7_9
private theorem p7219x4_9 : Sum (page 7219) 128 148 35181 := join (a:=128) (n:=64) (m:=84) (z:=18291) (w:=16890) p7219x4_6 p7219x6_9
private theorem p7219x0_9 : Sum (page 7219) 0 276 21784 := join (a:=0) (n:=128) (m:=148) (z:=(-13397)) (w:=35181) p7219x0_4 p7219x4_9
private theorem r7219 : Mixed 7219 7220 := rect_one (certify (K:=490) (blocks:=276) (s:=1737) (t:=21784) (by decide +kernel) s7219x0_3 p7219x0_9 (by decide +kernel))
private theorem g7219 : Mixed 7220 7229 := from_sparse (skip_interval (n:=9) (w:=0x40480832080f8080604) (by decide +kernel))
private theorem s7229x0_1 : Sum (candidate 7229) 1 192 (-1493) := checked (by decide +kernel)
private theorem s7229x1_2 : Sum (candidate 7229) 193 192 2240 := checked (by decide +kernel)
private theorem s7229x2_3 : Sum (candidate 7229) 385 105 872 := checked (by decide +kernel)
private theorem s7229x1_3 : Sum (candidate 7229) 193 297 3112 := join (a:=193) (n:=192) (m:=105) (z:=2240) (w:=872) s7229x1_2 s7229x2_3
private theorem s7229x0_3 : Sum (candidate 7229) 1 489 1619 := join (a:=1) (n:=192) (m:=297) (z:=(-1493)) (w:=3112) s7229x0_1 s7229x1_3
private theorem p7229x0_1 : Sum (page 7229) 0 32 127422 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7229x1_2 : Sum (page 7229) 32 32 (-102722) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7229x0_2 : Sum (page 7229) 0 64 24700 := join (a:=0) (n:=32) (m:=32) (z:=127422) (w:=(-102722)) p7229x0_1 p7229x1_2
private theorem p7229x2_3 : Sum (page 7229) 64 32 (-131149) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7229x3_4 : Sum (page 7229) 96 32 93133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7229x2_4 : Sum (page 7229) 64 64 (-38016) := join (a:=64) (n:=32) (m:=32) (z:=(-131149)) (w:=93133) p7229x2_3 p7229x3_4
private theorem p7229x0_4 : Sum (page 7229) 0 128 (-13316) := join (a:=0) (n:=64) (m:=64) (z:=24700) (w:=(-38016)) p7229x0_2 p7229x2_4
private theorem p7229x4_5 : Sum (page 7229) 128 32 13838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7229x5_6 : Sum (page 7229) 160 32 4464 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7229x4_6 : Sum (page 7229) 128 64 18302 := join (a:=128) (n:=32) (m:=32) (z:=13838) (w:=4464) p7229x4_5 p7229x5_6
private theorem p7229x6_7 : Sum (page 7229) 192 32 (-60623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7229x7_8 : Sum (page 7229) 224 32 66855 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7229x8_9 : Sum (page 7229) 256 20 10636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7229x7_9 : Sum (page 7229) 224 52 77491 := join (a:=224) (n:=32) (m:=20) (z:=66855) (w:=10636) p7229x7_8 p7229x8_9
private theorem p7229x6_9 : Sum (page 7229) 192 84 16868 := join (a:=192) (n:=32) (m:=52) (z:=(-60623)) (w:=77491) p7229x6_7 p7229x7_9
private theorem p7229x4_9 : Sum (page 7229) 128 148 35170 := join (a:=128) (n:=64) (m:=84) (z:=18302) (w:=16868) p7229x4_6 p7229x6_9
private theorem p7229x0_9 : Sum (page 7229) 0 276 21854 := join (a:=0) (n:=128) (m:=148) (z:=(-13316)) (w:=35170) p7229x0_4 p7229x4_9
private theorem r7229 : Mixed 7229 7230 := rect_one (certify (K:=489) (blocks:=276) (s:=1619) (t:=21854) (by decide +kernel) s7229x0_3 p7229x0_9 (by decide +kernel))
private theorem g7229 : Mixed 7230 7237 := from_sparse (skip_interval (n:=7) (w:=0x100a02019000e02) (by decide +kernel))
private theorem s7237x0_1 : Sum (candidate 7237) 1 192 (-1646) := checked (by decide +kernel)
private theorem s7237x1_2 : Sum (candidate 7237) 193 192 2430 := checked (by decide +kernel)
private theorem s7237x2_3 : Sum (candidate 7237) 385 104 771 := checked (by decide +kernel)
private theorem s7237x1_3 : Sum (candidate 7237) 193 296 3201 := join (a:=193) (n:=192) (m:=104) (z:=2430) (w:=771) s7237x1_2 s7237x2_3
private theorem s7237x0_3 : Sum (candidate 7237) 1 488 1555 := join (a:=1) (n:=192) (m:=296) (z:=(-1646)) (w:=3201) s7237x0_1 s7237x1_3
private theorem p7237x0_1 : Sum (page 7237) 0 32 127284 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7237x1_2 : Sum (page 7237) 32 32 (-102548) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7237x0_2 : Sum (page 7237) 0 64 24736 := join (a:=0) (n:=32) (m:=32) (z:=127284) (w:=(-102548)) p7237x0_1 p7237x1_2
private theorem p7237x2_3 : Sum (page 7237) 64 32 (-130965) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7237x3_4 : Sum (page 7237) 96 32 92913 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7237x2_4 : Sum (page 7237) 64 64 (-38052) := join (a:=64) (n:=32) (m:=32) (z:=(-130965)) (w:=92913) p7237x2_3 p7237x3_4
private theorem p7237x0_4 : Sum (page 7237) 0 128 (-13316) := join (a:=0) (n:=64) (m:=64) (z:=24736) (w:=(-38052)) p7237x0_2 p7237x2_4
private theorem p7237x4_5 : Sum (page 7237) 128 32 13818 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7237x5_6 : Sum (page 7237) 160 32 4471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7237x4_6 : Sum (page 7237) 128 64 18289 := join (a:=128) (n:=32) (m:=32) (z:=13818) (w:=4471) p7237x4_5 p7237x5_6
private theorem p7237x6_7 : Sum (page 7237) 192 32 (-60477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7237x7_8 : Sum (page 7237) 224 32 66749 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7237x8_9 : Sum (page 7237) 256 20 10625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7237x7_9 : Sum (page 7237) 224 52 77374 := join (a:=224) (n:=32) (m:=20) (z:=66749) (w:=10625) p7237x7_8 p7237x8_9
private theorem p7237x6_9 : Sum (page 7237) 192 84 16897 := join (a:=192) (n:=32) (m:=52) (z:=(-60477)) (w:=77374) p7237x6_7 p7237x7_9
private theorem p7237x4_9 : Sum (page 7237) 128 148 35186 := join (a:=128) (n:=64) (m:=84) (z:=18289) (w:=16897) p7237x4_6 p7237x6_9
private theorem p7237x0_9 : Sum (page 7237) 0 276 21870 := join (a:=0) (n:=128) (m:=148) (z:=(-13316)) (w:=35186) p7237x0_4 p7237x4_9
private theorem r7237 : Mixed 7237 7238 := rect_one (certify (K:=488) (blocks:=276) (s:=1555) (t:=21870) (by decide +kernel) s7237x0_3 p7237x0_9 (by decide +kernel))
private theorem g7237 : Mixed 7238 7243 := from_sparse (skip_interval (n:=5) (w:=0x2068200602) (by decide +kernel))
private theorem s7243x0_1 : Sum (candidate 7243) 1 192 (-1261) := checked (by decide +kernel)
private theorem s7243x1_2 : Sum (candidate 7243) 193 192 1843 := checked (by decide +kernel)
private theorem s7243x2_3 : Sum (candidate 7243) 385 104 973 := checked (by decide +kernel)
private theorem s7243x1_3 : Sum (candidate 7243) 193 296 2816 := join (a:=193) (n:=192) (m:=104) (z:=1843) (w:=973) s7243x1_2 s7243x2_3
private theorem s7243x0_3 : Sum (candidate 7243) 1 488 1555 := join (a:=1) (n:=192) (m:=296) (z:=(-1261)) (w:=2816) s7243x0_1 s7243x1_3
private theorem p7243x0_1 : Sum (page 7243) 0 32 127205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7243x1_2 : Sum (page 7243) 32 32 (-102514) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7243x0_2 : Sum (page 7243) 0 64 24691 := join (a:=0) (n:=32) (m:=32) (z:=127205) (w:=(-102514)) p7243x0_1 p7243x1_2
private theorem p7243x2_3 : Sum (page 7243) 64 32 (-130938) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7243x3_4 : Sum (page 7243) 96 32 92859 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7243x2_4 : Sum (page 7243) 64 64 (-38079) := join (a:=64) (n:=32) (m:=32) (z:=(-130938)) (w:=92859) p7243x2_3 p7243x3_4
private theorem p7243x0_4 : Sum (page 7243) 0 128 (-13388) := join (a:=0) (n:=64) (m:=64) (z:=24691) (w:=(-38079)) p7243x0_2 p7243x2_4
private theorem p7243x4_5 : Sum (page 7243) 128 32 13909 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7243x5_6 : Sum (page 7243) 160 32 4468 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7243x4_6 : Sum (page 7243) 128 64 18377 := join (a:=128) (n:=32) (m:=32) (z:=13909) (w:=4468) p7243x4_5 p7243x5_6
private theorem p7243x6_7 : Sum (page 7243) 192 32 (-60444) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7243x7_8 : Sum (page 7243) 224 32 66707 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7243x8_9 : Sum (page 7243) 256 20 10618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7243x7_9 : Sum (page 7243) 224 52 77325 := join (a:=224) (n:=32) (m:=20) (z:=66707) (w:=10618) p7243x7_8 p7243x8_9
private theorem p7243x6_9 : Sum (page 7243) 192 84 16881 := join (a:=192) (n:=32) (m:=52) (z:=(-60444)) (w:=77325) p7243x6_7 p7243x7_9
private theorem p7243x4_9 : Sum (page 7243) 128 148 35258 := join (a:=128) (n:=64) (m:=84) (z:=18377) (w:=16881) p7243x4_6 p7243x6_9
private theorem p7243x0_9 : Sum (page 7243) 0 276 21870 := join (a:=0) (n:=128) (m:=148) (z:=(-13388)) (w:=35258) p7243x0_4 p7243x4_9
private theorem r7243 : Mixed 7243 7244 := rect_one (certify (K:=488) (blocks:=276) (s:=1555) (t:=21870) (by decide +kernel) s7243x0_3 p7243x0_9 (by decide +kernel))
private theorem g7243 : Mixed 7244 7247 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s7247x0_1 : Sum (candidate 7247) 1 192 (-1132) := checked (by decide +kernel)
private theorem s7247x1_2 : Sum (candidate 7247) 193 192 1780 := checked (by decide +kernel)
private theorem s7247x2_3 : Sum (candidate 7247) 385 104 1063 := checked (by decide +kernel)
private theorem s7247x1_3 : Sum (candidate 7247) 193 296 2843 := join (a:=193) (n:=192) (m:=104) (z:=1780) (w:=1063) s7247x1_2 s7247x2_3
private theorem s7247x0_3 : Sum (candidate 7247) 1 488 1711 := join (a:=1) (n:=192) (m:=296) (z:=(-1132)) (w:=2843) s7247x0_1 s7247x1_3
private theorem p7247x0_1 : Sum (page 7247) 0 32 127164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7247x1_2 : Sum (page 7247) 32 32 (-102491) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7247x0_2 : Sum (page 7247) 0 64 24673 := join (a:=0) (n:=32) (m:=32) (z:=127164) (w:=(-102491)) p7247x0_1 p7247x1_2
private theorem p7247x2_3 : Sum (page 7247) 64 32 (-130878) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7247x3_4 : Sum (page 7247) 96 32 92813 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7247x2_4 : Sum (page 7247) 64 64 (-38065) := join (a:=64) (n:=32) (m:=32) (z:=(-130878)) (w:=92813) p7247x2_3 p7247x3_4
private theorem p7247x0_4 : Sum (page 7247) 0 128 (-13392) := join (a:=0) (n:=64) (m:=64) (z:=24673) (w:=(-38065)) p7247x0_2 p7247x2_4
private theorem p7247x4_5 : Sum (page 7247) 128 32 13696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7247x5_6 : Sum (page 7247) 160 32 4492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7247x4_6 : Sum (page 7247) 128 64 18188 := join (a:=128) (n:=32) (m:=32) (z:=13696) (w:=4492) p7247x4_5 p7247x5_6
private theorem p7247x6_7 : Sum (page 7247) 192 32 (-60387) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7247x7_8 : Sum (page 7247) 224 32 66684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7247x8_9 : Sum (page 7247) 256 20 10621 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7247x7_9 : Sum (page 7247) 224 52 77305 := join (a:=224) (n:=32) (m:=20) (z:=66684) (w:=10621) p7247x7_8 p7247x8_9
private theorem p7247x6_9 : Sum (page 7247) 192 84 16918 := join (a:=192) (n:=32) (m:=52) (z:=(-60387)) (w:=77305) p7247x6_7 p7247x7_9
private theorem p7247x4_9 : Sum (page 7247) 128 148 35106 := join (a:=128) (n:=64) (m:=84) (z:=18188) (w:=16918) p7247x4_6 p7247x6_9
private theorem p7247x0_9 : Sum (page 7247) 0 276 21714 := join (a:=0) (n:=128) (m:=148) (z:=(-13392)) (w:=35106) p7247x0_4 p7247x4_9
private theorem r7247 : Mixed 7247 7248 := rect_one (certify (K:=488) (blocks:=276) (s:=1711) (t:=21714) (by decide +kernel) s7247x0_3 p7247x0_9 (by decide +kernel))
private theorem g7247 : Mixed 7248 7253 := from_sparse (skip_interval (n:=5) (w:=0x4018081610) (by decide +kernel))
private theorem s7253x0_1 : Sum (candidate 7253) 1 192 (-1014) := checked (by decide +kernel)
private theorem s7253x1_2 : Sum (candidate 7253) 193 192 1818 := checked (by decide +kernel)
private theorem s7253x2_3 : Sum (candidate 7253) 385 103 885 := checked (by decide +kernel)
private theorem s7253x1_3 : Sum (candidate 7253) 193 295 2703 := join (a:=193) (n:=192) (m:=103) (z:=1818) (w:=885) s7253x1_2 s7253x2_3
private theorem s7253x0_3 : Sum (candidate 7253) 1 487 1689 := join (a:=1) (n:=192) (m:=295) (z:=(-1014)) (w:=2703) s7253x0_1 s7253x1_3
private theorem p7253x0_1 : Sum (page 7253) 0 32 127000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7253x1_2 : Sum (page 7253) 32 32 (-102339) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7253x0_2 : Sum (page 7253) 0 64 24661 := join (a:=0) (n:=32) (m:=32) (z:=127000) (w:=(-102339)) p7253x0_1 p7253x1_2
private theorem p7253x2_3 : Sum (page 7253) 64 32 (-130754) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7253x3_4 : Sum (page 7253) 96 32 92702 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7253x2_4 : Sum (page 7253) 64 64 (-38052) := join (a:=64) (n:=32) (m:=32) (z:=(-130754)) (w:=92702) p7253x2_3 p7253x3_4
private theorem p7253x0_4 : Sum (page 7253) 0 128 (-13391) := join (a:=0) (n:=64) (m:=64) (z:=24661) (w:=(-38052)) p7253x0_2 p7253x2_4
private theorem p7253x4_5 : Sum (page 7253) 128 32 13781 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7253x5_6 : Sum (page 7253) 160 32 4450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7253x4_6 : Sum (page 7253) 128 64 18231 := join (a:=128) (n:=32) (m:=32) (z:=13781) (w:=4450) p7253x4_5 p7253x5_6
private theorem p7253x6_7 : Sum (page 7253) 192 32 (-60431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7253x7_8 : Sum (page 7253) 224 32 66661 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7253x8_9 : Sum (page 7253) 256 20 10618 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7253x7_9 : Sum (page 7253) 224 52 77279 := join (a:=224) (n:=32) (m:=20) (z:=66661) (w:=10618) p7253x7_8 p7253x8_9
private theorem p7253x6_9 : Sum (page 7253) 192 84 16848 := join (a:=192) (n:=32) (m:=52) (z:=(-60431)) (w:=77279) p7253x6_7 p7253x7_9
private theorem p7253x4_9 : Sum (page 7253) 128 148 35079 := join (a:=128) (n:=64) (m:=84) (z:=18231) (w:=16848) p7253x4_6 p7253x6_9
private theorem p7253x0_9 : Sum (page 7253) 0 276 21688 := join (a:=0) (n:=128) (m:=148) (z:=(-13391)) (w:=35079) p7253x0_4 p7253x4_9
private theorem r7253 : Mixed 7253 7254 := rect_one (certify (K:=487) (blocks:=276) (s:=1689) (t:=21688) (by decide +kernel) s7253x0_3 p7253x0_9 (by decide +kernel))
private theorem g7253 : Mixed 7254 7283 := from_sparse (skip_interval (n:=29) (w:=0x2048403a020981006020382016020181056020288036021a8100e02018200a02) (by decide +kernel))
private theorem s7283x0_1 : Sum (candidate 7283) 1 192 (-1138) := checked (by decide +kernel)
private theorem s7283x1_2 : Sum (candidate 7283) 193 192 1391 := checked (by decide +kernel)
private theorem s7283x2_3 : Sum (candidate 7283) 385 103 1402 := checked (by decide +kernel)
private theorem s7283x1_3 : Sum (candidate 7283) 193 295 2793 := join (a:=193) (n:=192) (m:=103) (z:=1391) (w:=1402) s7283x1_2 s7283x2_3
private theorem s7283x0_3 : Sum (candidate 7283) 1 487 1655 := join (a:=1) (n:=192) (m:=295) (z:=(-1138)) (w:=2793) s7283x0_1 s7283x1_3
private theorem p7283x0_1 : Sum (page 7283) 0 32 126542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7283x1_2 : Sum (page 7283) 32 32 (-101991) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7283x0_2 : Sum (page 7283) 0 64 24551 := join (a:=0) (n:=32) (m:=32) (z:=126542) (w:=(-101991)) p7283x0_1 p7283x1_2
private theorem p7283x2_3 : Sum (page 7283) 64 32 (-130286) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7283x3_4 : Sum (page 7283) 96 32 92412 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7283x2_4 : Sum (page 7283) 64 64 (-37874) := join (a:=64) (n:=32) (m:=32) (z:=(-130286)) (w:=92412) p7283x2_3 p7283x3_4
private theorem p7283x0_4 : Sum (page 7283) 0 128 (-13323) := join (a:=0) (n:=64) (m:=64) (z:=24551) (w:=(-37874)) p7283x0_2 p7283x2_4
private theorem p7283x4_5 : Sum (page 7283) 128 32 13694 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7283x5_6 : Sum (page 7283) 160 32 4603 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7283x4_6 : Sum (page 7283) 128 64 18297 := join (a:=128) (n:=32) (m:=32) (z:=13694) (w:=4603) p7283x4_5 p7283x5_6
private theorem p7283x6_7 : Sum (page 7283) 192 32 (-60202) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7283x7_8 : Sum (page 7283) 224 32 66349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7283x8_9 : Sum (page 7283) 256 19 11575 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7283x7_9 : Sum (page 7283) 224 51 77924 := join (a:=224) (n:=32) (m:=19) (z:=66349) (w:=11575) p7283x7_8 p7283x8_9
private theorem p7283x6_9 : Sum (page 7283) 192 83 17722 := join (a:=192) (n:=32) (m:=51) (z:=(-60202)) (w:=77924) p7283x6_7 p7283x7_9
private theorem p7283x4_9 : Sum (page 7283) 128 147 36019 := join (a:=128) (n:=64) (m:=83) (z:=18297) (w:=17722) p7283x4_6 p7283x6_9
private theorem p7283x0_9 : Sum (page 7283) 0 275 22696 := join (a:=0) (n:=128) (m:=147) (z:=(-13323)) (w:=36019) p7283x0_4 p7283x4_9
private theorem r7283 : Mixed 7283 7284 := rect_one (certify (K:=487) (blocks:=275) (s:=1655) (t:=22696) (by decide +kernel) s7283x0_3 p7283x0_9 (by decide +kernel))
private theorem g7283 : Mixed 7284 7297 := from_sparse (skip_interval (n:=13) (w:=0x390280806040b8084a08018080a04) (by decide +kernel))
private theorem s7297x0_1 : Sum (candidate 7297) 1 192 (-1357) := checked (by decide +kernel)
private theorem s7297x1_2 : Sum (candidate 7297) 193 192 1604 := checked (by decide +kernel)
private theorem s7297x2_3 : Sum (candidate 7297) 385 102 1623 := checked (by decide +kernel)
private theorem s7297x1_3 : Sum (candidate 7297) 193 294 3227 := join (a:=193) (n:=192) (m:=102) (z:=1604) (w:=1623) s7297x1_2 s7297x2_3
private theorem s7297x0_3 : Sum (candidate 7297) 1 486 1870 := join (a:=1) (n:=192) (m:=294) (z:=(-1357)) (w:=3227) s7297x0_1 s7297x1_3
private theorem p7297x0_1 : Sum (page 7297) 0 32 126256 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7297x1_2 : Sum (page 7297) 32 32 (-101793) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7297x0_2 : Sum (page 7297) 0 64 24463 := join (a:=0) (n:=32) (m:=32) (z:=126256) (w:=(-101793)) p7297x0_1 p7297x1_2
private theorem p7297x2_3 : Sum (page 7297) 64 32 (-129979) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7297x3_4 : Sum (page 7297) 96 32 92207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7297x2_4 : Sum (page 7297) 64 64 (-37772) := join (a:=64) (n:=32) (m:=32) (z:=(-129979)) (w:=92207) p7297x2_3 p7297x3_4
private theorem p7297x0_4 : Sum (page 7297) 0 128 (-13309) := join (a:=0) (n:=64) (m:=64) (z:=24463) (w:=(-37772)) p7297x0_2 p7297x2_4
private theorem p7297x4_5 : Sum (page 7297) 128 32 13599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7297x5_6 : Sum (page 7297) 160 32 4358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7297x4_6 : Sum (page 7297) 128 64 17957 := join (a:=128) (n:=32) (m:=32) (z:=13599) (w:=4358) p7297x4_5 p7297x5_6
private theorem p7297x6_7 : Sum (page 7297) 192 32 (-60041) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7297x7_8 : Sum (page 7297) 224 32 66286 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7297x8_9 : Sum (page 7297) 256 19 11538 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7297x7_9 : Sum (page 7297) 224 51 77824 := join (a:=224) (n:=32) (m:=19) (z:=66286) (w:=11538) p7297x7_8 p7297x8_9
private theorem p7297x6_9 : Sum (page 7297) 192 83 17783 := join (a:=192) (n:=32) (m:=51) (z:=(-60041)) (w:=77824) p7297x6_7 p7297x7_9
private theorem p7297x4_9 : Sum (page 7297) 128 147 35740 := join (a:=128) (n:=64) (m:=83) (z:=17957) (w:=17783) p7297x4_6 p7297x6_9
private theorem p7297x0_9 : Sum (page 7297) 0 275 22431 := join (a:=0) (n:=128) (m:=147) (z:=(-13309)) (w:=35740) p7297x0_4 p7297x4_9
private theorem r7297 : Mixed 7297 7298 := rect_one (certify (K:=486) (blocks:=275) (s:=1870) (t:=22431) (by decide +kernel) s7297x0_3 p7297x0_9 (by decide +kernel))
private theorem g7297 : Mixed 7298 7307 := from_sparse (skip_interval (n:=9) (w:=0x2018208602188101202) (by decide +kernel))
private theorem s7307x0_1 : Sum (candidate 7307) 1 192 (-1036) := checked (by decide +kernel)
private theorem s7307x1_2 : Sum (candidate 7307) 193 192 1077 := checked (by decide +kernel)
private theorem s7307x2_3 : Sum (candidate 7307) 385 101 1725 := checked (by decide +kernel)
private theorem s7307x1_3 : Sum (candidate 7307) 193 293 2802 := join (a:=193) (n:=192) (m:=101) (z:=1077) (w:=1725) s7307x1_2 s7307x2_3
private theorem s7307x0_3 : Sum (candidate 7307) 1 485 1766 := join (a:=1) (n:=192) (m:=293) (z:=(-1036)) (w:=2802) s7307x0_1 s7307x1_3
private theorem p7307x0_1 : Sum (page 7307) 0 32 126044 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7307x1_2 : Sum (page 7307) 32 32 (-101580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7307x0_2 : Sum (page 7307) 0 64 24464 := join (a:=0) (n:=32) (m:=32) (z:=126044) (w:=(-101580)) p7307x0_1 p7307x1_2
private theorem p7307x2_3 : Sum (page 7307) 64 32 (-129773) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7307x3_4 : Sum (page 7307) 96 32 92059 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7307x2_4 : Sum (page 7307) 64 64 (-37714) := join (a:=64) (n:=32) (m:=32) (z:=(-129773)) (w:=92059) p7307x2_3 p7307x3_4
private theorem p7307x0_4 : Sum (page 7307) 0 128 (-13250) := join (a:=0) (n:=64) (m:=64) (z:=24464) (w:=(-37714)) p7307x0_2 p7307x2_4
private theorem p7307x4_5 : Sum (page 7307) 128 32 13695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7307x5_6 : Sum (page 7307) 160 32 4352 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7307x4_6 : Sum (page 7307) 128 64 18047 := join (a:=128) (n:=32) (m:=32) (z:=13695) (w:=4352) p7307x4_5 p7307x5_6
private theorem p7307x6_7 : Sum (page 7307) 192 32 (-59963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7307x7_8 : Sum (page 7307) 224 32 66169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7307x8_9 : Sum (page 7307) 256 19 11482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7307x7_9 : Sum (page 7307) 224 51 77651 := join (a:=224) (n:=32) (m:=19) (z:=66169) (w:=11482) p7307x7_8 p7307x8_9
private theorem p7307x6_9 : Sum (page 7307) 192 83 17688 := join (a:=192) (n:=32) (m:=51) (z:=(-59963)) (w:=77651) p7307x6_7 p7307x7_9
private theorem p7307x4_9 : Sum (page 7307) 128 147 35735 := join (a:=128) (n:=64) (m:=83) (z:=18047) (w:=17688) p7307x4_6 p7307x6_9
private theorem p7307x0_9 : Sum (page 7307) 0 275 22485 := join (a:=0) (n:=128) (m:=147) (z:=(-13250)) (w:=35735) p7307x0_4 p7307x4_9
private theorem r7307 : Mixed 7307 7308 := rect_one (certify (K:=485) (blocks:=275) (s:=1766) (t:=22485) (by decide +kernel) s7307x0_3 p7307x0_9 (by decide +kernel))
private theorem g7307 : Mixed 7308 7309 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s7309x0_1 : Sum (candidate 7309) 1 192 (-1033) := checked (by decide +kernel)
private theorem s7309x1_2 : Sum (candidate 7309) 193 192 983 := checked (by decide +kernel)
private theorem s7309x2_3 : Sum (candidate 7309) 385 101 1725 := checked (by decide +kernel)
private theorem s7309x1_3 : Sum (candidate 7309) 193 293 2708 := join (a:=193) (n:=192) (m:=101) (z:=983) (w:=1725) s7309x1_2 s7309x2_3
private theorem s7309x0_3 : Sum (candidate 7309) 1 485 1675 := join (a:=1) (n:=192) (m:=293) (z:=(-1033)) (w:=2708) s7309x0_1 s7309x1_3
private theorem p7309x0_1 : Sum (page 7309) 0 32 126014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7309x1_2 : Sum (page 7309) 32 32 (-101509) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7309x0_2 : Sum (page 7309) 0 64 24505 := join (a:=0) (n:=32) (m:=32) (z:=126014) (w:=(-101509)) p7309x0_1 p7309x1_2
private theorem p7309x2_3 : Sum (page 7309) 64 32 (-129741) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7309x3_4 : Sum (page 7309) 96 32 92042 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7309x2_4 : Sum (page 7309) 64 64 (-37699) := join (a:=64) (n:=32) (m:=32) (z:=(-129741)) (w:=92042) p7309x2_3 p7309x3_4
private theorem p7309x0_4 : Sum (page 7309) 0 128 (-13194) := join (a:=0) (n:=64) (m:=64) (z:=24505) (w:=(-37699)) p7309x0_2 p7309x2_4
private theorem p7309x4_5 : Sum (page 7309) 128 32 13666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7309x5_6 : Sum (page 7309) 160 32 4416 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7309x4_6 : Sum (page 7309) 128 64 18082 := join (a:=128) (n:=32) (m:=32) (z:=13666) (w:=4416) p7309x4_5 p7309x5_6
private theorem p7309x6_7 : Sum (page 7309) 192 32 (-59922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7309x7_8 : Sum (page 7309) 224 32 66101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7309x8_9 : Sum (page 7309) 256 19 11509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7309x7_9 : Sum (page 7309) 224 51 77610 := join (a:=224) (n:=32) (m:=19) (z:=66101) (w:=11509) p7309x7_8 p7309x8_9
private theorem p7309x6_9 : Sum (page 7309) 192 83 17688 := join (a:=192) (n:=32) (m:=51) (z:=(-59922)) (w:=77610) p7309x6_7 p7309x7_9
private theorem p7309x4_9 : Sum (page 7309) 128 147 35770 := join (a:=128) (n:=64) (m:=83) (z:=18082) (w:=17688) p7309x4_6 p7309x6_9
private theorem p7309x0_9 : Sum (page 7309) 0 275 22576 := join (a:=0) (n:=128) (m:=147) (z:=(-13194)) (w:=35770) p7309x0_4 p7309x4_9
private theorem r7309 : Mixed 7309 7310 := rect_one (certify (K:=485) (blocks:=275) (s:=1675) (t:=22576) (by decide +kernel) s7309x0_3 p7309x0_9 (by decide +kernel))
private theorem g7309 : Mixed 7310 7321 := from_sparse (skip_interval (n:=11) (w:=0x201a020d8100a02238400602) (by decide +kernel))
private theorem s7321x0_1 : Sum (candidate 7321) 1 192 (-1033) := checked (by decide +kernel)
private theorem s7321x1_2 : Sum (candidate 7321) 193 192 708 := checked (by decide +kernel)
private theorem s7321x2_3 : Sum (candidate 7321) 385 102 2066 := checked (by decide +kernel)
private theorem s7321x1_3 : Sum (candidate 7321) 193 294 2774 := join (a:=193) (n:=192) (m:=102) (z:=708) (w:=2066) s7321x1_2 s7321x2_3
private theorem s7321x0_3 : Sum (candidate 7321) 1 486 1741 := join (a:=1) (n:=192) (m:=294) (z:=(-1033)) (w:=2774) s7321x0_1 s7321x1_3
private theorem p7321x0_1 : Sum (page 7321) 0 32 125814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7321x1_2 : Sum (page 7321) 32 32 (-101327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7321x0_2 : Sum (page 7321) 0 64 24487 := join (a:=0) (n:=32) (m:=32) (z:=125814) (w:=(-101327)) p7321x0_1 p7321x1_2
private theorem p7321x2_3 : Sum (page 7321) 64 32 (-129461) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7321x3_4 : Sum (page 7321) 96 32 91845 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7321x2_4 : Sum (page 7321) 64 64 (-37616) := join (a:=64) (n:=32) (m:=32) (z:=(-129461)) (w:=91845) p7321x2_3 p7321x3_4
private theorem p7321x0_4 : Sum (page 7321) 0 128 (-13129) := join (a:=0) (n:=64) (m:=64) (z:=24487) (w:=(-37616)) p7321x0_2 p7321x2_4
private theorem p7321x4_5 : Sum (page 7321) 128 32 13574 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7321x5_6 : Sum (page 7321) 160 32 4411 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7321x4_6 : Sum (page 7321) 128 64 17985 := join (a:=128) (n:=32) (m:=32) (z:=13574) (w:=4411) p7321x4_5 p7321x5_6
private theorem p7321x6_7 : Sum (page 7321) 192 32 (-59796) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7321x7_8 : Sum (page 7321) 224 32 66014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7321x8_9 : Sum (page 7321) 256 18 6140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7321x7_9 : Sum (page 7321) 224 50 72154 := join (a:=224) (n:=32) (m:=18) (z:=66014) (w:=6140) p7321x7_8 p7321x8_9
private theorem p7321x6_9 : Sum (page 7321) 192 82 12358 := join (a:=192) (n:=32) (m:=50) (z:=(-59796)) (w:=72154) p7321x6_7 p7321x7_9
private theorem p7321x4_9 : Sum (page 7321) 128 146 30343 := join (a:=128) (n:=64) (m:=82) (z:=17985) (w:=12358) p7321x4_6 p7321x6_9
private theorem p7321x0_9 : Sum (page 7321) 0 274 17214 := join (a:=0) (n:=128) (m:=146) (z:=(-13129)) (w:=30343) p7321x0_4 p7321x4_9
private theorem r7321 : Mixed 7321 7322 := rect_one (certify (K:=486) (blocks:=274) (s:=1741) (t:=17214) (by decide +kernel) s7321x0_3 p7321x0_9 (by decide +kernel))
private theorem g7321 : Mixed 7322 7331 := from_sparse (skip_interval (n:=9) (w:=0x20188022020c8100602) (by decide +kernel))
private theorem s7331x0_1 : Sum (candidate 7331) 1 192 (-919) := checked (by decide +kernel)
private theorem s7331x1_2 : Sum (candidate 7331) 193 192 660 := checked (by decide +kernel)
private theorem s7331x2_3 : Sum (candidate 7331) 385 102 2024 := checked (by decide +kernel)
private theorem s7331x1_3 : Sum (candidate 7331) 193 294 2684 := join (a:=193) (n:=192) (m:=102) (z:=660) (w:=2024) s7331x1_2 s7331x2_3
private theorem s7331x0_3 : Sum (candidate 7331) 1 486 1765 := join (a:=1) (n:=192) (m:=294) (z:=(-919)) (w:=2684) s7331x0_1 s7331x1_3
private theorem p7331x0_1 : Sum (page 7331) 0 32 125635 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7331x1_2 : Sum (page 7331) 32 32 (-101222) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7331x0_2 : Sum (page 7331) 0 64 24413 := join (a:=0) (n:=32) (m:=32) (z:=125635) (w:=(-101222)) p7331x0_1 p7331x1_2
private theorem p7331x2_3 : Sum (page 7331) 64 32 (-129355) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7331x3_4 : Sum (page 7331) 96 32 91840 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7331x2_4 : Sum (page 7331) 64 64 (-37515) := join (a:=64) (n:=32) (m:=32) (z:=(-129355)) (w:=91840) p7331x2_3 p7331x3_4
private theorem p7331x0_4 : Sum (page 7331) 0 128 (-13102) := join (a:=0) (n:=64) (m:=64) (z:=24413) (w:=(-37515)) p7331x0_2 p7331x2_4
private theorem p7331x4_5 : Sum (page 7331) 128 32 13598 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7331x5_6 : Sum (page 7331) 160 32 4410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7331x4_6 : Sum (page 7331) 128 64 18008 := join (a:=128) (n:=32) (m:=32) (z:=13598) (w:=4410) p7331x4_5 p7331x5_6
private theorem p7331x6_7 : Sum (page 7331) 192 32 (-59756) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7331x7_8 : Sum (page 7331) 224 32 65859 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7331x8_9 : Sum (page 7331) 256 18 6181 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7331x7_9 : Sum (page 7331) 224 50 72040 := join (a:=224) (n:=32) (m:=18) (z:=65859) (w:=6181) p7331x7_8 p7331x8_9
private theorem p7331x6_9 : Sum (page 7331) 192 82 12284 := join (a:=192) (n:=32) (m:=50) (z:=(-59756)) (w:=72040) p7331x6_7 p7331x7_9
private theorem p7331x4_9 : Sum (page 7331) 128 146 30292 := join (a:=128) (n:=64) (m:=82) (z:=18008) (w:=12284) p7331x4_6 p7331x6_9
private theorem p7331x0_9 : Sum (page 7331) 0 274 17190 := join (a:=0) (n:=128) (m:=146) (z:=(-13102)) (w:=30292) p7331x0_4 p7331x4_9
private theorem r7331 : Mixed 7331 7332 := rect_one (certify (K:=486) (blocks:=274) (s:=1765) (t:=17190) (by decide +kernel) s7331x0_3 p7331x0_9 (by decide +kernel))
private theorem g7331 : Mixed 7332 7333 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s7333x0_1 : Sum (candidate 7333) 1 192 (-988) := checked (by decide +kernel)
private theorem s7333x1_2 : Sum (candidate 7333) 193 192 634 := checked (by decide +kernel)
private theorem s7333x2_3 : Sum (candidate 7333) 385 102 2141 := checked (by decide +kernel)
private theorem s7333x1_3 : Sum (candidate 7333) 193 294 2775 := join (a:=193) (n:=192) (m:=102) (z:=634) (w:=2141) s7333x1_2 s7333x2_3
private theorem s7333x0_3 : Sum (candidate 7333) 1 486 1787 := join (a:=1) (n:=192) (m:=294) (z:=(-988)) (w:=2775) s7333x0_1 s7333x1_3
private theorem p7333x0_1 : Sum (page 7333) 0 32 125585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7333x1_2 : Sum (page 7333) 32 32 (-101226) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7333x0_2 : Sum (page 7333) 0 64 24359 := join (a:=0) (n:=32) (m:=32) (z:=125585) (w:=(-101226)) p7333x0_1 p7333x1_2
private theorem p7333x2_3 : Sum (page 7333) 64 32 (-129293) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7333x3_4 : Sum (page 7333) 96 32 91732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7333x2_4 : Sum (page 7333) 64 64 (-37561) := join (a:=64) (n:=32) (m:=32) (z:=(-129293)) (w:=91732) p7333x2_3 p7333x3_4
private theorem p7333x0_4 : Sum (page 7333) 0 128 (-13202) := join (a:=0) (n:=64) (m:=64) (z:=24359) (w:=(-37561)) p7333x0_2 p7333x2_4
private theorem p7333x4_5 : Sum (page 7333) 128 32 13644 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7333x5_6 : Sum (page 7333) 160 32 4406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7333x4_6 : Sum (page 7333) 128 64 18050 := join (a:=128) (n:=32) (m:=32) (z:=13644) (w:=4406) p7333x4_5 p7333x5_6
private theorem p7333x6_7 : Sum (page 7333) 192 32 (-59718) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7333x7_8 : Sum (page 7333) 224 32 65906 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7333x8_9 : Sum (page 7333) 256 18 6132 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7333x7_9 : Sum (page 7333) 224 50 72038 := join (a:=224) (n:=32) (m:=18) (z:=65906) (w:=6132) p7333x7_8 p7333x8_9
private theorem p7333x6_9 : Sum (page 7333) 192 82 12320 := join (a:=192) (n:=32) (m:=50) (z:=(-59718)) (w:=72038) p7333x6_7 p7333x7_9
private theorem p7333x4_9 : Sum (page 7333) 128 146 30370 := join (a:=128) (n:=64) (m:=82) (z:=18050) (w:=12320) p7333x4_6 p7333x6_9
private theorem p7333x0_9 : Sum (page 7333) 0 274 17168 := join (a:=0) (n:=128) (m:=146) (z:=(-13202)) (w:=30370) p7333x0_4 p7333x4_9
private theorem r7333 : Mixed 7333 7334 := rect_one (certify (K:=486) (blocks:=274) (s:=1787) (t:=17168) (by decide +kernel) s7333x0_3 p7333x0_9 (by decide +kernel))
private theorem g7333 : Mixed 7334 7349 := from_sparse (skip_interval (n:=15) (w:=0x100602028400e02018105202058201202) (by decide +kernel))
private theorem s7349x0_1 : Sum (candidate 7349) 1 192 (-1083) := checked (by decide +kernel)
private theorem s7349x1_2 : Sum (candidate 7349) 193 192 533 := checked (by decide +kernel)
private theorem s7349x2_3 : Sum (candidate 7349) 385 100 2224 := checked (by decide +kernel)
private theorem s7349x1_3 : Sum (candidate 7349) 193 292 2757 := join (a:=193) (n:=192) (m:=100) (z:=533) (w:=2224) s7349x1_2 s7349x2_3
private theorem s7349x0_3 : Sum (candidate 7349) 1 484 1674 := join (a:=1) (n:=192) (m:=292) (z:=(-1083)) (w:=2757) s7349x0_1 s7349x1_3
private theorem p7349x0_1 : Sum (page 7349) 0 32 125383 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7349x1_2 : Sum (page 7349) 32 32 (-101101) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7349x0_2 : Sum (page 7349) 0 64 24282 := join (a:=0) (n:=32) (m:=32) (z:=125383) (w:=(-101101)) p7349x0_1 p7349x1_2
private theorem p7349x2_3 : Sum (page 7349) 64 32 (-129032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7349x3_4 : Sum (page 7349) 96 32 91627 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7349x2_4 : Sum (page 7349) 64 64 (-37405) := join (a:=64) (n:=32) (m:=32) (z:=(-129032)) (w:=91627) p7349x2_3 p7349x3_4
private theorem p7349x0_4 : Sum (page 7349) 0 128 (-13123) := join (a:=0) (n:=64) (m:=64) (z:=24282) (w:=(-37405)) p7349x0_2 p7349x2_4
private theorem p7349x4_5 : Sum (page 7349) 128 32 13617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7349x5_6 : Sum (page 7349) 160 32 4449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7349x4_6 : Sum (page 7349) 128 64 18066 := join (a:=128) (n:=32) (m:=32) (z:=13617) (w:=4449) p7349x4_5 p7349x5_6
private theorem p7349x6_7 : Sum (page 7349) 192 32 (-59666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7349x7_8 : Sum (page 7349) 224 32 65776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7349x8_9 : Sum (page 7349) 256 18 6150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7349x7_9 : Sum (page 7349) 224 50 71926 := join (a:=224) (n:=32) (m:=18) (z:=65776) (w:=6150) p7349x7_8 p7349x8_9
private theorem p7349x6_9 : Sum (page 7349) 192 82 12260 := join (a:=192) (n:=32) (m:=50) (z:=(-59666)) (w:=71926) p7349x6_7 p7349x7_9
private theorem p7349x4_9 : Sum (page 7349) 128 146 30326 := join (a:=128) (n:=64) (m:=82) (z:=18066) (w:=12260) p7349x4_6 p7349x6_9
private theorem p7349x0_9 : Sum (page 7349) 0 274 17203 := join (a:=0) (n:=128) (m:=146) (z:=(-13123)) (w:=30326) p7349x0_4 p7349x4_9
private theorem r7349 : Mixed 7349 7350 := rect_one (certify (K:=484) (blocks:=274) (s:=1674) (t:=17203) (by decide +kernel) s7349x0_3 p7349x0_9 (by decide +kernel))
private theorem g7349 : Mixed 7350 7351 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s7351x0_1 : Sum (candidate 7351) 1 192 (-832) := checked (by decide +kernel)
private theorem s7351x1_2 : Sum (candidate 7351) 193 192 331 := checked (by decide +kernel)
private theorem s7351x2_3 : Sum (candidate 7351) 385 100 2233 := checked (by decide +kernel)
private theorem s7351x1_3 : Sum (candidate 7351) 193 292 2564 := join (a:=193) (n:=192) (m:=100) (z:=331) (w:=2233) s7351x1_2 s7351x2_3
private theorem s7351x0_3 : Sum (candidate 7351) 1 484 1732 := join (a:=1) (n:=192) (m:=292) (z:=(-832)) (w:=2564) s7351x0_1 s7351x1_3
private theorem p7351x0_1 : Sum (page 7351) 0 32 125296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7351x1_2 : Sum (page 7351) 32 32 (-100949) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7351x0_2 : Sum (page 7351) 0 64 24347 := join (a:=0) (n:=32) (m:=32) (z:=125296) (w:=(-100949)) p7351x0_1 p7351x1_2
private theorem p7351x2_3 : Sum (page 7351) 64 32 (-129016) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7351x3_4 : Sum (page 7351) 96 32 91429 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7351x2_4 : Sum (page 7351) 64 64 (-37587) := join (a:=64) (n:=32) (m:=32) (z:=(-129016)) (w:=91429) p7351x2_3 p7351x3_4
private theorem p7351x0_4 : Sum (page 7351) 0 128 (-13240) := join (a:=0) (n:=64) (m:=64) (z:=24347) (w:=(-37587)) p7351x0_2 p7351x2_4
private theorem p7351x4_5 : Sum (page 7351) 128 32 13642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7351x5_6 : Sum (page 7351) 160 32 4376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7351x4_6 : Sum (page 7351) 128 64 18018 := join (a:=128) (n:=32) (m:=32) (z:=13642) (w:=4376) p7351x4_5 p7351x5_6
private theorem p7351x6_7 : Sum (page 7351) 192 32 (-59518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7351x7_8 : Sum (page 7351) 224 32 65772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7351x8_9 : Sum (page 7351) 256 18 6113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7351x7_9 : Sum (page 7351) 224 50 71885 := join (a:=224) (n:=32) (m:=18) (z:=65772) (w:=6113) p7351x7_8 p7351x8_9
private theorem p7351x6_9 : Sum (page 7351) 192 82 12367 := join (a:=192) (n:=32) (m:=50) (z:=(-59518)) (w:=71885) p7351x6_7 p7351x7_9
private theorem p7351x4_9 : Sum (page 7351) 128 146 30385 := join (a:=128) (n:=64) (m:=82) (z:=18018) (w:=12367) p7351x4_6 p7351x6_9
private theorem p7351x0_9 : Sum (page 7351) 0 274 17145 := join (a:=0) (n:=128) (m:=146) (z:=(-13240)) (w:=30385) p7351x0_4 p7351x4_9
private theorem r7351 : Mixed 7351 7352 := rect_one (certify (K:=484) (blocks:=274) (s:=1732) (t:=17145) (by decide +kernel) s7351x0_3 p7351x0_9 (by decide +kernel))
private theorem g7351 : Mixed 7352 7369 := from_sparse (skip_interval (n:=17) (w:=0x81a8080604128082240018080e04028081208) (by decide +kernel))
private theorem s7369x0_1 : Sum (candidate 7369) 1 192 (-1055) := checked (by decide +kernel)
private theorem s7369x1_2 : Sum (candidate 7369) 193 192 528 := checked (by decide +kernel)
private theorem s7369x2_3 : Sum (candidate 7369) 385 99 2403 := checked (by decide +kernel)
private theorem s7369x1_3 : Sum (candidate 7369) 193 291 2931 := join (a:=193) (n:=192) (m:=99) (z:=528) (w:=2403) s7369x1_2 s7369x2_3
private theorem s7369x0_3 : Sum (candidate 7369) 1 483 1876 := join (a:=1) (n:=192) (m:=291) (z:=(-1055)) (w:=2931) s7369x0_1 s7369x1_3
private theorem p7369x0_1 : Sum (page 7369) 0 32 125028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7369x1_2 : Sum (page 7369) 32 32 (-100752) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7369x0_2 : Sum (page 7369) 0 64 24276 := join (a:=0) (n:=32) (m:=32) (z:=125028) (w:=(-100752)) p7369x0_1 p7369x1_2
private theorem p7369x2_3 : Sum (page 7369) 64 32 (-128622) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7369x3_4 : Sum (page 7369) 96 32 91258 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7369x2_4 : Sum (page 7369) 64 64 (-37364) := join (a:=64) (n:=32) (m:=32) (z:=(-128622)) (w:=91258) p7369x2_3 p7369x3_4
private theorem p7369x0_4 : Sum (page 7369) 0 128 (-13088) := join (a:=0) (n:=64) (m:=64) (z:=24276) (w:=(-37364)) p7369x0_2 p7369x2_4
private theorem p7369x4_5 : Sum (page 7369) 128 32 13505 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7369x5_6 : Sum (page 7369) 160 32 4332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7369x4_6 : Sum (page 7369) 128 64 17837 := join (a:=128) (n:=32) (m:=32) (z:=13505) (w:=4332) p7369x4_5 p7369x5_6
private theorem p7369x6_7 : Sum (page 7369) 192 32 (-59485) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7369x7_8 : Sum (page 7369) 224 32 65582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7369x8_9 : Sum (page 7369) 256 18 6116 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7369x7_9 : Sum (page 7369) 224 50 71698 := join (a:=224) (n:=32) (m:=18) (z:=65582) (w:=6116) p7369x7_8 p7369x8_9
private theorem p7369x6_9 : Sum (page 7369) 192 82 12213 := join (a:=192) (n:=32) (m:=50) (z:=(-59485)) (w:=71698) p7369x6_7 p7369x7_9
private theorem p7369x4_9 : Sum (page 7369) 128 146 30050 := join (a:=128) (n:=64) (m:=82) (z:=17837) (w:=12213) p7369x4_6 p7369x6_9
private theorem p7369x0_9 : Sum (page 7369) 0 274 16962 := join (a:=0) (n:=128) (m:=146) (z:=(-13088)) (w:=30050) p7369x0_4 p7369x4_9
private theorem r7369 : Mixed 7369 7370 := rect_one (certify (K:=483) (blocks:=274) (s:=1876) (t:=16962) (by decide +kernel) s7369x0_3 p7369x0_9 (by decide +kernel))
private theorem g7369 : Mixed 7370 7393 := from_sparse (skip_interval (n:=23) (w:=0x80260204810a6020282006021e8105e0201840760224810a202) (by decide +kernel))
private theorem s7393x0_1 : Sum (candidate 7393) 1 192 (-584) := checked (by decide +kernel)
private theorem s7393x1_2 : Sum (candidate 7393) 193 192 (-523) := checked (by decide +kernel)
private theorem s7393x2_3 : Sum (candidate 7393) 385 99 2879 := checked (by decide +kernel)
private theorem s7393x1_3 : Sum (candidate 7393) 193 291 2356 := join (a:=193) (n:=192) (m:=99) (z:=(-523)) (w:=2879) s7393x1_2 s7393x2_3
private theorem s7393x0_3 : Sum (candidate 7393) 1 483 1772 := join (a:=1) (n:=192) (m:=291) (z:=(-584)) (w:=2356) s7393x0_1 s7393x1_3
private theorem p7393x0_1 : Sum (page 7393) 0 32 124611 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7393x1_2 : Sum (page 7393) 32 32 (-100371) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7393x0_2 : Sum (page 7393) 0 64 24240 := join (a:=0) (n:=32) (m:=32) (z:=124611) (w:=(-100371)) p7393x0_1 p7393x1_2
private theorem p7393x2_3 : Sum (page 7393) 64 32 (-128287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7393x3_4 : Sum (page 7393) 96 32 90991 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7393x2_4 : Sum (page 7393) 64 64 (-37296) := join (a:=64) (n:=32) (m:=32) (z:=(-128287)) (w:=90991) p7393x2_3 p7393x3_4
private theorem p7393x0_4 : Sum (page 7393) 0 128 (-13056) := join (a:=0) (n:=64) (m:=64) (z:=24240) (w:=(-37296)) p7393x0_2 p7393x2_4
private theorem p7393x4_5 : Sum (page 7393) 128 32 13504 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7393x5_6 : Sum (page 7393) 160 32 4467 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7393x4_6 : Sum (page 7393) 128 64 17971 := join (a:=128) (n:=32) (m:=32) (z:=13504) (w:=4467) p7393x4_5 p7393x5_6
private theorem p7393x6_7 : Sum (page 7393) 192 32 (-59311) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7393x7_8 : Sum (page 7393) 224 32 65374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7393x8_9 : Sum (page 7393) 256 17 292 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7393x7_9 : Sum (page 7393) 224 49 65666 := join (a:=224) (n:=32) (m:=17) (z:=65374) (w:=292) p7393x7_8 p7393x8_9
private theorem p7393x6_9 : Sum (page 7393) 192 81 6355 := join (a:=192) (n:=32) (m:=49) (z:=(-59311)) (w:=65666) p7393x6_7 p7393x7_9
private theorem p7393x4_9 : Sum (page 7393) 128 145 24326 := join (a:=128) (n:=64) (m:=81) (z:=17971) (w:=6355) p7393x4_6 p7393x6_9
private theorem p7393x0_9 : Sum (page 7393) 0 273 11270 := join (a:=0) (n:=128) (m:=145) (z:=(-13056)) (w:=24326) p7393x0_4 p7393x4_9
private theorem r7393 : Mixed 7393 7394 := rect_one (certify (K:=483) (blocks:=273) (s:=1772) (t:=11270) (by decide +kernel) s7393x0_3 p7393x0_9 (by decide +kernel))
private theorem g7393 : Mixed 7394 7411 := from_sparse (skip_interval (n:=17) (w:=0x20f8401202028101602018206202068100602) (by decide +kernel))
private theorem s7411x0_1 : Sum (candidate 7411) 1 192 (-792) := checked (by decide +kernel)
private theorem s7411x1_2 : Sum (candidate 7411) 193 192 (-489) := checked (by decide +kernel)
private theorem s7411x2_3 : Sum (candidate 7411) 385 98 3098 := checked (by decide +kernel)
private theorem s7411x1_3 : Sum (candidate 7411) 193 290 2609 := join (a:=193) (n:=192) (m:=98) (z:=(-489)) (w:=3098) s7411x1_2 s7411x2_3
private theorem s7411x0_3 : Sum (candidate 7411) 1 482 1817 := join (a:=1) (n:=192) (m:=290) (z:=(-792)) (w:=2609) s7411x0_1 s7411x1_3
private theorem p7411x0_1 : Sum (page 7411) 0 32 124263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7411x1_2 : Sum (page 7411) 32 32 (-100187) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7411x0_2 : Sum (page 7411) 0 64 24076 := join (a:=0) (n:=32) (m:=32) (z:=124263) (w:=(-100187)) p7411x0_1 p7411x1_2
private theorem p7411x2_3 : Sum (page 7411) 64 32 (-127926) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7411x3_4 : Sum (page 7411) 96 32 90751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7411x2_4 : Sum (page 7411) 64 64 (-37175) := join (a:=64) (n:=32) (m:=32) (z:=(-127926)) (w:=90751) p7411x2_3 p7411x3_4
private theorem p7411x0_4 : Sum (page 7411) 0 128 (-13099) := join (a:=0) (n:=64) (m:=64) (z:=24076) (w:=(-37175)) p7411x0_2 p7411x2_4
private theorem p7411x4_5 : Sum (page 7411) 128 32 13509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7411x5_6 : Sum (page 7411) 160 32 4324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7411x4_6 : Sum (page 7411) 128 64 17833 := join (a:=128) (n:=32) (m:=32) (z:=13509) (w:=4324) p7411x4_5 p7411x5_6
private theorem p7411x6_7 : Sum (page 7411) 192 32 (-59010) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7411x7_8 : Sum (page 7411) 224 32 65154 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7411x8_9 : Sum (page 7411) 256 17 320 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7411x7_9 : Sum (page 7411) 224 49 65474 := join (a:=224) (n:=32) (m:=17) (z:=65154) (w:=320) p7411x7_8 p7411x8_9
private theorem p7411x6_9 : Sum (page 7411) 192 81 6464 := join (a:=192) (n:=32) (m:=49) (z:=(-59010)) (w:=65474) p7411x6_7 p7411x7_9
private theorem p7411x4_9 : Sum (page 7411) 128 145 24297 := join (a:=128) (n:=64) (m:=81) (z:=17833) (w:=6464) p7411x4_6 p7411x6_9
private theorem p7411x0_9 : Sum (page 7411) 0 273 11198 := join (a:=0) (n:=128) (m:=145) (z:=(-13099)) (w:=24297) p7411x0_4 p7411x4_9
private theorem r7411 : Mixed 7411 7412 := rect_one (certify (K:=482) (blocks:=273) (s:=1817) (t:=11198) (by decide +kernel) s7411x0_3 p7411x0_9 (by decide +kernel))
private theorem g7411 : Mixed 7412 7417 := from_sparse (skip_interval (n:=5) (w:=0x8028080604) (by decide +kernel))
private theorem s7417x0_1 : Sum (candidate 7417) 1 192 (-575) := checked (by decide +kernel)
private theorem s7417x1_2 : Sum (candidate 7417) 193 192 (-685) := checked (by decide +kernel)
private theorem s7417x2_3 : Sum (candidate 7417) 385 98 3204 := checked (by decide +kernel)
private theorem s7417x1_3 : Sum (candidate 7417) 193 290 2519 := join (a:=193) (n:=192) (m:=98) (z:=(-685)) (w:=3204) s7417x1_2 s7417x2_3
private theorem s7417x0_3 : Sum (candidate 7417) 1 482 1944 := join (a:=1) (n:=192) (m:=290) (z:=(-575)) (w:=2519) s7417x0_1 s7417x1_3
private theorem p7417x0_1 : Sum (page 7417) 0 32 124231 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7417x1_2 : Sum (page 7417) 32 32 (-100116) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7417x0_2 : Sum (page 7417) 0 64 24115 := join (a:=0) (n:=32) (m:=32) (z:=124231) (w:=(-100116)) p7417x0_1 p7417x1_2
private theorem p7417x2_3 : Sum (page 7417) 64 32 (-127884) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7417x3_4 : Sum (page 7417) 96 32 90698 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7417x2_4 : Sum (page 7417) 64 64 (-37186) := join (a:=64) (n:=32) (m:=32) (z:=(-127884)) (w:=90698) p7417x2_3 p7417x3_4
private theorem p7417x0_4 : Sum (page 7417) 0 128 (-13071) := join (a:=0) (n:=64) (m:=64) (z:=24115) (w:=(-37186)) p7417x0_2 p7417x2_4
private theorem p7417x4_5 : Sum (page 7417) 128 32 13454 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7417x5_6 : Sum (page 7417) 160 32 4350 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7417x4_6 : Sum (page 7417) 128 64 17804 := join (a:=128) (n:=32) (m:=32) (z:=13454) (w:=4350) p7417x4_5 p7417x5_6
private theorem p7417x6_7 : Sum (page 7417) 192 32 (-59097) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7417x7_8 : Sum (page 7417) 224 32 65165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7417x8_9 : Sum (page 7417) 256 17 270 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7417x7_9 : Sum (page 7417) 224 49 65435 := join (a:=224) (n:=32) (m:=17) (z:=65165) (w:=270) p7417x7_8 p7417x8_9
private theorem p7417x6_9 : Sum (page 7417) 192 81 6338 := join (a:=192) (n:=32) (m:=49) (z:=(-59097)) (w:=65435) p7417x6_7 p7417x7_9
private theorem p7417x4_9 : Sum (page 7417) 128 145 24142 := join (a:=128) (n:=64) (m:=81) (z:=17804) (w:=6338) p7417x4_6 p7417x6_9
private theorem p7417x0_9 : Sum (page 7417) 0 273 11071 := join (a:=0) (n:=128) (m:=145) (z:=(-13071)) (w:=24142) p7417x0_4 p7417x4_9
private theorem r7417 : Mixed 7417 7418 := rect_one (certify (K:=482) (blocks:=273) (s:=1944) (t:=11071) (by decide +kernel) s7417x0_3 p7417x0_9 (by decide +kernel))
private theorem g7417 : Mixed 7418 7433 := from_sparse (skip_interval (n:=15) (w:=0x200602088100e020d8741a02148100602) (by decide +kernel))
private theorem s7433x0_1 : Sum (candidate 7433) 1 192 (-615) := checked (by decide +kernel)
private theorem s7433x1_2 : Sum (candidate 7433) 193 192 (-871) := checked (by decide +kernel)
private theorem s7433x2_3 : Sum (candidate 7433) 385 99 3309 := checked (by decide +kernel)
private theorem s7433x1_3 : Sum (candidate 7433) 193 291 2438 := join (a:=193) (n:=192) (m:=99) (z:=(-871)) (w:=3309) s7433x1_2 s7433x2_3
private theorem s7433x0_3 : Sum (candidate 7433) 1 483 1823 := join (a:=1) (n:=192) (m:=291) (z:=(-615)) (w:=2438) s7433x0_1 s7433x1_3
private theorem p7433x0_1 : Sum (page 7433) 0 32 123937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7433x1_2 : Sum (page 7433) 32 32 (-99927) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7433x0_2 : Sum (page 7433) 0 64 24010 := join (a:=0) (n:=32) (m:=32) (z:=123937) (w:=(-99927)) p7433x0_1 p7433x1_2
private theorem p7433x2_3 : Sum (page 7433) 64 32 (-127622) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7433x3_4 : Sum (page 7433) 96 32 90525 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7433x2_4 : Sum (page 7433) 64 64 (-37097) := join (a:=64) (n:=32) (m:=32) (z:=(-127622)) (w:=90525) p7433x2_3 p7433x3_4
private theorem p7433x0_4 : Sum (page 7433) 0 128 (-13087) := join (a:=0) (n:=64) (m:=64) (z:=24010) (w:=(-37097)) p7433x0_2 p7433x2_4
private theorem p7433x4_5 : Sum (page 7433) 128 32 13487 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7433x5_6 : Sum (page 7433) 160 32 4407 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7433x4_6 : Sum (page 7433) 128 64 17894 := join (a:=128) (n:=32) (m:=32) (z:=13487) (w:=4407) p7433x4_5 p7433x5_6
private theorem p7433x6_7 : Sum (page 7433) 192 32 (-58920) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7433x7_8 : Sum (page 7433) 224 32 64985 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7433x8_9 : Sum (page 7433) 256 16 (-12211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7433x7_9 : Sum (page 7433) 224 48 52774 := join (a:=224) (n:=32) (m:=16) (z:=64985) (w:=(-12211)) p7433x7_8 p7433x8_9
private theorem p7433x6_9 : Sum (page 7433) 192 80 (-6146) := join (a:=192) (n:=32) (m:=48) (z:=(-58920)) (w:=52774) p7433x6_7 p7433x7_9
private theorem p7433x4_9 : Sum (page 7433) 128 144 11748 := join (a:=128) (n:=64) (m:=80) (z:=17894) (w:=(-6146)) p7433x4_6 p7433x6_9
private theorem p7433x0_9 : Sum (page 7433) 0 272 (-1339) := join (a:=0) (n:=128) (m:=144) (z:=(-13087)) (w:=11748) p7433x0_4 p7433x4_9
private theorem r7433 : Mixed 7433 7434 := rect_one (certify (K:=483) (blocks:=272) (s:=1823) (t:=(-1339)) (by decide +kernel) s7433x0_3 p7433x0_9 (by decide +kernel))
private theorem g7433 : Mixed 7434 7451 := from_sparse (skip_interval (n:=17) (w:=0x2018201602028101202038405602018100a02) (by decide +kernel))
private theorem s7451x0_1 : Sum (candidate 7451) 1 192 (-343) := checked (by decide +kernel)
private theorem s7451x1_2 : Sum (candidate 7451) 193 192 (-1215) := checked (by decide +kernel)
private theorem s7451x2_3 : Sum (candidate 7451) 385 97 3450 := checked (by decide +kernel)
private theorem s7451x1_3 : Sum (candidate 7451) 193 289 2235 := join (a:=193) (n:=192) (m:=97) (z:=(-1215)) (w:=3450) s7451x1_2 s7451x2_3
private theorem s7451x0_3 : Sum (candidate 7451) 1 481 1892 := join (a:=1) (n:=192) (m:=289) (z:=(-343)) (w:=2235) s7451x0_1 s7451x1_3
private theorem p7451x0_1 : Sum (page 7451) 0 32 123609 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7451x1_2 : Sum (page 7451) 32 32 (-99656) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7451x0_2 : Sum (page 7451) 0 64 23953 := join (a:=0) (n:=32) (m:=32) (z:=123609) (w:=(-99656)) p7451x0_1 p7451x1_2
private theorem p7451x2_3 : Sum (page 7451) 64 32 (-127266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7451x3_4 : Sum (page 7451) 96 32 90330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7451x2_4 : Sum (page 7451) 64 64 (-36936) := join (a:=64) (n:=32) (m:=32) (z:=(-127266)) (w:=90330) p7451x2_3 p7451x3_4
private theorem p7451x0_4 : Sum (page 7451) 0 128 (-12983) := join (a:=0) (n:=64) (m:=64) (z:=23953) (w:=(-36936)) p7451x0_2 p7451x2_4
private theorem p7451x4_5 : Sum (page 7451) 128 32 13386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7451x5_6 : Sum (page 7451) 160 32 4305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7451x4_6 : Sum (page 7451) 128 64 17691 := join (a:=128) (n:=32) (m:=32) (z:=13386) (w:=4305) p7451x4_5 p7451x5_6
private theorem p7451x6_7 : Sum (page 7451) 192 32 (-58839) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7451x7_8 : Sum (page 7451) 224 32 64874 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7451x8_9 : Sum (page 7451) 256 16 (-12153) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7451x7_9 : Sum (page 7451) 224 48 52721 := join (a:=224) (n:=32) (m:=16) (z:=64874) (w:=(-12153)) p7451x7_8 p7451x8_9
private theorem p7451x6_9 : Sum (page 7451) 192 80 (-6118) := join (a:=192) (n:=32) (m:=48) (z:=(-58839)) (w:=52721) p7451x6_7 p7451x7_9
private theorem p7451x4_9 : Sum (page 7451) 128 144 11573 := join (a:=128) (n:=64) (m:=80) (z:=17691) (w:=(-6118)) p7451x4_6 p7451x6_9
private theorem p7451x0_9 : Sum (page 7451) 0 272 (-1410) := join (a:=0) (n:=128) (m:=144) (z:=(-12983)) (w:=11573) p7451x0_4 p7451x4_9
private theorem r7451 : Mixed 7451 7452 := rect_one (certify (K:=481) (blocks:=272) (s:=1892) (t:=(-1410)) (by decide +kernel) s7451x0_3 p7451x0_9 (by decide +kernel))
private theorem g7451 : Mixed 7452 7457 := from_sparse (skip_interval (n:=5) (w:=0x20018083a04) (by decide +kernel))
private theorem s7457x0_1 : Sum (candidate 7457) 1 192 (-277) := checked (by decide +kernel)
private theorem s7457x1_2 : Sum (candidate 7457) 193 192 (-1492) := checked (by decide +kernel)
private theorem s7457x2_3 : Sum (candidate 7457) 385 97 3580 := checked (by decide +kernel)
private theorem s7457x1_3 : Sum (candidate 7457) 193 289 2088 := join (a:=193) (n:=192) (m:=97) (z:=(-1492)) (w:=3580) s7457x1_2 s7457x2_3
private theorem s7457x0_3 : Sum (candidate 7457) 1 481 1811 := join (a:=1) (n:=192) (m:=289) (z:=(-277)) (w:=2088) s7457x0_1 s7457x1_3
private theorem p7457x0_1 : Sum (page 7457) 0 32 123549 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7457x1_2 : Sum (page 7457) 32 32 (-99513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7457x0_2 : Sum (page 7457) 0 64 24036 := join (a:=0) (n:=32) (m:=32) (z:=123549) (w:=(-99513)) p7457x0_1 p7457x1_2
private theorem p7457x2_3 : Sum (page 7457) 64 32 (-127243) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7457x3_4 : Sum (page 7457) 96 32 90224 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7457x2_4 : Sum (page 7457) 64 64 (-37019) := join (a:=64) (n:=32) (m:=32) (z:=(-127243)) (w:=90224) p7457x2_3 p7457x3_4
private theorem p7457x0_4 : Sum (page 7457) 0 128 (-12983) := join (a:=0) (n:=64) (m:=64) (z:=24036) (w:=(-37019)) p7457x0_2 p7457x2_4
private theorem p7457x4_5 : Sum (page 7457) 128 32 13393 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7457x5_6 : Sum (page 7457) 160 32 4388 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7457x4_6 : Sum (page 7457) 128 64 17781 := join (a:=128) (n:=32) (m:=32) (z:=13393) (w:=4388) p7457x4_5 p7457x5_6
private theorem p7457x6_7 : Sum (page 7457) 192 32 (-58774) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7457x7_8 : Sum (page 7457) 224 32 64825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7457x8_9 : Sum (page 7457) 256 16 (-12178) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7457x7_9 : Sum (page 7457) 224 48 52647 := join (a:=224) (n:=32) (m:=16) (z:=64825) (w:=(-12178)) p7457x7_8 p7457x8_9
private theorem p7457x6_9 : Sum (page 7457) 192 80 (-6127) := join (a:=192) (n:=32) (m:=48) (z:=(-58774)) (w:=52647) p7457x6_7 p7457x7_9
private theorem p7457x4_9 : Sum (page 7457) 128 144 11654 := join (a:=128) (n:=64) (m:=80) (z:=17781) (w:=(-6127)) p7457x4_6 p7457x6_9
private theorem p7457x0_9 : Sum (page 7457) 0 272 (-1329) := join (a:=0) (n:=128) (m:=144) (z:=(-12983)) (w:=11654) p7457x0_4 p7457x4_9
private theorem r7457 : Mixed 7457 7458 := rect_one (certify (K:=481) (blocks:=272) (s:=1811) (t:=(-1329)) (by decide +kernel) s7457x0_3 p7457x0_9 (by decide +kernel))
private theorem g7457 : Mixed 7458 7459 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s7459x0_1 : Sum (candidate 7459) 1 192 (-155) := checked (by decide +kernel)
private theorem s7459x1_2 : Sum (candidate 7459) 193 192 (-1560) := checked (by decide +kernel)
private theorem s7459x2_3 : Sum (candidate 7459) 385 97 3533 := checked (by decide +kernel)
private theorem s7459x1_3 : Sum (candidate 7459) 193 289 1973 := join (a:=193) (n:=192) (m:=97) (z:=(-1560)) (w:=3533) s7459x1_2 s7459x2_3
private theorem s7459x0_3 : Sum (candidate 7459) 1 481 1818 := join (a:=1) (n:=192) (m:=289) (z:=(-155)) (w:=1973) s7459x0_1 s7459x1_3
private theorem p7459x0_1 : Sum (page 7459) 0 32 123484 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7459x1_2 : Sum (page 7459) 32 32 (-99458) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7459x0_2 : Sum (page 7459) 0 64 24026 := join (a:=0) (n:=32) (m:=32) (z:=123484) (w:=(-99458)) p7459x0_1 p7459x1_2
private theorem p7459x2_3 : Sum (page 7459) 64 32 (-127140) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7459x3_4 : Sum (page 7459) 96 32 90155 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7459x2_4 : Sum (page 7459) 64 64 (-36985) := join (a:=64) (n:=32) (m:=32) (z:=(-127140)) (w:=90155) p7459x2_3 p7459x3_4
private theorem p7459x0_4 : Sum (page 7459) 0 128 (-12959) := join (a:=0) (n:=64) (m:=64) (z:=24026) (w:=(-36985)) p7459x0_2 p7459x2_4
private theorem p7459x4_5 : Sum (page 7459) 128 32 13382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7459x5_6 : Sum (page 7459) 160 32 4280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7459x4_6 : Sum (page 7459) 128 64 17662 := join (a:=128) (n:=32) (m:=32) (z:=13382) (w:=4280) p7459x4_5 p7459x5_6
private theorem p7459x6_7 : Sum (page 7459) 192 32 (-58634) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7459x7_8 : Sum (page 7459) 224 32 64795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7459x8_9 : Sum (page 7459) 256 16 (-12200) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7459x7_9 : Sum (page 7459) 224 48 52595 := join (a:=224) (n:=32) (m:=16) (z:=64795) (w:=(-12200)) p7459x7_8 p7459x8_9
private theorem p7459x6_9 : Sum (page 7459) 192 80 (-6039) := join (a:=192) (n:=32) (m:=48) (z:=(-58634)) (w:=52595) p7459x6_7 p7459x7_9
private theorem p7459x4_9 : Sum (page 7459) 128 144 11623 := join (a:=128) (n:=64) (m:=80) (z:=17662) (w:=(-6039)) p7459x4_6 p7459x6_9
private theorem p7459x0_9 : Sum (page 7459) 0 272 (-1336) := join (a:=0) (n:=128) (m:=144) (z:=(-12959)) (w:=11623) p7459x0_4 p7459x4_9
private theorem r7459 : Mixed 7459 7460 := rect_one (certify (K:=481) (blocks:=272) (s:=1818) (t:=(-1336)) (by decide +kernel) s7459x0_3 p7459x0_9 (by decide +kernel))
private theorem g7459 : Mixed 7460 7477 := from_sparse (skip_interval (n:=17) (w:=0x40c80806100f8080e04018080a08088081204) (by decide +kernel))
private theorem s7477x0_1 : Sum (candidate 7477) 1 192 (-448) := checked (by decide +kernel)
private theorem s7477x1_2 : Sum (candidate 7477) 193 192 (-1397) := checked (by decide +kernel)
private theorem s7477x2_3 : Sum (candidate 7477) 385 96 3730 := checked (by decide +kernel)
private theorem s7477x1_3 : Sum (candidate 7477) 193 288 2333 := join (a:=193) (n:=192) (m:=96) (z:=(-1397)) (w:=3730) s7477x1_2 s7477x2_3
private theorem s7477x0_3 : Sum (candidate 7477) 1 480 1885 := join (a:=1) (n:=192) (m:=288) (z:=(-448)) (w:=2333) s7477x0_1 s7477x1_3
private theorem p7477x0_1 : Sum (page 7477) 0 32 123172 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7477x1_2 : Sum (page 7477) 32 32 (-99287) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7477x0_2 : Sum (page 7477) 0 64 23885 := join (a:=0) (n:=32) (m:=32) (z:=123172) (w:=(-99287)) p7477x0_1 p7477x1_2
private theorem p7477x2_3 : Sum (page 7477) 64 32 (-126823) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7477x3_4 : Sum (page 7477) 96 32 89952 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7477x2_4 : Sum (page 7477) 64 64 (-36871) := join (a:=64) (n:=32) (m:=32) (z:=(-126823)) (w:=89952) p7477x2_3 p7477x3_4
private theorem p7477x0_4 : Sum (page 7477) 0 128 (-12986) := join (a:=0) (n:=64) (m:=64) (z:=23885) (w:=(-36871)) p7477x0_2 p7477x2_4
private theorem p7477x4_5 : Sum (page 7477) 128 32 13278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7477x5_6 : Sum (page 7477) 160 32 4419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7477x4_6 : Sum (page 7477) 128 64 17697 := join (a:=128) (n:=32) (m:=32) (z:=13278) (w:=4419) p7477x4_5 p7477x5_6
private theorem p7477x6_7 : Sum (page 7477) 192 32 (-58569) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7477x7_8 : Sum (page 7477) 224 32 64639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7477x8_9 : Sum (page 7477) 256 16 (-12185) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7477x7_9 : Sum (page 7477) 224 48 52454 := join (a:=224) (n:=32) (m:=16) (z:=64639) (w:=(-12185)) p7477x7_8 p7477x8_9
private theorem p7477x6_9 : Sum (page 7477) 192 80 (-6115) := join (a:=192) (n:=32) (m:=48) (z:=(-58569)) (w:=52454) p7477x6_7 p7477x7_9
private theorem p7477x4_9 : Sum (page 7477) 128 144 11582 := join (a:=128) (n:=64) (m:=80) (z:=17697) (w:=(-6115)) p7477x4_6 p7477x6_9
private theorem p7477x0_9 : Sum (page 7477) 0 272 (-1404) := join (a:=0) (n:=128) (m:=144) (z:=(-12986)) (w:=11582) p7477x0_4 p7477x4_9
private theorem r7477 : Mixed 7477 7478 := rect_one (certify (K:=480) (blocks:=272) (s:=1885) (t:=(-1404)) (by decide +kernel) s7477x0_3 p7477x0_9 (by decide +kernel))
private theorem g7477 : Mixed 7478 7481 := from_sparse (skip_interval (n:=3) (w:=0x203602) (by decide +kernel))
private theorem s7481x0_1 : Sum (candidate 7481) 1 192 (-371) := checked (by decide +kernel)
private theorem s7481x1_2 : Sum (candidate 7481) 193 192 (-1525) := checked (by decide +kernel)
private theorem s7481x2_3 : Sum (candidate 7481) 385 97 3670 := checked (by decide +kernel)
private theorem s7481x1_3 : Sum (candidate 7481) 193 289 2145 := join (a:=193) (n:=192) (m:=97) (z:=(-1525)) (w:=3670) s7481x1_2 s7481x2_3
private theorem s7481x0_3 : Sum (candidate 7481) 1 481 1774 := join (a:=1) (n:=192) (m:=289) (z:=(-371)) (w:=2145) s7481x0_1 s7481x1_3
private theorem p7481x0_1 : Sum (page 7481) 0 32 123139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7481x1_2 : Sum (page 7481) 32 32 (-99168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7481x0_2 : Sum (page 7481) 0 64 23971 := join (a:=0) (n:=32) (m:=32) (z:=123139) (w:=(-99168)) p7481x0_1 p7481x1_2
private theorem p7481x2_3 : Sum (page 7481) 64 32 (-126784) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7481x3_4 : Sum (page 7481) 96 32 89897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7481x2_4 : Sum (page 7481) 64 64 (-36887) := join (a:=64) (n:=32) (m:=32) (z:=(-126784)) (w:=89897) p7481x2_3 p7481x3_4
private theorem p7481x0_4 : Sum (page 7481) 0 128 (-12916) := join (a:=0) (n:=64) (m:=64) (z:=23971) (w:=(-36887)) p7481x0_2 p7481x2_4
private theorem p7481x4_5 : Sum (page 7481) 128 32 13361 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7481x5_6 : Sum (page 7481) 160 32 4277 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7481x4_6 : Sum (page 7481) 128 64 17638 := join (a:=128) (n:=32) (m:=32) (z:=13361) (w:=4277) p7481x4_5 p7481x5_6
private theorem p7481x6_7 : Sum (page 7481) 192 32 (-58541) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7481x7_8 : Sum (page 7481) 224 32 64649 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7481x8_9 : Sum (page 7481) 256 15 (-11641) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7481x7_9 : Sum (page 7481) 224 47 53008 := join (a:=224) (n:=32) (m:=15) (z:=64649) (w:=(-11641)) p7481x7_8 p7481x8_9
private theorem p7481x6_9 : Sum (page 7481) 192 79 (-5533) := join (a:=192) (n:=32) (m:=47) (z:=(-58541)) (w:=53008) p7481x6_7 p7481x7_9
private theorem p7481x4_9 : Sum (page 7481) 128 143 12105 := join (a:=128) (n:=64) (m:=79) (z:=17638) (w:=(-5533)) p7481x4_6 p7481x6_9
private theorem p7481x0_9 : Sum (page 7481) 0 271 (-811) := join (a:=0) (n:=128) (m:=143) (z:=(-12916)) (w:=12105) p7481x0_4 p7481x4_9
private theorem r7481 : Mixed 7481 7482 := rect_one (certify (K:=481) (blocks:=271) (s:=1774) (t:=(-811)) (by decide +kernel) s7481x0_3 p7481x0_9 (by decide +kernel))
private theorem g7481 : Mixed 7482 7487 := from_sparse (skip_interval (n:=5) (w:=0x2018100e02) (by decide +kernel))
private theorem s7487x0_1 : Sum (candidate 7487) 1 192 103 := checked (by decide +kernel)
private theorem s7487x1_2 : Sum (candidate 7487) 193 192 (-2200) := checked (by decide +kernel)
private theorem s7487x2_3 : Sum (candidate 7487) 385 97 3831 := checked (by decide +kernel)
private theorem s7487x1_3 : Sum (candidate 7487) 193 289 1631 := join (a:=193) (n:=192) (m:=97) (z:=(-2200)) (w:=3831) s7487x1_2 s7487x2_3
private theorem s7487x0_3 : Sum (candidate 7487) 1 481 1734 := join (a:=1) (n:=192) (m:=289) (z:=103) (w:=1631) s7487x0_1 s7487x1_3
private theorem p7487x0_1 : Sum (page 7487) 0 32 123002 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7487x1_2 : Sum (page 7487) 32 32 (-99129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7487x0_2 : Sum (page 7487) 0 64 23873 := join (a:=0) (n:=32) (m:=32) (z:=123002) (w:=(-99129)) p7487x0_1 p7487x1_2
private theorem p7487x2_3 : Sum (page 7487) 64 32 (-126595) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7487x3_4 : Sum (page 7487) 96 32 89823 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7487x2_4 : Sum (page 7487) 64 64 (-36772) := join (a:=64) (n:=32) (m:=32) (z:=(-126595)) (w:=89823) p7487x2_3 p7487x3_4
private theorem p7487x0_4 : Sum (page 7487) 0 128 (-12899) := join (a:=0) (n:=64) (m:=64) (z:=23873) (w:=(-36772)) p7487x0_2 p7487x2_4
private theorem p7487x4_5 : Sum (page 7487) 128 32 13345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7487x5_6 : Sum (page 7487) 160 32 4377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7487x4_6 : Sum (page 7487) 128 64 17722 := join (a:=128) (n:=32) (m:=32) (z:=13345) (w:=4377) p7487x4_5 p7487x5_6
private theorem p7487x6_7 : Sum (page 7487) 192 32 (-58477) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7487x7_8 : Sum (page 7487) 224 32 64531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7487x8_9 : Sum (page 7487) 256 15 (-11648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7487x7_9 : Sum (page 7487) 224 47 52883 := join (a:=224) (n:=32) (m:=15) (z:=64531) (w:=(-11648)) p7487x7_8 p7487x8_9
private theorem p7487x6_9 : Sum (page 7487) 192 79 (-5594) := join (a:=192) (n:=32) (m:=47) (z:=(-58477)) (w:=52883) p7487x6_7 p7487x7_9
private theorem p7487x4_9 : Sum (page 7487) 128 143 12128 := join (a:=128) (n:=64) (m:=79) (z:=17722) (w:=(-5594)) p7487x4_6 p7487x6_9
private theorem p7487x0_9 : Sum (page 7487) 0 271 (-771) := join (a:=0) (n:=128) (m:=143) (z:=(-12899)) (w:=12128) p7487x0_4 p7487x4_9
private theorem r7487 : Mixed 7487 7488 := rect_one (certify (K:=481) (blocks:=271) (s:=1734) (t:=(-771)) (by decide +kernel) s7487x0_3 p7487x0_9 (by decide +kernel))
private theorem g7487 : Mixed 7488 7489 := from_sparse (skip_interval (n:=1) (w:=0x40) (by decide +kernel))
private theorem s7489x0_1 : Sum (candidate 7489) 1 192 (-12) := checked (by decide +kernel)
private theorem s7489x1_2 : Sum (candidate 7489) 193 192 (-2036) := checked (by decide +kernel)
private theorem s7489x2_3 : Sum (candidate 7489) 385 97 3903 := checked (by decide +kernel)
private theorem s7489x1_3 : Sum (candidate 7489) 193 289 1867 := join (a:=193) (n:=192) (m:=97) (z:=(-2036)) (w:=3903) s7489x1_2 s7489x2_3
private theorem s7489x0_3 : Sum (candidate 7489) 1 481 1855 := join (a:=1) (n:=192) (m:=289) (z:=(-12)) (w:=1867) s7489x0_1 s7489x1_3
private theorem p7489x0_1 : Sum (page 7489) 0 32 122956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7489x1_2 : Sum (page 7489) 32 32 (-99081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7489x0_2 : Sum (page 7489) 0 64 23875 := join (a:=0) (n:=32) (m:=32) (z:=122956) (w:=(-99081)) p7489x0_1 p7489x1_2
private theorem p7489x2_3 : Sum (page 7489) 64 32 (-126680) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7489x3_4 : Sum (page 7489) 96 32 89843 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7489x2_4 : Sum (page 7489) 64 64 (-36837) := join (a:=64) (n:=32) (m:=32) (z:=(-126680)) (w:=89843) p7489x2_3 p7489x3_4
private theorem p7489x0_4 : Sum (page 7489) 0 128 (-12962) := join (a:=0) (n:=64) (m:=64) (z:=23875) (w:=(-36837)) p7489x0_2 p7489x2_4
private theorem p7489x4_5 : Sum (page 7489) 128 32 13374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7489x5_6 : Sum (page 7489) 160 32 4372 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7489x4_6 : Sum (page 7489) 128 64 17746 := join (a:=128) (n:=32) (m:=32) (z:=13374) (w:=4372) p7489x4_5 p7489x5_6
private theorem p7489x6_7 : Sum (page 7489) 192 32 (-58510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7489x7_8 : Sum (page 7489) 224 32 64493 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7489x8_9 : Sum (page 7489) 256 15 (-11659) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7489x7_9 : Sum (page 7489) 224 47 52834 := join (a:=224) (n:=32) (m:=15) (z:=64493) (w:=(-11659)) p7489x7_8 p7489x8_9
private theorem p7489x6_9 : Sum (page 7489) 192 79 (-5676) := join (a:=192) (n:=32) (m:=47) (z:=(-58510)) (w:=52834) p7489x6_7 p7489x7_9
private theorem p7489x4_9 : Sum (page 7489) 128 143 12070 := join (a:=128) (n:=64) (m:=79) (z:=17746) (w:=(-5676)) p7489x4_6 p7489x6_9
private theorem p7489x0_9 : Sum (page 7489) 0 271 (-892) := join (a:=0) (n:=128) (m:=143) (z:=(-12962)) (w:=12070) p7489x0_4 p7489x4_9
private theorem r7489 : Mixed 7489 7490 := rect_one (certify (K:=481) (blocks:=271) (s:=1855) (t:=(-892)) (by decide +kernel) s7489x0_3 p7489x0_9 (by decide +kernel))
private theorem g7489 : Mixed 7490 7499 := from_sparse (skip_interval (n:=9) (w:=0x2048200a021d8100602) (by decide +kernel))
private theorem s7499x0_1 : Sum (candidate 7499) 1 192 57 := checked (by decide +kernel)
private theorem s7499x1_2 : Sum (candidate 7499) 193 192 (-2289) := checked (by decide +kernel)
private theorem s7499x2_3 : Sum (candidate 7499) 385 96 3880 := checked (by decide +kernel)
private theorem s7499x1_3 : Sum (candidate 7499) 193 288 1591 := join (a:=193) (n:=192) (m:=96) (z:=(-2289)) (w:=3880) s7499x1_2 s7499x2_3
private theorem s7499x0_3 : Sum (candidate 7499) 1 480 1648 := join (a:=1) (n:=192) (m:=288) (z:=57) (w:=1591) s7499x0_1 s7499x1_3
private theorem p7499x0_1 : Sum (page 7499) 0 32 122804 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7499x1_2 : Sum (page 7499) 32 32 (-99002) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7499x0_2 : Sum (page 7499) 0 64 23802 := join (a:=0) (n:=32) (m:=32) (z:=122804) (w:=(-99002)) p7499x0_1 p7499x1_2
private theorem p7499x2_3 : Sum (page 7499) 64 32 (-126466) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7499x3_4 : Sum (page 7499) 96 32 89732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7499x2_4 : Sum (page 7499) 64 64 (-36734) := join (a:=64) (n:=32) (m:=32) (z:=(-126466)) (w:=89732) p7499x2_3 p7499x3_4
private theorem p7499x0_4 : Sum (page 7499) 0 128 (-12932) := join (a:=0) (n:=64) (m:=64) (z:=23802) (w:=(-36734)) p7499x0_2 p7499x2_4
private theorem p7499x4_5 : Sum (page 7499) 128 32 13299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7499x5_6 : Sum (page 7499) 160 32 4413 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7499x4_6 : Sum (page 7499) 128 64 17712 := join (a:=128) (n:=32) (m:=32) (z:=13299) (w:=4413) p7499x4_5 p7499x5_6
private theorem p7499x6_7 : Sum (page 7499) 192 32 (-58376) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7499x7_8 : Sum (page 7499) 224 32 64519 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7499x8_9 : Sum (page 7499) 256 15 (-11610) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7499x7_9 : Sum (page 7499) 224 47 52909 := join (a:=224) (n:=32) (m:=15) (z:=64519) (w:=(-11610)) p7499x7_8 p7499x8_9
private theorem p7499x6_9 : Sum (page 7499) 192 79 (-5467) := join (a:=192) (n:=32) (m:=47) (z:=(-58376)) (w:=52909) p7499x6_7 p7499x7_9
private theorem p7499x4_9 : Sum (page 7499) 128 143 12245 := join (a:=128) (n:=64) (m:=79) (z:=17712) (w:=(-5467)) p7499x4_6 p7499x6_9
private theorem p7499x0_9 : Sum (page 7499) 0 271 (-687) := join (a:=0) (n:=128) (m:=143) (z:=(-12932)) (w:=12245) p7499x0_4 p7499x4_9
private theorem r7499 : Mixed 7499 7500 := rect_one (certify (K:=480) (blocks:=271) (s:=1648) (t:=(-687)) (by decide +kernel) s7499x0_3 p7499x0_9 (by decide +kernel))
private theorem g7499 : Mixed 7500 7507 := from_sparse (skip_interval (n:=7) (w:=0x80a10018081a04) (by decide +kernel))
private theorem s7507x0_1 : Sum (candidate 7507) 1 192 (-272) := checked (by decide +kernel)
private theorem s7507x1_2 : Sum (candidate 7507) 193 192 (-2143) := checked (by decide +kernel)
private theorem s7507x2_3 : Sum (candidate 7507) 385 96 4168 := checked (by decide +kernel)
private theorem s7507x1_3 : Sum (candidate 7507) 193 288 2025 := join (a:=193) (n:=192) (m:=96) (z:=(-2143)) (w:=4168) s7507x1_2 s7507x2_3
private theorem s7507x0_3 : Sum (candidate 7507) 1 480 1753 := join (a:=1) (n:=192) (m:=288) (z:=(-272)) (w:=2025) s7507x0_1 s7507x1_3
private theorem p7507x0_1 : Sum (page 7507) 0 32 122686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7507x1_2 : Sum (page 7507) 32 32 (-98964) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7507x0_2 : Sum (page 7507) 0 64 23722 := join (a:=0) (n:=32) (m:=32) (z:=122686) (w:=(-98964)) p7507x0_1 p7507x1_2
private theorem p7507x2_3 : Sum (page 7507) 64 32 (-126299) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7507x3_4 : Sum (page 7507) 96 32 89626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7507x2_4 : Sum (page 7507) 64 64 (-36673) := join (a:=64) (n:=32) (m:=32) (z:=(-126299)) (w:=89626) p7507x2_3 p7507x3_4
private theorem p7507x0_4 : Sum (page 7507) 0 128 (-12951) := join (a:=0) (n:=64) (m:=64) (z:=23722) (w:=(-36673)) p7507x0_2 p7507x2_4
private theorem p7507x4_5 : Sum (page 7507) 128 32 13287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7507x5_6 : Sum (page 7507) 160 32 4373 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7507x4_6 : Sum (page 7507) 128 64 17660 := join (a:=128) (n:=32) (m:=32) (z:=13287) (w:=4373) p7507x4_5 p7507x5_6
private theorem p7507x6_7 : Sum (page 7507) 192 32 (-58266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7507x7_8 : Sum (page 7507) 224 32 64445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7507x8_9 : Sum (page 7507) 256 15 (-11680) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7507x7_9 : Sum (page 7507) 224 47 52765 := join (a:=224) (n:=32) (m:=15) (z:=64445) (w:=(-11680)) p7507x7_8 p7507x8_9
private theorem p7507x6_9 : Sum (page 7507) 192 79 (-5501) := join (a:=192) (n:=32) (m:=47) (z:=(-58266)) (w:=52765) p7507x6_7 p7507x7_9
private theorem p7507x4_9 : Sum (page 7507) 128 143 12159 := join (a:=128) (n:=64) (m:=79) (z:=17660) (w:=(-5501)) p7507x4_6 p7507x6_9
private theorem p7507x0_9 : Sum (page 7507) 0 271 (-792) := join (a:=0) (n:=128) (m:=143) (z:=(-12951)) (w:=12159) p7507x0_4 p7507x4_9
private theorem r7507 : Mixed 7507 7508 := rect_one (certify (K:=480) (blocks:=271) (s:=1753) (t:=(-792)) (by decide +kernel) s7507x0_3 p7507x0_9 (by decide +kernel))
private theorem g7507 : Mixed 7508 7517 := from_sparse (skip_interval (n:=9) (w:=0x4048081608038080604) (by decide +kernel))
private theorem s7517x0_1 : Sum (candidate 7517) 1 192 (-105) := checked (by decide +kernel)
private theorem s7517x1_2 : Sum (candidate 7517) 193 192 (-2129) := checked (by decide +kernel)
private theorem s7517x2_3 : Sum (candidate 7517) 385 95 4033 := checked (by decide +kernel)
private theorem s7517x1_3 : Sum (candidate 7517) 193 287 1904 := join (a:=193) (n:=192) (m:=95) (z:=(-2129)) (w:=4033) s7517x1_2 s7517x2_3
private theorem s7517x0_3 : Sum (candidate 7517) 1 479 1799 := join (a:=1) (n:=192) (m:=287) (z:=(-105)) (w:=1904) s7517x0_1 s7517x1_3
private theorem p7517x0_1 : Sum (page 7517) 0 32 122520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7517x1_2 : Sum (page 7517) 32 32 (-98667) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7517x0_2 : Sum (page 7517) 0 64 23853 := join (a:=0) (n:=32) (m:=32) (z:=122520) (w:=(-98667)) p7517x0_1 p7517x1_2
private theorem p7517x2_3 : Sum (page 7517) 64 32 (-126106) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7517x3_4 : Sum (page 7517) 96 32 89382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7517x2_4 : Sum (page 7517) 64 64 (-36724) := join (a:=64) (n:=32) (m:=32) (z:=(-126106)) (w:=89382) p7517x2_3 p7517x3_4
private theorem p7517x0_4 : Sum (page 7517) 0 128 (-12871) := join (a:=0) (n:=64) (m:=64) (z:=23853) (w:=(-36724)) p7517x0_2 p7517x2_4
private theorem p7517x4_5 : Sum (page 7517) 128 32 13261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7517x5_6 : Sum (page 7517) 160 32 4302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7517x4_6 : Sum (page 7517) 128 64 17563 := join (a:=128) (n:=32) (m:=32) (z:=13261) (w:=4302) p7517x4_5 p7517x5_6
private theorem p7517x6_7 : Sum (page 7517) 192 32 (-58219) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7517x7_8 : Sum (page 7517) 224 32 64269 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7517x8_9 : Sum (page 7517) 256 15 (-11582) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7517x7_9 : Sum (page 7517) 224 47 52687 := join (a:=224) (n:=32) (m:=15) (z:=64269) (w:=(-11582)) p7517x7_8 p7517x8_9
private theorem p7517x6_9 : Sum (page 7517) 192 79 (-5532) := join (a:=192) (n:=32) (m:=47) (z:=(-58219)) (w:=52687) p7517x6_7 p7517x7_9
private theorem p7517x4_9 : Sum (page 7517) 128 143 12031 := join (a:=128) (n:=64) (m:=79) (z:=17563) (w:=(-5532)) p7517x4_6 p7517x6_9
private theorem p7517x0_9 : Sum (page 7517) 0 271 (-840) := join (a:=0) (n:=128) (m:=143) (z:=(-12871)) (w:=12031) p7517x0_4 p7517x4_9
private theorem r7517 : Mixed 7517 7518 := rect_one (certify (K:=479) (blocks:=271) (s:=1799) (t:=(-840)) (by decide +kernel) s7517x0_3 p7517x0_9 (by decide +kernel))
private theorem g7517 : Mixed 7518 7523 := from_sparse (skip_interval (n:=5) (w:=0x2018809202) (by decide +kernel))
private theorem s7523x0_1 : Sum (candidate 7523) 1 192 103 := checked (by decide +kernel)
private theorem s7523x1_2 : Sum (candidate 7523) 193 192 (-2392) := checked (by decide +kernel)
private theorem s7523x2_3 : Sum (candidate 7523) 385 95 4261 := checked (by decide +kernel)
private theorem s7523x1_3 : Sum (candidate 7523) 193 287 1869 := join (a:=193) (n:=192) (m:=95) (z:=(-2392)) (w:=4261) s7523x1_2 s7523x2_3
private theorem s7523x0_3 : Sum (candidate 7523) 1 479 1972 := join (a:=1) (n:=192) (m:=287) (z:=103) (w:=1869) s7523x0_1 s7523x1_3
private theorem p7523x0_1 : Sum (page 7523) 0 32 122448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7523x1_2 : Sum (page 7523) 32 32 (-98653) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7523x0_2 : Sum (page 7523) 0 64 23795 := join (a:=0) (n:=32) (m:=32) (z:=122448) (w:=(-98653)) p7523x0_1 p7523x1_2
private theorem p7523x2_3 : Sum (page 7523) 64 32 (-126040) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7523x3_4 : Sum (page 7523) 96 32 89345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7523x2_4 : Sum (page 7523) 64 64 (-36695) := join (a:=64) (n:=32) (m:=32) (z:=(-126040)) (w:=89345) p7523x2_3 p7523x3_4
private theorem p7523x0_4 : Sum (page 7523) 0 128 (-12900) := join (a:=0) (n:=64) (m:=64) (z:=23795) (w:=(-36695)) p7523x0_2 p7523x2_4
private theorem p7523x4_5 : Sum (page 7523) 128 32 13200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7523x5_6 : Sum (page 7523) 160 32 4235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7523x4_6 : Sum (page 7523) 128 64 17435 := join (a:=128) (n:=32) (m:=32) (z:=13200) (w:=4235) p7523x4_5 p7523x5_6
private theorem p7523x6_7 : Sum (page 7523) 192 32 (-58230) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7523x7_8 : Sum (page 7523) 224 32 64296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7523x8_9 : Sum (page 7523) 256 15 (-11614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7523x7_9 : Sum (page 7523) 224 47 52682 := join (a:=224) (n:=32) (m:=15) (z:=64296) (w:=(-11614)) p7523x7_8 p7523x8_9
private theorem p7523x6_9 : Sum (page 7523) 192 79 (-5548) := join (a:=192) (n:=32) (m:=47) (z:=(-58230)) (w:=52682) p7523x6_7 p7523x7_9
private theorem p7523x4_9 : Sum (page 7523) 128 143 11887 := join (a:=128) (n:=64) (m:=79) (z:=17435) (w:=(-5548)) p7523x4_6 p7523x6_9
private theorem p7523x0_9 : Sum (page 7523) 0 271 (-1013) := join (a:=0) (n:=128) (m:=143) (z:=(-12900)) (w:=11887) p7523x0_4 p7523x4_9
private theorem r7523 : Mixed 7523 7524 := rect_one (certify (K:=479) (blocks:=271) (s:=1972) (t:=(-1013)) (by decide +kernel) s7523x0_3 p7523x0_9 (by decide +kernel))
private theorem g7523 : Mixed 7524 7529 := from_sparse (skip_interval (n:=5) (w:=0x8018083204) (by decide +kernel))
private theorem s7529x0_1 : Sum (candidate 7529) 1 192 119 := checked (by decide +kernel)
private theorem s7529x1_2 : Sum (candidate 7529) 193 192 (-2656) := checked (by decide +kernel)
private theorem s7529x2_3 : Sum (candidate 7529) 385 94 4335 := checked (by decide +kernel)
private theorem s7529x1_3 : Sum (candidate 7529) 193 286 1679 := join (a:=193) (n:=192) (m:=94) (z:=(-2656)) (w:=4335) s7529x1_2 s7529x2_3
private theorem s7529x0_3 : Sum (candidate 7529) 1 478 1798 := join (a:=1) (n:=192) (m:=286) (z:=119) (w:=1679) s7529x0_1 s7529x1_3
private theorem p7529x0_1 : Sum (page 7529) 0 32 122382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7529x1_2 : Sum (page 7529) 32 32 (-98564) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7529x0_2 : Sum (page 7529) 0 64 23818 := join (a:=0) (n:=32) (m:=32) (z:=122382) (w:=(-98564)) p7529x0_1 p7529x1_2
private theorem p7529x2_3 : Sum (page 7529) 64 32 (-126006) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7529x3_4 : Sum (page 7529) 96 32 89259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7529x2_4 : Sum (page 7529) 64 64 (-36747) := join (a:=64) (n:=32) (m:=32) (z:=(-126006)) (w:=89259) p7529x2_3 p7529x3_4
private theorem p7529x0_4 : Sum (page 7529) 0 128 (-12929) := join (a:=0) (n:=64) (m:=64) (z:=23818) (w:=(-36747)) p7529x0_2 p7529x2_4
private theorem p7529x4_5 : Sum (page 7529) 128 32 13225 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7529x5_6 : Sum (page 7529) 160 32 4366 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7529x4_6 : Sum (page 7529) 128 64 17591 := join (a:=128) (n:=32) (m:=32) (z:=13225) (w:=4366) p7529x4_5 p7529x5_6
private theorem p7529x6_7 : Sum (page 7529) 192 32 (-58159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7529x7_8 : Sum (page 7529) 224 32 64199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7529x8_9 : Sum (page 7529) 256 15 (-11543) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7529x7_9 : Sum (page 7529) 224 47 52656 := join (a:=224) (n:=32) (m:=15) (z:=64199) (w:=(-11543)) p7529x7_8 p7529x8_9
private theorem p7529x6_9 : Sum (page 7529) 192 79 (-5503) := join (a:=192) (n:=32) (m:=47) (z:=(-58159)) (w:=52656) p7529x6_7 p7529x7_9
private theorem p7529x4_9 : Sum (page 7529) 128 143 12088 := join (a:=128) (n:=64) (m:=79) (z:=17591) (w:=(-5503)) p7529x4_6 p7529x6_9
private theorem p7529x0_9 : Sum (page 7529) 0 271 (-841) := join (a:=0) (n:=128) (m:=143) (z:=(-12929)) (w:=12088) p7529x0_4 p7529x4_9
private theorem r7529 : Mixed 7529 7530 := rect_one (certify (K:=478) (blocks:=271) (s:=1798) (t:=(-841)) (by decide +kernel) s7529x0_3 p7529x0_9 (by decide +kernel))
private theorem g7529 : Mixed 7530 7537 := from_sparse (skip_interval (n:=7) (w:=0x400a020f8102202) (by decide +kernel))
private theorem s7537x0_1 : Sum (candidate 7537) 1 192 210 := checked (by decide +kernel)
private theorem s7537x1_2 : Sum (candidate 7537) 193 192 (-2610) := checked (by decide +kernel)
private theorem s7537x2_3 : Sum (candidate 7537) 385 95 4307 := checked (by decide +kernel)
private theorem s7537x1_3 : Sum (candidate 7537) 193 287 1697 := join (a:=193) (n:=192) (m:=95) (z:=(-2610)) (w:=4307) s7537x1_2 s7537x2_3
private theorem s7537x0_3 : Sum (candidate 7537) 1 479 1907 := join (a:=1) (n:=192) (m:=287) (z:=210) (w:=1697) s7537x0_1 s7537x1_3
private theorem p7537x0_1 : Sum (page 7537) 0 32 122186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7537x1_2 : Sum (page 7537) 32 32 (-98456) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7537x0_2 : Sum (page 7537) 0 64 23730 := join (a:=0) (n:=32) (m:=32) (z:=122186) (w:=(-98456)) p7537x0_1 p7537x1_2
private theorem p7537x2_3 : Sum (page 7537) 64 32 (-125828) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7537x3_4 : Sum (page 7537) 96 32 89186 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7537x2_4 : Sum (page 7537) 64 64 (-36642) := join (a:=64) (n:=32) (m:=32) (z:=(-125828)) (w:=89186) p7537x2_3 p7537x3_4
private theorem p7537x0_4 : Sum (page 7537) 0 128 (-12912) := join (a:=0) (n:=64) (m:=64) (z:=23730) (w:=(-36642)) p7537x0_2 p7537x2_4
private theorem p7537x4_5 : Sum (page 7537) 128 32 13274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7537x5_6 : Sum (page 7537) 160 32 4305 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7537x4_6 : Sum (page 7537) 128 64 17579 := join (a:=128) (n:=32) (m:=32) (z:=13274) (w:=4305) p7537x4_5 p7537x5_6
private theorem p7537x6_7 : Sum (page 7537) 192 32 (-58168) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7537x7_8 : Sum (page 7537) 224 32 64164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7537x8_9 : Sum (page 7537) 256 14 (-23107) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7537x7_9 : Sum (page 7537) 224 46 41057 := join (a:=224) (n:=32) (m:=14) (z:=64164) (w:=(-23107)) p7537x7_8 p7537x8_9
private theorem p7537x6_9 : Sum (page 7537) 192 78 (-17111) := join (a:=192) (n:=32) (m:=46) (z:=(-58168)) (w:=41057) p7537x6_7 p7537x7_9
private theorem p7537x4_9 : Sum (page 7537) 128 142 468 := join (a:=128) (n:=64) (m:=78) (z:=17579) (w:=(-17111)) p7537x4_6 p7537x6_9
private theorem p7537x0_9 : Sum (page 7537) 0 270 (-12444) := join (a:=0) (n:=128) (m:=142) (z:=(-12912)) (w:=468) p7537x0_4 p7537x4_9
private theorem r7537 : Mixed 7537 7538 := rect_one (certify (K:=479) (blocks:=270) (s:=1907) (t:=(-12444)) (by decide +kernel) s7537x0_3 p7537x0_9 (by decide +kernel))
private theorem g7537 : Mixed 7538 7541 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s7541x0_1 : Sum (candidate 7541) 1 192 44 := checked (by decide +kernel)
private theorem s7541x1_2 : Sum (candidate 7541) 193 192 (-2669) := checked (by decide +kernel)
private theorem s7541x2_3 : Sum (candidate 7541) 385 95 4416 := checked (by decide +kernel)
private theorem s7541x1_3 : Sum (candidate 7541) 193 287 1747 := join (a:=193) (n:=192) (m:=95) (z:=(-2669)) (w:=4416) s7541x1_2 s7541x2_3
private theorem s7541x0_3 : Sum (candidate 7541) 1 479 1791 := join (a:=1) (n:=192) (m:=287) (z:=44) (w:=1747) s7541x0_1 s7541x1_3
private theorem p7541x0_1 : Sum (page 7541) 0 32 122136 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7541x1_2 : Sum (page 7541) 32 32 (-98367) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7541x0_2 : Sum (page 7541) 0 64 23769 := join (a:=0) (n:=32) (m:=32) (z:=122136) (w:=(-98367)) p7541x0_1 p7541x1_2
private theorem p7541x2_3 : Sum (page 7541) 64 32 (-125780) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7541x3_4 : Sum (page 7541) 96 32 89150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7541x2_4 : Sum (page 7541) 64 64 (-36630) := join (a:=64) (n:=32) (m:=32) (z:=(-125780)) (w:=89150) p7541x2_3 p7541x3_4
private theorem p7541x0_4 : Sum (page 7541) 0 128 (-12861) := join (a:=0) (n:=64) (m:=64) (z:=23769) (w:=(-36630)) p7541x0_2 p7541x2_4
private theorem p7541x4_5 : Sum (page 7541) 128 32 13209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7541x5_6 : Sum (page 7541) 160 32 4296 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7541x4_6 : Sum (page 7541) 128 64 17505 := join (a:=128) (n:=32) (m:=32) (z:=13209) (w:=4296) p7541x4_5 p7541x5_6
private theorem p7541x6_7 : Sum (page 7541) 192 32 (-58043) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7541x7_8 : Sum (page 7541) 224 32 64087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7541x8_9 : Sum (page 7541) 256 14 (-23016) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7541x7_9 : Sum (page 7541) 224 46 41071 := join (a:=224) (n:=32) (m:=14) (z:=64087) (w:=(-23016)) p7541x7_8 p7541x8_9
private theorem p7541x6_9 : Sum (page 7541) 192 78 (-16972) := join (a:=192) (n:=32) (m:=46) (z:=(-58043)) (w:=41071) p7541x6_7 p7541x7_9
private theorem p7541x4_9 : Sum (page 7541) 128 142 533 := join (a:=128) (n:=64) (m:=78) (z:=17505) (w:=(-16972)) p7541x4_6 p7541x6_9
private theorem p7541x0_9 : Sum (page 7541) 0 270 (-12328) := join (a:=0) (n:=128) (m:=142) (z:=(-12861)) (w:=533) p7541x0_4 p7541x4_9
private theorem r7541 : Mixed 7541 7542 := rect_one (certify (K:=479) (blocks:=270) (s:=1791) (t:=(-12328)) (by decide +kernel) s7541x0_3 p7541x0_9 (by decide +kernel))
private theorem g7541 : Mixed 7542 7547 := from_sparse (skip_interval (n:=5) (w:=0x2018202602) (by decide +kernel))
private theorem s7547x0_1 : Sum (candidate 7547) 1 192 95 := checked (by decide +kernel)
private theorem s7547x1_2 : Sum (candidate 7547) 193 192 (-2652) := checked (by decide +kernel)
private theorem s7547x2_3 : Sum (candidate 7547) 385 95 4433 := checked (by decide +kernel)
private theorem s7547x1_3 : Sum (candidate 7547) 193 287 1781 := join (a:=193) (n:=192) (m:=95) (z:=(-2652)) (w:=4433) s7547x1_2 s7547x2_3
private theorem s7547x0_3 : Sum (candidate 7547) 1 479 1876 := join (a:=1) (n:=192) (m:=287) (z:=95) (w:=1781) s7547x0_1 s7547x1_3
private theorem p7547x0_1 : Sum (page 7547) 0 32 121996 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7547x1_2 : Sum (page 7547) 32 32 (-98290) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7547x0_2 : Sum (page 7547) 0 64 23706 := join (a:=0) (n:=32) (m:=32) (z:=121996) (w:=(-98290)) p7547x0_1 p7547x1_2
private theorem p7547x2_3 : Sum (page 7547) 64 32 (-125651) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7547x3_4 : Sum (page 7547) 96 32 89113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7547x2_4 : Sum (page 7547) 64 64 (-36538) := join (a:=64) (n:=32) (m:=32) (z:=(-125651)) (w:=89113) p7547x2_3 p7547x3_4
private theorem p7547x0_4 : Sum (page 7547) 0 128 (-12832) := join (a:=0) (n:=64) (m:=64) (z:=23706) (w:=(-36538)) p7547x0_2 p7547x2_4
private theorem p7547x4_5 : Sum (page 7547) 128 32 13169 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7547x5_6 : Sum (page 7547) 160 32 4282 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7547x4_6 : Sum (page 7547) 128 64 17451 := join (a:=128) (n:=32) (m:=32) (z:=13169) (w:=4282) p7547x4_5 p7547x5_6
private theorem p7547x6_7 : Sum (page 7547) 192 32 (-58027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7547x7_8 : Sum (page 7547) 224 32 64001 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7547x8_9 : Sum (page 7547) 256 14 (-23006) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7547x7_9 : Sum (page 7547) 224 46 40995 := join (a:=224) (n:=32) (m:=14) (z:=64001) (w:=(-23006)) p7547x7_8 p7547x8_9
private theorem p7547x6_9 : Sum (page 7547) 192 78 (-17032) := join (a:=192) (n:=32) (m:=46) (z:=(-58027)) (w:=40995) p7547x6_7 p7547x7_9
private theorem p7547x4_9 : Sum (page 7547) 128 142 419 := join (a:=128) (n:=64) (m:=78) (z:=17451) (w:=(-17032)) p7547x4_6 p7547x6_9
private theorem p7547x0_9 : Sum (page 7547) 0 270 (-12413) := join (a:=0) (n:=128) (m:=142) (z:=(-12832)) (w:=419) p7547x0_4 p7547x4_9
private theorem r7547 : Mixed 7547 7548 := rect_one (certify (K:=479) (blocks:=270) (s:=1876) (t:=(-12413)) (by decide +kernel) s7547x0_3 p7547x0_9 (by decide +kernel))
private theorem g7547 : Mixed 7548 7549 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s7549x0_1 : Sum (candidate 7549) 1 192 219 := checked (by decide +kernel)
private theorem s7549x1_2 : Sum (candidate 7549) 193 192 (-2761) := checked (by decide +kernel)
private theorem s7549x2_3 : Sum (candidate 7549) 385 95 4358 := checked (by decide +kernel)
private theorem s7549x1_3 : Sum (candidate 7549) 193 287 1597 := join (a:=193) (n:=192) (m:=95) (z:=(-2761)) (w:=4358) s7549x1_2 s7549x2_3
private theorem s7549x0_3 : Sum (candidate 7549) 1 479 1816 := join (a:=1) (n:=192) (m:=287) (z:=219) (w:=1597) s7549x0_1 s7549x1_3
private theorem p7549x0_1 : Sum (page 7549) 0 32 122034 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7549x1_2 : Sum (page 7549) 32 32 (-98281) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7549x0_2 : Sum (page 7549) 0 64 23753 := join (a:=0) (n:=32) (m:=32) (z:=122034) (w:=(-98281)) p7549x0_1 p7549x1_2
private theorem p7549x2_3 : Sum (page 7549) 64 32 (-125621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7549x3_4 : Sum (page 7549) 96 32 89077 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7549x2_4 : Sum (page 7549) 64 64 (-36544) := join (a:=64) (n:=32) (m:=32) (z:=(-125621)) (w:=89077) p7549x2_3 p7549x3_4
private theorem p7549x0_4 : Sum (page 7549) 0 128 (-12791) := join (a:=0) (n:=64) (m:=64) (z:=23753) (w:=(-36544)) p7549x0_2 p7549x2_4
private theorem p7549x4_5 : Sum (page 7549) 128 32 13241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7549x5_6 : Sum (page 7549) 160 32 4268 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7549x4_6 : Sum (page 7549) 128 64 17509 := join (a:=128) (n:=32) (m:=32) (z:=13241) (w:=4268) p7549x4_5 p7549x5_6
private theorem p7549x6_7 : Sum (page 7549) 192 32 (-58048) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7549x7_8 : Sum (page 7549) 224 32 63994 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7549x8_9 : Sum (page 7549) 256 14 (-23017) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7549x7_9 : Sum (page 7549) 224 46 40977 := join (a:=224) (n:=32) (m:=14) (z:=63994) (w:=(-23017)) p7549x7_8 p7549x8_9
private theorem p7549x6_9 : Sum (page 7549) 192 78 (-17071) := join (a:=192) (n:=32) (m:=46) (z:=(-58048)) (w:=40977) p7549x6_7 p7549x7_9
private theorem p7549x4_9 : Sum (page 7549) 128 142 438 := join (a:=128) (n:=64) (m:=78) (z:=17509) (w:=(-17071)) p7549x4_6 p7549x6_9
private theorem p7549x0_9 : Sum (page 7549) 0 270 (-12353) := join (a:=0) (n:=128) (m:=142) (z:=(-12791)) (w:=438) p7549x0_4 p7549x4_9
private theorem r7549 : Mixed 7549 7550 := rect_one (certify (K:=479) (blocks:=270) (s:=1816) (t:=(-12353)) (by decide +kernel) s7549x0_3 p7549x0_9 (by decide +kernel))
private theorem g7549 : Mixed 7550 7559 := from_sparse (skip_interval (n:=9) (w:=0x2018100a02038ec1202) (by decide +kernel))
private theorem s7559x0_1 : Sum (candidate 7559) 1 192 294 := checked (by decide +kernel)
private theorem s7559x1_2 : Sum (candidate 7559) 193 192 (-3054) := checked (by decide +kernel)
private theorem s7559x2_3 : Sum (candidate 7559) 385 94 4507 := checked (by decide +kernel)
private theorem s7559x1_3 : Sum (candidate 7559) 193 286 1453 := join (a:=193) (n:=192) (m:=94) (z:=(-3054)) (w:=4507) s7559x1_2 s7559x2_3
private theorem s7559x0_3 : Sum (candidate 7559) 1 478 1747 := join (a:=1) (n:=192) (m:=286) (z:=294) (w:=1453) s7559x0_1 s7559x1_3
private theorem p7559x0_1 : Sum (page 7559) 0 32 121888 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7559x1_2 : Sum (page 7559) 32 32 (-98239) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7559x0_2 : Sum (page 7559) 0 64 23649 := join (a:=0) (n:=32) (m:=32) (z:=121888) (w:=(-98239)) p7559x0_1 p7559x1_2
private theorem p7559x2_3 : Sum (page 7559) 64 32 (-125409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7559x3_4 : Sum (page 7559) 96 32 89025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7559x2_4 : Sum (page 7559) 64 64 (-36384) := join (a:=64) (n:=32) (m:=32) (z:=(-125409)) (w:=89025) p7559x2_3 p7559x3_4
private theorem p7559x0_4 : Sum (page 7559) 0 128 (-12735) := join (a:=0) (n:=64) (m:=64) (z:=23649) (w:=(-36384)) p7559x0_2 p7559x2_4
private theorem p7559x4_5 : Sum (page 7559) 128 32 13241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7559x5_6 : Sum (page 7559) 160 32 4278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7559x4_6 : Sum (page 7559) 128 64 17519 := join (a:=128) (n:=32) (m:=32) (z:=13241) (w:=4278) p7559x4_5 p7559x5_6
private theorem p7559x6_7 : Sum (page 7559) 192 32 (-57969) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7559x7_8 : Sum (page 7559) 224 32 63883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7559x8_9 : Sum (page 7559) 256 14 (-22960) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7559x7_9 : Sum (page 7559) 224 46 40923 := join (a:=224) (n:=32) (m:=14) (z:=63883) (w:=(-22960)) p7559x7_8 p7559x8_9
private theorem p7559x6_9 : Sum (page 7559) 192 78 (-17046) := join (a:=192) (n:=32) (m:=46) (z:=(-57969)) (w:=40923) p7559x6_7 p7559x7_9
private theorem p7559x4_9 : Sum (page 7559) 128 142 473 := join (a:=128) (n:=64) (m:=78) (z:=17519) (w:=(-17046)) p7559x4_6 p7559x6_9
private theorem p7559x0_9 : Sum (page 7559) 0 270 (-12262) := join (a:=0) (n:=128) (m:=142) (z:=(-12735)) (w:=473) p7559x0_4 p7559x4_9
private theorem r7559 : Mixed 7559 7560 := rect_one (certify (K:=478) (blocks:=270) (s:=1747) (t:=(-12262)) (by decide +kernel) s7559x0_3 p7559x0_9 (by decide +kernel))
private theorem g7559 : Mixed 7560 7561 := from_sparse (skip_interval (n:=1) (w:=0x8) (by decide +kernel))
private theorem s7561x0_1 : Sum (candidate 7561) 1 192 194 := checked (by decide +kernel)
private theorem s7561x1_2 : Sum (candidate 7561) 193 192 (-3000) := checked (by decide +kernel)
private theorem s7561x2_3 : Sum (candidate 7561) 385 94 4538 := checked (by decide +kernel)
private theorem s7561x1_3 : Sum (candidate 7561) 193 286 1538 := join (a:=193) (n:=192) (m:=94) (z:=(-3000)) (w:=4538) s7561x1_2 s7561x2_3
private theorem s7561x0_3 : Sum (candidate 7561) 1 478 1732 := join (a:=1) (n:=192) (m:=286) (z:=194) (w:=1538) s7561x0_1 s7561x1_3
private theorem p7561x0_1 : Sum (page 7561) 0 32 121875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7561x1_2 : Sum (page 7561) 32 32 (-98132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7561x0_2 : Sum (page 7561) 0 64 23743 := join (a:=0) (n:=32) (m:=32) (z:=121875) (w:=(-98132)) p7561x0_1 p7561x1_2
private theorem p7561x2_3 : Sum (page 7561) 64 32 (-125445) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7561x3_4 : Sum (page 7561) 96 32 88951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7561x2_4 : Sum (page 7561) 64 64 (-36494) := join (a:=64) (n:=32) (m:=32) (z:=(-125445)) (w:=88951) p7561x2_3 p7561x3_4
private theorem p7561x0_4 : Sum (page 7561) 0 128 (-12751) := join (a:=0) (n:=64) (m:=64) (z:=23743) (w:=(-36494)) p7561x0_2 p7561x2_4
private theorem p7561x4_5 : Sum (page 7561) 128 32 13232 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7561x5_6 : Sum (page 7561) 160 32 4327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7561x4_6 : Sum (page 7561) 128 64 17559 := join (a:=128) (n:=32) (m:=32) (z:=13232) (w:=4327) p7561x4_5 p7561x5_6
private theorem p7561x6_7 : Sum (page 7561) 192 32 (-57982) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7561x7_8 : Sum (page 7561) 224 32 63890 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7561x8_9 : Sum (page 7561) 256 14 (-22963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p7561x7_9 : Sum (page 7561) 224 46 40927 := join (a:=224) (n:=32) (m:=14) (z:=63890) (w:=(-22963)) p7561x7_8 p7561x8_9
private theorem p7561x6_9 : Sum (page 7561) 192 78 (-17055) := join (a:=192) (n:=32) (m:=46) (z:=(-57982)) (w:=40927) p7561x6_7 p7561x7_9
private theorem p7561x4_9 : Sum (page 7561) 128 142 504 := join (a:=128) (n:=64) (m:=78) (z:=17559) (w:=(-17055)) p7561x4_6 p7561x6_9
private theorem p7561x0_9 : Sum (page 7561) 0 270 (-12247) := join (a:=0) (n:=128) (m:=142) (z:=(-12751)) (w:=504) p7561x0_4 p7561x4_9
private theorem r7561 : Mixed 7561 7562 := rect_one (certify (K:=478) (blocks:=270) (s:=1732) (t:=(-12247)) (by decide +kernel) s7561x0_3 p7561x0_9 (by decide +kernel))
private theorem g7561 : Mixed 7562 7573 := from_sparse (skip_interval (n:=11) (w:=0x108602048400e02028100602) (by decide +kernel))
private theorem h0_1 : Mixed 7127 7128 := r7127
private theorem h1_2 : Mixed 7128 7129 := g7127
private theorem h2_3 : Mixed 7129 7130 := r7129
private theorem h1_3 : Mixed 7128 7130 := mixed_join (b:=7129) h1_2 h2_3
private theorem h0_3 : Mixed 7127 7130 := mixed_join (b:=7128) h0_1 h1_3
private theorem h3_4 : Mixed 7130 7151 := g7129
private theorem h4_5 : Mixed 7151 7152 := r7151
private theorem h5_6 : Mixed 7152 7159 := g7151
private theorem h4_6 : Mixed 7151 7159 := mixed_join (b:=7152) h4_5 h5_6
private theorem h3_6 : Mixed 7130 7159 := mixed_join (b:=7151) h3_4 h4_6
private theorem h0_6 : Mixed 7127 7159 := mixed_join (b:=7130) h0_3 h3_6
private theorem h6_7 : Mixed 7159 7160 := r7159
private theorem h7_8 : Mixed 7160 7177 := g7159
private theorem h8_9 : Mixed 7177 7178 := r7177
private theorem h7_9 : Mixed 7160 7178 := mixed_join (b:=7177) h7_8 h8_9
private theorem h6_9 : Mixed 7159 7178 := mixed_join (b:=7160) h6_7 h7_9
private theorem h9_10 : Mixed 7178 7187 := g7177
private theorem h10_11 : Mixed 7187 7188 := r7187
private theorem h11_12 : Mixed 7188 7193 := g7187
private theorem h10_12 : Mixed 7187 7193 := mixed_join (b:=7188) h10_11 h11_12
private theorem h9_12 : Mixed 7178 7193 := mixed_join (b:=7187) h9_10 h10_12
private theorem h6_12 : Mixed 7159 7193 := mixed_join (b:=7178) h6_9 h9_12
private theorem h0_12 : Mixed 7127 7193 := mixed_join (b:=7159) h0_6 h6_12
private theorem h12_13 : Mixed 7193 7194 := r7193
private theorem h13_14 : Mixed 7194 7207 := g7193
private theorem h14_15 : Mixed 7207 7208 := r7207
private theorem h13_15 : Mixed 7194 7208 := mixed_join (b:=7207) h13_14 h14_15
private theorem h12_15 : Mixed 7193 7208 := mixed_join (b:=7194) h12_13 h13_15
private theorem h15_16 : Mixed 7208 7211 := g7207
private theorem h16_17 : Mixed 7211 7212 := r7211
private theorem h17_18 : Mixed 7212 7213 := g7211
private theorem h16_18 : Mixed 7211 7213 := mixed_join (b:=7212) h16_17 h17_18
private theorem h15_18 : Mixed 7208 7213 := mixed_join (b:=7211) h15_16 h16_18
private theorem h12_18 : Mixed 7193 7213 := mixed_join (b:=7208) h12_15 h15_18
private theorem h18_19 : Mixed 7213 7214 := r7213
private theorem h19_20 : Mixed 7214 7219 := g7213
private theorem h20_21 : Mixed 7219 7220 := r7219
private theorem h19_21 : Mixed 7214 7220 := mixed_join (b:=7219) h19_20 h20_21
private theorem h18_21 : Mixed 7213 7220 := mixed_join (b:=7214) h18_19 h19_21
private theorem h21_22 : Mixed 7220 7229 := g7219
private theorem h22_23 : Mixed 7229 7230 := r7229
private theorem h23_24 : Mixed 7230 7237 := g7229
private theorem h22_24 : Mixed 7229 7237 := mixed_join (b:=7230) h22_23 h23_24
private theorem h21_24 : Mixed 7220 7237 := mixed_join (b:=7229) h21_22 h22_24
private theorem h18_24 : Mixed 7213 7237 := mixed_join (b:=7220) h18_21 h21_24
private theorem h12_24 : Mixed 7193 7237 := mixed_join (b:=7213) h12_18 h18_24
private theorem h0_24 : Mixed 7127 7237 := mixed_join (b:=7193) h0_12 h12_24
private theorem h24_25 : Mixed 7237 7238 := r7237
private theorem h25_26 : Mixed 7238 7243 := g7237
private theorem h26_27 : Mixed 7243 7244 := r7243
private theorem h25_27 : Mixed 7238 7244 := mixed_join (b:=7243) h25_26 h26_27
private theorem h24_27 : Mixed 7237 7244 := mixed_join (b:=7238) h24_25 h25_27
private theorem h27_28 : Mixed 7244 7247 := g7243
private theorem h28_29 : Mixed 7247 7248 := r7247
private theorem h29_30 : Mixed 7248 7253 := g7247
private theorem h28_30 : Mixed 7247 7253 := mixed_join (b:=7248) h28_29 h29_30
private theorem h27_30 : Mixed 7244 7253 := mixed_join (b:=7247) h27_28 h28_30
private theorem h24_30 : Mixed 7237 7253 := mixed_join (b:=7244) h24_27 h27_30
private theorem h30_31 : Mixed 7253 7254 := r7253
private theorem h31_32 : Mixed 7254 7283 := g7253
private theorem h32_33 : Mixed 7283 7284 := r7283
private theorem h31_33 : Mixed 7254 7284 := mixed_join (b:=7283) h31_32 h32_33
private theorem h30_33 : Mixed 7253 7284 := mixed_join (b:=7254) h30_31 h31_33
private theorem h33_34 : Mixed 7284 7297 := g7283
private theorem h34_35 : Mixed 7297 7298 := r7297
private theorem h35_36 : Mixed 7298 7307 := g7297
private theorem h34_36 : Mixed 7297 7307 := mixed_join (b:=7298) h34_35 h35_36
private theorem h33_36 : Mixed 7284 7307 := mixed_join (b:=7297) h33_34 h34_36
private theorem h30_36 : Mixed 7253 7307 := mixed_join (b:=7284) h30_33 h33_36
private theorem h24_36 : Mixed 7237 7307 := mixed_join (b:=7253) h24_30 h30_36
private theorem h36_37 : Mixed 7307 7308 := r7307
private theorem h37_38 : Mixed 7308 7309 := g7307
private theorem h38_39 : Mixed 7309 7310 := r7309
private theorem h37_39 : Mixed 7308 7310 := mixed_join (b:=7309) h37_38 h38_39
private theorem h36_39 : Mixed 7307 7310 := mixed_join (b:=7308) h36_37 h37_39
private theorem h39_40 : Mixed 7310 7321 := g7309
private theorem h40_41 : Mixed 7321 7322 := r7321
private theorem h41_42 : Mixed 7322 7331 := g7321
private theorem h40_42 : Mixed 7321 7331 := mixed_join (b:=7322) h40_41 h41_42
private theorem h39_42 : Mixed 7310 7331 := mixed_join (b:=7321) h39_40 h40_42
private theorem h36_42 : Mixed 7307 7331 := mixed_join (b:=7310) h36_39 h39_42
private theorem h42_43 : Mixed 7331 7332 := r7331
private theorem h43_44 : Mixed 7332 7333 := g7331
private theorem h44_45 : Mixed 7333 7334 := r7333
private theorem h43_45 : Mixed 7332 7334 := mixed_join (b:=7333) h43_44 h44_45
private theorem h42_45 : Mixed 7331 7334 := mixed_join (b:=7332) h42_43 h43_45
private theorem h45_46 : Mixed 7334 7349 := g7333
private theorem h46_47 : Mixed 7349 7350 := r7349
private theorem h47_48 : Mixed 7350 7351 := g7349
private theorem h46_48 : Mixed 7349 7351 := mixed_join (b:=7350) h46_47 h47_48
private theorem h45_48 : Mixed 7334 7351 := mixed_join (b:=7349) h45_46 h46_48
private theorem h42_48 : Mixed 7331 7351 := mixed_join (b:=7334) h42_45 h45_48
private theorem h36_48 : Mixed 7307 7351 := mixed_join (b:=7331) h36_42 h42_48
private theorem h24_48 : Mixed 7237 7351 := mixed_join (b:=7307) h24_36 h36_48
private theorem h0_48 : Mixed 7127 7351 := mixed_join (b:=7237) h0_24 h24_48
private theorem h48_49 : Mixed 7351 7352 := r7351
private theorem h49_50 : Mixed 7352 7369 := g7351
private theorem h50_51 : Mixed 7369 7370 := r7369
private theorem h49_51 : Mixed 7352 7370 := mixed_join (b:=7369) h49_50 h50_51
private theorem h48_51 : Mixed 7351 7370 := mixed_join (b:=7352) h48_49 h49_51
private theorem h51_52 : Mixed 7370 7393 := g7369
private theorem h52_53 : Mixed 7393 7394 := r7393
private theorem h53_54 : Mixed 7394 7411 := g7393
private theorem h52_54 : Mixed 7393 7411 := mixed_join (b:=7394) h52_53 h53_54
private theorem h51_54 : Mixed 7370 7411 := mixed_join (b:=7393) h51_52 h52_54
private theorem h48_54 : Mixed 7351 7411 := mixed_join (b:=7370) h48_51 h51_54
private theorem h54_55 : Mixed 7411 7412 := r7411
private theorem h55_56 : Mixed 7412 7417 := g7411
private theorem h56_57 : Mixed 7417 7418 := r7417
private theorem h55_57 : Mixed 7412 7418 := mixed_join (b:=7417) h55_56 h56_57
private theorem h54_57 : Mixed 7411 7418 := mixed_join (b:=7412) h54_55 h55_57
private theorem h57_58 : Mixed 7418 7433 := g7417
private theorem h58_59 : Mixed 7433 7434 := r7433
private theorem h59_60 : Mixed 7434 7451 := g7433
private theorem h58_60 : Mixed 7433 7451 := mixed_join (b:=7434) h58_59 h59_60
private theorem h57_60 : Mixed 7418 7451 := mixed_join (b:=7433) h57_58 h58_60
private theorem h54_60 : Mixed 7411 7451 := mixed_join (b:=7418) h54_57 h57_60
private theorem h48_60 : Mixed 7351 7451 := mixed_join (b:=7411) h48_54 h54_60
private theorem h60_61 : Mixed 7451 7452 := r7451
private theorem h61_62 : Mixed 7452 7457 := g7451
private theorem h62_63 : Mixed 7457 7458 := r7457
private theorem h61_63 : Mixed 7452 7458 := mixed_join (b:=7457) h61_62 h62_63
private theorem h60_63 : Mixed 7451 7458 := mixed_join (b:=7452) h60_61 h61_63
private theorem h63_64 : Mixed 7458 7459 := g7457
private theorem h64_65 : Mixed 7459 7460 := r7459
private theorem h65_66 : Mixed 7460 7477 := g7459
private theorem h64_66 : Mixed 7459 7477 := mixed_join (b:=7460) h64_65 h65_66
private theorem h63_66 : Mixed 7458 7477 := mixed_join (b:=7459) h63_64 h64_66
private theorem h60_66 : Mixed 7451 7477 := mixed_join (b:=7458) h60_63 h63_66
private theorem h66_67 : Mixed 7477 7478 := r7477
private theorem h67_68 : Mixed 7478 7481 := g7477
private theorem h68_69 : Mixed 7481 7482 := r7481
private theorem h67_69 : Mixed 7478 7482 := mixed_join (b:=7481) h67_68 h68_69
private theorem h66_69 : Mixed 7477 7482 := mixed_join (b:=7478) h66_67 h67_69
private theorem h69_70 : Mixed 7482 7487 := g7481
private theorem h70_71 : Mixed 7487 7488 := r7487
private theorem h71_72 : Mixed 7488 7489 := g7487
private theorem h70_72 : Mixed 7487 7489 := mixed_join (b:=7488) h70_71 h71_72
private theorem h69_72 : Mixed 7482 7489 := mixed_join (b:=7487) h69_70 h70_72
private theorem h66_72 : Mixed 7477 7489 := mixed_join (b:=7482) h66_69 h69_72
private theorem h60_72 : Mixed 7451 7489 := mixed_join (b:=7477) h60_66 h66_72
private theorem h48_72 : Mixed 7351 7489 := mixed_join (b:=7451) h48_60 h60_72
private theorem h72_73 : Mixed 7489 7490 := r7489
private theorem h73_74 : Mixed 7490 7499 := g7489
private theorem h74_75 : Mixed 7499 7500 := r7499
private theorem h73_75 : Mixed 7490 7500 := mixed_join (b:=7499) h73_74 h74_75
private theorem h72_75 : Mixed 7489 7500 := mixed_join (b:=7490) h72_73 h73_75
private theorem h75_76 : Mixed 7500 7507 := g7499
private theorem h76_77 : Mixed 7507 7508 := r7507
private theorem h77_78 : Mixed 7508 7517 := g7507
private theorem h76_78 : Mixed 7507 7517 := mixed_join (b:=7508) h76_77 h77_78
private theorem h75_78 : Mixed 7500 7517 := mixed_join (b:=7507) h75_76 h76_78
private theorem h72_78 : Mixed 7489 7517 := mixed_join (b:=7500) h72_75 h75_78
private theorem h78_79 : Mixed 7517 7518 := r7517
private theorem h79_80 : Mixed 7518 7523 := g7517
private theorem h80_81 : Mixed 7523 7524 := r7523
private theorem h79_81 : Mixed 7518 7524 := mixed_join (b:=7523) h79_80 h80_81
private theorem h78_81 : Mixed 7517 7524 := mixed_join (b:=7518) h78_79 h79_81
private theorem h81_82 : Mixed 7524 7529 := g7523
private theorem h82_83 : Mixed 7529 7530 := r7529
private theorem h83_84 : Mixed 7530 7537 := g7529
private theorem h82_84 : Mixed 7529 7537 := mixed_join (b:=7530) h82_83 h83_84
private theorem h81_84 : Mixed 7524 7537 := mixed_join (b:=7529) h81_82 h82_84
private theorem h78_84 : Mixed 7517 7537 := mixed_join (b:=7524) h78_81 h81_84
private theorem h72_84 : Mixed 7489 7537 := mixed_join (b:=7517) h72_78 h78_84
private theorem h84_85 : Mixed 7537 7538 := r7537
private theorem h85_86 : Mixed 7538 7541 := g7537
private theorem h86_87 : Mixed 7541 7542 := r7541
private theorem h85_87 : Mixed 7538 7542 := mixed_join (b:=7541) h85_86 h86_87
private theorem h84_87 : Mixed 7537 7542 := mixed_join (b:=7538) h84_85 h85_87
private theorem h87_88 : Mixed 7542 7547 := g7541
private theorem h88_89 : Mixed 7547 7548 := r7547
private theorem h89_90 : Mixed 7548 7549 := g7547
private theorem h88_90 : Mixed 7547 7549 := mixed_join (b:=7548) h88_89 h89_90
private theorem h87_90 : Mixed 7542 7549 := mixed_join (b:=7547) h87_88 h88_90
private theorem h84_90 : Mixed 7537 7549 := mixed_join (b:=7542) h84_87 h87_90
private theorem h90_91 : Mixed 7549 7550 := r7549
private theorem h91_92 : Mixed 7550 7559 := g7549
private theorem h92_93 : Mixed 7559 7560 := r7559
private theorem h91_93 : Mixed 7550 7560 := mixed_join (b:=7559) h91_92 h92_93
private theorem h90_93 : Mixed 7549 7560 := mixed_join (b:=7550) h90_91 h91_93
private theorem h93_94 : Mixed 7560 7561 := g7559
private theorem h94_95 : Mixed 7561 7562 := r7561
private theorem h95_96 : Mixed 7562 7573 := g7561
private theorem h94_96 : Mixed 7561 7573 := mixed_join (b:=7562) h94_95 h95_96
private theorem h93_96 : Mixed 7560 7573 := mixed_join (b:=7561) h93_94 h94_96
private theorem h90_96 : Mixed 7549 7573 := mixed_join (b:=7560) h90_93 h93_96
private theorem h84_96 : Mixed 7537 7573 := mixed_join (b:=7549) h84_90 h90_96
private theorem h72_96 : Mixed 7489 7573 := mixed_join (b:=7537) h72_84 h84_96
private theorem h48_96 : Mixed 7351 7573 := mixed_join (b:=7489) h48_72 h72_96
private theorem h0_96 : Mixed 7127 7573 := mixed_join (b:=7351) h0_48 h48_96
public theorem rows : Mixed 7127 7573 := h0_96
end ButheNumeric.Rect.RectGroup020
