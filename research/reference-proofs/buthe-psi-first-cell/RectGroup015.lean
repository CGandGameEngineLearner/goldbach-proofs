module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup015
private theorem s5077x0_1 : Sum (candidate 5077) 1 192 1341 := checked (by decide +kernel)
private theorem s5077x1_2 : Sum (candidate 5077) 193 192 (-4843) := checked (by decide +kernel)
private theorem s5077x0_2 : Sum (candidate 5077) 1 384 (-3502) := join (a:=1) (n:=192) (m:=192) (z:=1341) (w:=(-4843)) s5077x0_1 s5077x1_2
private theorem s5077x2_3 : Sum (candidate 5077) 385 192 (-1452) := checked (by decide +kernel)
private theorem s5077x3_4 : Sum (candidate 5077) 577 8 (-1480) := checked (by decide +kernel)
private theorem s5077x2_4 : Sum (candidate 5077) 385 200 (-2932) := join (a:=385) (n:=192) (m:=8) (z:=(-1452)) (w:=(-1480)) s5077x2_3 s5077x3_4
private theorem s5077x0_4 : Sum (candidate 5077) 1 584 (-6434) := join (a:=1) (n:=384) (m:=200) (z:=(-3502)) (w:=(-2932)) s5077x0_2 s5077x2_4
private theorem p5077x0_1 : Sum (page 5077) 0 32 181438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5077x1_2 : Sum (page 5077) 32 32 (-146222) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5077x0_2 : Sum (page 5077) 0 64 35216 := join (a:=0) (n:=32) (m:=32) (z:=181438) (w:=(-146222)) p5077x0_1 p5077x1_2
private theorem p5077x2_3 : Sum (page 5077) 64 32 (-186767) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5077x3_4 : Sum (page 5077) 96 32 132495 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5077x4_5 : Sum (page 5077) 128 32 19643 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5077x3_5 : Sum (page 5077) 96 64 152138 := join (a:=96) (n:=32) (m:=32) (z:=132495) (w:=19643) p5077x3_4 p5077x4_5
private theorem p5077x2_5 : Sum (page 5077) 64 96 (-34629) := join (a:=64) (n:=32) (m:=64) (z:=(-186767)) (w:=152138) p5077x2_3 p5077x3_5
private theorem p5077x0_5 : Sum (page 5077) 0 160 587 := join (a:=0) (n:=64) (m:=96) (z:=35216) (w:=(-34629)) p5077x0_2 p5077x2_5
private theorem p5077x5_6 : Sum (page 5077) 160 32 6391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5077x6_7 : Sum (page 5077) 192 32 (-86274) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5077x7_8 : Sum (page 5077) 224 32 95196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5077x6_8 : Sum (page 5077) 192 64 8922 := join (a:=192) (n:=32) (m:=32) (z:=(-86274)) (w:=95196) p5077x6_7 p5077x7_8
private theorem p5077x5_8 : Sum (page 5077) 160 96 15313 := join (a:=160) (n:=32) (m:=64) (z:=6391) (w:=8922) p5077x5_6 p5077x6_8
private theorem p5077x8_9 : Sum (page 5077) 256 32 77295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5077x9_10 : Sum (page 5077) 288 32 (-137101) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5077x10_11 : Sum (page 5077) 320 9 (-53611) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5077x9_11 : Sum (page 5077) 288 41 (-190712) := join (a:=288) (n:=32) (m:=9) (z:=(-137101)) (w:=(-53611)) p5077x9_10 p5077x10_11
private theorem p5077x8_11 : Sum (page 5077) 256 73 (-113417) := join (a:=256) (n:=32) (m:=41) (z:=77295) (w:=(-190712)) p5077x8_9 p5077x9_11
private theorem p5077x5_11 : Sum (page 5077) 160 169 (-98104) := join (a:=160) (n:=96) (m:=73) (z:=15313) (w:=(-113417)) p5077x5_8 p5077x8_11
private theorem p5077x0_11 : Sum (page 5077) 0 329 (-97517) := join (a:=0) (n:=160) (m:=169) (z:=587) (w:=(-98104)) p5077x0_5 p5077x5_11
private theorem r5077 : Mixed 5077 5078 := rect_one (certify (K:=584) (blocks:=329) (s:=(-6434)) (t:=(-97517)) (by decide +kernel) s5077x0_4 p5077x0_11 (by decide +kernel))
private theorem g5077 : Mixed 5078 5081 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s5081x0_1 : Sum (candidate 5081) 1 192 1745 := checked (by decide +kernel)
private theorem s5081x1_2 : Sum (candidate 5081) 193 192 (-4663) := checked (by decide +kernel)
private theorem s5081x0_2 : Sum (candidate 5081) 1 384 (-2918) := join (a:=1) (n:=192) (m:=192) (z:=1745) (w:=(-4663)) s5081x0_1 s5081x1_2
private theorem s5081x2_3 : Sum (candidate 5081) 385 192 (-1864) := checked (by decide +kernel)
private theorem s5081x3_4 : Sum (candidate 5081) 577 8 (-1489) := checked (by decide +kernel)
private theorem s5081x2_4 : Sum (candidate 5081) 385 200 (-3353) := join (a:=385) (n:=192) (m:=8) (z:=(-1864)) (w:=(-1489)) s5081x2_3 s5081x3_4
private theorem s5081x0_4 : Sum (candidate 5081) 1 584 (-6271) := join (a:=1) (n:=384) (m:=200) (z:=(-2918)) (w:=(-3353)) s5081x0_2 s5081x2_4
private theorem p5081x0_1 : Sum (page 5081) 0 32 181287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5081x1_2 : Sum (page 5081) 32 32 (-146138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5081x0_2 : Sum (page 5081) 0 64 35149 := join (a:=0) (n:=32) (m:=32) (z:=181287) (w:=(-146138)) p5081x0_1 p5081x1_2
private theorem p5081x2_3 : Sum (page 5081) 64 32 (-186620) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5081x3_4 : Sum (page 5081) 96 32 132327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5081x4_5 : Sum (page 5081) 128 32 19617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5081x3_5 : Sum (page 5081) 96 64 151944 := join (a:=96) (n:=32) (m:=32) (z:=132327) (w:=19617) p5081x3_4 p5081x4_5
private theorem p5081x2_5 : Sum (page 5081) 64 96 (-34676) := join (a:=64) (n:=32) (m:=64) (z:=(-186620)) (w:=151944) p5081x2_3 p5081x3_5
private theorem p5081x0_5 : Sum (page 5081) 0 160 473 := join (a:=0) (n:=64) (m:=96) (z:=35149) (w:=(-34676)) p5081x0_2 p5081x2_5
private theorem p5081x5_6 : Sum (page 5081) 160 32 6337 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5081x6_7 : Sum (page 5081) 192 32 (-86166) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5081x7_8 : Sum (page 5081) 224 32 95201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5081x6_8 : Sum (page 5081) 192 64 9035 := join (a:=192) (n:=32) (m:=32) (z:=(-86166)) (w:=95201) p5081x6_7 p5081x7_8
private theorem p5081x5_8 : Sum (page 5081) 160 96 15372 := join (a:=160) (n:=32) (m:=64) (z:=6337) (w:=9035) p5081x5_6 p5081x6_8
private theorem p5081x8_9 : Sum (page 5081) 256 32 77179 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5081x9_10 : Sum (page 5081) 288 32 (-137115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5081x10_11 : Sum (page 5081) 320 9 (-53589) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5081x9_11 : Sum (page 5081) 288 41 (-190704) := join (a:=288) (n:=32) (m:=9) (z:=(-137115)) (w:=(-53589)) p5081x9_10 p5081x10_11
private theorem p5081x8_11 : Sum (page 5081) 256 73 (-113525) := join (a:=256) (n:=32) (m:=41) (z:=77179) (w:=(-190704)) p5081x8_9 p5081x9_11
private theorem p5081x5_11 : Sum (page 5081) 160 169 (-98153) := join (a:=160) (n:=96) (m:=73) (z:=15372) (w:=(-113525)) p5081x5_8 p5081x8_11
private theorem p5081x0_11 : Sum (page 5081) 0 329 (-97680) := join (a:=0) (n:=160) (m:=169) (z:=473) (w:=(-98153)) p5081x0_5 p5081x5_11
private theorem r5081 : Mixed 5081 5082 := rect_one (certify (K:=584) (blocks:=329) (s:=(-6271)) (t:=(-97680)) (by decide +kernel) s5081x0_4 p5081x0_11 (by decide +kernel))
private theorem g5081 : Mixed 5082 5087 := from_sparse (skip_interval (n:=5) (w:=0x2048101a02) (by decide +kernel))
private theorem s5087x0_1 : Sum (candidate 5087) 1 192 1467 := checked (by decide +kernel)
private theorem s5087x1_2 : Sum (candidate 5087) 193 192 (-5060) := checked (by decide +kernel)
private theorem s5087x0_2 : Sum (candidate 5087) 1 384 (-3593) := join (a:=1) (n:=192) (m:=192) (z:=1467) (w:=(-5060)) s5087x0_1 s5087x1_2
private theorem s5087x2_3 : Sum (candidate 5087) 385 192 (-1684) := checked (by decide +kernel)
private theorem s5087x3_4 : Sum (candidate 5087) 577 7 (-1315) := checked (by decide +kernel)
private theorem s5087x2_4 : Sum (candidate 5087) 385 199 (-2999) := join (a:=385) (n:=192) (m:=7) (z:=(-1684)) (w:=(-1315)) s5087x2_3 s5087x3_4
private theorem s5087x0_4 : Sum (candidate 5087) 1 583 (-6592) := join (a:=1) (n:=384) (m:=199) (z:=(-3593)) (w:=(-2999)) s5087x0_2 s5087x2_4
private theorem p5087x0_1 : Sum (page 5087) 0 32 181070 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5087x1_2 : Sum (page 5087) 32 32 (-145886) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5087x0_2 : Sum (page 5087) 0 64 35184 := join (a:=0) (n:=32) (m:=32) (z:=181070) (w:=(-145886)) p5087x0_1 p5087x1_2
private theorem p5087x2_3 : Sum (page 5087) 64 32 (-186411) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5087x3_4 : Sum (page 5087) 96 32 132234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5087x4_5 : Sum (page 5087) 128 32 19683 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5087x3_5 : Sum (page 5087) 96 64 151917 := join (a:=96) (n:=32) (m:=32) (z:=132234) (w:=19683) p5087x3_4 p5087x4_5
private theorem p5087x2_5 : Sum (page 5087) 64 96 (-34494) := join (a:=64) (n:=32) (m:=64) (z:=(-186411)) (w:=151917) p5087x2_3 p5087x3_5
private theorem p5087x0_5 : Sum (page 5087) 0 160 690 := join (a:=0) (n:=64) (m:=96) (z:=35184) (w:=(-34494)) p5087x0_2 p5087x2_5
private theorem p5087x5_6 : Sum (page 5087) 160 32 6449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5087x6_7 : Sum (page 5087) 192 32 (-86132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5087x7_8 : Sum (page 5087) 224 32 95048 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5087x6_8 : Sum (page 5087) 192 64 8916 := join (a:=192) (n:=32) (m:=32) (z:=(-86132)) (w:=95048) p5087x6_7 p5087x7_8
private theorem p5087x5_8 : Sum (page 5087) 160 96 15365 := join (a:=160) (n:=32) (m:=64) (z:=6449) (w:=8916) p5087x5_6 p5087x6_8
private theorem p5087x8_9 : Sum (page 5087) 256 32 77139 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5087x9_10 : Sum (page 5087) 288 32 (-136862) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5087x10_11 : Sum (page 5087) 320 9 (-53513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5087x9_11 : Sum (page 5087) 288 41 (-190375) := join (a:=288) (n:=32) (m:=9) (z:=(-136862)) (w:=(-53513)) p5087x9_10 p5087x10_11
private theorem p5087x8_11 : Sum (page 5087) 256 73 (-113236) := join (a:=256) (n:=32) (m:=41) (z:=77139) (w:=(-190375)) p5087x8_9 p5087x9_11
private theorem p5087x5_11 : Sum (page 5087) 160 169 (-97871) := join (a:=160) (n:=96) (m:=73) (z:=15365) (w:=(-113236)) p5087x5_8 p5087x8_11
private theorem p5087x0_11 : Sum (page 5087) 0 329 (-97181) := join (a:=0) (n:=160) (m:=169) (z:=690) (w:=(-97871)) p5087x0_5 p5087x5_11
private theorem r5087 : Mixed 5087 5088 := rect_one (certify (K:=583) (blocks:=329) (s:=(-6592)) (t:=(-97181)) (by decide +kernel) s5087x0_4 p5087x0_11 (by decide +kernel))
private theorem g5087 : Mixed 5088 5099 := from_sparse (skip_interval (n:=11) (w:=0x80608028081604018080e20) (by decide +kernel))
private theorem s5099x0_1 : Sum (candidate 5099) 1 192 1423 := checked (by decide +kernel)
private theorem s5099x1_2 : Sum (candidate 5099) 193 192 (-4644) := checked (by decide +kernel)
private theorem s5099x0_2 : Sum (candidate 5099) 1 384 (-3221) := join (a:=1) (n:=192) (m:=192) (z:=1423) (w:=(-4644)) s5099x0_1 s5099x1_2
private theorem s5099x2_3 : Sum (candidate 5099) 385 192 (-1861) := checked (by decide +kernel)
private theorem s5099x3_4 : Sum (candidate 5099) 577 6 (-1137) := checked (by decide +kernel)
private theorem s5099x2_4 : Sum (candidate 5099) 385 198 (-2998) := join (a:=385) (n:=192) (m:=6) (z:=(-1861)) (w:=(-1137)) s5099x2_3 s5099x3_4
private theorem s5099x0_4 : Sum (candidate 5099) 1 582 (-6219) := join (a:=1) (n:=384) (m:=198) (z:=(-3221)) (w:=(-2998)) s5099x0_2 s5099x2_4
private theorem p5099x0_1 : Sum (page 5099) 0 32 180701 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5099x1_2 : Sum (page 5099) 32 32 (-145600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5099x0_2 : Sum (page 5099) 0 64 35101 := join (a:=0) (n:=32) (m:=32) (z:=180701) (w:=(-145600)) p5099x0_1 p5099x1_2
private theorem p5099x2_3 : Sum (page 5099) 64 32 (-186058) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5099x3_4 : Sum (page 5099) 96 32 131928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5099x4_5 : Sum (page 5099) 128 32 19676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5099x3_5 : Sum (page 5099) 96 64 151604 := join (a:=96) (n:=32) (m:=32) (z:=131928) (w:=19676) p5099x3_4 p5099x4_5
private theorem p5099x2_5 : Sum (page 5099) 64 96 (-34454) := join (a:=64) (n:=32) (m:=64) (z:=(-186058)) (w:=151604) p5099x2_3 p5099x3_5
private theorem p5099x0_5 : Sum (page 5099) 0 160 647 := join (a:=0) (n:=64) (m:=96) (z:=35101) (w:=(-34454)) p5099x0_2 p5099x2_5
private theorem p5099x5_6 : Sum (page 5099) 160 32 6294 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5099x6_7 : Sum (page 5099) 192 32 (-86027) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5099x7_8 : Sum (page 5099) 224 32 94851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5099x6_8 : Sum (page 5099) 192 64 8824 := join (a:=192) (n:=32) (m:=32) (z:=(-86027)) (w:=94851) p5099x6_7 p5099x7_8
private theorem p5099x5_8 : Sum (page 5099) 160 96 15118 := join (a:=160) (n:=32) (m:=64) (z:=6294) (w:=8824) p5099x5_6 p5099x6_8
private theorem p5099x8_9 : Sum (page 5099) 256 32 76875 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5099x9_10 : Sum (page 5099) 288 32 (-136618) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5099x10_11 : Sum (page 5099) 320 9 (-53398) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5099x9_11 : Sum (page 5099) 288 41 (-190016) := join (a:=288) (n:=32) (m:=9) (z:=(-136618)) (w:=(-53398)) p5099x9_10 p5099x10_11
private theorem p5099x8_11 : Sum (page 5099) 256 73 (-113141) := join (a:=256) (n:=32) (m:=41) (z:=76875) (w:=(-190016)) p5099x8_9 p5099x9_11
private theorem p5099x5_11 : Sum (page 5099) 160 169 (-98023) := join (a:=160) (n:=96) (m:=73) (z:=15118) (w:=(-113141)) p5099x5_8 p5099x8_11
private theorem p5099x0_11 : Sum (page 5099) 0 329 (-97376) := join (a:=0) (n:=160) (m:=169) (z:=647) (w:=(-98023)) p5099x0_5 p5099x5_11
private theorem r5099 : Mixed 5099 5100 := rect_one (certify (K:=582) (blocks:=329) (s:=(-6219)) (t:=(-97376)) (by decide +kernel) s5099x0_4 p5099x0_11 (by decide +kernel))
private theorem g5099 : Mixed 5100 5101 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s5101x0_1 : Sum (candidate 5101) 1 192 1321 := checked (by decide +kernel)
private theorem s5101x1_2 : Sum (candidate 5101) 193 192 (-4715) := checked (by decide +kernel)
private theorem s5101x0_2 : Sum (candidate 5101) 1 384 (-3394) := join (a:=1) (n:=192) (m:=192) (z:=1321) (w:=(-4715)) s5101x0_1 s5101x1_2
private theorem s5101x2_3 : Sum (candidate 5101) 385 192 (-2141) := checked (by decide +kernel)
private theorem s5101x3_4 : Sum (candidate 5101) 577 5 (-996) := checked (by decide +kernel)
private theorem s5101x2_4 : Sum (candidate 5101) 385 197 (-3137) := join (a:=385) (n:=192) (m:=5) (z:=(-2141)) (w:=(-996)) s5101x2_3 s5101x3_4
private theorem s5101x0_4 : Sum (candidate 5101) 1 581 (-6531) := join (a:=1) (n:=384) (m:=197) (z:=(-3394)) (w:=(-3137)) s5101x0_2 s5101x2_4
private theorem p5101x0_1 : Sum (page 5101) 0 32 180579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5101x1_2 : Sum (page 5101) 32 32 (-145532) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5101x0_2 : Sum (page 5101) 0 64 35047 := join (a:=0) (n:=32) (m:=32) (z:=180579) (w:=(-145532)) p5101x0_1 p5101x1_2
private theorem p5101x2_3 : Sum (page 5101) 64 32 (-185947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5101x3_4 : Sum (page 5101) 96 32 131893 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5101x4_5 : Sum (page 5101) 128 32 19491 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5101x3_5 : Sum (page 5101) 96 64 151384 := join (a:=96) (n:=32) (m:=32) (z:=131893) (w:=19491) p5101x3_4 p5101x4_5
private theorem p5101x2_5 : Sum (page 5101) 64 96 (-34563) := join (a:=64) (n:=32) (m:=64) (z:=(-185947)) (w:=151384) p5101x2_3 p5101x3_5
private theorem p5101x0_5 : Sum (page 5101) 0 160 484 := join (a:=0) (n:=64) (m:=96) (z:=35047) (w:=(-34563)) p5101x0_2 p5101x2_5
private theorem p5101x5_6 : Sum (page 5101) 160 32 6444 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5101x6_7 : Sum (page 5101) 192 32 (-85783) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5101x7_8 : Sum (page 5101) 224 32 94825 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5101x6_8 : Sum (page 5101) 192 64 9042 := join (a:=192) (n:=32) (m:=32) (z:=(-85783)) (w:=94825) p5101x6_7 p5101x7_8
private theorem p5101x5_8 : Sum (page 5101) 160 96 15486 := join (a:=160) (n:=32) (m:=64) (z:=6444) (w:=9042) p5101x5_6 p5101x6_8
private theorem p5101x8_9 : Sum (page 5101) 256 32 76938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5101x9_10 : Sum (page 5101) 288 32 (-136428) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5101x10_11 : Sum (page 5101) 320 9 (-53366) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5101x9_11 : Sum (page 5101) 288 41 (-189794) := join (a:=288) (n:=32) (m:=9) (z:=(-136428)) (w:=(-53366)) p5101x9_10 p5101x10_11
private theorem p5101x8_11 : Sum (page 5101) 256 73 (-112856) := join (a:=256) (n:=32) (m:=41) (z:=76938) (w:=(-189794)) p5101x8_9 p5101x9_11
private theorem p5101x5_11 : Sum (page 5101) 160 169 (-97370) := join (a:=160) (n:=96) (m:=73) (z:=15486) (w:=(-112856)) p5101x5_8 p5101x8_11
private theorem p5101x0_11 : Sum (page 5101) 0 329 (-96886) := join (a:=0) (n:=160) (m:=169) (z:=484) (w:=(-97370)) p5101x0_5 p5101x5_11
private theorem r5101 : Mixed 5101 5102 := rect_one (certify (K:=581) (blocks:=329) (s:=(-6531)) (t:=(-96886)) (by decide +kernel) s5101x0_4 p5101x0_11 (by decide +kernel))
private theorem g5101 : Mixed 5102 5107 := from_sparse (skip_interval (n:=5) (w:=0x2028400e02) (by decide +kernel))
private theorem s5107x0_1 : Sum (candidate 5107) 1 192 1673 := checked (by decide +kernel)
private theorem s5107x1_2 : Sum (candidate 5107) 193 192 (-5060) := checked (by decide +kernel)
private theorem s5107x0_2 : Sum (candidate 5107) 1 384 (-3387) := join (a:=1) (n:=192) (m:=192) (z:=1673) (w:=(-5060)) s5107x0_1 s5107x1_2
private theorem s5107x2_3 : Sum (candidate 5107) 385 192 (-2071) := checked (by decide +kernel)
private theorem s5107x3_4 : Sum (candidate 5107) 577 6 (-1151) := checked (by decide +kernel)
private theorem s5107x2_4 : Sum (candidate 5107) 385 198 (-3222) := join (a:=385) (n:=192) (m:=6) (z:=(-2071)) (w:=(-1151)) s5107x2_3 s5107x3_4
private theorem s5107x0_4 : Sum (candidate 5107) 1 582 (-6609) := join (a:=1) (n:=384) (m:=198) (z:=(-3387)) (w:=(-3222)) s5107x0_2 s5107x2_4
private theorem p5107x0_1 : Sum (page 5107) 0 32 180397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5107x1_2 : Sum (page 5107) 32 32 (-145329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5107x0_2 : Sum (page 5107) 0 64 35068 := join (a:=0) (n:=32) (m:=32) (z:=180397) (w:=(-145329)) p5107x0_1 p5107x1_2
private theorem p5107x2_3 : Sum (page 5107) 64 32 (-185738) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5107x3_4 : Sum (page 5107) 96 32 131689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5107x4_5 : Sum (page 5107) 128 32 19608 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5107x3_5 : Sum (page 5107) 96 64 151297 := join (a:=96) (n:=32) (m:=32) (z:=131689) (w:=19608) p5107x3_4 p5107x4_5
private theorem p5107x2_5 : Sum (page 5107) 64 96 (-34441) := join (a:=64) (n:=32) (m:=64) (z:=(-185738)) (w:=151297) p5107x2_3 p5107x3_5
private theorem p5107x0_5 : Sum (page 5107) 0 160 627 := join (a:=0) (n:=64) (m:=96) (z:=35068) (w:=(-34441)) p5107x0_2 p5107x2_5
private theorem p5107x5_6 : Sum (page 5107) 160 32 6306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5107x6_7 : Sum (page 5107) 192 32 (-85648) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5107x7_8 : Sum (page 5107) 224 32 94672 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5107x6_8 : Sum (page 5107) 192 64 9024 := join (a:=192) (n:=32) (m:=32) (z:=(-85648)) (w:=94672) p5107x6_7 p5107x7_8
private theorem p5107x5_8 : Sum (page 5107) 160 96 15330 := join (a:=160) (n:=32) (m:=64) (z:=6306) (w:=9024) p5107x5_6 p5107x6_8
private theorem p5107x8_9 : Sum (page 5107) 256 32 76811 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5107x9_10 : Sum (page 5107) 288 32 (-136426) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5107x10_11 : Sum (page 5107) 320 8 (-34122) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5107x9_11 : Sum (page 5107) 288 40 (-170548) := join (a:=288) (n:=32) (m:=8) (z:=(-136426)) (w:=(-34122)) p5107x9_10 p5107x10_11
private theorem p5107x8_11 : Sum (page 5107) 256 72 (-93737) := join (a:=256) (n:=32) (m:=40) (z:=76811) (w:=(-170548)) p5107x8_9 p5107x9_11
private theorem p5107x5_11 : Sum (page 5107) 160 168 (-78407) := join (a:=160) (n:=96) (m:=72) (z:=15330) (w:=(-93737)) p5107x5_8 p5107x8_11
private theorem p5107x0_11 : Sum (page 5107) 0 328 (-77780) := join (a:=0) (n:=160) (m:=168) (z:=627) (w:=(-78407)) p5107x0_5 p5107x5_11
private theorem r5107 : Mixed 5107 5108 := rect_one (certify (K:=582) (blocks:=328) (s:=(-6609)) (t:=(-77780)) (by decide +kernel) s5107x0_4 p5107x0_11 (by decide +kernel))
private theorem g5107 : Mixed 5108 5113 := from_sparse (skip_interval (n:=5) (w:=0x8098080604) (by decide +kernel))
private theorem s5113x0_1 : Sum (candidate 5113) 1 192 1890 := checked (by decide +kernel)
private theorem s5113x1_2 : Sum (candidate 5113) 193 192 (-5196) := checked (by decide +kernel)
private theorem s5113x0_2 : Sum (candidate 5113) 1 384 (-3306) := join (a:=1) (n:=192) (m:=192) (z:=1890) (w:=(-5196)) s5113x0_1 s5113x1_2
private theorem s5113x2_3 : Sum (candidate 5113) 385 192 (-2148) := checked (by decide +kernel)
private theorem s5113x3_4 : Sum (candidate 5113) 577 6 (-1115) := checked (by decide +kernel)
private theorem s5113x2_4 : Sum (candidate 5113) 385 198 (-3263) := join (a:=385) (n:=192) (m:=6) (z:=(-2148)) (w:=(-1115)) s5113x2_3 s5113x3_4
private theorem s5113x0_4 : Sum (candidate 5113) 1 582 (-6569) := join (a:=1) (n:=384) (m:=198) (z:=(-3306)) (w:=(-3263)) s5113x0_2 s5113x2_4
private theorem p5113x0_1 : Sum (page 5113) 0 32 180151 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5113x1_2 : Sum (page 5113) 32 32 (-145133) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5113x0_2 : Sum (page 5113) 0 64 35018 := join (a:=0) (n:=32) (m:=32) (z:=180151) (w:=(-145133)) p5113x0_1 p5113x1_2
private theorem p5113x2_3 : Sum (page 5113) 64 32 (-185391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5113x3_4 : Sum (page 5113) 96 32 131515 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5113x4_5 : Sum (page 5113) 128 32 19531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5113x3_5 : Sum (page 5113) 96 64 151046 := join (a:=96) (n:=32) (m:=32) (z:=131515) (w:=19531) p5113x3_4 p5113x4_5
private theorem p5113x2_5 : Sum (page 5113) 64 96 (-34345) := join (a:=64) (n:=32) (m:=64) (z:=(-185391)) (w:=151046) p5113x2_3 p5113x3_5
private theorem p5113x0_5 : Sum (page 5113) 0 160 673 := join (a:=0) (n:=64) (m:=96) (z:=35018) (w:=(-34345)) p5113x0_2 p5113x2_5
private theorem p5113x5_6 : Sum (page 5113) 160 32 6327 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5113x6_7 : Sum (page 5113) 192 32 (-85601) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5113x7_8 : Sum (page 5113) 224 32 94503 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5113x6_8 : Sum (page 5113) 192 64 8902 := join (a:=192) (n:=32) (m:=32) (z:=(-85601)) (w:=94503) p5113x6_7 p5113x7_8
private theorem p5113x5_8 : Sum (page 5113) 160 96 15229 := join (a:=160) (n:=32) (m:=64) (z:=6327) (w:=8902) p5113x5_6 p5113x6_8
private theorem p5113x8_9 : Sum (page 5113) 256 32 76651 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5113x9_10 : Sum (page 5113) 288 32 (-136281) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5113x10_11 : Sum (page 5113) 320 8 (-34092) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5113x9_11 : Sum (page 5113) 288 40 (-170373) := join (a:=288) (n:=32) (m:=8) (z:=(-136281)) (w:=(-34092)) p5113x9_10 p5113x10_11
private theorem p5113x8_11 : Sum (page 5113) 256 72 (-93722) := join (a:=256) (n:=32) (m:=40) (z:=76651) (w:=(-170373)) p5113x8_9 p5113x9_11
private theorem p5113x5_11 : Sum (page 5113) 160 168 (-78493) := join (a:=160) (n:=96) (m:=72) (z:=15229) (w:=(-93722)) p5113x5_8 p5113x8_11
private theorem p5113x0_11 : Sum (page 5113) 0 328 (-77820) := join (a:=0) (n:=160) (m:=168) (z:=673) (w:=(-78493)) p5113x0_5 p5113x5_11
private theorem r5113 : Mixed 5113 5114 := rect_one (certify (K:=582) (blocks:=328) (s:=(-6569)) (t:=(-77820)) (by decide +kernel) s5113x0_4 p5113x0_11 (by decide +kernel))
private theorem g5113 : Mixed 5114 5119 := from_sparse (skip_interval (n:=5) (w:=0x2038100602) (by decide +kernel))
private theorem s5119x0_1 : Sum (candidate 5119) 1 192 1721 := checked (by decide +kernel)
private theorem s5119x1_2 : Sum (candidate 5119) 193 192 (-4977) := checked (by decide +kernel)
private theorem s5119x0_2 : Sum (candidate 5119) 1 384 (-3256) := join (a:=1) (n:=192) (m:=192) (z:=1721) (w:=(-4977)) s5119x0_1 s5119x1_2
private theorem s5119x2_3 : Sum (candidate 5119) 385 192 (-2337) := checked (by decide +kernel)
private theorem s5119x3_4 : Sum (candidate 5119) 577 5 (-969) := checked (by decide +kernel)
private theorem s5119x2_4 : Sum (candidate 5119) 385 197 (-3306) := join (a:=385) (n:=192) (m:=5) (z:=(-2337)) (w:=(-969)) s5119x2_3 s5119x3_4
private theorem s5119x0_4 : Sum (candidate 5119) 1 581 (-6562) := join (a:=1) (n:=384) (m:=197) (z:=(-3256)) (w:=(-3306)) s5119x0_2 s5119x2_4
private theorem p5119x0_1 : Sum (page 5119) 0 32 179915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5119x1_2 : Sum (page 5119) 32 32 (-145047) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5119x0_2 : Sum (page 5119) 0 64 34868 := join (a:=0) (n:=32) (m:=32) (z:=179915) (w:=(-145047)) p5119x0_1 p5119x1_2
private theorem p5119x2_3 : Sum (page 5119) 64 32 (-185268) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5119x3_4 : Sum (page 5119) 96 32 131421 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5119x4_5 : Sum (page 5119) 128 32 19456 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5119x3_5 : Sum (page 5119) 96 64 150877 := join (a:=96) (n:=32) (m:=32) (z:=131421) (w:=19456) p5119x3_4 p5119x4_5
private theorem p5119x2_5 : Sum (page 5119) 64 96 (-34391) := join (a:=64) (n:=32) (m:=64) (z:=(-185268)) (w:=150877) p5119x2_3 p5119x3_5
private theorem p5119x0_5 : Sum (page 5119) 0 160 477 := join (a:=0) (n:=64) (m:=96) (z:=34868) (w:=(-34391)) p5119x0_2 p5119x2_5
private theorem p5119x5_6 : Sum (page 5119) 160 32 6345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5119x6_7 : Sum (page 5119) 192 32 (-85575) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5119x7_8 : Sum (page 5119) 224 32 94406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5119x6_8 : Sum (page 5119) 192 64 8831 := join (a:=192) (n:=32) (m:=32) (z:=(-85575)) (w:=94406) p5119x6_7 p5119x7_8
private theorem p5119x5_8 : Sum (page 5119) 160 96 15176 := join (a:=160) (n:=32) (m:=64) (z:=6345) (w:=8831) p5119x5_6 p5119x6_8
private theorem p5119x8_9 : Sum (page 5119) 256 32 76655 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5119x9_10 : Sum (page 5119) 288 32 (-135977) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5119x10_11 : Sum (page 5119) 320 8 (-34013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5119x9_11 : Sum (page 5119) 288 40 (-169990) := join (a:=288) (n:=32) (m:=8) (z:=(-135977)) (w:=(-34013)) p5119x9_10 p5119x10_11
private theorem p5119x8_11 : Sum (page 5119) 256 72 (-93335) := join (a:=256) (n:=32) (m:=40) (z:=76655) (w:=(-169990)) p5119x8_9 p5119x9_11
private theorem p5119x5_11 : Sum (page 5119) 160 168 (-78159) := join (a:=160) (n:=96) (m:=72) (z:=15176) (w:=(-93335)) p5119x5_8 p5119x8_11
private theorem p5119x0_11 : Sum (page 5119) 0 328 (-77682) := join (a:=0) (n:=160) (m:=168) (z:=477) (w:=(-78159)) p5119x0_5 p5119x5_11
private theorem r5119 : Mixed 5119 5120 := rect_one (certify (K:=581) (blocks:=328) (s:=(-6562)) (t:=(-77682)) (by decide +kernel) s5119x0_4 p5119x0_11 (by decide +kernel))
private theorem g5119 : Mixed 5120 5147 := from_sparse (skip_interval (n:=27) (w:=0x80608128086a04048081610028080604038082e08018085204178081205) (by decide +kernel))
private theorem s5147x0_1 : Sum (candidate 5147) 1 192 1741 := checked (by decide +kernel)
private theorem s5147x1_2 : Sum (candidate 5147) 193 192 (-5272) := checked (by decide +kernel)
private theorem s5147x0_2 : Sum (candidate 5147) 1 384 (-3531) := join (a:=1) (n:=192) (m:=192) (z:=1741) (w:=(-5272)) s5147x0_1 s5147x1_2
private theorem s5147x2_3 : Sum (candidate 5147) 385 192 (-2809) := checked (by decide +kernel)
private theorem s5147x3_4 : Sum (candidate 5147) 577 4 (-580) := checked (by decide +kernel)
private theorem s5147x2_4 : Sum (candidate 5147) 385 196 (-3389) := join (a:=385) (n:=192) (m:=4) (z:=(-2809)) (w:=(-580)) s5147x2_3 s5147x3_4
private theorem s5147x0_4 : Sum (candidate 5147) 1 580 (-6920) := join (a:=1) (n:=384) (m:=196) (z:=(-3531)) (w:=(-3389)) s5147x0_2 s5147x2_4
private theorem p5147x0_1 : Sum (page 5147) 0 32 178956 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5147x1_2 : Sum (page 5147) 32 32 (-144199) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5147x0_2 : Sum (page 5147) 0 64 34757 := join (a:=0) (n:=32) (m:=32) (z:=178956) (w:=(-144199)) p5147x0_1 p5147x1_2
private theorem p5147x2_3 : Sum (page 5147) 64 32 (-184250) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5147x3_4 : Sum (page 5147) 96 32 130652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5147x4_5 : Sum (page 5147) 128 32 19443 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5147x3_5 : Sum (page 5147) 96 64 150095 := join (a:=96) (n:=32) (m:=32) (z:=130652) (w:=19443) p5147x3_4 p5147x4_5
private theorem p5147x2_5 : Sum (page 5147) 64 96 (-34155) := join (a:=64) (n:=32) (m:=64) (z:=(-184250)) (w:=150095) p5147x2_3 p5147x3_5
private theorem p5147x0_5 : Sum (page 5147) 0 160 602 := join (a:=0) (n:=64) (m:=96) (z:=34757) (w:=(-34155)) p5147x0_2 p5147x2_5
private theorem p5147x5_6 : Sum (page 5147) 160 32 6306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5147x6_7 : Sum (page 5147) 192 32 (-85103) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5147x7_8 : Sum (page 5147) 224 32 94016 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5147x6_8 : Sum (page 5147) 192 64 8913 := join (a:=192) (n:=32) (m:=32) (z:=(-85103)) (w:=94016) p5147x6_7 p5147x7_8
private theorem p5147x5_8 : Sum (page 5147) 160 96 15219 := join (a:=160) (n:=32) (m:=64) (z:=6306) (w:=8913) p5147x5_6 p5147x6_8
private theorem p5147x8_9 : Sum (page 5147) 256 32 76248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5147x9_10 : Sum (page 5147) 288 32 (-135370) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5147x10_11 : Sum (page 5147) 320 7 (-23438) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5147x9_11 : Sum (page 5147) 288 39 (-158808) := join (a:=288) (n:=32) (m:=7) (z:=(-135370)) (w:=(-23438)) p5147x9_10 p5147x10_11
private theorem p5147x8_11 : Sum (page 5147) 256 71 (-82560) := join (a:=256) (n:=32) (m:=39) (z:=76248) (w:=(-158808)) p5147x8_9 p5147x9_11
private theorem p5147x5_11 : Sum (page 5147) 160 167 (-67341) := join (a:=160) (n:=96) (m:=71) (z:=15219) (w:=(-82560)) p5147x5_8 p5147x8_11
private theorem p5147x0_11 : Sum (page 5147) 0 327 (-66739) := join (a:=0) (n:=160) (m:=167) (z:=602) (w:=(-67341)) p5147x0_5 p5147x5_11
private theorem r5147 : Mixed 5147 5148 := rect_one (certify (K:=580) (blocks:=327) (s:=(-6920)) (t:=(-66739)) (by decide +kernel) s5147x0_4 p5147x0_11 (by decide +kernel))
private theorem g5147 : Mixed 5148 5153 := from_sparse (skip_interval (n:=5) (w:=0x20018082604) (by decide +kernel))
private theorem s5153x0_1 : Sum (candidate 5153) 1 192 2008 := checked (by decide +kernel)
private theorem s5153x1_2 : Sum (candidate 5153) 193 192 (-5771) := checked (by decide +kernel)
private theorem s5153x0_2 : Sum (candidate 5153) 1 384 (-3763) := join (a:=1) (n:=192) (m:=192) (z:=2008) (w:=(-5771)) s5153x0_1 s5153x1_2
private theorem s5153x2_3 : Sum (candidate 5153) 385 192 (-2731) := checked (by decide +kernel)
private theorem s5153x3_4 : Sum (candidate 5153) 577 3 (-458) := checked (by decide +kernel)
private theorem s5153x2_4 : Sum (candidate 5153) 385 195 (-3189) := join (a:=385) (n:=192) (m:=3) (z:=(-2731)) (w:=(-458)) s5153x2_3 s5153x3_4
private theorem s5153x0_4 : Sum (candidate 5153) 1 579 (-6952) := join (a:=1) (n:=384) (m:=195) (z:=(-3763)) (w:=(-3189)) s5153x0_2 s5153x2_4
private theorem p5153x0_1 : Sum (page 5153) 0 32 178778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5153x1_2 : Sum (page 5153) 32 32 (-144025) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5153x0_2 : Sum (page 5153) 0 64 34753 := join (a:=0) (n:=32) (m:=32) (z:=178778) (w:=(-144025)) p5153x0_1 p5153x1_2
private theorem p5153x2_3 : Sum (page 5153) 64 32 (-184032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5153x3_4 : Sum (page 5153) 96 32 130469 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5153x4_5 : Sum (page 5153) 128 32 19300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5153x3_5 : Sum (page 5153) 96 64 149769 := join (a:=96) (n:=32) (m:=32) (z:=130469) (w:=19300) p5153x3_4 p5153x4_5
private theorem p5153x2_5 : Sum (page 5153) 64 96 (-34263) := join (a:=64) (n:=32) (m:=64) (z:=(-184032)) (w:=149769) p5153x2_3 p5153x3_5
private theorem p5153x0_5 : Sum (page 5153) 0 160 490 := join (a:=0) (n:=64) (m:=96) (z:=34753) (w:=(-34263)) p5153x0_2 p5153x2_5
private theorem p5153x5_6 : Sum (page 5153) 160 32 6406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5153x6_7 : Sum (page 5153) 192 32 (-84987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5153x7_8 : Sum (page 5153) 224 32 93879 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5153x6_8 : Sum (page 5153) 192 64 8892 := join (a:=192) (n:=32) (m:=32) (z:=(-84987)) (w:=93879) p5153x6_7 p5153x7_8
private theorem p5153x5_8 : Sum (page 5153) 160 96 15298 := join (a:=160) (n:=32) (m:=64) (z:=6406) (w:=8892) p5153x5_6 p5153x6_8
private theorem p5153x8_9 : Sum (page 5153) 256 32 76168 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5153x9_10 : Sum (page 5153) 288 32 (-135159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5153x10_11 : Sum (page 5153) 320 7 (-23377) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5153x9_11 : Sum (page 5153) 288 39 (-158536) := join (a:=288) (n:=32) (m:=7) (z:=(-135159)) (w:=(-23377)) p5153x9_10 p5153x10_11
private theorem p5153x8_11 : Sum (page 5153) 256 71 (-82368) := join (a:=256) (n:=32) (m:=39) (z:=76168) (w:=(-158536)) p5153x8_9 p5153x9_11
private theorem p5153x5_11 : Sum (page 5153) 160 167 (-67070) := join (a:=160) (n:=96) (m:=71) (z:=15298) (w:=(-82368)) p5153x5_8 p5153x8_11
private theorem p5153x0_11 : Sum (page 5153) 0 327 (-66580) := join (a:=0) (n:=160) (m:=167) (z:=490) (w:=(-67070)) p5153x0_5 p5153x5_11
private theorem r5153 : Mixed 5153 5154 := rect_one (certify (K:=579) (blocks:=327) (s:=(-6952)) (t:=(-66580)) (by decide +kernel) s5153x0_4 p5153x0_11 (by decide +kernel))
private theorem g5153 : Mixed 5154 5167 := from_sparse (skip_interval (n:=13) (w:=0x2028100602068200e020d8100a02) (by decide +kernel))
private theorem s5167x0_1 : Sum (candidate 5167) 1 192 1851 := checked (by decide +kernel)
private theorem s5167x1_2 : Sum (candidate 5167) 193 192 (-5569) := checked (by decide +kernel)
private theorem s5167x0_2 : Sum (candidate 5167) 1 384 (-3718) := join (a:=1) (n:=192) (m:=192) (z:=1851) (w:=(-5569)) s5167x0_1 s5167x1_2
private theorem s5167x2_3 : Sum (candidate 5167) 385 192 (-3138) := checked (by decide +kernel)
private theorem s5167x3_4 : Sum (candidate 5167) 577 1 (-131) := checked (by decide +kernel)
private theorem s5167x2_4 : Sum (candidate 5167) 385 193 (-3269) := join (a:=385) (n:=192) (m:=1) (z:=(-3138)) (w:=(-131)) s5167x2_3 s5167x3_4
private theorem s5167x0_4 : Sum (candidate 5167) 1 577 (-6987) := join (a:=1) (n:=384) (m:=193) (z:=(-3718)) (w:=(-3269)) s5167x0_2 s5167x2_4
private theorem p5167x0_1 : Sum (page 5167) 0 32 178246 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5167x1_2 : Sum (page 5167) 32 32 (-143632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5167x0_2 : Sum (page 5167) 0 64 34614 := join (a:=0) (n:=32) (m:=32) (z:=178246) (w:=(-143632)) p5167x0_1 p5167x1_2
private theorem p5167x2_3 : Sum (page 5167) 64 32 (-183534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5167x3_4 : Sum (page 5167) 96 32 130213 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5167x4_5 : Sum (page 5167) 128 32 19370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5167x3_5 : Sum (page 5167) 96 64 149583 := join (a:=96) (n:=32) (m:=32) (z:=130213) (w:=19370) p5167x3_4 p5167x4_5
private theorem p5167x2_5 : Sum (page 5167) 64 96 (-33951) := join (a:=64) (n:=32) (m:=64) (z:=(-183534)) (w:=149583) p5167x2_3 p5167x3_5
private theorem p5167x0_5 : Sum (page 5167) 0 160 663 := join (a:=0) (n:=64) (m:=96) (z:=34614) (w:=(-33951)) p5167x0_2 p5167x2_5
private theorem p5167x5_6 : Sum (page 5167) 160 32 6330 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5167x6_7 : Sum (page 5167) 192 32 (-84788) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5167x7_8 : Sum (page 5167) 224 32 93604 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5167x6_8 : Sum (page 5167) 192 64 8816 := join (a:=192) (n:=32) (m:=32) (z:=(-84788)) (w:=93604) p5167x6_7 p5167x7_8
private theorem p5167x5_8 : Sum (page 5167) 160 96 15146 := join (a:=160) (n:=32) (m:=64) (z:=6330) (w:=8816) p5167x5_6 p5167x6_8
private theorem p5167x8_9 : Sum (page 5167) 256 32 75975 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5167x9_10 : Sum (page 5167) 288 32 (-134723) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5167x10_11 : Sum (page 5167) 320 7 (-23352) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5167x9_11 : Sum (page 5167) 288 39 (-158075) := join (a:=288) (n:=32) (m:=7) (z:=(-134723)) (w:=(-23352)) p5167x9_10 p5167x10_11
private theorem p5167x8_11 : Sum (page 5167) 256 71 (-82100) := join (a:=256) (n:=32) (m:=39) (z:=75975) (w:=(-158075)) p5167x8_9 p5167x9_11
private theorem p5167x5_11 : Sum (page 5167) 160 167 (-66954) := join (a:=160) (n:=96) (m:=71) (z:=15146) (w:=(-82100)) p5167x5_8 p5167x8_11
private theorem p5167x0_11 : Sum (page 5167) 0 327 (-66291) := join (a:=0) (n:=160) (m:=167) (z:=663) (w:=(-66954)) p5167x0_5 p5167x5_11
private theorem r5167 : Mixed 5167 5168 := rect_one (certify (K:=577) (blocks:=327) (s:=(-6987)) (t:=(-66291)) (by decide +kernel) s5167x0_4 p5167x0_11 (by decide +kernel))
private theorem g5167 : Mixed 5168 5171 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s5171x0_1 : Sum (candidate 5171) 1 192 2087 := checked (by decide +kernel)
private theorem s5171x1_2 : Sum (candidate 5171) 193 192 (-5767) := checked (by decide +kernel)
private theorem s5171x0_2 : Sum (candidate 5171) 1 384 (-3680) := join (a:=1) (n:=192) (m:=192) (z:=2087) (w:=(-5767)) s5171x0_1 s5171x1_2
private theorem s5171x2_3 : Sum (candidate 5171) 385 192 (-3065) := checked (by decide +kernel)
private theorem s5171x3_4 : Sum (candidate 5171) 577 3 (-394) := checked (by decide +kernel)
private theorem s5171x2_4 : Sum (candidate 5171) 385 195 (-3459) := join (a:=385) (n:=192) (m:=3) (z:=(-3065)) (w:=(-394)) s5171x2_3 s5171x3_4
private theorem s5171x0_4 : Sum (candidate 5171) 1 579 (-7139) := join (a:=1) (n:=384) (m:=195) (z:=(-3680)) (w:=(-3459)) s5171x0_2 s5171x2_4
private theorem p5171x0_1 : Sum (page 5171) 0 32 178131 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5171x1_2 : Sum (page 5171) 32 32 (-143572) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5171x0_2 : Sum (page 5171) 0 64 34559 := join (a:=0) (n:=32) (m:=32) (z:=178131) (w:=(-143572)) p5171x0_1 p5171x1_2
private theorem p5171x2_3 : Sum (page 5171) 64 32 (-183339) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5171x3_4 : Sum (page 5171) 96 32 130124 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5171x4_5 : Sum (page 5171) 128 32 19360 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5171x3_5 : Sum (page 5171) 96 64 149484 := join (a:=96) (n:=32) (m:=32) (z:=130124) (w:=19360) p5171x3_4 p5171x4_5
private theorem p5171x2_5 : Sum (page 5171) 64 96 (-33855) := join (a:=64) (n:=32) (m:=64) (z:=(-183339)) (w:=149484) p5171x2_3 p5171x3_5
private theorem p5171x0_5 : Sum (page 5171) 0 160 704 := join (a:=0) (n:=64) (m:=96) (z:=34559) (w:=(-33855)) p5171x0_2 p5171x2_5
private theorem p5171x5_6 : Sum (page 5171) 160 32 6302 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5171x6_7 : Sum (page 5171) 192 32 (-84676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5171x7_8 : Sum (page 5171) 224 32 93492 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5171x6_8 : Sum (page 5171) 192 64 8816 := join (a:=192) (n:=32) (m:=32) (z:=(-84676)) (w:=93492) p5171x6_7 p5171x7_8
private theorem p5171x5_8 : Sum (page 5171) 160 96 15118 := join (a:=160) (n:=32) (m:=64) (z:=6302) (w:=8816) p5171x5_6 p5171x6_8
private theorem p5171x8_9 : Sum (page 5171) 256 32 75830 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5171x9_10 : Sum (page 5171) 288 32 (-134760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5171x10_11 : Sum (page 5171) 320 6 (-19811) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5171x9_11 : Sum (page 5171) 288 38 (-154571) := join (a:=288) (n:=32) (m:=6) (z:=(-134760)) (w:=(-19811)) p5171x9_10 p5171x10_11
private theorem p5171x8_11 : Sum (page 5171) 256 70 (-78741) := join (a:=256) (n:=32) (m:=38) (z:=75830) (w:=(-154571)) p5171x8_9 p5171x9_11
private theorem p5171x5_11 : Sum (page 5171) 160 166 (-63623) := join (a:=160) (n:=96) (m:=70) (z:=15118) (w:=(-78741)) p5171x5_8 p5171x8_11
private theorem p5171x0_11 : Sum (page 5171) 0 326 (-62919) := join (a:=0) (n:=160) (m:=166) (z:=704) (w:=(-63623)) p5171x0_5 p5171x5_11
private theorem r5171 : Mixed 5171 5172 := rect_one (certify (K:=579) (blocks:=326) (s:=(-7139)) (t:=(-62919)) (by decide +kernel) s5171x0_4 p5171x0_11 (by decide +kernel))
private theorem g5171 : Mixed 5172 5179 := from_sparse (skip_interval (n:=7) (w:=0x83e08048080e04) (by decide +kernel))
private theorem s5179x0_1 : Sum (candidate 5179) 1 192 1937 := checked (by decide +kernel)
private theorem s5179x1_2 : Sum (candidate 5179) 193 192 (-5591) := checked (by decide +kernel)
private theorem s5179x0_2 : Sum (candidate 5179) 1 384 (-3654) := join (a:=1) (n:=192) (m:=192) (z:=1937) (w:=(-5591)) s5179x0_1 s5179x1_2
private theorem s5179x2_3 : Sum (candidate 5179) 385 192 (-3062) := checked (by decide +kernel)
private theorem s5179x3_4 : Sum (candidate 5179) 577 2 (-239) := checked (by decide +kernel)
private theorem s5179x2_4 : Sum (candidate 5179) 385 194 (-3301) := join (a:=385) (n:=192) (m:=2) (z:=(-3062)) (w:=(-239)) s5179x2_3 s5179x3_4
private theorem s5179x0_4 : Sum (candidate 5179) 1 578 (-6955) := join (a:=1) (n:=384) (m:=194) (z:=(-3654)) (w:=(-3301)) s5179x0_2 s5179x2_4
private theorem p5179x0_1 : Sum (page 5179) 0 32 177839 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5179x1_2 : Sum (page 5179) 32 32 (-143321) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5179x0_2 : Sum (page 5179) 0 64 34518 := join (a:=0) (n:=32) (m:=32) (z:=177839) (w:=(-143321)) p5179x0_1 p5179x1_2
private theorem p5179x2_3 : Sum (page 5179) 64 32 (-183096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5179x3_4 : Sum (page 5179) 96 32 129896 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5179x4_5 : Sum (page 5179) 128 32 19254 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5179x3_5 : Sum (page 5179) 96 64 149150 := join (a:=96) (n:=32) (m:=32) (z:=129896) (w:=19254) p5179x3_4 p5179x4_5
private theorem p5179x2_5 : Sum (page 5179) 64 96 (-33946) := join (a:=64) (n:=32) (m:=64) (z:=(-183096)) (w:=149150) p5179x2_3 p5179x3_5
private theorem p5179x0_5 : Sum (page 5179) 0 160 572 := join (a:=0) (n:=64) (m:=96) (z:=34518) (w:=(-33946)) p5179x0_2 p5179x2_5
private theorem p5179x5_6 : Sum (page 5179) 160 32 6235 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5179x6_7 : Sum (page 5179) 192 32 (-84558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5179x7_8 : Sum (page 5179) 224 32 93375 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5179x6_8 : Sum (page 5179) 192 64 8817 := join (a:=192) (n:=32) (m:=32) (z:=(-84558)) (w:=93375) p5179x6_7 p5179x7_8
private theorem p5179x5_8 : Sum (page 5179) 160 96 15052 := join (a:=160) (n:=32) (m:=64) (z:=6235) (w:=8817) p5179x5_6 p5179x6_8
private theorem p5179x8_9 : Sum (page 5179) 256 32 75723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5179x9_10 : Sum (page 5179) 288 32 (-134513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5179x10_11 : Sum (page 5179) 320 6 (-19816) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5179x9_11 : Sum (page 5179) 288 38 (-154329) := join (a:=288) (n:=32) (m:=6) (z:=(-134513)) (w:=(-19816)) p5179x9_10 p5179x10_11
private theorem p5179x8_11 : Sum (page 5179) 256 70 (-78606) := join (a:=256) (n:=32) (m:=38) (z:=75723) (w:=(-154329)) p5179x8_9 p5179x9_11
private theorem p5179x5_11 : Sum (page 5179) 160 166 (-63554) := join (a:=160) (n:=96) (m:=70) (z:=15052) (w:=(-78606)) p5179x5_8 p5179x8_11
private theorem p5179x0_11 : Sum (page 5179) 0 326 (-62982) := join (a:=0) (n:=160) (m:=166) (z:=572) (w:=(-63554)) p5179x0_5 p5179x5_11
private theorem r5179 : Mixed 5179 5180 := rect_one (certify (K:=578) (blocks:=326) (s:=(-6955)) (t:=(-62982)) (by decide +kernel) s5179x0_4 p5179x0_11 (by decide +kernel))
private theorem g5179 : Mixed 5180 5189 := from_sparse (skip_interval (n:=9) (w:=0x4018080a40238080604) (by decide +kernel))
private theorem s5189x0_1 : Sum (candidate 5189) 1 192 2146 := checked (by decide +kernel)
private theorem s5189x1_2 : Sum (candidate 5189) 193 192 (-5757) := checked (by decide +kernel)
private theorem s5189x0_2 : Sum (candidate 5189) 1 384 (-3611) := join (a:=1) (n:=192) (m:=192) (z:=2146) (w:=(-5757)) s5189x0_1 s5189x1_2
private theorem s5189x2_3 : Sum (candidate 5189) 385 192 (-3249) := checked (by decide +kernel)
private theorem s5189x3_4 : Sum (candidate 5189) 577 1 (-130) := checked (by decide +kernel)
private theorem s5189x2_4 : Sum (candidate 5189) 385 193 (-3379) := join (a:=385) (n:=192) (m:=1) (z:=(-3249)) (w:=(-130)) s5189x2_3 s5189x3_4
private theorem s5189x0_4 : Sum (candidate 5189) 1 577 (-6990) := join (a:=1) (n:=384) (m:=193) (z:=(-3611)) (w:=(-3379)) s5189x0_2 s5189x2_4
private theorem p5189x0_1 : Sum (page 5189) 0 32 177544 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5189x1_2 : Sum (page 5189) 32 32 (-143052) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5189x0_2 : Sum (page 5189) 0 64 34492 := join (a:=0) (n:=32) (m:=32) (z:=177544) (w:=(-143052)) p5189x0_1 p5189x1_2
private theorem p5189x2_3 : Sum (page 5189) 64 32 (-182784) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5189x3_4 : Sum (page 5189) 96 32 129656 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5189x4_5 : Sum (page 5189) 128 32 19252 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5189x3_5 : Sum (page 5189) 96 64 148908 := join (a:=96) (n:=32) (m:=32) (z:=129656) (w:=19252) p5189x3_4 p5189x4_5
private theorem p5189x2_5 : Sum (page 5189) 64 96 (-33876) := join (a:=64) (n:=32) (m:=64) (z:=(-182784)) (w:=148908) p5189x2_3 p5189x3_5
private theorem p5189x0_5 : Sum (page 5189) 0 160 616 := join (a:=0) (n:=64) (m:=96) (z:=34492) (w:=(-33876)) p5189x0_2 p5189x2_5
private theorem p5189x5_6 : Sum (page 5189) 160 32 6242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5189x6_7 : Sum (page 5189) 192 32 (-84406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5189x7_8 : Sum (page 5189) 224 32 93108 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5189x6_8 : Sum (page 5189) 192 64 8702 := join (a:=192) (n:=32) (m:=32) (z:=(-84406)) (w:=93108) p5189x6_7 p5189x7_8
private theorem p5189x5_8 : Sum (page 5189) 160 96 14944 := join (a:=160) (n:=32) (m:=64) (z:=6242) (w:=8702) p5189x5_6 p5189x6_8
private theorem p5189x8_9 : Sum (page 5189) 256 32 75606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5189x9_10 : Sum (page 5189) 288 32 (-134260) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5189x10_11 : Sum (page 5189) 320 6 (-19732) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5189x9_11 : Sum (page 5189) 288 38 (-153992) := join (a:=288) (n:=32) (m:=6) (z:=(-134260)) (w:=(-19732)) p5189x9_10 p5189x10_11
private theorem p5189x8_11 : Sum (page 5189) 256 70 (-78386) := join (a:=256) (n:=32) (m:=38) (z:=75606) (w:=(-153992)) p5189x8_9 p5189x9_11
private theorem p5189x5_11 : Sum (page 5189) 160 166 (-63442) := join (a:=160) (n:=96) (m:=70) (z:=14944) (w:=(-78386)) p5189x5_8 p5189x8_11
private theorem p5189x0_11 : Sum (page 5189) 0 326 (-62826) := join (a:=0) (n:=160) (m:=166) (z:=616) (w:=(-63442)) p5189x0_5 p5189x5_11
private theorem r5189 : Mixed 5189 5190 := rect_one (certify (K:=577) (blocks:=326) (s:=(-6990)) (t:=(-62826)) (by decide +kernel) s5189x0_4 p5189x0_11 (by decide +kernel))
private theorem g5189 : Mixed 5190 5197 := from_sparse (skip_interval (n:=7) (w:=0x100a02048203a02) (by decide +kernel))
private theorem s5197x0_1 : Sum (candidate 5197) 1 192 2204 := checked (by decide +kernel)
private theorem s5197x1_2 : Sum (candidate 5197) 193 192 (-5757) := checked (by decide +kernel)
private theorem s5197x2_3 : Sum (candidate 5197) 385 192 (-3339) := checked (by decide +kernel)
private theorem s5197x1_3 : Sum (candidate 5197) 193 384 (-9096) := join (a:=193) (n:=192) (m:=192) (z:=(-5757)) (w:=(-3339)) s5197x1_2 s5197x2_3
private theorem s5197x0_3 : Sum (candidate 5197) 1 576 (-6892) := join (a:=1) (n:=192) (m:=384) (z:=2204) (w:=(-9096)) s5197x0_1 s5197x1_3
private theorem p5197x0_1 : Sum (page 5197) 0 32 177181 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5197x1_2 : Sum (page 5197) 32 32 (-142806) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5197x0_2 : Sum (page 5197) 0 64 34375 := join (a:=0) (n:=32) (m:=32) (z:=177181) (w:=(-142806)) p5197x0_1 p5197x1_2
private theorem p5197x2_3 : Sum (page 5197) 64 32 (-182460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5197x3_4 : Sum (page 5197) 96 32 129418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5197x4_5 : Sum (page 5197) 128 32 19180 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5197x3_5 : Sum (page 5197) 96 64 148598 := join (a:=96) (n:=32) (m:=32) (z:=129418) (w:=19180) p5197x3_4 p5197x4_5
private theorem p5197x2_5 : Sum (page 5197) 64 96 (-33862) := join (a:=64) (n:=32) (m:=64) (z:=(-182460)) (w:=148598) p5197x2_3 p5197x3_5
private theorem p5197x0_5 : Sum (page 5197) 0 160 513 := join (a:=0) (n:=64) (m:=96) (z:=34375) (w:=(-33862)) p5197x0_2 p5197x2_5
private theorem p5197x5_6 : Sum (page 5197) 160 32 6193 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5197x6_7 : Sum (page 5197) 192 32 (-84224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5197x7_8 : Sum (page 5197) 224 32 93011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5197x6_8 : Sum (page 5197) 192 64 8787 := join (a:=192) (n:=32) (m:=32) (z:=(-84224)) (w:=93011) p5197x6_7 p5197x7_8
private theorem p5197x5_8 : Sum (page 5197) 160 96 14980 := join (a:=160) (n:=32) (m:=64) (z:=6193) (w:=8787) p5197x5_6 p5197x6_8
private theorem p5197x8_9 : Sum (page 5197) 256 32 75488 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5197x9_10 : Sum (page 5197) 288 32 (-134036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5197x10_11 : Sum (page 5197) 320 6 (-19748) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5197x9_11 : Sum (page 5197) 288 38 (-153784) := join (a:=288) (n:=32) (m:=6) (z:=(-134036)) (w:=(-19748)) p5197x9_10 p5197x10_11
private theorem p5197x8_11 : Sum (page 5197) 256 70 (-78296) := join (a:=256) (n:=32) (m:=38) (z:=75488) (w:=(-153784)) p5197x8_9 p5197x9_11
private theorem p5197x5_11 : Sum (page 5197) 160 166 (-63316) := join (a:=160) (n:=96) (m:=70) (z:=14980) (w:=(-78296)) p5197x5_8 p5197x8_11
private theorem p5197x0_11 : Sum (page 5197) 0 326 (-62803) := join (a:=0) (n:=160) (m:=166) (z:=513) (w:=(-63316)) p5197x0_5 p5197x5_11
private theorem r5197 : Mixed 5197 5198 := rect_one (certify (K:=576) (blocks:=326) (s:=(-6892)) (t:=(-62803)) (by decide +kernel) s5197x0_3 p5197x0_11 (by decide +kernel))
private theorem g5197 : Mixed 5198 5209 := from_sparse (skip_interval (n:=11) (w:=0x205202018105602038400602) (by decide +kernel))
private theorem s5209x0_1 : Sum (candidate 5209) 1 192 2473 := checked (by decide +kernel)
private theorem s5209x1_2 : Sum (candidate 5209) 193 192 (-6323) := checked (by decide +kernel)
private theorem s5209x2_3 : Sum (candidate 5209) 385 192 (-3377) := checked (by decide +kernel)
private theorem s5209x1_3 : Sum (candidate 5209) 193 384 (-9700) := join (a:=193) (n:=192) (m:=192) (z:=(-6323)) (w:=(-3377)) s5209x1_2 s5209x2_3
private theorem s5209x0_3 : Sum (candidate 5209) 1 576 (-7227) := join (a:=1) (n:=192) (m:=384) (z:=2473) (w:=(-9700)) s5209x0_1 s5209x1_3
private theorem p5209x0_1 : Sum (page 5209) 0 32 176838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5209x1_2 : Sum (page 5209) 32 32 (-142516) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5209x0_2 : Sum (page 5209) 0 64 34322 := join (a:=0) (n:=32) (m:=32) (z:=176838) (w:=(-142516)) p5209x0_1 p5209x1_2
private theorem p5209x2_3 : Sum (page 5209) 64 32 (-182036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5209x3_4 : Sum (page 5209) 96 32 129191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5209x4_5 : Sum (page 5209) 128 32 19137 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5209x3_5 : Sum (page 5209) 96 64 148328 := join (a:=96) (n:=32) (m:=32) (z:=129191) (w:=19137) p5209x3_4 p5209x4_5
private theorem p5209x2_5 : Sum (page 5209) 64 96 (-33708) := join (a:=64) (n:=32) (m:=64) (z:=(-182036)) (w:=148328) p5209x2_3 p5209x3_5
private theorem p5209x0_5 : Sum (page 5209) 0 160 614 := join (a:=0) (n:=64) (m:=96) (z:=34322) (w:=(-33708)) p5209x0_2 p5209x2_5
private theorem p5209x5_6 : Sum (page 5209) 160 32 6259 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5209x6_7 : Sum (page 5209) 192 32 (-84081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5209x7_8 : Sum (page 5209) 224 32 92820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5209x6_8 : Sum (page 5209) 192 64 8739 := join (a:=192) (n:=32) (m:=32) (z:=(-84081)) (w:=92820) p5209x6_7 p5209x7_8
private theorem p5209x5_8 : Sum (page 5209) 160 96 14998 := join (a:=160) (n:=32) (m:=64) (z:=6259) (w:=8739) p5209x5_6 p5209x6_8
private theorem p5209x8_9 : Sum (page 5209) 256 32 75309 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5209x9_10 : Sum (page 5209) 288 32 (-133663) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5209x10_11 : Sum (page 5209) 320 5 (-8782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5209x9_11 : Sum (page 5209) 288 37 (-142445) := join (a:=288) (n:=32) (m:=5) (z:=(-133663)) (w:=(-8782)) p5209x9_10 p5209x10_11
private theorem p5209x8_11 : Sum (page 5209) 256 69 (-67136) := join (a:=256) (n:=32) (m:=37) (z:=75309) (w:=(-142445)) p5209x8_9 p5209x9_11
private theorem p5209x5_11 : Sum (page 5209) 160 165 (-52138) := join (a:=160) (n:=96) (m:=69) (z:=14998) (w:=(-67136)) p5209x5_8 p5209x8_11
private theorem p5209x0_11 : Sum (page 5209) 0 325 (-51524) := join (a:=0) (n:=160) (m:=165) (z:=614) (w:=(-52138)) p5209x0_5 p5209x5_11
private theorem r5209 : Mixed 5209 5210 := rect_one (certify (K:=576) (blocks:=325) (s:=(-7227)) (t:=(-51524)) (by decide +kernel) s5209x0_3 p5209x0_11 (by decide +kernel))
private theorem g5209 : Mixed 5210 5227 := from_sparse (skip_interval (n:=17) (w:=0x20c82006020b8102202018800a02068103602) (by decide +kernel))
private theorem s5227x0_1 : Sum (candidate 5227) 1 192 2595 := checked (by decide +kernel)
private theorem s5227x1_2 : Sum (candidate 5227) 193 192 (-6099) := checked (by decide +kernel)
private theorem s5227x2_3 : Sum (candidate 5227) 385 190 (-3701) := checked (by decide +kernel)
private theorem s5227x1_3 : Sum (candidate 5227) 193 382 (-9800) := join (a:=193) (n:=192) (m:=190) (z:=(-6099)) (w:=(-3701)) s5227x1_2 s5227x2_3
private theorem s5227x0_3 : Sum (candidate 5227) 1 574 (-7205) := join (a:=1) (n:=192) (m:=382) (z:=2595) (w:=(-9800)) s5227x0_1 s5227x1_3
private theorem p5227x0_1 : Sum (page 5227) 0 32 176221 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5227x1_2 : Sum (page 5227) 32 32 (-142010) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5227x0_2 : Sum (page 5227) 0 64 34211 := join (a:=0) (n:=32) (m:=32) (z:=176221) (w:=(-142010)) p5227x0_1 p5227x1_2
private theorem p5227x2_3 : Sum (page 5227) 64 32 (-181400) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5227x3_4 : Sum (page 5227) 96 32 128750 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5227x4_5 : Sum (page 5227) 128 32 19101 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5227x3_5 : Sum (page 5227) 96 64 147851 := join (a:=96) (n:=32) (m:=32) (z:=128750) (w:=19101) p5227x3_4 p5227x4_5
private theorem p5227x2_5 : Sum (page 5227) 64 96 (-33549) := join (a:=64) (n:=32) (m:=64) (z:=(-181400)) (w:=147851) p5227x2_3 p5227x3_5
private theorem p5227x0_5 : Sum (page 5227) 0 160 662 := join (a:=0) (n:=64) (m:=96) (z:=34211) (w:=(-33549)) p5227x0_2 p5227x2_5
private theorem p5227x5_6 : Sum (page 5227) 160 32 6191 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5227x6_7 : Sum (page 5227) 192 32 (-83769) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5227x7_8 : Sum (page 5227) 224 32 92517 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5227x6_8 : Sum (page 5227) 192 64 8748 := join (a:=192) (n:=32) (m:=32) (z:=(-83769)) (w:=92517) p5227x6_7 p5227x7_8
private theorem p5227x5_8 : Sum (page 5227) 160 96 14939 := join (a:=160) (n:=32) (m:=64) (z:=6191) (w:=8748) p5227x5_6 p5227x6_8
private theorem p5227x8_9 : Sum (page 5227) 256 32 75039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5227x9_10 : Sum (page 5227) 288 32 (-133234) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5227x10_11 : Sum (page 5227) 320 5 (-8748) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5227x9_11 : Sum (page 5227) 288 37 (-141982) := join (a:=288) (n:=32) (m:=5) (z:=(-133234)) (w:=(-8748)) p5227x9_10 p5227x10_11
private theorem p5227x8_11 : Sum (page 5227) 256 69 (-66943) := join (a:=256) (n:=32) (m:=37) (z:=75039) (w:=(-141982)) p5227x8_9 p5227x9_11
private theorem p5227x5_11 : Sum (page 5227) 160 165 (-52004) := join (a:=160) (n:=96) (m:=69) (z:=14939) (w:=(-66943)) p5227x5_8 p5227x8_11
private theorem p5227x0_11 : Sum (page 5227) 0 325 (-51342) := join (a:=0) (n:=160) (m:=165) (z:=662) (w:=(-52004)) p5227x0_5 p5227x5_11
private theorem r5227 : Mixed 5227 5228 := rect_one (certify (K:=574) (blocks:=325) (s:=(-7205)) (t:=(-51342)) (by decide +kernel) s5227x0_3 p5227x0_11 (by decide +kernel))
private theorem g5227 : Mixed 5228 5231 := from_sparse (skip_interval (n:=3) (w:=0x81204) (by decide +kernel))
private theorem s5231x0_1 : Sum (candidate 5231) 1 192 2511 := checked (by decide +kernel)
private theorem s5231x1_2 : Sum (candidate 5231) 193 192 (-6104) := checked (by decide +kernel)
private theorem s5231x2_3 : Sum (candidate 5231) 385 190 (-3347) := checked (by decide +kernel)
private theorem s5231x1_3 : Sum (candidate 5231) 193 382 (-9451) := join (a:=193) (n:=192) (m:=190) (z:=(-6104)) (w:=(-3347)) s5231x1_2 s5231x2_3
private theorem s5231x0_3 : Sum (candidate 5231) 1 574 (-6940) := join (a:=1) (n:=192) (m:=382) (z:=2511) (w:=(-9451)) s5231x0_1 s5231x1_3
private theorem p5231x0_1 : Sum (page 5231) 0 32 176071 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5231x1_2 : Sum (page 5231) 32 32 (-141943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5231x0_2 : Sum (page 5231) 0 64 34128 := join (a:=0) (n:=32) (m:=32) (z:=176071) (w:=(-141943)) p5231x0_1 p5231x1_2
private theorem p5231x2_3 : Sum (page 5231) 64 32 (-181273) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5231x3_4 : Sum (page 5231) 96 32 128625 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5231x4_5 : Sum (page 5231) 128 32 19089 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5231x3_5 : Sum (page 5231) 96 64 147714 := join (a:=96) (n:=32) (m:=32) (z:=128625) (w:=19089) p5231x3_4 p5231x4_5
private theorem p5231x2_5 : Sum (page 5231) 64 96 (-33559) := join (a:=64) (n:=32) (m:=64) (z:=(-181273)) (w:=147714) p5231x2_3 p5231x3_5
private theorem p5231x0_5 : Sum (page 5231) 0 160 569 := join (a:=0) (n:=64) (m:=96) (z:=34128) (w:=(-33559)) p5231x0_2 p5231x2_5
private theorem p5231x5_6 : Sum (page 5231) 160 32 6253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5231x6_7 : Sum (page 5231) 192 32 (-83788) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5231x7_8 : Sum (page 5231) 224 32 92355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5231x6_8 : Sum (page 5231) 192 64 8567 := join (a:=192) (n:=32) (m:=32) (z:=(-83788)) (w:=92355) p5231x6_7 p5231x7_8
private theorem p5231x5_8 : Sum (page 5231) 160 96 14820 := join (a:=160) (n:=32) (m:=64) (z:=6253) (w:=8567) p5231x5_6 p5231x6_8
private theorem p5231x8_9 : Sum (page 5231) 256 32 74951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5231x9_10 : Sum (page 5231) 288 32 (-133185) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5231x10_11 : Sum (page 5231) 320 5 (-8762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5231x9_11 : Sum (page 5231) 288 37 (-141947) := join (a:=288) (n:=32) (m:=5) (z:=(-133185)) (w:=(-8762)) p5231x9_10 p5231x10_11
private theorem p5231x8_11 : Sum (page 5231) 256 69 (-66996) := join (a:=256) (n:=32) (m:=37) (z:=74951) (w:=(-141947)) p5231x8_9 p5231x9_11
private theorem p5231x5_11 : Sum (page 5231) 160 165 (-52176) := join (a:=160) (n:=96) (m:=69) (z:=14820) (w:=(-66996)) p5231x5_8 p5231x8_11
private theorem p5231x0_11 : Sum (page 5231) 0 325 (-51607) := join (a:=0) (n:=160) (m:=165) (z:=569) (w:=(-52176)) p5231x0_5 p5231x5_11
private theorem r5231 : Mixed 5231 5232 := rect_one (certify (K:=574) (blocks:=325) (s:=(-6940)) (t:=(-51607)) (by decide +kernel) s5231x0_3 p5231x0_11 (by decide +kernel))
private theorem g5231 : Mixed 5232 5233 := from_sparse (skip_interval (n:=1) (w:=0x10) (by decide +kernel))
private theorem s5233x0_1 : Sum (candidate 5233) 1 192 2523 := checked (by decide +kernel)
private theorem s5233x1_2 : Sum (candidate 5233) 193 192 (-6267) := checked (by decide +kernel)
private theorem s5233x2_3 : Sum (candidate 5233) 385 191 (-3610) := checked (by decide +kernel)
private theorem s5233x1_3 : Sum (candidate 5233) 193 383 (-9877) := join (a:=193) (n:=192) (m:=191) (z:=(-6267)) (w:=(-3610)) s5233x1_2 s5233x2_3
private theorem s5233x0_3 : Sum (candidate 5233) 1 575 (-7354) := join (a:=1) (n:=192) (m:=383) (z:=2523) (w:=(-9877)) s5233x0_1 s5233x1_3
private theorem p5233x0_1 : Sum (page 5233) 0 32 176015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5233x1_2 : Sum (page 5233) 32 32 (-141877) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5233x0_2 : Sum (page 5233) 0 64 34138 := join (a:=0) (n:=32) (m:=32) (z:=176015) (w:=(-141877)) p5233x0_1 p5233x1_2
private theorem p5233x2_3 : Sum (page 5233) 64 32 (-181209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5233x3_4 : Sum (page 5233) 96 32 128582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5233x4_5 : Sum (page 5233) 128 32 19140 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5233x3_5 : Sum (page 5233) 96 64 147722 := join (a:=96) (n:=32) (m:=32) (z:=128582) (w:=19140) p5233x3_4 p5233x4_5
private theorem p5233x2_5 : Sum (page 5233) 64 96 (-33487) := join (a:=64) (n:=32) (m:=64) (z:=(-181209)) (w:=147722) p5233x2_3 p5233x3_5
private theorem p5233x0_5 : Sum (page 5233) 0 160 651 := join (a:=0) (n:=64) (m:=96) (z:=34138) (w:=(-33487)) p5233x0_2 p5233x2_5
private theorem p5233x5_6 : Sum (page 5233) 160 32 6251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5233x6_7 : Sum (page 5233) 192 32 (-83676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5233x7_8 : Sum (page 5233) 224 32 92328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5233x6_8 : Sum (page 5233) 192 64 8652 := join (a:=192) (n:=32) (m:=32) (z:=(-83676)) (w:=92328) p5233x6_7 p5233x7_8
private theorem p5233x5_8 : Sum (page 5233) 160 96 14903 := join (a:=160) (n:=32) (m:=64) (z:=6251) (w:=8652) p5233x5_6 p5233x6_8
private theorem p5233x8_9 : Sum (page 5233) 256 32 74935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5233x9_10 : Sum (page 5233) 288 32 (-133079) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5233x10_11 : Sum (page 5233) 320 4 (-22505) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5233x9_11 : Sum (page 5233) 288 36 (-155584) := join (a:=288) (n:=32) (m:=4) (z:=(-133079)) (w:=(-22505)) p5233x9_10 p5233x10_11
private theorem p5233x8_11 : Sum (page 5233) 256 68 (-80649) := join (a:=256) (n:=32) (m:=36) (z:=74935) (w:=(-155584)) p5233x8_9 p5233x9_11
private theorem p5233x5_11 : Sum (page 5233) 160 164 (-65746) := join (a:=160) (n:=96) (m:=68) (z:=14903) (w:=(-80649)) p5233x5_8 p5233x8_11
private theorem p5233x0_11 : Sum (page 5233) 0 324 (-65095) := join (a:=0) (n:=160) (m:=164) (z:=651) (w:=(-65746)) p5233x0_5 p5233x5_11
private theorem r5233 : Mixed 5233 5234 := rect_one (certify (K:=575) (blocks:=324) (s:=(-7354)) (t:=(-65095)) (by decide +kernel) s5233x0_3 p5233x0_11 (by decide +kernel))
private theorem g5233 : Mixed 5234 5237 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s5237x0_1 : Sum (candidate 5237) 1 192 2577 := checked (by decide +kernel)
private theorem s5237x1_2 : Sum (candidate 5237) 193 192 (-6094) := checked (by decide +kernel)
private theorem s5237x2_3 : Sum (candidate 5237) 385 191 (-3741) := checked (by decide +kernel)
private theorem s5237x1_3 : Sum (candidate 5237) 193 383 (-9835) := join (a:=193) (n:=192) (m:=191) (z:=(-6094)) (w:=(-3741)) s5237x1_2 s5237x2_3
private theorem s5237x0_3 : Sum (candidate 5237) 1 575 (-7258) := join (a:=1) (n:=192) (m:=383) (z:=2577) (w:=(-9835)) s5237x0_1 s5237x1_3
private theorem p5237x0_1 : Sum (page 5237) 0 32 175889 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5237x1_2 : Sum (page 5237) 32 32 (-141709) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5237x0_2 : Sum (page 5237) 0 64 34180 := join (a:=0) (n:=32) (m:=32) (z:=175889) (w:=(-141709)) p5237x0_1 p5237x1_2
private theorem p5237x2_3 : Sum (page 5237) 64 32 (-181090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5237x3_4 : Sum (page 5237) 96 32 128404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5237x4_5 : Sum (page 5237) 128 32 19097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5237x3_5 : Sum (page 5237) 96 64 147501 := join (a:=96) (n:=32) (m:=32) (z:=128404) (w:=19097) p5237x3_4 p5237x4_5
private theorem p5237x2_5 : Sum (page 5237) 64 96 (-33589) := join (a:=64) (n:=32) (m:=64) (z:=(-181090)) (w:=147501) p5237x2_3 p5237x3_5
private theorem p5237x0_5 : Sum (page 5237) 0 160 591 := join (a:=0) (n:=64) (m:=96) (z:=34180) (w:=(-33589)) p5237x0_2 p5237x2_5
private theorem p5237x5_6 : Sum (page 5237) 160 32 6148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5237x6_7 : Sum (page 5237) 192 32 (-83678) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5237x7_8 : Sum (page 5237) 224 32 92271 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5237x6_8 : Sum (page 5237) 192 64 8593 := join (a:=192) (n:=32) (m:=32) (z:=(-83678)) (w:=92271) p5237x6_7 p5237x7_8
private theorem p5237x5_8 : Sum (page 5237) 160 96 14741 := join (a:=160) (n:=32) (m:=64) (z:=6148) (w:=8593) p5237x5_6 p5237x6_8
private theorem p5237x8_9 : Sum (page 5237) 256 32 74970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5237x9_10 : Sum (page 5237) 288 32 (-132980) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5237x10_11 : Sum (page 5237) 320 4 (-22513) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5237x9_11 : Sum (page 5237) 288 36 (-155493) := join (a:=288) (n:=32) (m:=4) (z:=(-132980)) (w:=(-22513)) p5237x9_10 p5237x10_11
private theorem p5237x8_11 : Sum (page 5237) 256 68 (-80523) := join (a:=256) (n:=32) (m:=36) (z:=74970) (w:=(-155493)) p5237x8_9 p5237x9_11
private theorem p5237x5_11 : Sum (page 5237) 160 164 (-65782) := join (a:=160) (n:=96) (m:=68) (z:=14741) (w:=(-80523)) p5237x5_8 p5237x8_11
private theorem p5237x0_11 : Sum (page 5237) 0 324 (-65191) := join (a:=0) (n:=160) (m:=164) (z:=591) (w:=(-65782)) p5237x0_5 p5237x5_11
private theorem r5237 : Mixed 5237 5238 := rect_one (certify (K:=575) (blocks:=324) (s:=(-7258)) (t:=(-65191)) (by decide +kernel) s5237x0_3 p5237x0_11 (by decide +kernel))
private theorem g5237 : Mixed 5238 5261 := from_sparse (skip_interval (n:=23) (w:=0x100602038200a020181076020e8a41202028106202018203e02) (by decide +kernel))
private theorem s5261x0_1 : Sum (candidate 5261) 1 192 2556 := checked (by decide +kernel)
private theorem s5261x1_2 : Sum (candidate 5261) 193 192 (-6376) := checked (by decide +kernel)
private theorem s5261x2_3 : Sum (candidate 5261) 385 188 (-3413) := checked (by decide +kernel)
private theorem s5261x1_3 : Sum (candidate 5261) 193 380 (-9789) := join (a:=193) (n:=192) (m:=188) (z:=(-6376)) (w:=(-3413)) s5261x1_2 s5261x2_3
private theorem s5261x0_3 : Sum (candidate 5261) 1 572 (-7233) := join (a:=1) (n:=192) (m:=380) (z:=2556) (w:=(-9789)) s5261x0_1 s5261x1_3
private theorem p5261x0_1 : Sum (page 5261) 0 32 175057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5261x1_2 : Sum (page 5261) 32 32 (-141072) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5261x0_2 : Sum (page 5261) 0 64 33985 := join (a:=0) (n:=32) (m:=32) (z:=175057) (w:=(-141072)) p5261x0_1 p5261x1_2
private theorem p5261x2_3 : Sum (page 5261) 64 32 (-180316) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5261x3_4 : Sum (page 5261) 96 32 127833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5261x4_5 : Sum (page 5261) 128 32 19000 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5261x3_5 : Sum (page 5261) 96 64 146833 := join (a:=96) (n:=32) (m:=32) (z:=127833) (w:=19000) p5261x3_4 p5261x4_5
private theorem p5261x2_5 : Sum (page 5261) 64 96 (-33483) := join (a:=64) (n:=32) (m:=64) (z:=(-180316)) (w:=146833) p5261x2_3 p5261x3_5
private theorem p5261x0_5 : Sum (page 5261) 0 160 502 := join (a:=0) (n:=64) (m:=96) (z:=33985) (w:=(-33483)) p5261x0_2 p5261x2_5
private theorem p5261x5_6 : Sum (page 5261) 160 32 6143 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5261x6_7 : Sum (page 5261) 192 32 (-83280) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5261x7_8 : Sum (page 5261) 224 32 91943 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5261x6_8 : Sum (page 5261) 192 64 8663 := join (a:=192) (n:=32) (m:=32) (z:=(-83280)) (w:=91943) p5261x6_7 p5261x7_8
private theorem p5261x5_8 : Sum (page 5261) 160 96 14806 := join (a:=160) (n:=32) (m:=64) (z:=6143) (w:=8663) p5261x5_6 p5261x6_8
private theorem p5261x8_9 : Sum (page 5261) 256 32 74578 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5261x9_10 : Sum (page 5261) 288 32 (-132361) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5261x10_11 : Sum (page 5261) 320 4 (-22363) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5261x9_11 : Sum (page 5261) 288 36 (-154724) := join (a:=288) (n:=32) (m:=4) (z:=(-132361)) (w:=(-22363)) p5261x9_10 p5261x10_11
private theorem p5261x8_11 : Sum (page 5261) 256 68 (-80146) := join (a:=256) (n:=32) (m:=36) (z:=74578) (w:=(-154724)) p5261x8_9 p5261x9_11
private theorem p5261x5_11 : Sum (page 5261) 160 164 (-65340) := join (a:=160) (n:=96) (m:=68) (z:=14806) (w:=(-80146)) p5261x5_8 p5261x8_11
private theorem p5261x0_11 : Sum (page 5261) 0 324 (-64838) := join (a:=0) (n:=160) (m:=164) (z:=502) (w:=(-65340)) p5261x0_5 p5261x5_11
private theorem r5261 : Mixed 5261 5262 := rect_one (certify (K:=572) (blocks:=324) (s:=(-7233)) (t:=(-64838)) (by decide +kernel) s5261x0_3 p5261x0_11 (by decide +kernel))
private theorem g5261 : Mixed 5262 5273 := from_sparse (skip_interval (n:=11) (w:=0x200602058102e02208402602) (by decide +kernel))
private theorem s5273x0_1 : Sum (candidate 5273) 1 192 2947 := checked (by decide +kernel)
private theorem s5273x1_2 : Sum (candidate 5273) 193 192 (-6654) := checked (by decide +kernel)
private theorem s5273x2_3 : Sum (candidate 5273) 385 189 (-3872) := checked (by decide +kernel)
private theorem s5273x1_3 : Sum (candidate 5273) 193 381 (-10526) := join (a:=193) (n:=192) (m:=189) (z:=(-6654)) (w:=(-3872)) s5273x1_2 s5273x2_3
private theorem s5273x0_3 : Sum (candidate 5273) 1 573 (-7579) := join (a:=1) (n:=192) (m:=381) (z:=2947) (w:=(-10526)) s5273x0_1 s5273x1_3
private theorem p5273x0_1 : Sum (page 5273) 0 32 174697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5273x1_2 : Sum (page 5273) 32 32 (-140785) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5273x0_2 : Sum (page 5273) 0 64 33912 := join (a:=0) (n:=32) (m:=32) (z:=174697) (w:=(-140785)) p5273x0_1 p5273x1_2
private theorem p5273x2_3 : Sum (page 5273) 64 32 (-179825) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5273x3_4 : Sum (page 5273) 96 32 127600 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5273x4_5 : Sum (page 5273) 128 32 18966 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5273x3_5 : Sum (page 5273) 96 64 146566 := join (a:=96) (n:=32) (m:=32) (z:=127600) (w:=18966) p5273x3_4 p5273x4_5
private theorem p5273x2_5 : Sum (page 5273) 64 96 (-33259) := join (a:=64) (n:=32) (m:=64) (z:=(-179825)) (w:=146566) p5273x2_3 p5273x3_5
private theorem p5273x0_5 : Sum (page 5273) 0 160 653 := join (a:=0) (n:=64) (m:=96) (z:=33912) (w:=(-33259)) p5273x0_2 p5273x2_5
private theorem p5273x5_6 : Sum (page 5273) 160 32 6146 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5273x6_7 : Sum (page 5273) 192 32 (-83096) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5273x7_8 : Sum (page 5273) 224 32 91684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5273x6_8 : Sum (page 5273) 192 64 8588 := join (a:=192) (n:=32) (m:=32) (z:=(-83096)) (w:=91684) p5273x6_7 p5273x7_8
private theorem p5273x5_8 : Sum (page 5273) 160 96 14734 := join (a:=160) (n:=32) (m:=64) (z:=6146) (w:=8588) p5273x5_6 p5273x6_8
private theorem p5273x8_9 : Sum (page 5273) 256 32 74449 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5273x9_10 : Sum (page 5273) 288 32 (-132102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5273x10_11 : Sum (page 5273) 320 3 (-29801) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5273x9_11 : Sum (page 5273) 288 35 (-161903) := join (a:=288) (n:=32) (m:=3) (z:=(-132102)) (w:=(-29801)) p5273x9_10 p5273x10_11
private theorem p5273x8_11 : Sum (page 5273) 256 67 (-87454) := join (a:=256) (n:=32) (m:=35) (z:=74449) (w:=(-161903)) p5273x8_9 p5273x9_11
private theorem p5273x5_11 : Sum (page 5273) 160 163 (-72720) := join (a:=160) (n:=96) (m:=67) (z:=14734) (w:=(-87454)) p5273x5_8 p5273x8_11
private theorem p5273x0_11 : Sum (page 5273) 0 323 (-72067) := join (a:=0) (n:=160) (m:=163) (z:=653) (w:=(-72720)) p5273x0_5 p5273x5_11
private theorem r5273 : Mixed 5273 5274 := rect_one (certify (K:=573) (blocks:=323) (s:=(-7579)) (t:=(-72067)) (by decide +kernel) s5273x0_3 p5273x0_11 (by decide +kernel))
private theorem g5273 : Mixed 5274 5279 := from_sparse (skip_interval (n:=5) (w:=0x2018103202) (by decide +kernel))
private theorem s5279x0_1 : Sum (candidate 5279) 1 192 2898 := checked (by decide +kernel)
private theorem s5279x1_2 : Sum (candidate 5279) 193 192 (-6617) := checked (by decide +kernel)
private theorem s5279x2_3 : Sum (candidate 5279) 385 188 (-3681) := checked (by decide +kernel)
private theorem s5279x1_3 : Sum (candidate 5279) 193 380 (-10298) := join (a:=193) (n:=192) (m:=188) (z:=(-6617)) (w:=(-3681)) s5279x1_2 s5279x2_3
private theorem s5279x0_3 : Sum (candidate 5279) 1 572 (-7400) := join (a:=1) (n:=192) (m:=380) (z:=2898) (w:=(-10298)) s5279x0_1 s5279x1_3
private theorem p5279x0_1 : Sum (page 5279) 0 32 174521 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5279x1_2 : Sum (page 5279) 32 32 (-140656) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5279x0_2 : Sum (page 5279) 0 64 33865 := join (a:=0) (n:=32) (m:=32) (z:=174521) (w:=(-140656)) p5279x0_1 p5279x1_2
private theorem p5279x2_3 : Sum (page 5279) 64 32 (-179617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5279x3_4 : Sum (page 5279) 96 32 127448 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5279x4_5 : Sum (page 5279) 128 32 18891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5279x3_5 : Sum (page 5279) 96 64 146339 := join (a:=96) (n:=32) (m:=32) (z:=127448) (w:=18891) p5279x3_4 p5279x4_5
private theorem p5279x2_5 : Sum (page 5279) 64 96 (-33278) := join (a:=64) (n:=32) (m:=64) (z:=(-179617)) (w:=146339) p5279x2_3 p5279x3_5
private theorem p5279x0_5 : Sum (page 5279) 0 160 587 := join (a:=0) (n:=64) (m:=96) (z:=33865) (w:=(-33278)) p5279x0_2 p5279x2_5
private theorem p5279x5_6 : Sum (page 5279) 160 32 6113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5279x6_7 : Sum (page 5279) 192 32 (-82998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5279x7_8 : Sum (page 5279) 224 32 91541 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5279x6_8 : Sum (page 5279) 192 64 8543 := join (a:=192) (n:=32) (m:=32) (z:=(-82998)) (w:=91541) p5279x6_7 p5279x7_8
private theorem p5279x5_8 : Sum (page 5279) 160 96 14656 := join (a:=160) (n:=32) (m:=64) (z:=6113) (w:=8543) p5279x5_6 p5279x6_8
private theorem p5279x8_9 : Sum (page 5279) 256 32 74291 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5279x9_10 : Sum (page 5279) 288 32 (-131908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5279x10_11 : Sum (page 5279) 320 3 (-29733) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5279x9_11 : Sum (page 5279) 288 35 (-161641) := join (a:=288) (n:=32) (m:=3) (z:=(-131908)) (w:=(-29733)) p5279x9_10 p5279x10_11
private theorem p5279x8_11 : Sum (page 5279) 256 67 (-87350) := join (a:=256) (n:=32) (m:=35) (z:=74291) (w:=(-161641)) p5279x8_9 p5279x9_11
private theorem p5279x5_11 : Sum (page 5279) 160 163 (-72694) := join (a:=160) (n:=96) (m:=67) (z:=14656) (w:=(-87350)) p5279x5_8 p5279x8_11
private theorem p5279x0_11 : Sum (page 5279) 0 323 (-72107) := join (a:=0) (n:=160) (m:=163) (z:=587) (w:=(-72694)) p5279x0_5 p5279x5_11
private theorem r5279 : Mixed 5279 5280 := rect_one (certify (K:=572) (blocks:=323) (s:=(-7400)) (t:=(-72107)) (by decide +kernel) s5279x0_3 p5279x0_11 (by decide +kernel))
private theorem g5279 : Mixed 5280 5281 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s5281x0_1 : Sum (candidate 5281) 1 192 2999 := checked (by decide +kernel)
private theorem s5281x1_2 : Sum (candidate 5281) 193 192 (-6711) := checked (by decide +kernel)
private theorem s5281x2_3 : Sum (candidate 5281) 385 188 (-3885) := checked (by decide +kernel)
private theorem s5281x1_3 : Sum (candidate 5281) 193 380 (-10596) := join (a:=193) (n:=192) (m:=188) (z:=(-6711)) (w:=(-3885)) s5281x1_2 s5281x2_3
private theorem s5281x0_3 : Sum (candidate 5281) 1 572 (-7597) := join (a:=1) (n:=192) (m:=380) (z:=2999) (w:=(-10596)) s5281x0_1 s5281x1_3
private theorem p5281x0_1 : Sum (page 5281) 0 32 174445 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5281x1_2 : Sum (page 5281) 32 32 (-140608) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5281x0_2 : Sum (page 5281) 0 64 33837 := join (a:=0) (n:=32) (m:=32) (z:=174445) (w:=(-140608)) p5281x0_1 p5281x1_2
private theorem p5281x2_3 : Sum (page 5281) 64 32 (-179600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5281x3_4 : Sum (page 5281) 96 32 127406 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5281x4_5 : Sum (page 5281) 128 32 18933 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5281x3_5 : Sum (page 5281) 96 64 146339 := join (a:=96) (n:=32) (m:=32) (z:=127406) (w:=18933) p5281x3_4 p5281x4_5
private theorem p5281x2_5 : Sum (page 5281) 64 96 (-33261) := join (a:=64) (n:=32) (m:=64) (z:=(-179600)) (w:=146339) p5281x2_3 p5281x3_5
private theorem p5281x0_5 : Sum (page 5281) 0 160 576 := join (a:=0) (n:=64) (m:=96) (z:=33837) (w:=(-33261)) p5281x0_2 p5281x2_5
private theorem p5281x5_6 : Sum (page 5281) 160 32 6152 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5281x6_7 : Sum (page 5281) 192 32 (-82916) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5281x7_8 : Sum (page 5281) 224 32 91558 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5281x6_8 : Sum (page 5281) 192 64 8642 := join (a:=192) (n:=32) (m:=32) (z:=(-82916)) (w:=91558) p5281x6_7 p5281x7_8
private theorem p5281x5_8 : Sum (page 5281) 160 96 14794 := join (a:=160) (n:=32) (m:=64) (z:=6152) (w:=8642) p5281x5_6 p5281x6_8
private theorem p5281x8_9 : Sum (page 5281) 256 32 74368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5281x9_10 : Sum (page 5281) 288 32 (-131913) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5281x10_11 : Sum (page 5281) 320 3 (-29735) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5281x9_11 : Sum (page 5281) 288 35 (-161648) := join (a:=288) (n:=32) (m:=3) (z:=(-131913)) (w:=(-29735)) p5281x9_10 p5281x10_11
private theorem p5281x8_11 : Sum (page 5281) 256 67 (-87280) := join (a:=256) (n:=32) (m:=35) (z:=74368) (w:=(-161648)) p5281x8_9 p5281x9_11
private theorem p5281x5_11 : Sum (page 5281) 160 163 (-72486) := join (a:=160) (n:=96) (m:=67) (z:=14794) (w:=(-87280)) p5281x5_8 p5281x8_11
private theorem p5281x0_11 : Sum (page 5281) 0 323 (-71910) := join (a:=0) (n:=160) (m:=163) (z:=576) (w:=(-72486)) p5281x0_5 p5281x5_11
private theorem r5281 : Mixed 5281 5282 := rect_one (certify (K:=572) (blocks:=323) (s:=(-7597)) (t:=(-71910)) (by decide +kernel) s5281x0_3 p5281x0_11 (by decide +kernel))
private theorem g5281 : Mixed 5282 5297 := from_sparse (skip_interval (n:=15) (w:=0x400602218101602018202202028101202) (by decide +kernel))
private theorem s5297x0_1 : Sum (candidate 5297) 1 192 2918 := checked (by decide +kernel)
private theorem s5297x1_2 : Sum (candidate 5297) 193 192 (-6590) := checked (by decide +kernel)
private theorem s5297x2_3 : Sum (candidate 5297) 385 186 (-3780) := checked (by decide +kernel)
private theorem s5297x1_3 : Sum (candidate 5297) 193 378 (-10370) := join (a:=193) (n:=192) (m:=186) (z:=(-6590)) (w:=(-3780)) s5297x1_2 s5297x2_3
private theorem s5297x0_3 : Sum (candidate 5297) 1 570 (-7452) := join (a:=1) (n:=192) (m:=378) (z:=2918) (w:=(-10370)) s5297x0_1 s5297x1_3
private theorem p5297x0_1 : Sum (page 5297) 0 32 173883 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5297x1_2 : Sum (page 5297) 32 32 (-140209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5297x0_2 : Sum (page 5297) 0 64 33674 := join (a:=0) (n:=32) (m:=32) (z:=173883) (w:=(-140209)) p5297x0_1 p5297x1_2
private theorem p5297x2_3 : Sum (page 5297) 64 32 (-179095) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5297x3_4 : Sum (page 5297) 96 32 126951 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5297x4_5 : Sum (page 5297) 128 32 18946 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5297x3_5 : Sum (page 5297) 96 64 145897 := join (a:=96) (n:=32) (m:=32) (z:=126951) (w:=18946) p5297x3_4 p5297x4_5
private theorem p5297x2_5 : Sum (page 5297) 64 96 (-33198) := join (a:=64) (n:=32) (m:=64) (z:=(-179095)) (w:=145897) p5297x2_3 p5297x3_5
private theorem p5297x0_5 : Sum (page 5297) 0 160 476 := join (a:=0) (n:=64) (m:=96) (z:=33674) (w:=(-33198)) p5297x0_2 p5297x2_5
private theorem p5297x5_6 : Sum (page 5297) 160 32 6145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5297x6_7 : Sum (page 5297) 192 32 (-82696) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5297x7_8 : Sum (page 5297) 224 32 91279 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5297x6_8 : Sum (page 5297) 192 64 8583 := join (a:=192) (n:=32) (m:=32) (z:=(-82696)) (w:=91279) p5297x6_7 p5297x7_8
private theorem p5297x5_8 : Sum (page 5297) 160 96 14728 := join (a:=160) (n:=32) (m:=64) (z:=6145) (w:=8583) p5297x5_6 p5297x6_8
private theorem p5297x8_9 : Sum (page 5297) 256 32 74117 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5297x9_10 : Sum (page 5297) 288 32 (-131462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5297x10_11 : Sum (page 5297) 320 3 (-29636) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5297x9_11 : Sum (page 5297) 288 35 (-161098) := join (a:=288) (n:=32) (m:=3) (z:=(-131462)) (w:=(-29636)) p5297x9_10 p5297x10_11
private theorem p5297x8_11 : Sum (page 5297) 256 67 (-86981) := join (a:=256) (n:=32) (m:=35) (z:=74117) (w:=(-161098)) p5297x8_9 p5297x9_11
private theorem p5297x5_11 : Sum (page 5297) 160 163 (-72253) := join (a:=160) (n:=96) (m:=67) (z:=14728) (w:=(-86981)) p5297x5_8 p5297x8_11
private theorem p5297x0_11 : Sum (page 5297) 0 323 (-71777) := join (a:=0) (n:=160) (m:=163) (z:=476) (w:=(-72253)) p5297x0_5 p5297x5_11
private theorem r5297 : Mixed 5297 5298 := rect_one (certify (K:=570) (blocks:=323) (s:=(-7452)) (t:=(-71777)) (by decide +kernel) s5297x0_3 p5297x0_11 (by decide +kernel))
private theorem g5297 : Mixed 5298 5303 := from_sparse (skip_interval (n:=5) (w:=0x2048100e02) (by decide +kernel))
private theorem s5303x0_1 : Sum (candidate 5303) 1 192 3056 := checked (by decide +kernel)
private theorem s5303x1_2 : Sum (candidate 5303) 193 192 (-6630) := checked (by decide +kernel)
private theorem s5303x2_3 : Sum (candidate 5303) 385 187 (-3879) := checked (by decide +kernel)
private theorem s5303x1_3 : Sum (candidate 5303) 193 379 (-10509) := join (a:=193) (n:=192) (m:=187) (z:=(-6630)) (w:=(-3879)) s5303x1_2 s5303x2_3
private theorem s5303x0_3 : Sum (candidate 5303) 1 571 (-7453) := join (a:=1) (n:=192) (m:=379) (z:=3056) (w:=(-10509)) s5303x0_1 s5303x1_3
private theorem p5303x0_1 : Sum (page 5303) 0 32 173753 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5303x1_2 : Sum (page 5303) 32 32 (-139990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5303x0_2 : Sum (page 5303) 0 64 33763 := join (a:=0) (n:=32) (m:=32) (z:=173753) (w:=(-139990)) p5303x0_1 p5303x1_2
private theorem p5303x2_3 : Sum (page 5303) 64 32 (-178815) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5303x3_4 : Sum (page 5303) 96 32 126832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5303x4_5 : Sum (page 5303) 128 32 18844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5303x3_5 : Sum (page 5303) 96 64 145676 := join (a:=96) (n:=32) (m:=32) (z:=126832) (w:=18844) p5303x3_4 p5303x4_5
private theorem p5303x2_5 : Sum (page 5303) 64 96 (-33139) := join (a:=64) (n:=32) (m:=64) (z:=(-178815)) (w:=145676) p5303x2_3 p5303x3_5
private theorem p5303x0_5 : Sum (page 5303) 0 160 624 := join (a:=0) (n:=64) (m:=96) (z:=33763) (w:=(-33139)) p5303x0_2 p5303x2_5
private theorem p5303x5_6 : Sum (page 5303) 160 32 6073 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5303x6_7 : Sum (page 5303) 192 32 (-82621) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5303x7_8 : Sum (page 5303) 224 32 91113 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5303x6_8 : Sum (page 5303) 192 64 8492 := join (a:=192) (n:=32) (m:=32) (z:=(-82621)) (w:=91113) p5303x6_7 p5303x7_8
private theorem p5303x5_8 : Sum (page 5303) 160 96 14565 := join (a:=160) (n:=32) (m:=64) (z:=6073) (w:=8492) p5303x5_6 p5303x6_8
private theorem p5303x8_9 : Sum (page 5303) 256 32 73946 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5303x9_10 : Sum (page 5303) 288 32 (-131371) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5303x10_11 : Sum (page 5303) 320 2 9149 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5303x9_11 : Sum (page 5303) 288 34 (-122222) := join (a:=288) (n:=32) (m:=2) (z:=(-131371)) (w:=9149) p5303x9_10 p5303x10_11
private theorem p5303x8_11 : Sum (page 5303) 256 66 (-48276) := join (a:=256) (n:=32) (m:=34) (z:=73946) (w:=(-122222)) p5303x8_9 p5303x9_11
private theorem p5303x5_11 : Sum (page 5303) 160 162 (-33711) := join (a:=160) (n:=96) (m:=66) (z:=14565) (w:=(-48276)) p5303x5_8 p5303x8_11
private theorem p5303x0_11 : Sum (page 5303) 0 322 (-33087) := join (a:=0) (n:=160) (m:=162) (z:=624) (w:=(-33711)) p5303x0_5 p5303x5_11
private theorem r5303 : Mixed 5303 5304 := rect_one (certify (K:=571) (blocks:=322) (s:=(-7453)) (t:=(-33087)) (by decide +kernel) s5303x0_3 p5303x0_11 (by decide +kernel))
private theorem g5303 : Mixed 5304 5309 := from_sparse (skip_interval (n:=5) (w:=0x4018080a08) (by decide +kernel))
private theorem s5309x0_1 : Sum (candidate 5309) 1 192 3229 := checked (by decide +kernel)
private theorem s5309x1_2 : Sum (candidate 5309) 193 192 (-6774) := checked (by decide +kernel)
private theorem s5309x2_3 : Sum (candidate 5309) 385 187 (-4103) := checked (by decide +kernel)
private theorem s5309x1_3 : Sum (candidate 5309) 193 379 (-10877) := join (a:=193) (n:=192) (m:=187) (z:=(-6774)) (w:=(-4103)) s5309x1_2 s5309x2_3
private theorem s5309x0_3 : Sum (candidate 5309) 1 571 (-7648) := join (a:=1) (n:=192) (m:=379) (z:=3229) (w:=(-10877)) s5309x0_1 s5309x1_3
private theorem p5309x0_1 : Sum (page 5309) 0 32 173524 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5309x1_2 : Sum (page 5309) 32 32 (-139857) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5309x0_2 : Sum (page 5309) 0 64 33667 := join (a:=0) (n:=32) (m:=32) (z:=173524) (w:=(-139857)) p5309x0_1 p5309x1_2
private theorem p5309x2_3 : Sum (page 5309) 64 32 (-178627) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5309x3_4 : Sum (page 5309) 96 32 126732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5309x4_5 : Sum (page 5309) 128 32 18788 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5309x3_5 : Sum (page 5309) 96 64 145520 := join (a:=96) (n:=32) (m:=32) (z:=126732) (w:=18788) p5309x3_4 p5309x4_5
private theorem p5309x2_5 : Sum (page 5309) 64 96 (-33107) := join (a:=64) (n:=32) (m:=64) (z:=(-178627)) (w:=145520) p5309x2_3 p5309x3_5
private theorem p5309x0_5 : Sum (page 5309) 0 160 560 := join (a:=0) (n:=64) (m:=96) (z:=33667) (w:=(-33107)) p5309x0_2 p5309x2_5
private theorem p5309x5_6 : Sum (page 5309) 160 32 6181 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5309x6_7 : Sum (page 5309) 192 32 (-82560) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5309x7_8 : Sum (page 5309) 224 32 91035 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5309x6_8 : Sum (page 5309) 192 64 8475 := join (a:=192) (n:=32) (m:=32) (z:=(-82560)) (w:=91035) p5309x6_7 p5309x7_8
private theorem p5309x5_8 : Sum (page 5309) 160 96 14656 := join (a:=160) (n:=32) (m:=64) (z:=6181) (w:=8475) p5309x5_6 p5309x6_8
private theorem p5309x8_9 : Sum (page 5309) 256 32 73885 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5309x9_10 : Sum (page 5309) 288 32 (-131143) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5309x10_11 : Sum (page 5309) 320 2 9150 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5309x9_11 : Sum (page 5309) 288 34 (-121993) := join (a:=288) (n:=32) (m:=2) (z:=(-131143)) (w:=9150) p5309x9_10 p5309x10_11
private theorem p5309x8_11 : Sum (page 5309) 256 66 (-48108) := join (a:=256) (n:=32) (m:=34) (z:=73885) (w:=(-121993)) p5309x8_9 p5309x9_11
private theorem p5309x5_11 : Sum (page 5309) 160 162 (-33452) := join (a:=160) (n:=96) (m:=66) (z:=14656) (w:=(-48108)) p5309x5_8 p5309x8_11
private theorem p5309x0_11 : Sum (page 5309) 0 322 (-32892) := join (a:=0) (n:=160) (m:=162) (z:=560) (w:=(-33452)) p5309x0_5 p5309x5_11
private theorem r5309 : Mixed 5309 5310 := rect_one (certify (K:=571) (blocks:=322) (s:=(-7648)) (t:=(-32892)) (by decide +kernel) s5309x0_3 p5309x0_11 (by decide +kernel))
private theorem g5309 : Mixed 5310 5323 := from_sparse (skip_interval (n:=13) (w:=0x2088203602068100a02019005e02) (by decide +kernel))
private theorem s5323x0_1 : Sum (candidate 5323) 1 192 3115 := checked (by decide +kernel)
private theorem s5323x1_2 : Sum (candidate 5323) 193 192 (-6702) := checked (by decide +kernel)
private theorem s5323x2_3 : Sum (candidate 5323) 385 185 (-4025) := checked (by decide +kernel)
private theorem s5323x1_3 : Sum (candidate 5323) 193 377 (-10727) := join (a:=193) (n:=192) (m:=185) (z:=(-6702)) (w:=(-4025)) s5323x1_2 s5323x2_3
private theorem s5323x0_3 : Sum (candidate 5323) 1 569 (-7612) := join (a:=1) (n:=192) (m:=377) (z:=3115) (w:=(-10727)) s5323x0_1 s5323x1_3
private theorem p5323x0_1 : Sum (page 5323) 0 32 173097 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5323x1_2 : Sum (page 5323) 32 32 (-139401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5323x0_2 : Sum (page 5323) 0 64 33696 := join (a:=0) (n:=32) (m:=32) (z:=173097) (w:=(-139401)) p5323x0_1 p5323x1_2
private theorem p5323x2_3 : Sum (page 5323) 64 32 (-178181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5323x3_4 : Sum (page 5323) 96 32 126307 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5323x4_5 : Sum (page 5323) 128 32 18762 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5323x3_5 : Sum (page 5323) 96 64 145069 := join (a:=96) (n:=32) (m:=32) (z:=126307) (w:=18762) p5323x3_4 p5323x4_5
private theorem p5323x2_5 : Sum (page 5323) 64 96 (-33112) := join (a:=64) (n:=32) (m:=64) (z:=(-178181)) (w:=145069) p5323x2_3 p5323x3_5
private theorem p5323x0_5 : Sum (page 5323) 0 160 584 := join (a:=0) (n:=64) (m:=96) (z:=33696) (w:=(-33112)) p5323x0_2 p5323x2_5
private theorem p5323x5_6 : Sum (page 5323) 160 32 6080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5323x6_7 : Sum (page 5323) 192 32 (-82295) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5323x7_8 : Sum (page 5323) 224 32 90844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5323x6_8 : Sum (page 5323) 192 64 8549 := join (a:=192) (n:=32) (m:=32) (z:=(-82295)) (w:=90844) p5323x6_7 p5323x7_8
private theorem p5323x5_8 : Sum (page 5323) 160 96 14629 := join (a:=160) (n:=32) (m:=64) (z:=6080) (w:=8549) p5323x5_6 p5323x6_8
private theorem p5323x8_9 : Sum (page 5323) 256 32 73713 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5323x9_10 : Sum (page 5323) 288 32 (-130843) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5323x10_11 : Sum (page 5323) 320 2 9131 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5323x9_11 : Sum (page 5323) 288 34 (-121712) := join (a:=288) (n:=32) (m:=2) (z:=(-130843)) (w:=9131) p5323x9_10 p5323x10_11
private theorem p5323x8_11 : Sum (page 5323) 256 66 (-47999) := join (a:=256) (n:=32) (m:=34) (z:=73713) (w:=(-121712)) p5323x8_9 p5323x9_11
private theorem p5323x5_11 : Sum (page 5323) 160 162 (-33370) := join (a:=160) (n:=96) (m:=66) (z:=14629) (w:=(-47999)) p5323x5_8 p5323x8_11
private theorem p5323x0_11 : Sum (page 5323) 0 322 (-32786) := join (a:=0) (n:=160) (m:=162) (z:=584) (w:=(-33370)) p5323x0_5 p5323x5_11
private theorem r5323 : Mixed 5323 5324 := rect_one (certify (K:=569) (blocks:=322) (s:=(-7612)) (t:=(-32786)) (by decide +kernel) s5323x0_3 p5323x0_11 (by decide +kernel))
private theorem g5323 : Mixed 5324 5329 := from_sparse (skip_interval (n:=5) (w:=0x10038080604) (by decide +kernel))
private theorem s5329x0_1 : Sum (candidate 5329) 1 192 3254 := checked (by decide +kernel)
private theorem s5329x1_2 : Sum (candidate 5329) 193 192 (-6896) := checked (by decide +kernel)
private theorem s5329x2_3 : Sum (candidate 5329) 385 185 (-4043) := checked (by decide +kernel)
private theorem s5329x1_3 : Sum (candidate 5329) 193 377 (-10939) := join (a:=193) (n:=192) (m:=185) (z:=(-6896)) (w:=(-4043)) s5329x1_2 s5329x2_3
private theorem s5329x0_3 : Sum (candidate 5329) 1 569 (-7685) := join (a:=1) (n:=192) (m:=377) (z:=3254) (w:=(-10939)) s5329x0_1 s5329x1_3
private theorem p5329x0_1 : Sum (page 5329) 0 32 172849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5329x1_2 : Sum (page 5329) 32 32 (-139266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5329x0_2 : Sum (page 5329) 0 64 33583 := join (a:=0) (n:=32) (m:=32) (z:=172849) (w:=(-139266)) p5329x0_1 p5329x1_2
private theorem p5329x2_3 : Sum (page 5329) 64 32 (-177972) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5329x3_4 : Sum (page 5329) 96 32 126226 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5329x4_5 : Sum (page 5329) 128 32 18722 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5329x3_5 : Sum (page 5329) 96 64 144948 := join (a:=96) (n:=32) (m:=32) (z:=126226) (w:=18722) p5329x3_4 p5329x4_5
private theorem p5329x2_5 : Sum (page 5329) 64 96 (-33024) := join (a:=64) (n:=32) (m:=64) (z:=(-177972)) (w:=144948) p5329x2_3 p5329x3_5
private theorem p5329x0_5 : Sum (page 5329) 0 160 559 := join (a:=0) (n:=64) (m:=96) (z:=33583) (w:=(-33024)) p5329x0_2 p5329x2_5
private theorem p5329x5_6 : Sum (page 5329) 160 32 6134 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5329x6_7 : Sum (page 5329) 192 32 (-82205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5329x7_8 : Sum (page 5329) 224 32 90748 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5329x6_8 : Sum (page 5329) 192 64 8543 := join (a:=192) (n:=32) (m:=32) (z:=(-82205)) (w:=90748) p5329x6_7 p5329x7_8
private theorem p5329x5_8 : Sum (page 5329) 160 96 14677 := join (a:=160) (n:=32) (m:=64) (z:=6134) (w:=8543) p5329x5_6 p5329x6_8
private theorem p5329x8_9 : Sum (page 5329) 256 32 73620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5329x9_10 : Sum (page 5329) 288 32 (-130676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5329x10_11 : Sum (page 5329) 320 2 9107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5329x9_11 : Sum (page 5329) 288 34 (-121569) := join (a:=288) (n:=32) (m:=2) (z:=(-130676)) (w:=9107) p5329x9_10 p5329x10_11
private theorem p5329x8_11 : Sum (page 5329) 256 66 (-47949) := join (a:=256) (n:=32) (m:=34) (z:=73620) (w:=(-121569)) p5329x8_9 p5329x9_11
private theorem p5329x5_11 : Sum (page 5329) 160 162 (-33272) := join (a:=160) (n:=96) (m:=66) (z:=14677) (w:=(-47949)) p5329x5_8 p5329x8_11
private theorem p5329x0_11 : Sum (page 5329) 0 322 (-32713) := join (a:=0) (n:=160) (m:=162) (z:=559) (w:=(-33272)) p5329x0_5 p5329x5_11
private theorem r5329 : Mixed 5329 5330 := rect_one (certify (K:=569) (blocks:=322) (s:=(-7685)) (t:=(-32713)) (by decide +kernel) s5329x0_3 p5329x0_11 (by decide +kernel))
private theorem g5329 : Mixed 5330 5333 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s5333x0_1 : Sum (candidate 5333) 1 192 2867 := checked (by decide +kernel)
private theorem s5333x1_2 : Sum (candidate 5333) 193 192 (-6521) := checked (by decide +kernel)
private theorem s5333x2_3 : Sum (candidate 5333) 385 186 (-4063) := checked (by decide +kernel)
private theorem s5333x1_3 : Sum (candidate 5333) 193 378 (-10584) := join (a:=193) (n:=192) (m:=186) (z:=(-6521)) (w:=(-4063)) s5333x1_2 s5333x2_3
private theorem s5333x0_3 : Sum (candidate 5333) 1 570 (-7717) := join (a:=1) (n:=192) (m:=378) (z:=2867) (w:=(-10584)) s5333x0_1 s5333x1_3
private theorem p5333x0_1 : Sum (page 5333) 0 32 172725 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5333x1_2 : Sum (page 5333) 32 32 (-139172) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5333x0_2 : Sum (page 5333) 0 64 33553 := join (a:=0) (n:=32) (m:=32) (z:=172725) (w:=(-139172)) p5333x0_1 p5333x1_2
private theorem p5333x2_3 : Sum (page 5333) 64 32 (-177850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5333x3_4 : Sum (page 5333) 96 32 126178 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5333x4_5 : Sum (page 5333) 128 32 18696 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5333x3_5 : Sum (page 5333) 96 64 144874 := join (a:=96) (n:=32) (m:=32) (z:=126178) (w:=18696) p5333x3_4 p5333x4_5
private theorem p5333x2_5 : Sum (page 5333) 64 96 (-32976) := join (a:=64) (n:=32) (m:=64) (z:=(-177850)) (w:=144874) p5333x2_3 p5333x3_5
private theorem p5333x0_5 : Sum (page 5333) 0 160 577 := join (a:=0) (n:=64) (m:=96) (z:=33553) (w:=(-32976)) p5333x0_2 p5333x2_5
private theorem p5333x5_6 : Sum (page 5333) 160 32 6025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5333x6_7 : Sum (page 5333) 192 32 (-82097) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5333x7_8 : Sum (page 5333) 224 32 90642 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5333x6_8 : Sum (page 5333) 192 64 8545 := join (a:=192) (n:=32) (m:=32) (z:=(-82097)) (w:=90642) p5333x6_7 p5333x7_8
private theorem p5333x5_8 : Sum (page 5333) 160 96 14570 := join (a:=160) (n:=32) (m:=64) (z:=6025) (w:=8545) p5333x5_6 p5333x6_8
private theorem p5333x8_9 : Sum (page 5333) 256 32 73573 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5333x9_10 : Sum (page 5333) 288 32 (-130590) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5333x10_11 : Sum (page 5333) 320 1 9688 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5333x9_11 : Sum (page 5333) 288 33 (-120902) := join (a:=288) (n:=32) (m:=1) (z:=(-130590)) (w:=9688) p5333x9_10 p5333x10_11
private theorem p5333x8_11 : Sum (page 5333) 256 65 (-47329) := join (a:=256) (n:=32) (m:=33) (z:=73573) (w:=(-120902)) p5333x8_9 p5333x9_11
private theorem p5333x5_11 : Sum (page 5333) 160 161 (-32759) := join (a:=160) (n:=96) (m:=65) (z:=14570) (w:=(-47329)) p5333x5_8 p5333x8_11
private theorem p5333x0_11 : Sum (page 5333) 0 321 (-32182) := join (a:=0) (n:=160) (m:=161) (z:=577) (w:=(-32759)) p5333x0_5 p5333x5_11
private theorem r5333 : Mixed 5333 5334 := rect_one (certify (K:=570) (blocks:=321) (s:=(-7717)) (t:=(-32182)) (by decide +kernel) s5333x0_3 p5333x0_11 (by decide +kernel))
private theorem g5333 : Mixed 5334 5347 := from_sparse (skip_interval (n:=13) (w:=0x2028800602188102602048200a02) (by decide +kernel))
private theorem s5347x0_1 : Sum (candidate 5347) 1 192 3082 := checked (by decide +kernel)
private theorem s5347x1_2 : Sum (candidate 5347) 193 192 (-6735) := checked (by decide +kernel)
private theorem s5347x2_3 : Sum (candidate 5347) 385 184 (-4014) := checked (by decide +kernel)
private theorem s5347x1_3 : Sum (candidate 5347) 193 376 (-10749) := join (a:=193) (n:=192) (m:=184) (z:=(-6735)) (w:=(-4014)) s5347x1_2 s5347x2_3
private theorem s5347x0_3 : Sum (candidate 5347) 1 568 (-7667) := join (a:=1) (n:=192) (m:=376) (z:=3082) (w:=(-10749)) s5347x0_1 s5347x1_3
private theorem p5347x0_1 : Sum (page 5347) 0 32 172300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5347x1_2 : Sum (page 5347) 32 32 (-138835) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5347x0_2 : Sum (page 5347) 0 64 33465 := join (a:=0) (n:=32) (m:=32) (z:=172300) (w:=(-138835)) p5347x0_1 p5347x1_2
private theorem p5347x2_3 : Sum (page 5347) 64 32 (-177353) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5347x3_4 : Sum (page 5347) 96 32 125785 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5347x4_5 : Sum (page 5347) 128 32 18676 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5347x3_5 : Sum (page 5347) 96 64 144461 := join (a:=96) (n:=32) (m:=32) (z:=125785) (w:=18676) p5347x3_4 p5347x4_5
private theorem p5347x2_5 : Sum (page 5347) 64 96 (-32892) := join (a:=64) (n:=32) (m:=64) (z:=(-177353)) (w:=144461) p5347x2_3 p5347x3_5
private theorem p5347x0_5 : Sum (page 5347) 0 160 573 := join (a:=0) (n:=64) (m:=96) (z:=33465) (w:=(-32892)) p5347x0_2 p5347x2_5
private theorem p5347x5_6 : Sum (page 5347) 160 32 6078 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5347x6_7 : Sum (page 5347) 192 32 (-81941) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5347x7_8 : Sum (page 5347) 224 32 90377 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5347x6_8 : Sum (page 5347) 192 64 8436 := join (a:=192) (n:=32) (m:=32) (z:=(-81941)) (w:=90377) p5347x6_7 p5347x7_8
private theorem p5347x5_8 : Sum (page 5347) 160 96 14514 := join (a:=160) (n:=32) (m:=64) (z:=6078) (w:=8436) p5347x5_6 p5347x6_8
private theorem p5347x8_9 : Sum (page 5347) 256 32 73435 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5347x9_10 : Sum (page 5347) 288 32 (-130265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5347x10_11 : Sum (page 5347) 320 1 9651 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5347x9_11 : Sum (page 5347) 288 33 (-120614) := join (a:=288) (n:=32) (m:=1) (z:=(-130265)) (w:=9651) p5347x9_10 p5347x10_11
private theorem p5347x8_11 : Sum (page 5347) 256 65 (-47179) := join (a:=256) (n:=32) (m:=33) (z:=73435) (w:=(-120614)) p5347x8_9 p5347x9_11
private theorem p5347x5_11 : Sum (page 5347) 160 161 (-32665) := join (a:=160) (n:=96) (m:=65) (z:=14514) (w:=(-47179)) p5347x5_8 p5347x8_11
private theorem p5347x0_11 : Sum (page 5347) 0 321 (-32092) := join (a:=0) (n:=160) (m:=161) (z:=573) (w:=(-32665)) p5347x0_5 p5347x5_11
private theorem r5347 : Mixed 5347 5348 := rect_one (certify (K:=568) (blocks:=321) (s:=(-7667)) (t:=(-32092)) (by decide +kernel) s5347x0_3 p5347x0_11 (by decide +kernel))
private theorem g5347 : Mixed 5348 5351 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s5351x0_1 : Sum (candidate 5351) 1 192 2921 := checked (by decide +kernel)
private theorem s5351x1_2 : Sum (candidate 5351) 193 192 (-6571) := checked (by decide +kernel)
private theorem s5351x2_3 : Sum (candidate 5351) 385 184 (-4193) := checked (by decide +kernel)
private theorem s5351x1_3 : Sum (candidate 5351) 193 376 (-10764) := join (a:=193) (n:=192) (m:=184) (z:=(-6571)) (w:=(-4193)) s5351x1_2 s5351x2_3
private theorem s5351x0_3 : Sum (candidate 5351) 1 568 (-7843) := join (a:=1) (n:=192) (m:=376) (z:=2921) (w:=(-10764)) s5351x0_1 s5351x1_3
private theorem p5351x0_1 : Sum (page 5351) 0 32 172117 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5351x1_2 : Sum (page 5351) 32 32 (-138695) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5351x0_2 : Sum (page 5351) 0 64 33422 := join (a:=0) (n:=32) (m:=32) (z:=172117) (w:=(-138695)) p5351x0_1 p5351x1_2
private theorem p5351x2_3 : Sum (page 5351) 64 32 (-177181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5351x3_4 : Sum (page 5351) 96 32 125673 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5351x4_5 : Sum (page 5351) 128 32 18632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5351x3_5 : Sum (page 5351) 96 64 144305 := join (a:=96) (n:=32) (m:=32) (z:=125673) (w:=18632) p5351x3_4 p5351x4_5
private theorem p5351x2_5 : Sum (page 5351) 64 96 (-32876) := join (a:=64) (n:=32) (m:=64) (z:=(-177181)) (w:=144305) p5351x2_3 p5351x3_5
private theorem p5351x0_5 : Sum (page 5351) 0 160 546 := join (a:=0) (n:=64) (m:=96) (z:=33422) (w:=(-32876)) p5351x0_2 p5351x2_5
private theorem p5351x5_6 : Sum (page 5351) 160 32 6117 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5351x6_7 : Sum (page 5351) 192 32 (-81782) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5351x7_8 : Sum (page 5351) 224 32 90408 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5351x6_8 : Sum (page 5351) 192 64 8626 := join (a:=192) (n:=32) (m:=32) (z:=(-81782)) (w:=90408) p5351x6_7 p5351x7_8
private theorem p5351x5_8 : Sum (page 5351) 160 96 14743 := join (a:=160) (n:=32) (m:=64) (z:=6117) (w:=8626) p5351x5_6 p5351x6_8
private theorem p5351x8_9 : Sum (page 5351) 256 32 73272 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5351x9_10 : Sum (page 5351) 288 32 (-130129) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5351x10_11 : Sum (page 5351) 320 1 9652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5351x9_11 : Sum (page 5351) 288 33 (-120477) := join (a:=288) (n:=32) (m:=1) (z:=(-130129)) (w:=9652) p5351x9_10 p5351x10_11
private theorem p5351x8_11 : Sum (page 5351) 256 65 (-47205) := join (a:=256) (n:=32) (m:=33) (z:=73272) (w:=(-120477)) p5351x8_9 p5351x9_11
private theorem p5351x5_11 : Sum (page 5351) 160 161 (-32462) := join (a:=160) (n:=96) (m:=65) (z:=14743) (w:=(-47205)) p5351x5_8 p5351x8_11
private theorem p5351x0_11 : Sum (page 5351) 0 321 (-31916) := join (a:=0) (n:=160) (m:=161) (z:=546) (w:=(-32462)) p5351x0_5 p5351x5_11
private theorem r5351 : Mixed 5351 5352 := rect_one (certify (K:=568) (blocks:=321) (s:=(-7843)) (t:=(-31916)) (by decide +kernel) s5351x0_3 p5351x0_11 (by decide +kernel))
private theorem g5351 : Mixed 5352 5381 := from_sparse (skip_interval (n:=29) (w:=0x4018082615158083604148080e08018080a040f80806100b8081604048086a08) (by decide +kernel))
private theorem s5381x0_1 : Sum (candidate 5381) 1 192 2918 := checked (by decide +kernel)
private theorem s5381x1_2 : Sum (candidate 5381) 193 192 (-6409) := checked (by decide +kernel)
private theorem s5381x2_3 : Sum (candidate 5381) 385 183 (-4262) := checked (by decide +kernel)
private theorem s5381x1_3 : Sum (candidate 5381) 193 375 (-10671) := join (a:=193) (n:=192) (m:=183) (z:=(-6409)) (w:=(-4262)) s5381x1_2 s5381x2_3
private theorem s5381x0_3 : Sum (candidate 5381) 1 567 (-7753) := join (a:=1) (n:=192) (m:=375) (z:=2918) (w:=(-10671)) s5381x0_1 s5381x1_3
private theorem p5381x0_1 : Sum (page 5381) 0 32 171209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5381x1_2 : Sum (page 5381) 32 32 (-137963) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5381x0_2 : Sum (page 5381) 0 64 33246 := join (a:=0) (n:=32) (m:=32) (z:=171209) (w:=(-137963)) p5381x0_1 p5381x1_2
private theorem p5381x2_3 : Sum (page 5381) 64 32 (-176259) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5381x3_4 : Sum (page 5381) 96 32 125033 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5381x4_5 : Sum (page 5381) 128 32 18568 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5381x3_5 : Sum (page 5381) 96 64 143601 := join (a:=96) (n:=32) (m:=32) (z:=125033) (w:=18568) p5381x3_4 p5381x4_5
private theorem p5381x2_5 : Sum (page 5381) 64 96 (-32658) := join (a:=64) (n:=32) (m:=64) (z:=(-176259)) (w:=143601) p5381x2_3 p5381x3_5
private theorem p5381x0_5 : Sum (page 5381) 0 160 588 := join (a:=0) (n:=64) (m:=96) (z:=33246) (w:=(-32658)) p5381x0_2 p5381x2_5
private theorem p5381x5_6 : Sum (page 5381) 160 32 6004 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5381x6_7 : Sum (page 5381) 192 32 (-81397) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5381x5_7 : Sum (page 5381) 160 64 (-75393) := join (a:=160) (n:=32) (m:=32) (z:=6004) (w:=(-81397)) p5381x5_6 p5381x6_7
private theorem p5381x7_8 : Sum (page 5381) 224 32 89727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5381x8_9 : Sum (page 5381) 256 32 72877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5381x9_10 : Sum (page 5381) 288 32 (-129374) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5381x8_10 : Sum (page 5381) 256 64 (-56497) := join (a:=256) (n:=32) (m:=32) (z:=72877) (w:=(-129374)) p5381x8_9 p5381x9_10
private theorem p5381x7_10 : Sum (page 5381) 224 96 33230 := join (a:=224) (n:=32) (m:=64) (z:=89727) (w:=(-56497)) p5381x7_8 p5381x8_10
private theorem p5381x5_10 : Sum (page 5381) 160 160 (-42163) := join (a:=160) (n:=64) (m:=96) (z:=(-75393)) (w:=33230) p5381x5_7 p5381x7_10
private theorem p5381x0_10 : Sum (page 5381) 0 320 (-41575) := join (a:=0) (n:=160) (m:=160) (z:=588) (w:=(-42163)) p5381x0_5 p5381x5_10
private theorem r5381 : Mixed 5381 5382 := rect_one (certify (K:=567) (blocks:=320) (s:=(-7753)) (t:=(-41575)) (by decide +kernel) s5381x0_3 p5381x0_10 (by decide +kernel))
private theorem g5381 : Mixed 5382 5387 := from_sparse (skip_interval (n:=5) (w:=0x2018200e02) (by decide +kernel))
private theorem s5387x0_1 : Sum (candidate 5387) 1 192 2967 := checked (by decide +kernel)
private theorem s5387x1_2 : Sum (candidate 5387) 193 192 (-6407) := checked (by decide +kernel)
private theorem s5387x2_3 : Sum (candidate 5387) 385 182 (-4332) := checked (by decide +kernel)
private theorem s5387x1_3 : Sum (candidate 5387) 193 374 (-10739) := join (a:=193) (n:=192) (m:=182) (z:=(-6407)) (w:=(-4332)) s5387x1_2 s5387x2_3
private theorem s5387x0_3 : Sum (candidate 5387) 1 566 (-7772) := join (a:=1) (n:=192) (m:=374) (z:=2967) (w:=(-10739)) s5387x0_1 s5387x1_3
private theorem p5387x0_1 : Sum (page 5387) 0 32 170979 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5387x1_2 : Sum (page 5387) 32 32 (-137867) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5387x0_2 : Sum (page 5387) 0 64 33112 := join (a:=0) (n:=32) (m:=32) (z:=170979) (w:=(-137867)) p5387x0_1 p5387x1_2
private theorem p5387x2_3 : Sum (page 5387) 64 32 (-176014) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5387x3_4 : Sum (page 5387) 96 32 124844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5387x4_5 : Sum (page 5387) 128 32 18566 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5387x3_5 : Sum (page 5387) 96 64 143410 := join (a:=96) (n:=32) (m:=32) (z:=124844) (w:=18566) p5387x3_4 p5387x4_5
private theorem p5387x2_5 : Sum (page 5387) 64 96 (-32604) := join (a:=64) (n:=32) (m:=64) (z:=(-176014)) (w:=143410) p5387x2_3 p5387x3_5
private theorem p5387x0_5 : Sum (page 5387) 0 160 508 := join (a:=0) (n:=64) (m:=96) (z:=33112) (w:=(-32604)) p5387x0_2 p5387x2_5
private theorem p5387x5_6 : Sum (page 5387) 160 32 6049 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5387x6_7 : Sum (page 5387) 192 32 (-81275) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5387x5_7 : Sum (page 5387) 160 64 (-75226) := join (a:=160) (n:=32) (m:=32) (z:=6049) (w:=(-81275)) p5387x5_6 p5387x6_7
private theorem p5387x7_8 : Sum (page 5387) 224 32 89683 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5387x8_9 : Sum (page 5387) 256 32 72832 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5387x9_10 : Sum (page 5387) 288 32 (-129266) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5387x8_10 : Sum (page 5387) 256 64 (-56434) := join (a:=256) (n:=32) (m:=32) (z:=72832) (w:=(-129266)) p5387x8_9 p5387x9_10
private theorem p5387x7_10 : Sum (page 5387) 224 96 33249 := join (a:=224) (n:=32) (m:=64) (z:=89683) (w:=(-56434)) p5387x7_8 p5387x8_10
private theorem p5387x5_10 : Sum (page 5387) 160 160 (-41977) := join (a:=160) (n:=64) (m:=96) (z:=(-75226)) (w:=33249) p5387x5_7 p5387x7_10
private theorem p5387x0_10 : Sum (page 5387) 0 320 (-41469) := join (a:=0) (n:=160) (m:=160) (z:=508) (w:=(-41977)) p5387x0_5 p5387x5_10
private theorem r5387 : Mixed 5387 5388 := rect_one (certify (K:=566) (blocks:=320) (s:=(-7772)) (t:=(-41469)) (by decide +kernel) s5387x0_3 p5387x0_10 (by decide +kernel))
private theorem g5387 : Mixed 5388 5393 := from_sparse (skip_interval (n:=5) (w:=0x10048082204) (by decide +kernel))
private theorem s5393x0_1 : Sum (candidate 5393) 1 192 2972 := checked (by decide +kernel)
private theorem s5393x1_2 : Sum (candidate 5393) 193 192 (-6429) := checked (by decide +kernel)
private theorem s5393x2_3 : Sum (candidate 5393) 385 181 (-4269) := checked (by decide +kernel)
private theorem s5393x1_3 : Sum (candidate 5393) 193 373 (-10698) := join (a:=193) (n:=192) (m:=181) (z:=(-6429)) (w:=(-4269)) s5393x1_2 s5393x2_3
private theorem s5393x0_3 : Sum (candidate 5393) 1 565 (-7726) := join (a:=1) (n:=192) (m:=373) (z:=2972) (w:=(-10698)) s5393x0_1 s5393x1_3
private theorem p5393x0_1 : Sum (page 5393) 0 32 170787 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5393x1_2 : Sum (page 5393) 32 32 (-137627) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5393x0_2 : Sum (page 5393) 0 64 33160 := join (a:=0) (n:=32) (m:=32) (z:=170787) (w:=(-137627)) p5393x0_1 p5393x1_2
private theorem p5393x2_3 : Sum (page 5393) 64 32 (-175838) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5393x3_4 : Sum (page 5393) 96 32 124663 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5393x4_5 : Sum (page 5393) 128 32 18509 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5393x3_5 : Sum (page 5393) 96 64 143172 := join (a:=96) (n:=32) (m:=32) (z:=124663) (w:=18509) p5393x3_4 p5393x4_5
private theorem p5393x2_5 : Sum (page 5393) 64 96 (-32666) := join (a:=64) (n:=32) (m:=64) (z:=(-175838)) (w:=143172) p5393x2_3 p5393x3_5
private theorem p5393x0_5 : Sum (page 5393) 0 160 494 := join (a:=0) (n:=64) (m:=96) (z:=33160) (w:=(-32666)) p5393x0_2 p5393x2_5
private theorem p5393x5_6 : Sum (page 5393) 160 32 5950 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5393x6_7 : Sum (page 5393) 192 32 (-81201) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5393x5_7 : Sum (page 5393) 160 64 (-75251) := join (a:=160) (n:=32) (m:=32) (z:=5950) (w:=(-81201)) p5393x5_6 p5393x6_7
private theorem p5393x7_8 : Sum (page 5393) 224 32 89660 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5393x8_9 : Sum (page 5393) 256 32 72820 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5393x9_10 : Sum (page 5393) 288 32 (-129151) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5393x8_10 : Sum (page 5393) 256 64 (-56331) := join (a:=256) (n:=32) (m:=32) (z:=72820) (w:=(-129151)) p5393x8_9 p5393x9_10
private theorem p5393x7_10 : Sum (page 5393) 224 96 33329 := join (a:=224) (n:=32) (m:=64) (z:=89660) (w:=(-56331)) p5393x7_8 p5393x8_10
private theorem p5393x5_10 : Sum (page 5393) 160 160 (-41922) := join (a:=160) (n:=64) (m:=96) (z:=(-75251)) (w:=33329) p5393x5_7 p5393x7_10
private theorem p5393x0_10 : Sum (page 5393) 0 320 (-41428) := join (a:=0) (n:=160) (m:=160) (z:=494) (w:=(-41922)) p5393x0_5 p5393x5_10
private theorem r5393 : Mixed 5393 5394 := rect_one (certify (K:=565) (blocks:=320) (s:=(-7726)) (t:=(-41428)) (by decide +kernel) s5393x0_3 p5393x0_10 (by decide +kernel))
private theorem g5393 : Mixed 5394 5399 := from_sparse (skip_interval (n:=5) (w:=0x2018100a02) (by decide +kernel))
private theorem s5399x0_1 : Sum (candidate 5399) 1 192 2905 := checked (by decide +kernel)
private theorem s5399x1_2 : Sum (candidate 5399) 193 192 (-6401) := checked (by decide +kernel)
private theorem s5399x2_3 : Sum (candidate 5399) 385 183 (-4553) := checked (by decide +kernel)
private theorem s5399x1_3 : Sum (candidate 5399) 193 375 (-10954) := join (a:=193) (n:=192) (m:=183) (z:=(-6401)) (w:=(-4553)) s5399x1_2 s5399x2_3
private theorem s5399x0_3 : Sum (candidate 5399) 1 567 (-8049) := join (a:=1) (n:=192) (m:=375) (z:=2905) (w:=(-10954)) s5399x0_1 s5399x1_3
private theorem p5399x0_1 : Sum (page 5399) 0 32 170650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5399x1_2 : Sum (page 5399) 32 32 (-137488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5399x0_2 : Sum (page 5399) 0 64 33162 := join (a:=0) (n:=32) (m:=32) (z:=170650) (w:=(-137488)) p5399x0_1 p5399x1_2
private theorem p5399x2_3 : Sum (page 5399) 64 32 (-175701) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5399x3_4 : Sum (page 5399) 96 32 124562 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5399x4_5 : Sum (page 5399) 128 32 18475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5399x3_5 : Sum (page 5399) 96 64 143037 := join (a:=96) (n:=32) (m:=32) (z:=124562) (w:=18475) p5399x3_4 p5399x4_5
private theorem p5399x2_5 : Sum (page 5399) 64 96 (-32664) := join (a:=64) (n:=32) (m:=64) (z:=(-175701)) (w:=143037) p5399x2_3 p5399x3_5
private theorem p5399x0_5 : Sum (page 5399) 0 160 498 := join (a:=0) (n:=64) (m:=96) (z:=33162) (w:=(-32664)) p5399x0_2 p5399x2_5
private theorem p5399x5_6 : Sum (page 5399) 160 32 6015 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5399x6_7 : Sum (page 5399) 192 32 (-81093) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5399x5_7 : Sum (page 5399) 160 64 (-75078) := join (a:=160) (n:=32) (m:=32) (z:=6015) (w:=(-81093)) p5399x5_6 p5399x6_7
private theorem p5399x7_8 : Sum (page 5399) 224 32 89599 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5399x8_9 : Sum (page 5399) 256 32 72677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5399x9_10 : Sum (page 5399) 288 31 (-113666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5399x8_10 : Sum (page 5399) 256 63 (-40989) := join (a:=256) (n:=32) (m:=31) (z:=72677) (w:=(-113666)) p5399x8_9 p5399x9_10
private theorem p5399x7_10 : Sum (page 5399) 224 95 48610 := join (a:=224) (n:=32) (m:=63) (z:=89599) (w:=(-40989)) p5399x7_8 p5399x8_10
private theorem p5399x5_10 : Sum (page 5399) 160 159 (-26468) := join (a:=160) (n:=64) (m:=95) (z:=(-75078)) (w:=48610) p5399x5_7 p5399x7_10
private theorem p5399x0_10 : Sum (page 5399) 0 319 (-25970) := join (a:=0) (n:=160) (m:=159) (z:=498) (w:=(-26468)) p5399x0_5 p5399x5_10
private theorem r5399 : Mixed 5399 5400 := rect_one (certify (K:=567) (blocks:=319) (s:=(-8049)) (t:=(-25970)) (by decide +kernel) s5399x0_3 p5399x0_10 (by decide +kernel))
private theorem g5399 : Mixed 5400 5407 := from_sparse (skip_interval (n:=7) (w:=0x80a04018081608) (by decide +kernel))
private theorem s5407x0_1 : Sum (candidate 5407) 1 192 3033 := checked (by decide +kernel)
private theorem s5407x1_2 : Sum (candidate 5407) 193 192 (-6643) := checked (by decide +kernel)
private theorem s5407x2_3 : Sum (candidate 5407) 385 182 (-4341) := checked (by decide +kernel)
private theorem s5407x1_3 : Sum (candidate 5407) 193 374 (-10984) := join (a:=193) (n:=192) (m:=182) (z:=(-6643)) (w:=(-4341)) s5407x1_2 s5407x2_3
private theorem s5407x0_3 : Sum (candidate 5407) 1 566 (-7951) := join (a:=1) (n:=192) (m:=374) (z:=3033) (w:=(-10984)) s5407x0_1 s5407x1_3
private theorem p5407x0_1 : Sum (page 5407) 0 32 170325 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5407x1_2 : Sum (page 5407) 32 32 (-137237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5407x0_2 : Sum (page 5407) 0 64 33088 := join (a:=0) (n:=32) (m:=32) (z:=170325) (w:=(-137237)) p5407x0_1 p5407x1_2
private theorem p5407x2_3 : Sum (page 5407) 64 32 (-175395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5407x3_4 : Sum (page 5407) 96 32 124420 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5407x4_5 : Sum (page 5407) 128 32 18462 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5407x3_5 : Sum (page 5407) 96 64 142882 := join (a:=96) (n:=32) (m:=32) (z:=124420) (w:=18462) p5407x3_4 p5407x4_5
private theorem p5407x2_5 : Sum (page 5407) 64 96 (-32513) := join (a:=64) (n:=32) (m:=64) (z:=(-175395)) (w:=142882) p5407x2_3 p5407x3_5
private theorem p5407x0_5 : Sum (page 5407) 0 160 575 := join (a:=0) (n:=64) (m:=96) (z:=33088) (w:=(-32513)) p5407x0_2 p5407x2_5
private theorem p5407x5_6 : Sum (page 5407) 160 32 5970 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5407x6_7 : Sum (page 5407) 192 32 (-81028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5407x5_7 : Sum (page 5407) 160 64 (-75058) := join (a:=160) (n:=32) (m:=32) (z:=5970) (w:=(-81028)) p5407x5_6 p5407x6_7
private theorem p5407x7_8 : Sum (page 5407) 224 32 89426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5407x8_9 : Sum (page 5407) 256 32 72586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5407x9_10 : Sum (page 5407) 288 31 (-113537) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5407x8_10 : Sum (page 5407) 256 63 (-40951) := join (a:=256) (n:=32) (m:=31) (z:=72586) (w:=(-113537)) p5407x8_9 p5407x9_10
private theorem p5407x7_10 : Sum (page 5407) 224 95 48475 := join (a:=224) (n:=32) (m:=63) (z:=89426) (w:=(-40951)) p5407x7_8 p5407x8_10
private theorem p5407x5_10 : Sum (page 5407) 160 159 (-26583) := join (a:=160) (n:=64) (m:=95) (z:=(-75058)) (w:=48475) p5407x5_7 p5407x7_10
private theorem p5407x0_10 : Sum (page 5407) 0 319 (-26008) := join (a:=0) (n:=160) (m:=159) (z:=575) (w:=(-26583)) p5407x0_5 p5407x5_10
private theorem r5407 : Mixed 5407 5408 := rect_one (certify (K:=566) (blocks:=319) (s:=(-7951)) (t:=(-26008)) (by decide +kernel) s5407x0_3 p5407x0_10 (by decide +kernel))
private theorem g5407 : Mixed 5408 5413 := from_sparse (skip_interval (n:=5) (w:=0x4038081220) (by decide +kernel))
private theorem s5413x0_1 : Sum (candidate 5413) 1 192 2687 := checked (by decide +kernel)
private theorem s5413x1_2 : Sum (candidate 5413) 193 192 (-6060) := checked (by decide +kernel)
private theorem s5413x2_3 : Sum (candidate 5413) 385 181 (-4486) := checked (by decide +kernel)
private theorem s5413x1_3 : Sum (candidate 5413) 193 373 (-10546) := join (a:=193) (n:=192) (m:=181) (z:=(-6060)) (w:=(-4486)) s5413x1_2 s5413x2_3
private theorem s5413x0_3 : Sum (candidate 5413) 1 565 (-7859) := join (a:=1) (n:=192) (m:=373) (z:=2687) (w:=(-10546)) s5413x0_1 s5413x1_3
private theorem p5413x0_1 : Sum (page 5413) 0 32 170175 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5413x1_2 : Sum (page 5413) 32 32 (-137102) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5413x0_2 : Sum (page 5413) 0 64 33073 := join (a:=0) (n:=32) (m:=32) (z:=170175) (w:=(-137102)) p5413x0_1 p5413x1_2
private theorem p5413x2_3 : Sum (page 5413) 64 32 (-175231) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5413x3_4 : Sum (page 5413) 96 32 124265 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5413x4_5 : Sum (page 5413) 128 32 18442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5413x3_5 : Sum (page 5413) 96 64 142707 := join (a:=96) (n:=32) (m:=32) (z:=124265) (w:=18442) p5413x3_4 p5413x4_5
private theorem p5413x2_5 : Sum (page 5413) 64 96 (-32524) := join (a:=64) (n:=32) (m:=64) (z:=(-175231)) (w:=142707) p5413x2_3 p5413x3_5
private theorem p5413x0_5 : Sum (page 5413) 0 160 549 := join (a:=0) (n:=64) (m:=96) (z:=33073) (w:=(-32524)) p5413x0_2 p5413x2_5
private theorem p5413x5_6 : Sum (page 5413) 160 32 6025 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5413x6_7 : Sum (page 5413) 192 32 (-80959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5413x5_7 : Sum (page 5413) 160 64 (-74934) := join (a:=160) (n:=32) (m:=32) (z:=6025) (w:=(-80959)) p5413x5_6 p5413x6_7
private theorem p5413x7_8 : Sum (page 5413) 224 32 89355 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5413x8_9 : Sum (page 5413) 256 32 72475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5413x9_10 : Sum (page 5413) 288 31 (-113485) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5413x8_10 : Sum (page 5413) 256 63 (-41010) := join (a:=256) (n:=32) (m:=31) (z:=72475) (w:=(-113485)) p5413x8_9 p5413x9_10
private theorem p5413x7_10 : Sum (page 5413) 224 95 48345 := join (a:=224) (n:=32) (m:=63) (z:=89355) (w:=(-41010)) p5413x7_8 p5413x8_10
private theorem p5413x5_10 : Sum (page 5413) 160 159 (-26589) := join (a:=160) (n:=64) (m:=95) (z:=(-74934)) (w:=48345) p5413x5_7 p5413x7_10
private theorem p5413x0_10 : Sum (page 5413) 0 319 (-26040) := join (a:=0) (n:=160) (m:=159) (z:=549) (w:=(-26589)) p5413x0_5 p5413x5_10
private theorem r5413 : Mixed 5413 5414 := rect_one (certify (K:=565) (blocks:=319) (s:=(-7859)) (t:=(-26040)) (by decide +kernel) s5413x0_3 p5413x0_10 (by decide +kernel))
private theorem g5413 : Mixed 5414 5417 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s5417x0_1 : Sum (candidate 5417) 1 192 3166 := checked (by decide +kernel)
private theorem s5417x1_2 : Sum (candidate 5417) 193 192 (-6505) := checked (by decide +kernel)
private theorem s5417x2_3 : Sum (candidate 5417) 385 181 (-4500) := checked (by decide +kernel)
private theorem s5417x1_3 : Sum (candidate 5417) 193 373 (-11005) := join (a:=193) (n:=192) (m:=181) (z:=(-6505)) (w:=(-4500)) s5417x1_2 s5417x2_3
private theorem s5417x0_3 : Sum (candidate 5417) 1 565 (-7839) := join (a:=1) (n:=192) (m:=373) (z:=3166) (w:=(-11005)) s5417x0_1 s5417x1_3
private theorem p5417x0_1 : Sum (page 5417) 0 32 170083 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5417x1_2 : Sum (page 5417) 32 32 (-137047) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5417x0_2 : Sum (page 5417) 0 64 33036 := join (a:=0) (n:=32) (m:=32) (z:=170083) (w:=(-137047)) p5417x0_1 p5417x1_2
private theorem p5417x2_3 : Sum (page 5417) 64 32 (-175067) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5417x3_4 : Sum (page 5417) 96 32 124148 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5417x4_5 : Sum (page 5417) 128 32 18452 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5417x3_5 : Sum (page 5417) 96 64 142600 := join (a:=96) (n:=32) (m:=32) (z:=124148) (w:=18452) p5417x3_4 p5417x4_5
private theorem p5417x2_5 : Sum (page 5417) 64 96 (-32467) := join (a:=64) (n:=32) (m:=64) (z:=(-175067)) (w:=142600) p5417x2_3 p5417x3_5
private theorem p5417x0_5 : Sum (page 5417) 0 160 569 := join (a:=0) (n:=64) (m:=96) (z:=33036) (w:=(-32467)) p5417x0_2 p5417x2_5
private theorem p5417x5_6 : Sum (page 5417) 160 32 5939 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5417x6_7 : Sum (page 5417) 192 32 (-80845) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5417x5_7 : Sum (page 5417) 160 64 (-74906) := join (a:=160) (n:=32) (m:=32) (z:=5939) (w:=(-80845)) p5417x5_6 p5417x6_7
private theorem p5417x7_8 : Sum (page 5417) 224 32 89217 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5417x8_9 : Sum (page 5417) 256 32 72389 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5417x9_10 : Sum (page 5417) 288 31 (-113329) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5417x8_10 : Sum (page 5417) 256 63 (-40940) := join (a:=256) (n:=32) (m:=31) (z:=72389) (w:=(-113329)) p5417x8_9 p5417x9_10
private theorem p5417x7_10 : Sum (page 5417) 224 95 48277 := join (a:=224) (n:=32) (m:=63) (z:=89217) (w:=(-40940)) p5417x7_8 p5417x8_10
private theorem p5417x5_10 : Sum (page 5417) 160 159 (-26629) := join (a:=160) (n:=64) (m:=95) (z:=(-74906)) (w:=48277) p5417x5_7 p5417x7_10
private theorem p5417x0_10 : Sum (page 5417) 0 319 (-26060) := join (a:=0) (n:=160) (m:=159) (z:=569) (w:=(-26629)) p5417x0_5 p5417x5_10
private theorem r5417 : Mixed 5417 5418 := rect_one (certify (K:=565) (blocks:=319) (s:=(-7839)) (t:=(-26060)) (by decide +kernel) s5417x0_3 p5417x0_10 (by decide +kernel))
private theorem g5417 : Mixed 5418 5419 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s5419x0_1 : Sum (candidate 5419) 1 192 3067 := checked (by decide +kernel)
private theorem s5419x1_2 : Sum (candidate 5419) 193 192 (-6479) := checked (by decide +kernel)
private theorem s5419x2_3 : Sum (candidate 5419) 385 180 (-4500) := checked (by decide +kernel)
private theorem s5419x1_3 : Sum (candidate 5419) 193 372 (-10979) := join (a:=193) (n:=192) (m:=180) (z:=(-6479)) (w:=(-4500)) s5419x1_2 s5419x2_3
private theorem s5419x0_3 : Sum (candidate 5419) 1 564 (-7912) := join (a:=1) (n:=192) (m:=372) (z:=3067) (w:=(-10979)) s5419x0_1 s5419x1_3
private theorem p5419x0_1 : Sum (page 5419) 0 32 169974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5419x1_2 : Sum (page 5419) 32 32 (-136978) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5419x0_2 : Sum (page 5419) 0 64 32996 := join (a:=0) (n:=32) (m:=32) (z:=169974) (w:=(-136978)) p5419x0_1 p5419x1_2
private theorem p5419x2_3 : Sum (page 5419) 64 32 (-174977) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5419x3_4 : Sum (page 5419) 96 32 124153 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5419x4_5 : Sum (page 5419) 128 32 18423 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5419x3_5 : Sum (page 5419) 96 64 142576 := join (a:=96) (n:=32) (m:=32) (z:=124153) (w:=18423) p5419x3_4 p5419x4_5
private theorem p5419x2_5 : Sum (page 5419) 64 96 (-32401) := join (a:=64) (n:=32) (m:=64) (z:=(-174977)) (w:=142576) p5419x2_3 p5419x3_5
private theorem p5419x0_5 : Sum (page 5419) 0 160 595 := join (a:=0) (n:=64) (m:=96) (z:=32996) (w:=(-32401)) p5419x0_2 p5419x2_5
private theorem p5419x5_6 : Sum (page 5419) 160 32 5960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5419x6_7 : Sum (page 5419) 192 32 (-80873) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5419x5_7 : Sum (page 5419) 160 64 (-74913) := join (a:=160) (n:=32) (m:=32) (z:=5960) (w:=(-80873)) p5419x5_6 p5419x6_7
private theorem p5419x7_8 : Sum (page 5419) 224 32 89280 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5419x8_9 : Sum (page 5419) 256 32 72378 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5419x9_10 : Sum (page 5419) 288 31 (-113267) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5419x8_10 : Sum (page 5419) 256 63 (-40889) := join (a:=256) (n:=32) (m:=31) (z:=72378) (w:=(-113267)) p5419x8_9 p5419x9_10
private theorem p5419x7_10 : Sum (page 5419) 224 95 48391 := join (a:=224) (n:=32) (m:=63) (z:=89280) (w:=(-40889)) p5419x7_8 p5419x8_10
private theorem p5419x5_10 : Sum (page 5419) 160 159 (-26522) := join (a:=160) (n:=64) (m:=95) (z:=(-74913)) (w:=48391) p5419x5_7 p5419x7_10
private theorem p5419x0_10 : Sum (page 5419) 0 319 (-25927) := join (a:=0) (n:=160) (m:=159) (z:=595) (w:=(-26522)) p5419x0_5 p5419x5_10
private theorem r5419 : Mixed 5419 5420 := rect_one (certify (K:=564) (blocks:=319) (s:=(-7912)) (t:=(-25927)) (by decide +kernel) s5419x0_3 p5419x0_10 (by decide +kernel))
private theorem g5419 : Mixed 5420 5431 := from_sparse (skip_interval (n:=11) (w:=0x87a04218083210058080604) (by decide +kernel))
private theorem s5431x0_1 : Sum (candidate 5431) 1 192 3203 := checked (by decide +kernel)
private theorem s5431x1_2 : Sum (candidate 5431) 193 192 (-6455) := checked (by decide +kernel)
private theorem s5431x2_3 : Sum (candidate 5431) 385 179 (-4456) := checked (by decide +kernel)
private theorem s5431x1_3 : Sum (candidate 5431) 193 371 (-10911) := join (a:=193) (n:=192) (m:=179) (z:=(-6455)) (w:=(-4456)) s5431x1_2 s5431x2_3
private theorem s5431x0_3 : Sum (candidate 5431) 1 563 (-7708) := join (a:=1) (n:=192) (m:=371) (z:=3203) (w:=(-10911)) s5431x0_1 s5431x1_3
private theorem p5431x0_1 : Sum (page 5431) 0 32 169632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5431x1_2 : Sum (page 5431) 32 32 (-136716) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5431x0_2 : Sum (page 5431) 0 64 32916 := join (a:=0) (n:=32) (m:=32) (z:=169632) (w:=(-136716)) p5431x0_1 p5431x1_2
private theorem p5431x2_3 : Sum (page 5431) 64 32 (-174666) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5431x3_4 : Sum (page 5431) 96 32 123851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5431x4_5 : Sum (page 5431) 128 32 18419 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5431x3_5 : Sum (page 5431) 96 64 142270 := join (a:=96) (n:=32) (m:=32) (z:=123851) (w:=18419) p5431x3_4 p5431x4_5
private theorem p5431x2_5 : Sum (page 5431) 64 96 (-32396) := join (a:=64) (n:=32) (m:=64) (z:=(-174666)) (w:=142270) p5431x2_3 p5431x3_5
private theorem p5431x0_5 : Sum (page 5431) 0 160 520 := join (a:=0) (n:=64) (m:=96) (z:=32916) (w:=(-32396)) p5431x0_2 p5431x2_5
private theorem p5431x5_6 : Sum (page 5431) 160 32 5946 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5431x6_7 : Sum (page 5431) 192 32 (-80683) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5431x5_7 : Sum (page 5431) 160 64 (-74737) := join (a:=160) (n:=32) (m:=32) (z:=5946) (w:=(-80683)) p5431x5_6 p5431x6_7
private theorem p5431x7_8 : Sum (page 5431) 224 32 89005 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5431x8_9 : Sum (page 5431) 256 32 72263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5431x9_10 : Sum (page 5431) 288 31 (-113122) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5431x8_10 : Sum (page 5431) 256 63 (-40859) := join (a:=256) (n:=32) (m:=31) (z:=72263) (w:=(-113122)) p5431x8_9 p5431x9_10
private theorem p5431x7_10 : Sum (page 5431) 224 95 48146 := join (a:=224) (n:=32) (m:=63) (z:=89005) (w:=(-40859)) p5431x7_8 p5431x8_10
private theorem p5431x5_10 : Sum (page 5431) 160 159 (-26591) := join (a:=160) (n:=64) (m:=95) (z:=(-74737)) (w:=48146) p5431x5_7 p5431x7_10
private theorem p5431x0_10 : Sum (page 5431) 0 319 (-26071) := join (a:=0) (n:=160) (m:=159) (z:=520) (w:=(-26591)) p5431x0_5 p5431x5_10
private theorem r5431 : Mixed 5431 5432 := rect_one (certify (K:=563) (blocks:=319) (s:=(-7708)) (t:=(-26071)) (by decide +kernel) s5431x0_3 p5431x0_10 (by decide +kernel))
private theorem g5431 : Mixed 5432 5437 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem s5437x0_1 : Sum (candidate 5437) 1 192 3072 := checked (by decide +kernel)
private theorem s5437x1_2 : Sum (candidate 5437) 193 192 (-6415) := checked (by decide +kernel)
private theorem s5437x2_3 : Sum (candidate 5437) 385 180 (-4453) := checked (by decide +kernel)
private theorem s5437x1_3 : Sum (candidate 5437) 193 372 (-10868) := join (a:=193) (n:=192) (m:=180) (z:=(-6415)) (w:=(-4453)) s5437x1_2 s5437x2_3
private theorem s5437x0_3 : Sum (candidate 5437) 1 564 (-7796) := join (a:=1) (n:=192) (m:=372) (z:=3072) (w:=(-10868)) s5437x0_1 s5437x1_3
private theorem p5437x0_1 : Sum (page 5437) 0 32 169471 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5437x1_2 : Sum (page 5437) 32 32 (-136519) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5437x0_2 : Sum (page 5437) 0 64 32952 := join (a:=0) (n:=32) (m:=32) (z:=169471) (w:=(-136519)) p5437x0_1 p5437x1_2
private theorem p5437x2_3 : Sum (page 5437) 64 32 (-174387) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5437x3_4 : Sum (page 5437) 96 32 123691 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5437x4_5 : Sum (page 5437) 128 32 18344 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5437x3_5 : Sum (page 5437) 96 64 142035 := join (a:=96) (n:=32) (m:=32) (z:=123691) (w:=18344) p5437x3_4 p5437x4_5
private theorem p5437x2_5 : Sum (page 5437) 64 96 (-32352) := join (a:=64) (n:=32) (m:=64) (z:=(-174387)) (w:=142035) p5437x2_3 p5437x3_5
private theorem p5437x0_5 : Sum (page 5437) 0 160 600 := join (a:=0) (n:=64) (m:=96) (z:=32952) (w:=(-32352)) p5437x0_2 p5437x2_5
private theorem p5437x5_6 : Sum (page 5437) 160 32 5902 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5437x6_7 : Sum (page 5437) 192 32 (-80579) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5437x5_7 : Sum (page 5437) 160 64 (-74677) := join (a:=160) (n:=32) (m:=32) (z:=5902) (w:=(-80579)) p5437x5_6 p5437x6_7
private theorem p5437x7_8 : Sum (page 5437) 224 32 88864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5437x8_9 : Sum (page 5437) 256 32 72087 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5437x9_10 : Sum (page 5437) 288 30 (-108969) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5437x8_10 : Sum (page 5437) 256 62 (-36882) := join (a:=256) (n:=32) (m:=30) (z:=72087) (w:=(-108969)) p5437x8_9 p5437x9_10
private theorem p5437x7_10 : Sum (page 5437) 224 94 51982 := join (a:=224) (n:=32) (m:=62) (z:=88864) (w:=(-36882)) p5437x7_8 p5437x8_10
private theorem p5437x5_10 : Sum (page 5437) 160 158 (-22695) := join (a:=160) (n:=64) (m:=94) (z:=(-74677)) (w:=51982) p5437x5_7 p5437x7_10
private theorem p5437x0_10 : Sum (page 5437) 0 318 (-22095) := join (a:=0) (n:=160) (m:=158) (z:=600) (w:=(-22695)) p5437x0_5 p5437x5_10
private theorem r5437 : Mixed 5437 5438 := rect_one (certify (K:=564) (blocks:=318) (s:=(-7796)) (t:=(-22095)) (by decide +kernel) s5437x0_3 p5437x0_10 (by decide +kernel))
private theorem g5437 : Mixed 5438 5441 := from_sparse (skip_interval (n:=3) (w:=0x1000602) (by decide +kernel))
private theorem s5441x0_1 : Sum (candidate 5441) 1 192 2739 := checked (by decide +kernel)
private theorem s5441x1_2 : Sum (candidate 5441) 193 192 (-6136) := checked (by decide +kernel)
private theorem s5441x2_3 : Sum (candidate 5441) 385 180 (-4653) := checked (by decide +kernel)
private theorem s5441x1_3 : Sum (candidate 5441) 193 372 (-10789) := join (a:=193) (n:=192) (m:=180) (z:=(-6136)) (w:=(-4653)) s5441x1_2 s5441x2_3
private theorem s5441x0_3 : Sum (candidate 5441) 1 564 (-8050) := join (a:=1) (n:=192) (m:=372) (z:=2739) (w:=(-10789)) s5441x0_1 s5441x1_3
private theorem p5441x0_1 : Sum (page 5441) 0 32 169253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5441x1_2 : Sum (page 5441) 32 32 (-136406) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5441x0_2 : Sum (page 5441) 0 64 32847 := join (a:=0) (n:=32) (m:=32) (z:=169253) (w:=(-136406)) p5441x0_1 p5441x1_2
private theorem p5441x2_3 : Sum (page 5441) 64 32 (-174289) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5441x3_4 : Sum (page 5441) 96 32 123700 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5441x4_5 : Sum (page 5441) 128 32 18385 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5441x3_5 : Sum (page 5441) 96 64 142085 := join (a:=96) (n:=32) (m:=32) (z:=123700) (w:=18385) p5441x3_4 p5441x4_5
private theorem p5441x2_5 : Sum (page 5441) 64 96 (-32204) := join (a:=64) (n:=32) (m:=64) (z:=(-174289)) (w:=142085) p5441x2_3 p5441x3_5
private theorem p5441x0_5 : Sum (page 5441) 0 160 643 := join (a:=0) (n:=64) (m:=96) (z:=32847) (w:=(-32204)) p5441x0_2 p5441x2_5
private theorem p5441x5_6 : Sum (page 5441) 160 32 5902 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5441x6_7 : Sum (page 5441) 192 32 (-80476) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5441x5_7 : Sum (page 5441) 160 64 (-74574) := join (a:=160) (n:=32) (m:=32) (z:=5902) (w:=(-80476)) p5441x5_6 p5441x6_7
private theorem p5441x7_8 : Sum (page 5441) 224 32 88872 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5441x8_9 : Sum (page 5441) 256 32 72126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5441x9_10 : Sum (page 5441) 288 30 (-108908) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5441x8_10 : Sum (page 5441) 256 62 (-36782) := join (a:=256) (n:=32) (m:=30) (z:=72126) (w:=(-108908)) p5441x8_9 p5441x9_10
private theorem p5441x7_10 : Sum (page 5441) 224 94 52090 := join (a:=224) (n:=32) (m:=62) (z:=88872) (w:=(-36782)) p5441x7_8 p5441x8_10
private theorem p5441x5_10 : Sum (page 5441) 160 158 (-22484) := join (a:=160) (n:=64) (m:=94) (z:=(-74574)) (w:=52090) p5441x5_7 p5441x7_10
private theorem p5441x0_10 : Sum (page 5441) 0 318 (-21841) := join (a:=0) (n:=160) (m:=158) (z:=643) (w:=(-22484)) p5441x0_5 p5441x5_10
private theorem r5441 : Mixed 5441 5442 := rect_one (certify (K:=564) (blocks:=318) (s:=(-8050)) (t:=(-21841)) (by decide +kernel) s5441x0_3 p5441x0_10 (by decide +kernel))
private theorem g5441 : Mixed 5442 5443 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s5443x0_1 : Sum (candidate 5443) 1 192 2597 := checked (by decide +kernel)
private theorem s5443x1_2 : Sum (candidate 5443) 193 192 (-5995) := checked (by decide +kernel)
private theorem s5443x2_3 : Sum (candidate 5443) 385 180 (-4565) := checked (by decide +kernel)
private theorem s5443x1_3 : Sum (candidate 5443) 193 372 (-10560) := join (a:=193) (n:=192) (m:=180) (z:=(-5995)) (w:=(-4565)) s5443x1_2 s5443x2_3
private theorem s5443x0_3 : Sum (candidate 5443) 1 564 (-7963) := join (a:=1) (n:=192) (m:=372) (z:=2597) (w:=(-10560)) s5443x0_1 s5443x1_3
private theorem p5443x0_1 : Sum (page 5443) 0 32 169242 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5443x1_2 : Sum (page 5443) 32 32 (-136431) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5443x0_2 : Sum (page 5443) 0 64 32811 := join (a:=0) (n:=32) (m:=32) (z:=169242) (w:=(-136431)) p5443x0_1 p5443x1_2
private theorem p5443x2_3 : Sum (page 5443) 64 32 (-174282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5443x3_4 : Sum (page 5443) 96 32 123511 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5443x4_5 : Sum (page 5443) 128 32 18379 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5443x3_5 : Sum (page 5443) 96 64 141890 := join (a:=96) (n:=32) (m:=32) (z:=123511) (w:=18379) p5443x3_4 p5443x4_5
private theorem p5443x2_5 : Sum (page 5443) 64 96 (-32392) := join (a:=64) (n:=32) (m:=64) (z:=(-174282)) (w:=141890) p5443x2_3 p5443x3_5
private theorem p5443x0_5 : Sum (page 5443) 0 160 419 := join (a:=0) (n:=64) (m:=96) (z:=32811) (w:=(-32392)) p5443x0_2 p5443x2_5
private theorem p5443x5_6 : Sum (page 5443) 160 32 6014 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5443x6_7 : Sum (page 5443) 192 32 (-80460) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5443x5_7 : Sum (page 5443) 160 64 (-74446) := join (a:=160) (n:=32) (m:=32) (z:=6014) (w:=(-80460)) p5443x5_6 p5443x6_7
private theorem p5443x7_8 : Sum (page 5443) 224 32 88836 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5443x8_9 : Sum (page 5443) 256 32 72090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5443x9_10 : Sum (page 5443) 288 30 (-108827) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5443x8_10 : Sum (page 5443) 256 62 (-36737) := join (a:=256) (n:=32) (m:=30) (z:=72090) (w:=(-108827)) p5443x8_9 p5443x9_10
private theorem p5443x7_10 : Sum (page 5443) 224 94 52099 := join (a:=224) (n:=32) (m:=62) (z:=88836) (w:=(-36737)) p5443x7_8 p5443x8_10
private theorem p5443x5_10 : Sum (page 5443) 160 158 (-22347) := join (a:=160) (n:=64) (m:=94) (z:=(-74446)) (w:=52099) p5443x5_7 p5443x7_10
private theorem p5443x0_10 : Sum (page 5443) 0 318 (-21928) := join (a:=0) (n:=160) (m:=158) (z:=419) (w:=(-22347)) p5443x0_5 p5443x5_10
private theorem r5443 : Mixed 5443 5444 := rect_one (certify (K:=564) (blocks:=318) (s:=(-7963)) (t:=(-21928)) (by decide +kernel) s5443x0_3 p5443x0_10 (by decide +kernel))
private theorem g5443 : Mixed 5444 5449 := from_sparse (skip_interval (n:=5) (w:=0x8068081204) (by decide +kernel))
private theorem s5449x0_1 : Sum (candidate 5449) 1 192 2897 := checked (by decide +kernel)
private theorem s5449x1_2 : Sum (candidate 5449) 193 192 (-6289) := checked (by decide +kernel)
private theorem s5449x2_3 : Sum (candidate 5449) 385 179 (-4641) := checked (by decide +kernel)
private theorem s5449x1_3 : Sum (candidate 5449) 193 371 (-10930) := join (a:=193) (n:=192) (m:=179) (z:=(-6289)) (w:=(-4641)) s5449x1_2 s5449x2_3
private theorem s5449x0_3 : Sum (candidate 5449) 1 563 (-8033) := join (a:=1) (n:=192) (m:=371) (z:=2897) (w:=(-10930)) s5449x0_1 s5449x1_3
private theorem p5449x0_1 : Sum (page 5449) 0 32 169039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5449x1_2 : Sum (page 5449) 32 32 (-136204) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5449x0_2 : Sum (page 5449) 0 64 32835 := join (a:=0) (n:=32) (m:=32) (z:=169039) (w:=(-136204)) p5449x0_1 p5449x1_2
private theorem p5449x2_3 : Sum (page 5449) 64 32 (-174018) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5449x3_4 : Sum (page 5449) 96 32 123446 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5449x4_5 : Sum (page 5449) 128 32 18354 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5449x3_5 : Sum (page 5449) 96 64 141800 := join (a:=96) (n:=32) (m:=32) (z:=123446) (w:=18354) p5449x3_4 p5449x4_5
private theorem p5449x2_5 : Sum (page 5449) 64 96 (-32218) := join (a:=64) (n:=32) (m:=64) (z:=(-174018)) (w:=141800) p5449x2_3 p5449x3_5
private theorem p5449x0_5 : Sum (page 5449) 0 160 617 := join (a:=0) (n:=64) (m:=96) (z:=32835) (w:=(-32218)) p5449x0_2 p5449x2_5
private theorem p5449x5_6 : Sum (page 5449) 160 32 5976 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5449x6_7 : Sum (page 5449) 192 32 (-80392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5449x5_7 : Sum (page 5449) 160 64 (-74416) := join (a:=160) (n:=32) (m:=32) (z:=5976) (w:=(-80392)) p5449x5_6 p5449x6_7
private theorem p5449x7_8 : Sum (page 5449) 224 32 88708 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5449x8_9 : Sum (page 5449) 256 32 72051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5449x9_10 : Sum (page 5449) 288 30 (-108765) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5449x8_10 : Sum (page 5449) 256 62 (-36714) := join (a:=256) (n:=32) (m:=30) (z:=72051) (w:=(-108765)) p5449x8_9 p5449x9_10
private theorem p5449x7_10 : Sum (page 5449) 224 94 51994 := join (a:=224) (n:=32) (m:=62) (z:=88708) (w:=(-36714)) p5449x7_8 p5449x8_10
private theorem p5449x5_10 : Sum (page 5449) 160 158 (-22422) := join (a:=160) (n:=64) (m:=94) (z:=(-74416)) (w:=51994) p5449x5_7 p5449x7_10
private theorem p5449x0_10 : Sum (page 5449) 0 318 (-21805) := join (a:=0) (n:=160) (m:=158) (z:=617) (w:=(-22422)) p5449x0_5 p5449x5_10
private theorem r5449 : Mixed 5449 5450 := rect_one (certify (K:=563) (blocks:=318) (s:=(-8033)) (t:=(-21805)) (by decide +kernel) s5449x0_3 p5449x0_10 (by decide +kernel))
private theorem g5449 : Mixed 5450 5471 := from_sparse (skip_interval (n:=21) (w:=0x2018100e02028201202158106a02018400a02038100602) (by decide +kernel))
private theorem s5471x0_1 : Sum (candidate 5471) 1 192 2681 := checked (by decide +kernel)
private theorem s5471x1_2 : Sum (candidate 5471) 193 192 (-5944) := checked (by decide +kernel)
private theorem s5471x2_3 : Sum (candidate 5471) 385 179 (-4806) := checked (by decide +kernel)
private theorem s5471x1_3 : Sum (candidate 5471) 193 371 (-10750) := join (a:=193) (n:=192) (m:=179) (z:=(-5944)) (w:=(-4806)) s5471x1_2 s5471x2_3
private theorem s5471x0_3 : Sum (candidate 5471) 1 563 (-8069) := join (a:=1) (n:=192) (m:=371) (z:=2681) (w:=(-10750)) s5471x0_1 s5471x1_3
private theorem p5471x0_1 : Sum (page 5471) 0 32 168356 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5471x1_2 : Sum (page 5471) 32 32 (-135676) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5471x0_2 : Sum (page 5471) 0 64 32680 := join (a:=0) (n:=32) (m:=32) (z:=168356) (w:=(-135676)) p5471x0_1 p5471x1_2
private theorem p5471x2_3 : Sum (page 5471) 64 32 (-173347) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5471x3_4 : Sum (page 5471) 96 32 122949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5471x4_5 : Sum (page 5471) 128 32 18234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5471x3_5 : Sum (page 5471) 96 64 141183 := join (a:=96) (n:=32) (m:=32) (z:=122949) (w:=18234) p5471x3_4 p5471x4_5
private theorem p5471x2_5 : Sum (page 5471) 64 96 (-32164) := join (a:=64) (n:=32) (m:=64) (z:=(-173347)) (w:=141183) p5471x2_3 p5471x3_5
private theorem p5471x0_5 : Sum (page 5471) 0 160 516 := join (a:=0) (n:=64) (m:=96) (z:=32680) (w:=(-32164)) p5471x0_2 p5471x2_5
private theorem p5471x5_6 : Sum (page 5471) 160 32 5937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5471x6_7 : Sum (page 5471) 192 32 (-79998) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5471x5_7 : Sum (page 5471) 160 64 (-74061) := join (a:=160) (n:=32) (m:=32) (z:=5937) (w:=(-79998)) p5471x5_6 p5471x6_7
private theorem p5471x7_8 : Sum (page 5471) 224 32 88331 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5471x8_9 : Sum (page 5471) 256 32 71687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5471x9_10 : Sum (page 5471) 288 29 (-112746) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5471x8_10 : Sum (page 5471) 256 61 (-41059) := join (a:=256) (n:=32) (m:=29) (z:=71687) (w:=(-112746)) p5471x8_9 p5471x9_10
private theorem p5471x7_10 : Sum (page 5471) 224 93 47272 := join (a:=224) (n:=32) (m:=61) (z:=88331) (w:=(-41059)) p5471x7_8 p5471x8_10
private theorem p5471x5_10 : Sum (page 5471) 160 157 (-26789) := join (a:=160) (n:=64) (m:=93) (z:=(-74061)) (w:=47272) p5471x5_7 p5471x7_10
private theorem p5471x0_10 : Sum (page 5471) 0 317 (-26273) := join (a:=0) (n:=160) (m:=157) (z:=516) (w:=(-26789)) p5471x0_5 p5471x5_10
private theorem r5471 : Mixed 5471 5472 := rect_one (certify (K:=563) (blocks:=317) (s:=(-8069)) (t:=(-26273)) (by decide +kernel) s5471x0_3 p5471x0_10 (by decide +kernel))
private theorem g5471 : Mixed 5472 5477 := from_sparse (skip_interval (n:=5) (w:=0x4018081a20) (by decide +kernel))
private theorem s5477x0_1 : Sum (candidate 5477) 1 192 2823 := checked (by decide +kernel)
private theorem s5477x1_2 : Sum (candidate 5477) 193 192 (-6196) := checked (by decide +kernel)
private theorem s5477x2_3 : Sum (candidate 5477) 385 178 (-4815) := checked (by decide +kernel)
private theorem s5477x1_3 : Sum (candidate 5477) 193 370 (-11011) := join (a:=193) (n:=192) (m:=178) (z:=(-6196)) (w:=(-4815)) s5477x1_2 s5477x2_3
private theorem s5477x0_3 : Sum (candidate 5477) 1 562 (-8188) := join (a:=1) (n:=192) (m:=370) (z:=2823) (w:=(-11011)) s5477x0_1 s5477x1_3
private theorem p5477x0_1 : Sum (page 5477) 0 32 168201 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5477x1_2 : Sum (page 5477) 32 32 (-135499) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5477x0_2 : Sum (page 5477) 0 64 32702 := join (a:=0) (n:=32) (m:=32) (z:=168201) (w:=(-135499)) p5477x0_1 p5477x1_2
private theorem p5477x2_3 : Sum (page 5477) 64 32 (-173147) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5477x3_4 : Sum (page 5477) 96 32 122835 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5477x4_5 : Sum (page 5477) 128 32 18287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5477x3_5 : Sum (page 5477) 96 64 141122 := join (a:=96) (n:=32) (m:=32) (z:=122835) (w:=18287) p5477x3_4 p5477x4_5
private theorem p5477x2_5 : Sum (page 5477) 64 96 (-32025) := join (a:=64) (n:=32) (m:=64) (z:=(-173147)) (w:=141122) p5477x2_3 p5477x3_5
private theorem p5477x0_5 : Sum (page 5477) 0 160 677 := join (a:=0) (n:=64) (m:=96) (z:=32702) (w:=(-32025)) p5477x0_2 p5477x2_5
private theorem p5477x5_6 : Sum (page 5477) 160 32 5899 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5477x6_7 : Sum (page 5477) 192 32 (-79937) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5477x5_7 : Sum (page 5477) 160 64 (-74038) := join (a:=160) (n:=32) (m:=32) (z:=5899) (w:=(-79937)) p5477x5_6 p5477x6_7
private theorem p5477x7_8 : Sum (page 5477) 224 32 88295 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5477x8_9 : Sum (page 5477) 256 32 71619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5477x9_10 : Sum (page 5477) 288 29 (-112646) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5477x8_10 : Sum (page 5477) 256 61 (-41027) := join (a:=256) (n:=32) (m:=29) (z:=71619) (w:=(-112646)) p5477x8_9 p5477x9_10
private theorem p5477x7_10 : Sum (page 5477) 224 93 47268 := join (a:=224) (n:=32) (m:=61) (z:=88295) (w:=(-41027)) p5477x7_8 p5477x8_10
private theorem p5477x5_10 : Sum (page 5477) 160 157 (-26770) := join (a:=160) (n:=64) (m:=93) (z:=(-74038)) (w:=47268) p5477x5_7 p5477x7_10
private theorem p5477x0_10 : Sum (page 5477) 0 317 (-26093) := join (a:=0) (n:=160) (m:=157) (z:=677) (w:=(-26770)) p5477x0_5 p5477x5_10
private theorem r5477 : Mixed 5477 5478 := rect_one (certify (K:=562) (blocks:=317) (s:=(-8188)) (t:=(-26093)) (by decide +kernel) s5477x0_3 p5477x0_10 (by decide +kernel))
private theorem g5477 : Mixed 5478 5479 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s5479x0_1 : Sum (candidate 5479) 1 192 3060 := checked (by decide +kernel)
private theorem s5479x1_2 : Sum (candidate 5479) 193 192 (-6140) := checked (by decide +kernel)
private theorem s5479x2_3 : Sum (candidate 5479) 385 178 (-4922) := checked (by decide +kernel)
private theorem s5479x1_3 : Sum (candidate 5479) 193 370 (-11062) := join (a:=193) (n:=192) (m:=178) (z:=(-6140)) (w:=(-4922)) s5479x1_2 s5479x2_3
private theorem s5479x0_3 : Sum (candidate 5479) 1 562 (-8002) := join (a:=1) (n:=192) (m:=370) (z:=3060) (w:=(-11062)) s5479x0_1 s5479x1_3
private theorem p5479x0_1 : Sum (page 5479) 0 32 168133 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5479x1_2 : Sum (page 5479) 32 32 (-135442) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5479x0_2 : Sum (page 5479) 0 64 32691 := join (a:=0) (n:=32) (m:=32) (z:=168133) (w:=(-135442)) p5479x0_1 p5479x1_2
private theorem p5479x2_3 : Sum (page 5479) 64 32 (-173086) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5479x3_4 : Sum (page 5479) 96 32 122769 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5479x4_5 : Sum (page 5479) 128 32 18233 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5479x3_5 : Sum (page 5479) 96 64 141002 := join (a:=96) (n:=32) (m:=32) (z:=122769) (w:=18233) p5479x3_4 p5479x4_5
private theorem p5479x2_5 : Sum (page 5479) 64 96 (-32084) := join (a:=64) (n:=32) (m:=64) (z:=(-173086)) (w:=141002) p5479x2_3 p5479x3_5
private theorem p5479x0_5 : Sum (page 5479) 0 160 607 := join (a:=0) (n:=64) (m:=96) (z:=32691) (w:=(-32084)) p5479x0_2 p5479x2_5
private theorem p5479x5_6 : Sum (page 5479) 160 32 5928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5479x6_7 : Sum (page 5479) 192 32 (-80013) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5479x5_7 : Sum (page 5479) 160 64 (-74085) := join (a:=160) (n:=32) (m:=32) (z:=5928) (w:=(-80013)) p5479x5_6 p5479x6_7
private theorem p5479x7_8 : Sum (page 5479) 224 32 88202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5479x8_9 : Sum (page 5479) 256 32 71564 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5479x9_10 : Sum (page 5479) 288 29 (-112567) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p5479x8_10 : Sum (page 5479) 256 61 (-41003) := join (a:=256) (n:=32) (m:=29) (z:=71564) (w:=(-112567)) p5479x8_9 p5479x9_10
private theorem p5479x7_10 : Sum (page 5479) 224 93 47199 := join (a:=224) (n:=32) (m:=61) (z:=88202) (w:=(-41003)) p5479x7_8 p5479x8_10
private theorem p5479x5_10 : Sum (page 5479) 160 157 (-26886) := join (a:=160) (n:=64) (m:=93) (z:=(-74085)) (w:=47199) p5479x5_7 p5479x7_10
private theorem p5479x0_10 : Sum (page 5479) 0 317 (-26279) := join (a:=0) (n:=160) (m:=157) (z:=607) (w:=(-26886)) p5479x0_5 p5479x5_10
private theorem r5479 : Mixed 5479 5480 := rect_one (certify (K:=562) (blocks:=317) (s:=(-8002)) (t:=(-26279)) (by decide +kernel) s5479x0_3 p5479x0_10 (by decide +kernel))
private theorem g5479 : Mixed 5480 5483 := from_sparse (skip_interval (n:=3) (w:=0x83608) (by decide +kernel))
private theorem h0_1 : Mixed 5077 5078 := r5077
private theorem h1_2 : Mixed 5078 5081 := g5077
private theorem h2_3 : Mixed 5081 5082 := r5081
private theorem h1_3 : Mixed 5078 5082 := mixed_join (b:=5081) h1_2 h2_3
private theorem h0_3 : Mixed 5077 5082 := mixed_join (b:=5078) h0_1 h1_3
private theorem h3_4 : Mixed 5082 5087 := g5081
private theorem h4_5 : Mixed 5087 5088 := r5087
private theorem h5_6 : Mixed 5088 5099 := g5087
private theorem h4_6 : Mixed 5087 5099 := mixed_join (b:=5088) h4_5 h5_6
private theorem h3_6 : Mixed 5082 5099 := mixed_join (b:=5087) h3_4 h4_6
private theorem h0_6 : Mixed 5077 5099 := mixed_join (b:=5082) h0_3 h3_6
private theorem h6_7 : Mixed 5099 5100 := r5099
private theorem h7_8 : Mixed 5100 5101 := g5099
private theorem h8_9 : Mixed 5101 5102 := r5101
private theorem h7_9 : Mixed 5100 5102 := mixed_join (b:=5101) h7_8 h8_9
private theorem h6_9 : Mixed 5099 5102 := mixed_join (b:=5100) h6_7 h7_9
private theorem h9_10 : Mixed 5102 5107 := g5101
private theorem h10_11 : Mixed 5107 5108 := r5107
private theorem h11_12 : Mixed 5108 5113 := g5107
private theorem h10_12 : Mixed 5107 5113 := mixed_join (b:=5108) h10_11 h11_12
private theorem h9_12 : Mixed 5102 5113 := mixed_join (b:=5107) h9_10 h10_12
private theorem h6_12 : Mixed 5099 5113 := mixed_join (b:=5102) h6_9 h9_12
private theorem h0_12 : Mixed 5077 5113 := mixed_join (b:=5099) h0_6 h6_12
private theorem h12_13 : Mixed 5113 5114 := r5113
private theorem h13_14 : Mixed 5114 5119 := g5113
private theorem h14_15 : Mixed 5119 5120 := r5119
private theorem h13_15 : Mixed 5114 5120 := mixed_join (b:=5119) h13_14 h14_15
private theorem h12_15 : Mixed 5113 5120 := mixed_join (b:=5114) h12_13 h13_15
private theorem h15_16 : Mixed 5120 5147 := g5119
private theorem h16_17 : Mixed 5147 5148 := r5147
private theorem h17_18 : Mixed 5148 5153 := g5147
private theorem h16_18 : Mixed 5147 5153 := mixed_join (b:=5148) h16_17 h17_18
private theorem h15_18 : Mixed 5120 5153 := mixed_join (b:=5147) h15_16 h16_18
private theorem h12_18 : Mixed 5113 5153 := mixed_join (b:=5120) h12_15 h15_18
private theorem h18_19 : Mixed 5153 5154 := r5153
private theorem h19_20 : Mixed 5154 5167 := g5153
private theorem h20_21 : Mixed 5167 5168 := r5167
private theorem h19_21 : Mixed 5154 5168 := mixed_join (b:=5167) h19_20 h20_21
private theorem h18_21 : Mixed 5153 5168 := mixed_join (b:=5154) h18_19 h19_21
private theorem h21_22 : Mixed 5168 5171 := g5167
private theorem h22_23 : Mixed 5171 5172 := r5171
private theorem h23_24 : Mixed 5172 5179 := g5171
private theorem h22_24 : Mixed 5171 5179 := mixed_join (b:=5172) h22_23 h23_24
private theorem h21_24 : Mixed 5168 5179 := mixed_join (b:=5171) h21_22 h22_24
private theorem h18_24 : Mixed 5153 5179 := mixed_join (b:=5168) h18_21 h21_24
private theorem h12_24 : Mixed 5113 5179 := mixed_join (b:=5153) h12_18 h18_24
private theorem h0_24 : Mixed 5077 5179 := mixed_join (b:=5113) h0_12 h12_24
private theorem h24_25 : Mixed 5179 5180 := r5179
private theorem h25_26 : Mixed 5180 5189 := g5179
private theorem h26_27 : Mixed 5189 5190 := r5189
private theorem h25_27 : Mixed 5180 5190 := mixed_join (b:=5189) h25_26 h26_27
private theorem h24_27 : Mixed 5179 5190 := mixed_join (b:=5180) h24_25 h25_27
private theorem h27_28 : Mixed 5190 5197 := g5189
private theorem h28_29 : Mixed 5197 5198 := r5197
private theorem h29_30 : Mixed 5198 5209 := g5197
private theorem h28_30 : Mixed 5197 5209 := mixed_join (b:=5198) h28_29 h29_30
private theorem h27_30 : Mixed 5190 5209 := mixed_join (b:=5197) h27_28 h28_30
private theorem h24_30 : Mixed 5179 5209 := mixed_join (b:=5190) h24_27 h27_30
private theorem h30_31 : Mixed 5209 5210 := r5209
private theorem h31_32 : Mixed 5210 5227 := g5209
private theorem h32_33 : Mixed 5227 5228 := r5227
private theorem h31_33 : Mixed 5210 5228 := mixed_join (b:=5227) h31_32 h32_33
private theorem h30_33 : Mixed 5209 5228 := mixed_join (b:=5210) h30_31 h31_33
private theorem h33_34 : Mixed 5228 5231 := g5227
private theorem h34_35 : Mixed 5231 5232 := r5231
private theorem h35_36 : Mixed 5232 5233 := g5231
private theorem h34_36 : Mixed 5231 5233 := mixed_join (b:=5232) h34_35 h35_36
private theorem h33_36 : Mixed 5228 5233 := mixed_join (b:=5231) h33_34 h34_36
private theorem h30_36 : Mixed 5209 5233 := mixed_join (b:=5228) h30_33 h33_36
private theorem h24_36 : Mixed 5179 5233 := mixed_join (b:=5209) h24_30 h30_36
private theorem h36_37 : Mixed 5233 5234 := r5233
private theorem h37_38 : Mixed 5234 5237 := g5233
private theorem h38_39 : Mixed 5237 5238 := r5237
private theorem h37_39 : Mixed 5234 5238 := mixed_join (b:=5237) h37_38 h38_39
private theorem h36_39 : Mixed 5233 5238 := mixed_join (b:=5234) h36_37 h37_39
private theorem h39_40 : Mixed 5238 5261 := g5237
private theorem h40_41 : Mixed 5261 5262 := r5261
private theorem h41_42 : Mixed 5262 5273 := g5261
private theorem h40_42 : Mixed 5261 5273 := mixed_join (b:=5262) h40_41 h41_42
private theorem h39_42 : Mixed 5238 5273 := mixed_join (b:=5261) h39_40 h40_42
private theorem h36_42 : Mixed 5233 5273 := mixed_join (b:=5238) h36_39 h39_42
private theorem h42_43 : Mixed 5273 5274 := r5273
private theorem h43_44 : Mixed 5274 5279 := g5273
private theorem h44_45 : Mixed 5279 5280 := r5279
private theorem h43_45 : Mixed 5274 5280 := mixed_join (b:=5279) h43_44 h44_45
private theorem h42_45 : Mixed 5273 5280 := mixed_join (b:=5274) h42_43 h43_45
private theorem h45_46 : Mixed 5280 5281 := g5279
private theorem h46_47 : Mixed 5281 5282 := r5281
private theorem h47_48 : Mixed 5282 5297 := g5281
private theorem h46_48 : Mixed 5281 5297 := mixed_join (b:=5282) h46_47 h47_48
private theorem h45_48 : Mixed 5280 5297 := mixed_join (b:=5281) h45_46 h46_48
private theorem h42_48 : Mixed 5273 5297 := mixed_join (b:=5280) h42_45 h45_48
private theorem h36_48 : Mixed 5233 5297 := mixed_join (b:=5273) h36_42 h42_48
private theorem h24_48 : Mixed 5179 5297 := mixed_join (b:=5233) h24_36 h36_48
private theorem h0_48 : Mixed 5077 5297 := mixed_join (b:=5179) h0_24 h24_48
private theorem h48_49 : Mixed 5297 5298 := r5297
private theorem h49_50 : Mixed 5298 5303 := g5297
private theorem h50_51 : Mixed 5303 5304 := r5303
private theorem h49_51 : Mixed 5298 5304 := mixed_join (b:=5303) h49_50 h50_51
private theorem h48_51 : Mixed 5297 5304 := mixed_join (b:=5298) h48_49 h49_51
private theorem h51_52 : Mixed 5304 5309 := g5303
private theorem h52_53 : Mixed 5309 5310 := r5309
private theorem h53_54 : Mixed 5310 5323 := g5309
private theorem h52_54 : Mixed 5309 5323 := mixed_join (b:=5310) h52_53 h53_54
private theorem h51_54 : Mixed 5304 5323 := mixed_join (b:=5309) h51_52 h52_54
private theorem h48_54 : Mixed 5297 5323 := mixed_join (b:=5304) h48_51 h51_54
private theorem h54_55 : Mixed 5323 5324 := r5323
private theorem h55_56 : Mixed 5324 5329 := g5323
private theorem h56_57 : Mixed 5329 5330 := r5329
private theorem h55_57 : Mixed 5324 5330 := mixed_join (b:=5329) h55_56 h56_57
private theorem h54_57 : Mixed 5323 5330 := mixed_join (b:=5324) h54_55 h55_57
private theorem h57_58 : Mixed 5330 5333 := g5329
private theorem h58_59 : Mixed 5333 5334 := r5333
private theorem h59_60 : Mixed 5334 5347 := g5333
private theorem h58_60 : Mixed 5333 5347 := mixed_join (b:=5334) h58_59 h59_60
private theorem h57_60 : Mixed 5330 5347 := mixed_join (b:=5333) h57_58 h58_60
private theorem h54_60 : Mixed 5323 5347 := mixed_join (b:=5330) h54_57 h57_60
private theorem h48_60 : Mixed 5297 5347 := mixed_join (b:=5323) h48_54 h54_60
private theorem h60_61 : Mixed 5347 5348 := r5347
private theorem h61_62 : Mixed 5348 5351 := g5347
private theorem h62_63 : Mixed 5351 5352 := r5351
private theorem h61_63 : Mixed 5348 5352 := mixed_join (b:=5351) h61_62 h62_63
private theorem h60_63 : Mixed 5347 5352 := mixed_join (b:=5348) h60_61 h61_63
private theorem h63_64 : Mixed 5352 5381 := g5351
private theorem h64_65 : Mixed 5381 5382 := r5381
private theorem h65_66 : Mixed 5382 5387 := g5381
private theorem h64_66 : Mixed 5381 5387 := mixed_join (b:=5382) h64_65 h65_66
private theorem h63_66 : Mixed 5352 5387 := mixed_join (b:=5381) h63_64 h64_66
private theorem h60_66 : Mixed 5347 5387 := mixed_join (b:=5352) h60_63 h63_66
private theorem h66_67 : Mixed 5387 5388 := r5387
private theorem h67_68 : Mixed 5388 5393 := g5387
private theorem h68_69 : Mixed 5393 5394 := r5393
private theorem h67_69 : Mixed 5388 5394 := mixed_join (b:=5393) h67_68 h68_69
private theorem h66_69 : Mixed 5387 5394 := mixed_join (b:=5388) h66_67 h67_69
private theorem h69_70 : Mixed 5394 5399 := g5393
private theorem h70_71 : Mixed 5399 5400 := r5399
private theorem h71_72 : Mixed 5400 5407 := g5399
private theorem h70_72 : Mixed 5399 5407 := mixed_join (b:=5400) h70_71 h71_72
private theorem h69_72 : Mixed 5394 5407 := mixed_join (b:=5399) h69_70 h70_72
private theorem h66_72 : Mixed 5387 5407 := mixed_join (b:=5394) h66_69 h69_72
private theorem h60_72 : Mixed 5347 5407 := mixed_join (b:=5387) h60_66 h66_72
private theorem h48_72 : Mixed 5297 5407 := mixed_join (b:=5347) h48_60 h60_72
private theorem h72_73 : Mixed 5407 5408 := r5407
private theorem h73_74 : Mixed 5408 5413 := g5407
private theorem h74_75 : Mixed 5413 5414 := r5413
private theorem h73_75 : Mixed 5408 5414 := mixed_join (b:=5413) h73_74 h74_75
private theorem h72_75 : Mixed 5407 5414 := mixed_join (b:=5408) h72_73 h73_75
private theorem h75_76 : Mixed 5414 5417 := g5413
private theorem h76_77 : Mixed 5417 5418 := r5417
private theorem h77_78 : Mixed 5418 5419 := g5417
private theorem h76_78 : Mixed 5417 5419 := mixed_join (b:=5418) h76_77 h77_78
private theorem h75_78 : Mixed 5414 5419 := mixed_join (b:=5417) h75_76 h76_78
private theorem h72_78 : Mixed 5407 5419 := mixed_join (b:=5414) h72_75 h75_78
private theorem h78_79 : Mixed 5419 5420 := r5419
private theorem h79_80 : Mixed 5420 5431 := g5419
private theorem h80_81 : Mixed 5431 5432 := r5431
private theorem h79_81 : Mixed 5420 5432 := mixed_join (b:=5431) h79_80 h80_81
private theorem h78_81 : Mixed 5419 5432 := mixed_join (b:=5420) h78_79 h79_81
private theorem h81_82 : Mixed 5432 5437 := g5431
private theorem h82_83 : Mixed 5437 5438 := r5437
private theorem h83_84 : Mixed 5438 5441 := g5437
private theorem h82_84 : Mixed 5437 5441 := mixed_join (b:=5438) h82_83 h83_84
private theorem h81_84 : Mixed 5432 5441 := mixed_join (b:=5437) h81_82 h82_84
private theorem h78_84 : Mixed 5419 5441 := mixed_join (b:=5432) h78_81 h81_84
private theorem h72_84 : Mixed 5407 5441 := mixed_join (b:=5419) h72_78 h78_84
private theorem h84_85 : Mixed 5441 5442 := r5441
private theorem h85_86 : Mixed 5442 5443 := g5441
private theorem h86_87 : Mixed 5443 5444 := r5443
private theorem h85_87 : Mixed 5442 5444 := mixed_join (b:=5443) h85_86 h86_87
private theorem h84_87 : Mixed 5441 5444 := mixed_join (b:=5442) h84_85 h85_87
private theorem h87_88 : Mixed 5444 5449 := g5443
private theorem h88_89 : Mixed 5449 5450 := r5449
private theorem h89_90 : Mixed 5450 5471 := g5449
private theorem h88_90 : Mixed 5449 5471 := mixed_join (b:=5450) h88_89 h89_90
private theorem h87_90 : Mixed 5444 5471 := mixed_join (b:=5449) h87_88 h88_90
private theorem h84_90 : Mixed 5441 5471 := mixed_join (b:=5444) h84_87 h87_90
private theorem h90_91 : Mixed 5471 5472 := r5471
private theorem h91_92 : Mixed 5472 5477 := g5471
private theorem h92_93 : Mixed 5477 5478 := r5477
private theorem h91_93 : Mixed 5472 5478 := mixed_join (b:=5477) h91_92 h92_93
private theorem h90_93 : Mixed 5471 5478 := mixed_join (b:=5472) h90_91 h91_93
private theorem h93_94 : Mixed 5478 5479 := g5477
private theorem h94_95 : Mixed 5479 5480 := r5479
private theorem h95_96 : Mixed 5480 5483 := g5479
private theorem h94_96 : Mixed 5479 5483 := mixed_join (b:=5480) h94_95 h95_96
private theorem h93_96 : Mixed 5478 5483 := mixed_join (b:=5479) h93_94 h94_96
private theorem h90_96 : Mixed 5471 5483 := mixed_join (b:=5478) h90_93 h93_96
private theorem h84_96 : Mixed 5441 5483 := mixed_join (b:=5471) h84_90 h90_96
private theorem h72_96 : Mixed 5407 5483 := mixed_join (b:=5441) h72_84 h84_96
private theorem h48_96 : Mixed 5297 5483 := mixed_join (b:=5407) h48_72 h72_96
private theorem h0_96 : Mixed 5077 5483 := mixed_join (b:=5297) h0_48 h48_96
public theorem rows : Mixed 5077 5483 := h0_96
end ButheNumeric.Rect.RectGroup015
