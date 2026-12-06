module
public import RectOps
import WordEvaluation
import WordTables
namespace ButheNumeric.Rect.RectGroup010
private theorem s3121x0_1 : Sum (candidate 3121) 1 192 1364 := checked (by decide +kernel)
private theorem s3121x1_2 : Sum (candidate 3121) 193 192 (-5253) := checked (by decide +kernel)
private theorem s3121x0_2 : Sum (candidate 3121) 1 384 (-3889) := join (a:=1) (n:=192) (m:=192) (z:=1364) (w:=(-5253)) s3121x0_1 s3121x1_2
private theorem s3121x2_3 : Sum (candidate 3121) 385 192 1859 := checked (by decide +kernel)
private theorem s3121x3_4 : Sum (candidate 3121) 577 169 602 := checked (by decide +kernel)
private theorem s3121x2_4 : Sum (candidate 3121) 385 361 2461 := join (a:=385) (n:=192) (m:=169) (z:=1859) (w:=602) s3121x2_3 s3121x3_4
private theorem s3121x0_4 : Sum (candidate 3121) 1 745 (-1428) := join (a:=1) (n:=384) (m:=361) (z:=(-3889)) (w:=2461) s3121x0_2 s3121x2_4
private theorem p3121x0_1 : Sum (page 3121) 0 32 295130 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x1_2 : Sum (page 3121) 32 32 (-237835) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x2_3 : Sum (page 3121) 64 32 (-303888) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x1_3 : Sum (page 3121) 32 64 (-541723) := join (a:=32) (n:=32) (m:=32) (z:=(-237835)) (w:=(-303888)) p3121x1_2 p3121x2_3
private theorem p3121x0_3 : Sum (page 3121) 0 96 (-246593) := join (a:=0) (n:=32) (m:=64) (z:=295130) (w:=(-541723)) p3121x0_1 p3121x1_3
private theorem p3121x3_4 : Sum (page 3121) 96 32 215619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x4_5 : Sum (page 3121) 128 32 31997 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x3_5 : Sum (page 3121) 96 64 247616 := join (a:=96) (n:=32) (m:=32) (z:=215619) (w:=31997) p3121x3_4 p3121x4_5
private theorem p3121x5_6 : Sum (page 3121) 160 32 10390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x6_7 : Sum (page 3121) 192 32 (-140395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x5_7 : Sum (page 3121) 160 64 (-130005) := join (a:=160) (n:=32) (m:=32) (z:=10390) (w:=(-140395)) p3121x5_6 p3121x6_7
private theorem p3121x3_7 : Sum (page 3121) 96 128 117611 := join (a:=96) (n:=64) (m:=64) (z:=247616) (w:=(-130005)) p3121x3_5 p3121x5_7
private theorem p3121x0_7 : Sum (page 3121) 0 224 (-128982) := join (a:=0) (n:=96) (m:=128) (z:=(-246593)) (w:=117611) p3121x0_3 p3121x3_7
private theorem p3121x7_8 : Sum (page 3121) 224 32 154886 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x8_9 : Sum (page 3121) 256 32 125650 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x9_10 : Sum (page 3121) 288 32 (-223165) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x8_10 : Sum (page 3121) 256 64 (-97515) := join (a:=256) (n:=32) (m:=32) (z:=125650) (w:=(-223165)) p3121x8_9 p3121x9_10
private theorem p3121x7_10 : Sum (page 3121) 224 96 57371 := join (a:=224) (n:=32) (m:=64) (z:=154886) (w:=(-97515)) p3121x7_8 p3121x8_10
private theorem p3121x10_11 : Sum (page 3121) 320 32 (-72003) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x11_12 : Sum (page 3121) 352 32 134207 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x10_12 : Sum (page 3121) 320 64 62204 := join (a:=320) (n:=32) (m:=32) (z:=(-72003)) (w:=134207) p3121x10_11 p3121x11_12
private theorem p3121x12_13 : Sum (page 3121) 384 32 102523 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x13_14 : Sum (page 3121) 416 4 (-59652) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3121x12_14 : Sum (page 3121) 384 36 42871 := join (a:=384) (n:=32) (m:=4) (z:=102523) (w:=(-59652)) p3121x12_13 p3121x13_14
private theorem p3121x10_14 : Sum (page 3121) 320 100 105075 := join (a:=320) (n:=64) (m:=36) (z:=62204) (w:=42871) p3121x10_12 p3121x12_14
private theorem p3121x7_14 : Sum (page 3121) 224 196 162446 := join (a:=224) (n:=96) (m:=100) (z:=57371) (w:=105075) p3121x7_10 p3121x10_14
private theorem p3121x0_14 : Sum (page 3121) 0 420 33464 := join (a:=0) (n:=224) (m:=196) (z:=(-128982)) (w:=162446) p3121x0_7 p3121x7_14
private theorem r3121 : Mixed 3121 3122 := rect_one (certify (K:=745) (blocks:=420) (s:=(-1428)) (t:=33464) (by decide +kernel) s3121x0_4 p3121x0_14 (by decide +kernel))
private theorem g3121 : Mixed 3122 3125 := from_sparse (skip_interval (n:=3) (w:=0x101202) (by decide +kernel))
private theorem s3125x0_1 : Sum (candidate 3125) 1 192 1870 := checked (by decide +kernel)
private theorem s3125x1_2 : Sum (candidate 3125) 193 192 (-5643) := checked (by decide +kernel)
private theorem s3125x0_2 : Sum (candidate 3125) 1 384 (-3773) := join (a:=1) (n:=192) (m:=192) (z:=1870) (w:=(-5643)) s3125x0_1 s3125x1_2
private theorem s3125x2_3 : Sum (candidate 3125) 385 192 1762 := checked (by decide +kernel)
private theorem s3125x3_4 : Sum (candidate 3125) 577 168 469 := checked (by decide +kernel)
private theorem s3125x2_4 : Sum (candidate 3125) 385 360 2231 := join (a:=385) (n:=192) (m:=168) (z:=1762) (w:=469) s3125x2_3 s3125x3_4
private theorem s3125x0_4 : Sum (candidate 3125) 1 744 (-1542) := join (a:=1) (n:=384) (m:=360) (z:=(-3773)) (w:=2231) s3125x0_2 s3125x2_4
private theorem p3125x0_1 : Sum (page 3125) 0 32 294767 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x1_2 : Sum (page 3125) 32 32 (-237558) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x2_3 : Sum (page 3125) 64 32 (-303553) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x1_3 : Sum (page 3125) 32 64 (-541111) := join (a:=32) (n:=32) (m:=32) (z:=(-237558)) (w:=(-303553)) p3125x1_2 p3125x2_3
private theorem p3125x0_3 : Sum (page 3125) 0 96 (-246344) := join (a:=0) (n:=32) (m:=64) (z:=294767) (w:=(-541111)) p3125x0_1 p3125x1_3
private theorem p3125x3_4 : Sum (page 3125) 96 32 215263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x4_5 : Sum (page 3125) 128 32 32057 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x3_5 : Sum (page 3125) 96 64 247320 := join (a:=96) (n:=32) (m:=32) (z:=215263) (w:=32057) p3125x3_4 p3125x4_5
private theorem p3125x5_6 : Sum (page 3125) 160 32 10358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x6_7 : Sum (page 3125) 192 32 (-140240) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x5_7 : Sum (page 3125) 160 64 (-129882) := join (a:=160) (n:=32) (m:=32) (z:=10358) (w:=(-140240)) p3125x5_6 p3125x6_7
private theorem p3125x3_7 : Sum (page 3125) 96 128 117438 := join (a:=96) (n:=64) (m:=64) (z:=247320) (w:=(-129882)) p3125x3_5 p3125x5_7
private theorem p3125x0_7 : Sum (page 3125) 0 224 (-128906) := join (a:=0) (n:=96) (m:=128) (z:=(-246344)) (w:=117438) p3125x0_3 p3125x3_7
private theorem p3125x7_8 : Sum (page 3125) 224 32 154831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x8_9 : Sum (page 3125) 256 32 125685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x9_10 : Sum (page 3125) 288 32 (-222955) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x8_10 : Sum (page 3125) 256 64 (-97270) := join (a:=256) (n:=32) (m:=32) (z:=125685) (w:=(-222955)) p3125x8_9 p3125x9_10
private theorem p3125x7_10 : Sum (page 3125) 224 96 57561 := join (a:=224) (n:=32) (m:=64) (z:=154831) (w:=(-97270)) p3125x7_8 p3125x8_10
private theorem p3125x10_11 : Sum (page 3125) 320 32 (-71924) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x11_12 : Sum (page 3125) 352 32 133975 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x10_12 : Sum (page 3125) 320 64 62051 := join (a:=320) (n:=32) (m:=32) (z:=(-71924)) (w:=133975) p3125x10_11 p3125x11_12
private theorem p3125x12_13 : Sum (page 3125) 384 32 102392 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x13_14 : Sum (page 3125) 416 4 (-59563) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3125x12_14 : Sum (page 3125) 384 36 42829 := join (a:=384) (n:=32) (m:=4) (z:=102392) (w:=(-59563)) p3125x12_13 p3125x13_14
private theorem p3125x10_14 : Sum (page 3125) 320 100 104880 := join (a:=320) (n:=64) (m:=36) (z:=62051) (w:=42829) p3125x10_12 p3125x12_14
private theorem p3125x7_14 : Sum (page 3125) 224 196 162441 := join (a:=224) (n:=96) (m:=100) (z:=57561) (w:=104880) p3125x7_10 p3125x10_14
private theorem p3125x0_14 : Sum (page 3125) 0 420 33535 := join (a:=0) (n:=224) (m:=196) (z:=(-128906)) (w:=162441) p3125x0_7 p3125x7_14
private theorem r3125 : Mixed 3125 3126 := rect_one (certify (K:=744) (blocks:=420) (s:=(-1542)) (t:=33535) (by decide +kernel) s3125x0_4 p3125x0_14 (by decide +kernel))
private theorem g3125 : Mixed 3126 3137 := from_sparse (skip_interval (n:=11) (w:=0xc40602068103e02018206a02) (by decide +kernel))
private theorem s3137x0_1 : Sum (candidate 3137) 1 192 1503 := checked (by decide +kernel)
private theorem s3137x1_2 : Sum (candidate 3137) 193 192 (-5676) := checked (by decide +kernel)
private theorem s3137x0_2 : Sum (candidate 3137) 1 384 (-4173) := join (a:=1) (n:=192) (m:=192) (z:=1503) (w:=(-5676)) s3137x0_1 s3137x1_2
private theorem s3137x2_3 : Sum (candidate 3137) 385 192 2285 := checked (by decide +kernel)
private theorem s3137x3_4 : Sum (candidate 3137) 577 166 445 := checked (by decide +kernel)
private theorem s3137x2_4 : Sum (candidate 3137) 385 358 2730 := join (a:=385) (n:=192) (m:=166) (z:=2285) (w:=445) s3137x2_3 s3137x3_4
private theorem s3137x0_4 : Sum (candidate 3137) 1 742 (-1443) := join (a:=1) (n:=384) (m:=358) (z:=(-4173)) (w:=2730) s3137x0_2 s3137x2_4
private theorem p3137x0_1 : Sum (page 3137) 0 32 293677 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x1_2 : Sum (page 3137) 32 32 (-236632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x2_3 : Sum (page 3137) 64 32 (-302317) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x1_3 : Sum (page 3137) 32 64 (-538949) := join (a:=32) (n:=32) (m:=32) (z:=(-236632)) (w:=(-302317)) p3137x1_2 p3137x2_3
private theorem p3137x0_3 : Sum (page 3137) 0 96 (-245272) := join (a:=0) (n:=32) (m:=64) (z:=293677) (w:=(-538949)) p3137x0_1 p3137x1_3
private theorem p3137x3_4 : Sum (page 3137) 96 32 214394 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x4_5 : Sum (page 3137) 128 32 31835 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x3_5 : Sum (page 3137) 96 64 246229 := join (a:=96) (n:=32) (m:=32) (z:=214394) (w:=31835) p3137x3_4 p3137x4_5
private theorem p3137x5_6 : Sum (page 3137) 160 32 10351 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x6_7 : Sum (page 3137) 192 32 (-139576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x5_7 : Sum (page 3137) 160 64 (-129225) := join (a:=160) (n:=32) (m:=32) (z:=10351) (w:=(-139576)) p3137x5_6 p3137x6_7
private theorem p3137x3_7 : Sum (page 3137) 96 128 117004 := join (a:=96) (n:=64) (m:=64) (z:=246229) (w:=(-129225)) p3137x3_5 p3137x5_7
private theorem p3137x0_7 : Sum (page 3137) 0 224 (-128268) := join (a:=0) (n:=96) (m:=128) (z:=(-245272)) (w:=117004) p3137x0_3 p3137x3_7
private theorem p3137x7_8 : Sum (page 3137) 224 32 154211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x8_9 : Sum (page 3137) 256 32 125018 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x9_10 : Sum (page 3137) 288 32 (-222070) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x8_10 : Sum (page 3137) 256 64 (-97052) := join (a:=256) (n:=32) (m:=32) (z:=125018) (w:=(-222070)) p3137x8_9 p3137x9_10
private theorem p3137x7_10 : Sum (page 3137) 224 96 57159 := join (a:=224) (n:=32) (m:=64) (z:=154211) (w:=(-97052)) p3137x7_8 p3137x8_10
private theorem p3137x10_11 : Sum (page 3137) 320 32 (-71679) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x11_12 : Sum (page 3137) 352 32 133441 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x10_12 : Sum (page 3137) 320 64 61762 := join (a:=320) (n:=32) (m:=32) (z:=(-71679)) (w:=133441) p3137x10_11 p3137x11_12
private theorem p3137x12_13 : Sum (page 3137) 384 32 102042 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x13_14 : Sum (page 3137) 416 3 (-22245) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3137x12_14 : Sum (page 3137) 384 35 79797 := join (a:=384) (n:=32) (m:=3) (z:=102042) (w:=(-22245)) p3137x12_13 p3137x13_14
private theorem p3137x10_14 : Sum (page 3137) 320 99 141559 := join (a:=320) (n:=64) (m:=35) (z:=61762) (w:=79797) p3137x10_12 p3137x12_14
private theorem p3137x7_14 : Sum (page 3137) 224 195 198718 := join (a:=224) (n:=96) (m:=99) (z:=57159) (w:=141559) p3137x7_10 p3137x10_14
private theorem p3137x0_14 : Sum (page 3137) 0 419 70450 := join (a:=0) (n:=224) (m:=195) (z:=(-128268)) (w:=198718) p3137x0_7 p3137x7_14
private theorem r3137 : Mixed 3137 3138 := rect_one (certify (K:=742) (blocks:=419) (s:=(-1443)) (t:=70450) (by decide +kernel) s3137x0_4 p3137x0_14 (by decide +kernel))
private theorem g3137 : Mixed 3138 3163 := from_sparse (skip_interval (n:=25) (w:=0x20e8201a02038100a02018402e02178100602028200e02048105602) (by decide +kernel))
private theorem s3163x0_1 : Sum (candidate 3163) 1 192 2208 := checked (by decide +kernel)
private theorem s3163x1_2 : Sum (candidate 3163) 193 192 (-6756) := checked (by decide +kernel)
private theorem s3163x0_2 : Sum (candidate 3163) 1 384 (-4548) := join (a:=1) (n:=192) (m:=192) (z:=2208) (w:=(-6756)) s3163x0_1 s3163x1_2
private theorem s3163x2_3 : Sum (candidate 3163) 385 192 3021 := checked (by decide +kernel)
private theorem s3163x3_4 : Sum (candidate 3163) 577 164 795 := checked (by decide +kernel)
private theorem s3163x2_4 : Sum (candidate 3163) 385 356 3816 := join (a:=385) (n:=192) (m:=164) (z:=3021) (w:=795) s3163x2_3 s3163x3_4
private theorem s3163x0_4 : Sum (candidate 3163) 1 740 (-732) := join (a:=1) (n:=384) (m:=356) (z:=(-4548)) (w:=3816) s3163x0_2 s3163x2_4
private theorem p3163x0_1 : Sum (page 3163) 0 32 291202 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x1_2 : Sum (page 3163) 32 32 (-234678) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x2_3 : Sum (page 3163) 64 32 (-299855) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x1_3 : Sum (page 3163) 32 64 (-534533) := join (a:=32) (n:=32) (m:=32) (z:=(-234678)) (w:=(-299855)) p3163x1_2 p3163x2_3
private theorem p3163x0_3 : Sum (page 3163) 0 96 (-243331) := join (a:=0) (n:=32) (m:=64) (z:=291202) (w:=(-534533)) p3163x0_1 p3163x1_3
private theorem p3163x3_4 : Sum (page 3163) 96 32 212657 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x4_5 : Sum (page 3163) 128 32 31617 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x3_5 : Sum (page 3163) 96 64 244274 := join (a:=96) (n:=32) (m:=32) (z:=212657) (w:=31617) p3163x3_4 p3163x4_5
private theorem p3163x5_6 : Sum (page 3163) 160 32 10167 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x6_7 : Sum (page 3163) 192 32 (-138534) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x5_7 : Sum (page 3163) 160 64 (-128367) := join (a:=160) (n:=32) (m:=32) (z:=10167) (w:=(-138534)) p3163x5_6 p3163x6_7
private theorem p3163x3_7 : Sum (page 3163) 96 128 115907 := join (a:=96) (n:=64) (m:=64) (z:=244274) (w:=(-128367)) p3163x3_5 p3163x5_7
private theorem p3163x0_7 : Sum (page 3163) 0 224 (-127424) := join (a:=0) (n:=96) (m:=128) (z:=(-243331)) (w:=115907) p3163x0_3 p3163x3_7
private theorem p3163x7_8 : Sum (page 3163) 224 32 152922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x8_9 : Sum (page 3163) 256 32 124040 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x9_10 : Sum (page 3163) 288 32 (-220284) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x8_10 : Sum (page 3163) 256 64 (-96244) := join (a:=256) (n:=32) (m:=32) (z:=124040) (w:=(-220284)) p3163x8_9 p3163x9_10
private theorem p3163x7_10 : Sum (page 3163) 224 96 56678 := join (a:=224) (n:=32) (m:=64) (z:=152922) (w:=(-96244)) p3163x7_8 p3163x8_10
private theorem p3163x10_11 : Sum (page 3163) 320 32 (-71056) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x11_12 : Sum (page 3163) 352 32 132341 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x10_12 : Sum (page 3163) 320 64 61285 := join (a:=320) (n:=32) (m:=32) (z:=(-71056)) (w:=132341) p3163x10_11 p3163x11_12
private theorem p3163x12_13 : Sum (page 3163) 384 32 101164 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x13_14 : Sum (page 3163) 416 1 14850 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3163x12_14 : Sum (page 3163) 384 33 116014 := join (a:=384) (n:=32) (m:=1) (z:=101164) (w:=14850) p3163x12_13 p3163x13_14
private theorem p3163x10_14 : Sum (page 3163) 320 97 177299 := join (a:=320) (n:=64) (m:=33) (z:=61285) (w:=116014) p3163x10_12 p3163x12_14
private theorem p3163x7_14 : Sum (page 3163) 224 193 233977 := join (a:=224) (n:=96) (m:=97) (z:=56678) (w:=177299) p3163x7_10 p3163x10_14
private theorem p3163x0_14 : Sum (page 3163) 0 417 106553 := join (a:=0) (n:=224) (m:=193) (z:=(-127424)) (w:=233977) p3163x0_7 p3163x7_14
private theorem r3163 : Mixed 3163 3164 := rect_one (certify (K:=740) (blocks:=417) (s:=(-732)) (t:=106553) (by decide +kernel) s3163x0_4 p3163x0_14 (by decide +kernel))
private theorem g3163 : Mixed 3164 3167 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s3167x0_1 : Sum (candidate 3167) 1 192 1765 := checked (by decide +kernel)
private theorem s3167x1_2 : Sum (candidate 3167) 193 192 (-6351) := checked (by decide +kernel)
private theorem s3167x0_2 : Sum (candidate 3167) 1 384 (-4586) := join (a:=1) (n:=192) (m:=192) (z:=1765) (w:=(-6351)) s3167x0_1 s3167x1_2
private theorem s3167x2_3 : Sum (candidate 3167) 385 192 2935 := checked (by decide +kernel)
private theorem s3167x3_4 : Sum (candidate 3167) 577 163 921 := checked (by decide +kernel)
private theorem s3167x2_4 : Sum (candidate 3167) 385 355 3856 := join (a:=385) (n:=192) (m:=163) (z:=2935) (w:=921) s3167x2_3 s3167x3_4
private theorem s3167x0_4 : Sum (candidate 3167) 1 739 (-730) := join (a:=1) (n:=384) (m:=355) (z:=(-4586)) (w:=3856) s3167x0_2 s3167x2_4
private theorem p3167x0_1 : Sum (page 3167) 0 32 290870 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x1_2 : Sum (page 3167) 32 32 (-234409) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x2_3 : Sum (page 3167) 64 32 (-299490) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x1_3 : Sum (page 3167) 32 64 (-533899) := join (a:=32) (n:=32) (m:=32) (z:=(-234409)) (w:=(-299490)) p3167x1_2 p3167x2_3
private theorem p3167x0_3 : Sum (page 3167) 0 96 (-243029) := join (a:=0) (n:=32) (m:=64) (z:=290870) (w:=(-533899)) p3167x0_1 p3167x1_3
private theorem p3167x3_4 : Sum (page 3167) 96 32 212349 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x4_5 : Sum (page 3167) 128 32 31493 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x3_5 : Sum (page 3167) 96 64 243842 := join (a:=96) (n:=32) (m:=32) (z:=212349) (w:=31493) p3167x3_4 p3167x4_5
private theorem p3167x5_6 : Sum (page 3167) 160 32 10278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x6_7 : Sum (page 3167) 192 32 (-138391) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x5_7 : Sum (page 3167) 160 64 (-128113) := join (a:=160) (n:=32) (m:=32) (z:=10278) (w:=(-138391)) p3167x5_6 p3167x6_7
private theorem p3167x3_7 : Sum (page 3167) 96 128 115729 := join (a:=96) (n:=64) (m:=64) (z:=243842) (w:=(-128113)) p3167x3_5 p3167x5_7
private theorem p3167x0_7 : Sum (page 3167) 0 224 (-127300) := join (a:=0) (n:=96) (m:=128) (z:=(-243029)) (w:=115729) p3167x0_3 p3167x3_7
private theorem p3167x7_8 : Sum (page 3167) 224 32 152672 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x8_9 : Sum (page 3167) 256 32 123922 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x9_10 : Sum (page 3167) 288 32 (-219990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x8_10 : Sum (page 3167) 256 64 (-96068) := join (a:=256) (n:=32) (m:=32) (z:=123922) (w:=(-219990)) p3167x8_9 p3167x9_10
private theorem p3167x7_10 : Sum (page 3167) 224 96 56604 := join (a:=224) (n:=32) (m:=64) (z:=152672) (w:=(-96068)) p3167x7_8 p3167x8_10
private theorem p3167x10_11 : Sum (page 3167) 320 32 (-70983) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x11_12 : Sum (page 3167) 352 32 132196 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x10_12 : Sum (page 3167) 320 64 61213 := join (a:=320) (n:=32) (m:=32) (z:=(-70983)) (w:=132196) p3167x10_11 p3167x11_12
private theorem p3167x12_13 : Sum (page 3167) 384 32 101067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x13_14 : Sum (page 3167) 416 1 14824 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3167x12_14 : Sum (page 3167) 384 33 115891 := join (a:=384) (n:=32) (m:=1) (z:=101067) (w:=14824) p3167x12_13 p3167x13_14
private theorem p3167x10_14 : Sum (page 3167) 320 97 177104 := join (a:=320) (n:=64) (m:=33) (z:=61213) (w:=115891) p3167x10_12 p3167x12_14
private theorem p3167x7_14 : Sum (page 3167) 224 193 233708 := join (a:=224) (n:=96) (m:=97) (z:=56604) (w:=177104) p3167x7_10 p3167x10_14
private theorem p3167x0_14 : Sum (page 3167) 0 417 106408 := join (a:=0) (n:=224) (m:=193) (z:=(-127300)) (w:=233708) p3167x0_7 p3167x7_14
private theorem r3167 : Mixed 3167 3168 := rect_one (certify (K:=739) (blocks:=417) (s:=(-730)) (t:=106408) (by decide +kernel) s3167x0_4 p3167x0_14 (by decide +kernel))
private theorem g3167 : Mixed 3168 3169 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s3169x0_1 : Sum (candidate 3169) 1 192 1576 := checked (by decide +kernel)
private theorem s3169x1_2 : Sum (candidate 3169) 193 192 (-6796) := checked (by decide +kernel)
private theorem s3169x0_2 : Sum (candidate 3169) 1 384 (-5220) := join (a:=1) (n:=192) (m:=192) (z:=1576) (w:=(-6796)) s3169x0_1 s3169x1_2
private theorem s3169x2_3 : Sum (candidate 3169) 385 192 3153 := checked (by decide +kernel)
private theorem s3169x3_4 : Sum (candidate 3169) 577 162 907 := checked (by decide +kernel)
private theorem s3169x2_4 : Sum (candidate 3169) 385 354 4060 := join (a:=385) (n:=192) (m:=162) (z:=3153) (w:=907) s3169x2_3 s3169x3_4
private theorem s3169x0_4 : Sum (candidate 3169) 1 738 (-1160) := join (a:=1) (n:=384) (m:=354) (z:=(-5220)) (w:=4060) s3169x0_2 s3169x2_4
private theorem p3169x0_1 : Sum (page 3169) 0 32 290741 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x1_2 : Sum (page 3169) 32 32 (-234309) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x2_3 : Sum (page 3169) 64 32 (-299252) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x1_3 : Sum (page 3169) 32 64 (-533561) := join (a:=32) (n:=32) (m:=32) (z:=(-234309)) (w:=(-299252)) p3169x1_2 p3169x2_3
private theorem p3169x0_3 : Sum (page 3169) 0 96 (-242820) := join (a:=0) (n:=32) (m:=64) (z:=290741) (w:=(-533561)) p3169x0_1 p3169x1_3
private theorem p3169x3_4 : Sum (page 3169) 96 32 212347 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x4_5 : Sum (page 3169) 128 32 31550 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x3_5 : Sum (page 3169) 96 64 243897 := join (a:=96) (n:=32) (m:=32) (z:=212347) (w:=31550) p3169x3_4 p3169x4_5
private theorem p3169x5_6 : Sum (page 3169) 160 32 10256 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x6_7 : Sum (page 3169) 192 32 (-138301) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x5_7 : Sum (page 3169) 160 64 (-128045) := join (a:=160) (n:=32) (m:=32) (z:=10256) (w:=(-138301)) p3169x5_6 p3169x6_7
private theorem p3169x3_7 : Sum (page 3169) 96 128 115852 := join (a:=96) (n:=64) (m:=64) (z:=243897) (w:=(-128045)) p3169x3_5 p3169x5_7
private theorem p3169x0_7 : Sum (page 3169) 0 224 (-126968) := join (a:=0) (n:=96) (m:=128) (z:=(-242820)) (w:=115852) p3169x0_3 p3169x3_7
private theorem p3169x7_8 : Sum (page 3169) 224 32 152570 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x8_9 : Sum (page 3169) 256 32 123798 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x9_10 : Sum (page 3169) 288 32 (-219837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x8_10 : Sum (page 3169) 256 64 (-96039) := join (a:=256) (n:=32) (m:=32) (z:=123798) (w:=(-219837)) p3169x8_9 p3169x9_10
private theorem p3169x7_10 : Sum (page 3169) 224 96 56531 := join (a:=224) (n:=32) (m:=64) (z:=152570) (w:=(-96039)) p3169x7_8 p3169x8_10
private theorem p3169x10_11 : Sum (page 3169) 320 32 (-70872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x11_12 : Sum (page 3169) 352 32 132129 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x10_12 : Sum (page 3169) 320 64 61257 := join (a:=320) (n:=32) (m:=32) (z:=(-70872)) (w:=132129) p3169x10_11 p3169x11_12
private theorem p3169x12_13 : Sum (page 3169) 384 32 101074 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x13_14 : Sum (page 3169) 416 1 14801 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3169x12_14 : Sum (page 3169) 384 33 115875 := join (a:=384) (n:=32) (m:=1) (z:=101074) (w:=14801) p3169x12_13 p3169x13_14
private theorem p3169x10_14 : Sum (page 3169) 320 97 177132 := join (a:=320) (n:=64) (m:=33) (z:=61257) (w:=115875) p3169x10_12 p3169x12_14
private theorem p3169x7_14 : Sum (page 3169) 224 193 233663 := join (a:=224) (n:=96) (m:=97) (z:=56531) (w:=177132) p3169x7_10 p3169x10_14
private theorem p3169x0_14 : Sum (page 3169) 0 417 106695 := join (a:=0) (n:=224) (m:=193) (z:=(-126968)) (w:=233663) p3169x0_7 p3169x7_14
private theorem r3169 : Mixed 3169 3170 := rect_one (certify (K:=738) (blocks:=417) (s:=(-1160)) (t:=106695) (by decide +kernel) s3169x0_4 p3169x0_14 (by decide +kernel))
private theorem g3169 : Mixed 3170 3181 := from_sparse (skip_interval (n:=11) (w:=0x101602048203202098100602) (by decide +kernel))
private theorem s3181x0_1 : Sum (candidate 3181) 1 192 1844 := checked (by decide +kernel)
private theorem s3181x1_2 : Sum (candidate 3181) 193 192 (-6938) := checked (by decide +kernel)
private theorem s3181x0_2 : Sum (candidate 3181) 1 384 (-5094) := join (a:=1) (n:=192) (m:=192) (z:=1844) (w:=(-6938)) s3181x0_1 s3181x1_2
private theorem s3181x2_3 : Sum (candidate 3181) 385 192 3309 := checked (by decide +kernel)
private theorem s3181x3_4 : Sum (candidate 3181) 577 161 1038 := checked (by decide +kernel)
private theorem s3181x2_4 : Sum (candidate 3181) 385 353 4347 := join (a:=385) (n:=192) (m:=161) (z:=3309) (w:=1038) s3181x2_3 s3181x3_4
private theorem s3181x0_4 : Sum (candidate 3181) 1 737 (-747) := join (a:=1) (n:=384) (m:=353) (z:=(-5094)) (w:=4347) s3181x0_2 s3181x2_4
private theorem p3181x0_1 : Sum (page 3181) 0 32 289536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3181x1_2 : Sum (page 3181) 32 32 (-233327) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3181x2_3 : Sum (page 3181) 64 32 (-298083) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3181x1_3 : Sum (page 3181) 32 64 (-531410) := join (a:=32) (n:=32) (m:=32) (z:=(-233327)) (w:=(-298083)) p3181x1_2 p3181x2_3
private theorem p3181x0_3 : Sum (page 3181) 0 96 (-241874) := join (a:=0) (n:=32) (m:=64) (z:=289536) (w:=(-531410)) p3181x0_1 p3181x1_3
private theorem p3181x3_4 : Sum (page 3181) 96 32 211459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3181x4_5 : Sum (page 3181) 128 32 31390 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3181x5_6 : Sum (page 3181) 160 32 10172 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3181x4_6 : Sum (page 3181) 128 64 41562 := join (a:=128) (n:=32) (m:=32) (z:=31390) (w:=10172) p3181x4_5 p3181x5_6
private theorem p3181x3_6 : Sum (page 3181) 96 96 253021 := join (a:=96) (n:=32) (m:=64) (z:=211459) (w:=41562) p3181x3_4 p3181x4_6
private theorem p3181x0_6 : Sum (page 3181) 0 192 11147 := join (a:=0) (n:=96) (m:=96) (z:=(-241874)) (w:=253021) p3181x0_3 p3181x3_6
private theorem p3181x6_7 : Sum (page 3181) 192 32 (-137781) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3181x7_8 : Sum (page 3181) 224 32 152062 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3181x8_9 : Sum (page 3181) 256 32 123382 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3181x7_9 : Sum (page 3181) 224 64 275444 := join (a:=224) (n:=32) (m:=32) (z:=152062) (w:=123382) p3181x7_8 p3181x8_9
private theorem p3181x6_9 : Sum (page 3181) 192 96 137663 := join (a:=192) (n:=32) (m:=64) (z:=(-137781)) (w:=275444) p3181x6_7 p3181x7_9
private theorem p3181x9_10 : Sum (page 3181) 288 32 (-218990) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3181x10_11 : Sum (page 3181) 320 32 (-70671) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3181x9_11 : Sum (page 3181) 288 64 (-289661) := join (a:=288) (n:=32) (m:=32) (z:=(-218990)) (w:=(-70671)) p3181x9_10 p3181x10_11
private theorem p3181x11_12 : Sum (page 3181) 352 32 131532 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3181x12_13 : Sum (page 3181) 384 32 100718 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3181x11_13 : Sum (page 3181) 352 64 232250 := join (a:=352) (n:=32) (m:=32) (z:=131532) (w:=100718) p3181x11_12 p3181x12_13
private theorem p3181x9_13 : Sum (page 3181) 288 128 (-57411) := join (a:=288) (n:=64) (m:=64) (z:=(-289661)) (w:=232250) p3181x9_11 p3181x11_13
private theorem p3181x6_13 : Sum (page 3181) 192 224 80252 := join (a:=192) (n:=96) (m:=128) (z:=137663) (w:=(-57411)) p3181x6_9 p3181x9_13
private theorem p3181x0_13 : Sum (page 3181) 0 416 91399 := join (a:=0) (n:=192) (m:=224) (z:=11147) (w:=80252) p3181x0_6 p3181x6_13
private theorem r3181 : Mixed 3181 3182 := rect_one (certify (K:=737) (blocks:=416) (s:=(-747)) (t:=91399) (by decide +kernel) s3181x0_4 p3181x0_13 (by decide +kernel))
private theorem g3181 : Mixed 3182 3187 := from_sparse (skip_interval (n:=5) (w:=0x2028400602) (by decide +kernel))
private theorem s3187x0_1 : Sum (candidate 3187) 1 192 1889 := checked (by decide +kernel)
private theorem s3187x1_2 : Sum (candidate 3187) 193 192 (-7274) := checked (by decide +kernel)
private theorem s3187x0_2 : Sum (candidate 3187) 1 384 (-5385) := join (a:=1) (n:=192) (m:=192) (z:=1889) (w:=(-7274)) s3187x0_1 s3187x1_2
private theorem s3187x2_3 : Sum (candidate 3187) 385 192 3408 := checked (by decide +kernel)
private theorem s3187x3_4 : Sum (candidate 3187) 577 160 1188 := checked (by decide +kernel)
private theorem s3187x2_4 : Sum (candidate 3187) 385 352 4596 := join (a:=385) (n:=192) (m:=160) (z:=3408) (w:=1188) s3187x2_3 s3187x3_4
private theorem s3187x0_4 : Sum (candidate 3187) 1 736 (-789) := join (a:=1) (n:=384) (m:=352) (z:=(-5385)) (w:=4596) s3187x0_2 s3187x2_4
private theorem p3187x0_1 : Sum (page 3187) 0 32 289039 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3187x1_2 : Sum (page 3187) 32 32 (-232938) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3187x2_3 : Sum (page 3187) 64 32 (-297581) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3187x1_3 : Sum (page 3187) 32 64 (-530519) := join (a:=32) (n:=32) (m:=32) (z:=(-232938)) (w:=(-297581)) p3187x1_2 p3187x2_3
private theorem p3187x0_3 : Sum (page 3187) 0 96 (-241480) := join (a:=0) (n:=32) (m:=64) (z:=289039) (w:=(-530519)) p3187x0_1 p3187x1_3
private theorem p3187x3_4 : Sum (page 3187) 96 32 211080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3187x4_5 : Sum (page 3187) 128 32 31332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3187x5_6 : Sum (page 3187) 160 32 10274 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3187x4_6 : Sum (page 3187) 128 64 41606 := join (a:=128) (n:=32) (m:=32) (z:=31332) (w:=10274) p3187x4_5 p3187x5_6
private theorem p3187x3_6 : Sum (page 3187) 96 96 252686 := join (a:=96) (n:=32) (m:=64) (z:=211080) (w:=41606) p3187x3_4 p3187x4_6
private theorem p3187x0_6 : Sum (page 3187) 0 192 11206 := join (a:=0) (n:=96) (m:=96) (z:=(-241480)) (w:=252686) p3187x0_3 p3187x3_6
private theorem p3187x6_7 : Sum (page 3187) 192 32 (-137488) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3187x7_8 : Sum (page 3187) 224 32 151735 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3187x8_9 : Sum (page 3187) 256 32 123124 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3187x7_9 : Sum (page 3187) 224 64 274859 := join (a:=224) (n:=32) (m:=32) (z:=151735) (w:=123124) p3187x7_8 p3187x8_9
private theorem p3187x6_9 : Sum (page 3187) 192 96 137371 := join (a:=192) (n:=32) (m:=64) (z:=(-137488)) (w:=274859) p3187x6_7 p3187x7_9
private theorem p3187x9_10 : Sum (page 3187) 288 32 (-218551) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3187x10_11 : Sum (page 3187) 320 32 (-70518) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3187x9_11 : Sum (page 3187) 288 64 (-289069) := join (a:=288) (n:=32) (m:=32) (z:=(-218551)) (w:=(-70518)) p3187x9_10 p3187x10_11
private theorem p3187x11_12 : Sum (page 3187) 352 32 131400 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3187x12_13 : Sum (page 3187) 384 32 100410 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3187x11_13 : Sum (page 3187) 352 64 231810 := join (a:=352) (n:=32) (m:=32) (z:=131400) (w:=100410) p3187x11_12 p3187x12_13
private theorem p3187x9_13 : Sum (page 3187) 288 128 (-57259) := join (a:=288) (n:=64) (m:=64) (z:=(-289069)) (w:=231810) p3187x9_11 p3187x11_13
private theorem p3187x6_13 : Sum (page 3187) 192 224 80112 := join (a:=192) (n:=96) (m:=128) (z:=137371) (w:=(-57259)) p3187x6_9 p3187x9_13
private theorem p3187x0_13 : Sum (page 3187) 0 416 91318 := join (a:=0) (n:=192) (m:=224) (z:=11206) (w:=80112) p3187x0_6 p3187x6_13
private theorem r3187 : Mixed 3187 3188 := rect_one (certify (K:=736) (blocks:=416) (s:=(-789)) (t:=91318) (by decide +kernel) s3187x0_4 p3187x0_13 (by decide +kernel))
private theorem g3187 : Mixed 3188 3191 := from_sparse (skip_interval (n:=3) (w:=0x80604) (by decide +kernel))
private theorem s3191x0_1 : Sum (candidate 3191) 1 192 1973 := checked (by decide +kernel)
private theorem s3191x1_2 : Sum (candidate 3191) 193 192 (-6989) := checked (by decide +kernel)
private theorem s3191x0_2 : Sum (candidate 3191) 1 384 (-5016) := join (a:=1) (n:=192) (m:=192) (z:=1973) (w:=(-6989)) s3191x0_1 s3191x1_2
private theorem s3191x2_3 : Sum (candidate 3191) 385 192 3163 := checked (by decide +kernel)
private theorem s3191x3_4 : Sum (candidate 3191) 577 161 1398 := checked (by decide +kernel)
private theorem s3191x2_4 : Sum (candidate 3191) 385 353 4561 := join (a:=385) (n:=192) (m:=161) (z:=3163) (w:=1398) s3191x2_3 s3191x3_4
private theorem s3191x0_4 : Sum (candidate 3191) 1 737 (-455) := join (a:=1) (n:=384) (m:=353) (z:=(-5016)) (w:=4561) s3191x0_2 s3191x2_4
private theorem p3191x0_1 : Sum (page 3191) 0 32 288692 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3191x1_2 : Sum (page 3191) 32 32 (-232614) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3191x2_3 : Sum (page 3191) 64 32 (-297213) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3191x1_3 : Sum (page 3191) 32 64 (-529827) := join (a:=32) (n:=32) (m:=32) (z:=(-232614)) (w:=(-297213)) p3191x1_2 p3191x2_3
private theorem p3191x0_3 : Sum (page 3191) 0 96 (-241135) := join (a:=0) (n:=32) (m:=64) (z:=288692) (w:=(-529827)) p3191x0_1 p3191x1_3
private theorem p3191x3_4 : Sum (page 3191) 96 32 210733 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3191x4_5 : Sum (page 3191) 128 32 31300 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3191x5_6 : Sum (page 3191) 160 32 10239 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3191x4_6 : Sum (page 3191) 128 64 41539 := join (a:=128) (n:=32) (m:=32) (z:=31300) (w:=10239) p3191x4_5 p3191x5_6
private theorem p3191x3_6 : Sum (page 3191) 96 96 252272 := join (a:=96) (n:=32) (m:=64) (z:=210733) (w:=41539) p3191x3_4 p3191x4_6
private theorem p3191x0_6 : Sum (page 3191) 0 192 11137 := join (a:=0) (n:=96) (m:=96) (z:=(-241135)) (w:=252272) p3191x0_3 p3191x3_6
private theorem p3191x6_7 : Sum (page 3191) 192 32 (-137262) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3191x7_8 : Sum (page 3191) 224 32 151544 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3191x8_9 : Sum (page 3191) 256 32 122961 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3191x7_9 : Sum (page 3191) 224 64 274505 := join (a:=224) (n:=32) (m:=32) (z:=151544) (w:=122961) p3191x7_8 p3191x8_9
private theorem p3191x6_9 : Sum (page 3191) 192 96 137243 := join (a:=192) (n:=32) (m:=64) (z:=(-137262)) (w:=274505) p3191x6_7 p3191x7_9
private theorem p3191x9_10 : Sum (page 3191) 288 32 (-218270) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3191x10_11 : Sum (page 3191) 320 32 (-70474) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3191x9_11 : Sum (page 3191) 288 64 (-288744) := join (a:=288) (n:=32) (m:=32) (z:=(-218270)) (w:=(-70474)) p3191x9_10 p3191x10_11
private theorem p3191x11_12 : Sum (page 3191) 352 32 131241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3191x12_13 : Sum (page 3191) 384 31 98756 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3191x11_13 : Sum (page 3191) 352 63 229997 := join (a:=352) (n:=32) (m:=31) (z:=131241) (w:=98756) p3191x11_12 p3191x12_13
private theorem p3191x9_13 : Sum (page 3191) 288 127 (-58747) := join (a:=288) (n:=64) (m:=63) (z:=(-288744)) (w:=229997) p3191x9_11 p3191x11_13
private theorem p3191x6_13 : Sum (page 3191) 192 223 78496 := join (a:=192) (n:=96) (m:=127) (z:=137243) (w:=(-58747)) p3191x6_9 p3191x9_13
private theorem p3191x0_13 : Sum (page 3191) 0 415 89633 := join (a:=0) (n:=192) (m:=223) (z:=11137) (w:=78496) p3191x0_6 p3191x6_13
private theorem r3191 : Mixed 3191 3192 := rect_one (certify (K:=737) (blocks:=415) (s:=(-455)) (t:=89633) (by decide +kernel) s3191x0_4 p3191x0_13 (by decide +kernel))
private theorem g3191 : Mixed 3192 3203 := from_sparse (skip_interval (n:=11) (w:=0x80619038082e04048083e08) (by decide +kernel))
private theorem s3203x0_1 : Sum (candidate 3203) 1 192 2014 := checked (by decide +kernel)
private theorem s3203x1_2 : Sum (candidate 3203) 193 192 (-7332) := checked (by decide +kernel)
private theorem s3203x0_2 : Sum (candidate 3203) 1 384 (-5318) := join (a:=1) (n:=192) (m:=192) (z:=2014) (w:=(-7332)) s3203x0_1 s3203x1_2
private theorem s3203x2_3 : Sum (candidate 3203) 385 192 3223 := checked (by decide +kernel)
private theorem s3203x3_4 : Sum (candidate 3203) 577 158 1589 := checked (by decide +kernel)
private theorem s3203x2_4 : Sum (candidate 3203) 385 350 4812 := join (a:=385) (n:=192) (m:=158) (z:=3223) (w:=1589) s3203x2_3 s3203x3_4
private theorem s3203x0_4 : Sum (candidate 3203) 1 734 (-506) := join (a:=1) (n:=384) (m:=350) (z:=(-5318)) (w:=4812) s3203x0_2 s3203x2_4
private theorem p3203x0_1 : Sum (page 3203) 0 32 287543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3203x1_2 : Sum (page 3203) 32 32 (-231710) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3203x2_3 : Sum (page 3203) 64 32 (-296089) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3203x1_3 : Sum (page 3203) 32 64 (-527799) := join (a:=32) (n:=32) (m:=32) (z:=(-231710)) (w:=(-296089)) p3203x1_2 p3203x2_3
private theorem p3203x0_3 : Sum (page 3203) 0 96 (-240256) := join (a:=0) (n:=32) (m:=64) (z:=287543) (w:=(-527799)) p3203x0_1 p3203x1_3
private theorem p3203x3_4 : Sum (page 3203) 96 32 209999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3203x4_5 : Sum (page 3203) 128 32 31192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3203x5_6 : Sum (page 3203) 160 32 10194 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3203x4_6 : Sum (page 3203) 128 64 41386 := join (a:=128) (n:=32) (m:=32) (z:=31192) (w:=10194) p3203x4_5 p3203x5_6
private theorem p3203x3_6 : Sum (page 3203) 96 96 251385 := join (a:=96) (n:=32) (m:=64) (z:=209999) (w:=41386) p3203x3_4 p3203x4_6
private theorem p3203x0_6 : Sum (page 3203) 0 192 11129 := join (a:=0) (n:=96) (m:=96) (z:=(-240256)) (w:=251385) p3203x0_3 p3203x3_6
private theorem p3203x6_7 : Sum (page 3203) 192 32 (-136798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3203x7_8 : Sum (page 3203) 224 32 151006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3203x8_9 : Sum (page 3203) 256 32 122534 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3203x7_9 : Sum (page 3203) 224 64 273540 := join (a:=224) (n:=32) (m:=32) (z:=151006) (w:=122534) p3203x7_8 p3203x8_9
private theorem p3203x6_9 : Sum (page 3203) 192 96 136742 := join (a:=192) (n:=32) (m:=64) (z:=(-136798)) (w:=273540) p3203x6_7 p3203x7_9
private theorem p3203x9_10 : Sum (page 3203) 288 32 (-217491) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3203x10_11 : Sum (page 3203) 320 32 (-70181) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3203x9_11 : Sum (page 3203) 288 64 (-287672) := join (a:=288) (n:=32) (m:=32) (z:=(-217491)) (w:=(-70181)) p3203x9_10 p3203x10_11
private theorem p3203x11_12 : Sum (page 3203) 352 32 130721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3203x12_13 : Sum (page 3203) 384 31 98401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3203x11_13 : Sum (page 3203) 352 63 229122 := join (a:=352) (n:=32) (m:=31) (z:=130721) (w:=98401) p3203x11_12 p3203x12_13
private theorem p3203x9_13 : Sum (page 3203) 288 127 (-58550) := join (a:=288) (n:=64) (m:=63) (z:=(-287672)) (w:=229122) p3203x9_11 p3203x11_13
private theorem p3203x6_13 : Sum (page 3203) 192 223 78192 := join (a:=192) (n:=96) (m:=127) (z:=136742) (w:=(-58550)) p3203x6_9 p3203x9_13
private theorem p3203x0_13 : Sum (page 3203) 0 415 89321 := join (a:=0) (n:=192) (m:=223) (z:=11129) (w:=78192) p3203x0_6 p3203x6_13
private theorem r3203 : Mixed 3203 3204 := rect_one (certify (K:=734) (blocks:=415) (s:=(-506)) (t:=89321) (by decide +kernel) s3203x0_4 p3203x0_13 (by decide +kernel))
private theorem g3203 : Mixed 3204 3209 := from_sparse (skip_interval (n:=5) (w:=0x8018080a04) (by decide +kernel))
private theorem s3209x0_1 : Sum (candidate 3209) 1 192 2083 := checked (by decide +kernel)
private theorem s3209x1_2 : Sum (candidate 3209) 193 192 (-7361) := checked (by decide +kernel)
private theorem s3209x0_2 : Sum (candidate 3209) 1 384 (-5278) := join (a:=1) (n:=192) (m:=192) (z:=2083) (w:=(-7361)) s3209x0_1 s3209x1_2
private theorem s3209x2_3 : Sum (candidate 3209) 385 192 3202 := checked (by decide +kernel)
private theorem s3209x3_4 : Sum (candidate 3209) 577 159 1834 := checked (by decide +kernel)
private theorem s3209x2_4 : Sum (candidate 3209) 385 351 5036 := join (a:=385) (n:=192) (m:=159) (z:=3202) (w:=1834) s3209x2_3 s3209x3_4
private theorem s3209x0_4 : Sum (candidate 3209) 1 735 (-242) := join (a:=1) (n:=384) (m:=351) (z:=(-5278)) (w:=5036) s3209x0_2 s3209x2_4
private theorem p3209x0_1 : Sum (page 3209) 0 32 287060 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3209x1_2 : Sum (page 3209) 32 32 (-231299) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3209x2_3 : Sum (page 3209) 64 32 (-295617) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3209x1_3 : Sum (page 3209) 32 64 (-526916) := join (a:=32) (n:=32) (m:=32) (z:=(-231299)) (w:=(-295617)) p3209x1_2 p3209x2_3
private theorem p3209x0_3 : Sum (page 3209) 0 96 (-239856) := join (a:=0) (n:=32) (m:=64) (z:=287060) (w:=(-526916)) p3209x0_1 p3209x1_3
private theorem p3209x3_4 : Sum (page 3209) 96 32 209616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3209x4_5 : Sum (page 3209) 128 32 31240 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3209x5_6 : Sum (page 3209) 160 32 10126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3209x4_6 : Sum (page 3209) 128 64 41366 := join (a:=128) (n:=32) (m:=32) (z:=31240) (w:=10126) p3209x4_5 p3209x5_6
private theorem p3209x3_6 : Sum (page 3209) 96 96 250982 := join (a:=96) (n:=32) (m:=64) (z:=209616) (w:=41366) p3209x3_4 p3209x4_6
private theorem p3209x0_6 : Sum (page 3209) 0 192 11126 := join (a:=0) (n:=96) (m:=96) (z:=(-239856)) (w:=250982) p3209x0_3 p3209x3_6
private theorem p3209x6_7 : Sum (page 3209) 192 32 (-136539) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3209x7_8 : Sum (page 3209) 224 32 150687 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3209x8_9 : Sum (page 3209) 256 32 122312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3209x7_9 : Sum (page 3209) 224 64 272999 := join (a:=224) (n:=32) (m:=32) (z:=150687) (w:=122312) p3209x7_8 p3209x8_9
private theorem p3209x6_9 : Sum (page 3209) 192 96 136460 := join (a:=192) (n:=32) (m:=64) (z:=(-136539)) (w:=272999) p3209x6_7 p3209x7_9
private theorem p3209x9_10 : Sum (page 3209) 288 32 (-217060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3209x10_11 : Sum (page 3209) 320 32 (-70051) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3209x9_11 : Sum (page 3209) 288 64 (-287111) := join (a:=288) (n:=32) (m:=32) (z:=(-217060)) (w:=(-70051)) p3209x9_10 p3209x10_11
private theorem p3209x11_12 : Sum (page 3209) 352 32 130402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3209x12_13 : Sum (page 3209) 384 30 104916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3209x11_13 : Sum (page 3209) 352 62 235318 := join (a:=352) (n:=32) (m:=30) (z:=130402) (w:=104916) p3209x11_12 p3209x12_13
private theorem p3209x9_13 : Sum (page 3209) 288 126 (-51793) := join (a:=288) (n:=64) (m:=62) (z:=(-287111)) (w:=235318) p3209x9_11 p3209x11_13
private theorem p3209x6_13 : Sum (page 3209) 192 222 84667 := join (a:=192) (n:=96) (m:=126) (z:=136460) (w:=(-51793)) p3209x6_9 p3209x9_13
private theorem p3209x0_13 : Sum (page 3209) 0 414 95793 := join (a:=0) (n:=192) (m:=222) (z:=11126) (w:=84667) p3209x0_6 p3209x6_13
private theorem r3209 : Mixed 3209 3210 := rect_one (certify (K:=735) (blocks:=414) (s:=(-242)) (t:=95793) (by decide +kernel) s3209x0_4 p3209x0_13 (by decide +kernel))
private theorem g3209 : Mixed 3210 3217 := from_sparse (skip_interval (n:=7) (w:=0x400a020d8102602) (by decide +kernel))
private theorem s3217x0_1 : Sum (candidate 3217) 1 192 2383 := checked (by decide +kernel)
private theorem s3217x1_2 : Sum (candidate 3217) 193 192 (-7485) := checked (by decide +kernel)
private theorem s3217x0_2 : Sum (candidate 3217) 1 384 (-5102) := join (a:=1) (n:=192) (m:=192) (z:=2383) (w:=(-7485)) s3217x0_1 s3217x1_2
private theorem s3217x2_3 : Sum (candidate 3217) 385 192 2896 := checked (by decide +kernel)
private theorem s3217x3_4 : Sum (candidate 3217) 577 157 1907 := checked (by decide +kernel)
private theorem s3217x2_4 : Sum (candidate 3217) 385 349 4803 := join (a:=385) (n:=192) (m:=157) (z:=2896) (w:=1907) s3217x2_3 s3217x3_4
private theorem s3217x0_4 : Sum (candidate 3217) 1 733 (-299) := join (a:=1) (n:=384) (m:=349) (z:=(-5102)) (w:=4803) s3217x0_2 s3217x2_4
private theorem p3217x0_1 : Sum (page 3217) 0 32 286317 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3217x1_2 : Sum (page 3217) 32 32 (-230751) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3217x2_3 : Sum (page 3217) 64 32 (-294770) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3217x1_3 : Sum (page 3217) 32 64 (-525521) := join (a:=32) (n:=32) (m:=32) (z:=(-230751)) (w:=(-294770)) p3217x1_2 p3217x2_3
private theorem p3217x0_3 : Sum (page 3217) 0 96 (-239204) := join (a:=0) (n:=32) (m:=64) (z:=286317) (w:=(-525521)) p3217x0_1 p3217x1_3
private theorem p3217x3_4 : Sum (page 3217) 96 32 209135 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3217x4_5 : Sum (page 3217) 128 32 31067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3217x5_6 : Sum (page 3217) 160 32 10091 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3217x4_6 : Sum (page 3217) 128 64 41158 := join (a:=128) (n:=32) (m:=32) (z:=31067) (w:=10091) p3217x4_5 p3217x5_6
private theorem p3217x3_6 : Sum (page 3217) 96 96 250293 := join (a:=96) (n:=32) (m:=64) (z:=209135) (w:=41158) p3217x3_4 p3217x4_6
private theorem p3217x0_6 : Sum (page 3217) 0 192 11089 := join (a:=0) (n:=96) (m:=96) (z:=(-239204)) (w:=250293) p3217x0_3 p3217x3_6
private theorem p3217x6_7 : Sum (page 3217) 192 32 (-136205) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3217x7_8 : Sum (page 3217) 224 32 150332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3217x8_9 : Sum (page 3217) 256 32 121973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3217x7_9 : Sum (page 3217) 224 64 272305 := join (a:=224) (n:=32) (m:=32) (z:=150332) (w:=121973) p3217x7_8 p3217x8_9
private theorem p3217x6_9 : Sum (page 3217) 192 96 136100 := join (a:=192) (n:=32) (m:=64) (z:=(-136205)) (w:=272305) p3217x6_7 p3217x7_9
private theorem p3217x9_10 : Sum (page 3217) 288 32 (-216549) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3217x10_11 : Sum (page 3217) 320 32 (-69841) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3217x9_11 : Sum (page 3217) 288 64 (-286390) := join (a:=288) (n:=32) (m:=32) (z:=(-216549)) (w:=(-69841)) p3217x9_10 p3217x10_11
private theorem p3217x11_12 : Sum (page 3217) 352 32 130168 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3217x12_13 : Sum (page 3217) 384 30 104623 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3217x11_13 : Sum (page 3217) 352 62 234791 := join (a:=352) (n:=32) (m:=30) (z:=130168) (w:=104623) p3217x11_12 p3217x12_13
private theorem p3217x9_13 : Sum (page 3217) 288 126 (-51599) := join (a:=288) (n:=64) (m:=62) (z:=(-286390)) (w:=234791) p3217x9_11 p3217x11_13
private theorem p3217x6_13 : Sum (page 3217) 192 222 84501 := join (a:=192) (n:=96) (m:=126) (z:=136100) (w:=(-51599)) p3217x6_9 p3217x9_13
private theorem p3217x0_13 : Sum (page 3217) 0 414 95590 := join (a:=0) (n:=192) (m:=222) (z:=11089) (w:=84501) p3217x0_6 p3217x6_13
private theorem r3217 : Mixed 3217 3218 := rect_one (certify (K:=733) (blocks:=414) (s:=(-299)) (t:=95590) (by decide +kernel) s3217x0_4 p3217x0_13 (by decide +kernel))
private theorem g3217 : Mixed 3218 3221 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s3221x0_1 : Sum (candidate 3221) 1 192 2490 := checked (by decide +kernel)
private theorem s3221x1_2 : Sum (candidate 3221) 193 192 (-7844) := checked (by decide +kernel)
private theorem s3221x0_2 : Sum (candidate 3221) 1 384 (-5354) := join (a:=1) (n:=192) (m:=192) (z:=2490) (w:=(-7844)) s3221x0_1 s3221x1_2
private theorem s3221x2_3 : Sum (candidate 3221) 385 192 3048 := checked (by decide +kernel)
private theorem s3221x3_4 : Sum (candidate 3221) 577 158 2341 := checked (by decide +kernel)
private theorem s3221x2_4 : Sum (candidate 3221) 385 350 5389 := join (a:=385) (n:=192) (m:=158) (z:=3048) (w:=2341) s3221x2_3 s3221x3_4
private theorem s3221x0_4 : Sum (candidate 3221) 1 734 35 := join (a:=1) (n:=384) (m:=350) (z:=(-5354)) (w:=5389) s3221x0_2 s3221x2_4
private theorem p3221x0_1 : Sum (page 3221) 0 32 285993 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3221x1_2 : Sum (page 3221) 32 32 (-230465) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3221x2_3 : Sum (page 3221) 64 32 (-294453) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3221x1_3 : Sum (page 3221) 32 64 (-524918) := join (a:=32) (n:=32) (m:=32) (z:=(-230465)) (w:=(-294453)) p3221x1_2 p3221x2_3
private theorem p3221x0_3 : Sum (page 3221) 0 96 (-238925) := join (a:=0) (n:=32) (m:=64) (z:=285993) (w:=(-524918)) p3221x0_1 p3221x1_3
private theorem p3221x3_4 : Sum (page 3221) 96 32 208852 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3221x4_5 : Sum (page 3221) 128 32 31029 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3221x5_6 : Sum (page 3221) 160 32 10028 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3221x4_6 : Sum (page 3221) 128 64 41057 := join (a:=128) (n:=32) (m:=32) (z:=31029) (w:=10028) p3221x4_5 p3221x5_6
private theorem p3221x3_6 : Sum (page 3221) 96 96 249909 := join (a:=96) (n:=32) (m:=64) (z:=208852) (w:=41057) p3221x3_4 p3221x4_6
private theorem p3221x0_6 : Sum (page 3221) 0 192 10984 := join (a:=0) (n:=96) (m:=96) (z:=(-238925)) (w:=249909) p3221x0_3 p3221x3_6
private theorem p3221x6_7 : Sum (page 3221) 192 32 (-135995) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3221x7_8 : Sum (page 3221) 224 32 150102 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3221x8_9 : Sum (page 3221) 256 32 121838 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3221x7_9 : Sum (page 3221) 224 64 271940 := join (a:=224) (n:=32) (m:=32) (z:=150102) (w:=121838) p3221x7_8 p3221x8_9
private theorem p3221x6_9 : Sum (page 3221) 192 96 135945 := join (a:=192) (n:=32) (m:=64) (z:=(-135995)) (w:=271940) p3221x6_7 p3221x7_9
private theorem p3221x9_10 : Sum (page 3221) 288 32 (-216304) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3221x10_11 : Sum (page 3221) 320 32 (-69707) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3221x9_11 : Sum (page 3221) 288 64 (-286011) := join (a:=288) (n:=32) (m:=32) (z:=(-216304)) (w:=(-69707)) p3221x9_10 p3221x10_11
private theorem p3221x11_12 : Sum (page 3221) 352 32 130006 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3221x12_13 : Sum (page 3221) 384 29 138960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3221x11_13 : Sum (page 3221) 352 61 268966 := join (a:=352) (n:=32) (m:=29) (z:=130006) (w:=138960) p3221x11_12 p3221x12_13
private theorem p3221x9_13 : Sum (page 3221) 288 125 (-17045) := join (a:=288) (n:=64) (m:=61) (z:=(-286011)) (w:=268966) p3221x9_11 p3221x11_13
private theorem p3221x6_13 : Sum (page 3221) 192 221 118900 := join (a:=192) (n:=96) (m:=125) (z:=135945) (w:=(-17045)) p3221x6_9 p3221x9_13
private theorem p3221x0_13 : Sum (page 3221) 0 413 129884 := join (a:=0) (n:=192) (m:=221) (z:=10984) (w:=118900) p3221x0_6 p3221x6_13
private theorem r3221 : Mixed 3221 3222 := rect_one (certify (K:=734) (blocks:=413) (s:=35) (t:=129884) (by decide +kernel) s3221x0_4 p3221x0_13 (by decide +kernel))
private theorem g3221 : Mixed 3222 3229 := from_sparse (skip_interval (n:=7) (w:=0x100e02018201602) (by decide +kernel))
private theorem s3229x0_1 : Sum (candidate 3229) 1 192 2464 := checked (by decide +kernel)
private theorem s3229x1_2 : Sum (candidate 3229) 193 192 (-7876) := checked (by decide +kernel)
private theorem s3229x0_2 : Sum (candidate 3229) 1 384 (-5412) := join (a:=1) (n:=192) (m:=192) (z:=2464) (w:=(-7876)) s3229x0_1 s3229x1_2
private theorem s3229x2_3 : Sum (candidate 3229) 385 192 3038 := checked (by decide +kernel)
private theorem s3229x3_4 : Sum (candidate 3229) 577 156 2349 := checked (by decide +kernel)
private theorem s3229x2_4 : Sum (candidate 3229) 385 348 5387 := join (a:=385) (n:=192) (m:=156) (z:=3038) (w:=2349) s3229x2_3 s3229x3_4
private theorem s3229x0_4 : Sum (candidate 3229) 1 732 (-25) := join (a:=1) (n:=384) (m:=348) (z:=(-5412)) (w:=5387) s3229x0_2 s3229x2_4
private theorem p3229x0_1 : Sum (page 3229) 0 32 285289 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3229x1_2 : Sum (page 3229) 32 32 (-229915) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3229x2_3 : Sum (page 3229) 64 32 (-293714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3229x1_3 : Sum (page 3229) 32 64 (-523629) := join (a:=32) (n:=32) (m:=32) (z:=(-229915)) (w:=(-293714)) p3229x1_2 p3229x2_3
private theorem p3229x0_3 : Sum (page 3229) 0 96 (-238340) := join (a:=0) (n:=32) (m:=64) (z:=285289) (w:=(-523629)) p3229x0_1 p3229x1_3
private theorem p3229x3_4 : Sum (page 3229) 96 32 208402 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3229x4_5 : Sum (page 3229) 128 32 30912 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3229x5_6 : Sum (page 3229) 160 32 10051 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3229x4_6 : Sum (page 3229) 128 64 40963 := join (a:=128) (n:=32) (m:=32) (z:=30912) (w:=10051) p3229x4_5 p3229x5_6
private theorem p3229x3_6 : Sum (page 3229) 96 96 249365 := join (a:=96) (n:=32) (m:=64) (z:=208402) (w:=40963) p3229x3_4 p3229x4_6
private theorem p3229x0_6 : Sum (page 3229) 0 192 11025 := join (a:=0) (n:=96) (m:=96) (z:=(-238340)) (w:=249365) p3229x0_3 p3229x3_6
private theorem p3229x6_7 : Sum (page 3229) 192 32 (-135694) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3229x7_8 : Sum (page 3229) 224 32 149736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3229x8_9 : Sum (page 3229) 256 32 121540 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3229x7_9 : Sum (page 3229) 224 64 271276 := join (a:=224) (n:=32) (m:=32) (z:=149736) (w:=121540) p3229x7_8 p3229x8_9
private theorem p3229x6_9 : Sum (page 3229) 192 96 135582 := join (a:=192) (n:=32) (m:=64) (z:=(-135694)) (w:=271276) p3229x6_7 p3229x7_9
private theorem p3229x9_10 : Sum (page 3229) 288 32 (-215681) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3229x10_11 : Sum (page 3229) 320 32 (-69580) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3229x9_11 : Sum (page 3229) 288 64 (-285261) := join (a:=288) (n:=32) (m:=32) (z:=(-215681)) (w:=(-69580)) p3229x9_10 p3229x10_11
private theorem p3229x11_12 : Sum (page 3229) 352 32 129664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3229x12_13 : Sum (page 3229) 384 29 138580 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3229x11_13 : Sum (page 3229) 352 61 268244 := join (a:=352) (n:=32) (m:=29) (z:=129664) (w:=138580) p3229x11_12 p3229x12_13
private theorem p3229x9_13 : Sum (page 3229) 288 125 (-17017) := join (a:=288) (n:=64) (m:=61) (z:=(-285261)) (w:=268244) p3229x9_11 p3229x11_13
private theorem p3229x6_13 : Sum (page 3229) 192 221 118565 := join (a:=192) (n:=96) (m:=125) (z:=135582) (w:=(-17017)) p3229x6_9 p3229x9_13
private theorem p3229x0_13 : Sum (page 3229) 0 413 129590 := join (a:=0) (n:=192) (m:=221) (z:=11025) (w:=118565) p3229x0_6 p3229x6_13
private theorem r3229 : Mixed 3229 3230 := rect_one (certify (K:=732) (blocks:=413) (s:=(-25)) (t:=129590) (by decide +kernel) s3229x0_4 p3229x0_13 (by decide +kernel))
private theorem g3229 : Mixed 3230 3251 := from_sparse (skip_interval (n:=21) (w:=0x2048402202028100602038205202018100a021a8801202) (by decide +kernel))
private theorem s3251x0_1 : Sum (candidate 3251) 1 192 2724 := checked (by decide +kernel)
private theorem s3251x1_2 : Sum (candidate 3251) 193 192 (-7985) := checked (by decide +kernel)
private theorem s3251x0_2 : Sum (candidate 3251) 1 384 (-5261) := join (a:=1) (n:=192) (m:=192) (z:=2724) (w:=(-7985)) s3251x0_1 s3251x1_2
private theorem s3251x2_3 : Sum (candidate 3251) 385 192 2757 := checked (by decide +kernel)
private theorem s3251x3_4 : Sum (candidate 3251) 577 153 2946 := checked (by decide +kernel)
private theorem s3251x2_4 : Sum (candidate 3251) 385 345 5703 := join (a:=385) (n:=192) (m:=153) (z:=2757) (w:=2946) s3251x2_3 s3251x3_4
private theorem s3251x0_4 : Sum (candidate 3251) 1 729 442 := join (a:=1) (n:=384) (m:=345) (z:=(-5261)) (w:=5703) s3251x0_2 s3251x2_4
private theorem p3251x0_1 : Sum (page 3251) 0 32 283342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3251x1_2 : Sum (page 3251) 32 32 (-228434) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3251x2_3 : Sum (page 3251) 64 32 (-291807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3251x1_3 : Sum (page 3251) 32 64 (-520241) := join (a:=32) (n:=32) (m:=32) (z:=(-228434)) (w:=(-291807)) p3251x1_2 p3251x2_3
private theorem p3251x0_3 : Sum (page 3251) 0 96 (-236899) := join (a:=0) (n:=32) (m:=64) (z:=283342) (w:=(-520241)) p3251x0_1 p3251x1_3
private theorem p3251x3_4 : Sum (page 3251) 96 32 206958 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3251x4_5 : Sum (page 3251) 128 32 30743 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3251x5_6 : Sum (page 3251) 160 32 9963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3251x4_6 : Sum (page 3251) 128 64 40706 := join (a:=128) (n:=32) (m:=32) (z:=30743) (w:=9963) p3251x4_5 p3251x5_6
private theorem p3251x3_6 : Sum (page 3251) 96 96 247664 := join (a:=96) (n:=32) (m:=64) (z:=206958) (w:=40706) p3251x3_4 p3251x4_6
private theorem p3251x0_6 : Sum (page 3251) 0 192 10765 := join (a:=0) (n:=96) (m:=96) (z:=(-236899)) (w:=247664) p3251x0_3 p3251x3_6
private theorem p3251x6_7 : Sum (page 3251) 192 32 (-134755) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3251x7_8 : Sum (page 3251) 224 32 148764 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3251x8_9 : Sum (page 3251) 256 32 120666 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3251x7_9 : Sum (page 3251) 224 64 269430 := join (a:=224) (n:=32) (m:=32) (z:=148764) (w:=120666) p3251x7_8 p3251x8_9
private theorem p3251x6_9 : Sum (page 3251) 192 96 134675 := join (a:=192) (n:=32) (m:=64) (z:=(-134755)) (w:=269430) p3251x6_7 p3251x7_9
private theorem p3251x9_10 : Sum (page 3251) 288 32 (-214221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3251x10_11 : Sum (page 3251) 320 32 (-69060) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3251x9_11 : Sum (page 3251) 288 64 (-283281) := join (a:=288) (n:=32) (m:=32) (z:=(-214221)) (w:=(-69060)) p3251x9_10 p3251x10_11
private theorem p3251x11_12 : Sum (page 3251) 352 32 128782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3251x12_13 : Sum (page 3251) 384 28 131090 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3251x11_13 : Sum (page 3251) 352 60 259872 := join (a:=352) (n:=32) (m:=28) (z:=128782) (w:=131090) p3251x11_12 p3251x12_13
private theorem p3251x9_13 : Sum (page 3251) 288 124 (-23409) := join (a:=288) (n:=64) (m:=60) (z:=(-283281)) (w:=259872) p3251x9_11 p3251x11_13
private theorem p3251x6_13 : Sum (page 3251) 192 220 111266 := join (a:=192) (n:=96) (m:=124) (z:=134675) (w:=(-23409)) p3251x6_9 p3251x9_13
private theorem p3251x0_13 : Sum (page 3251) 0 412 122031 := join (a:=0) (n:=192) (m:=220) (z:=10765) (w:=111266) p3251x0_6 p3251x6_13
private theorem r3251 : Mixed 3251 3252 := rect_one (certify (K:=729) (blocks:=412) (s:=442) (t:=122031) (by decide +kernel) s3251x0_4 p3251x0_13 (by decide +kernel))
private theorem g3251 : Mixed 3252 3253 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s3253x0_1 : Sum (candidate 3253) 1 192 2156 := checked (by decide +kernel)
private theorem s3253x1_2 : Sum (candidate 3253) 193 192 (-7226) := checked (by decide +kernel)
private theorem s3253x0_2 : Sum (candidate 3253) 1 384 (-5070) := join (a:=1) (n:=192) (m:=192) (z:=2156) (w:=(-7226)) s3253x0_1 s3253x1_2
private theorem s3253x2_3 : Sum (candidate 3253) 385 192 2573 := checked (by decide +kernel)
private theorem s3253x3_4 : Sum (candidate 3253) 577 154 3272 := checked (by decide +kernel)
private theorem s3253x2_4 : Sum (candidate 3253) 385 346 5845 := join (a:=385) (n:=192) (m:=154) (z:=2573) (w:=3272) s3253x2_3 s3253x3_4
private theorem s3253x0_4 : Sum (candidate 3253) 1 730 775 := join (a:=1) (n:=384) (m:=346) (z:=(-5070)) (w:=5845) s3253x0_2 s3253x2_4
private theorem p3253x0_1 : Sum (page 3253) 0 32 283200 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3253x1_2 : Sum (page 3253) 32 32 (-228114) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3253x2_3 : Sum (page 3253) 64 32 (-291623) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3253x1_3 : Sum (page 3253) 32 64 (-519737) := join (a:=32) (n:=32) (m:=32) (z:=(-228114)) (w:=(-291623)) p3253x1_2 p3253x2_3
private theorem p3253x0_3 : Sum (page 3253) 0 96 (-236537) := join (a:=0) (n:=32) (m:=64) (z:=283200) (w:=(-519737)) p3253x0_1 p3253x1_3
private theorem p3253x3_4 : Sum (page 3253) 96 32 206684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3253x4_5 : Sum (page 3253) 128 32 30695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3253x5_6 : Sum (page 3253) 160 32 9935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3253x4_6 : Sum (page 3253) 128 64 40630 := join (a:=128) (n:=32) (m:=32) (z:=30695) (w:=9935) p3253x4_5 p3253x5_6
private theorem p3253x3_6 : Sum (page 3253) 96 96 247314 := join (a:=96) (n:=32) (m:=64) (z:=206684) (w:=40630) p3253x3_4 p3253x4_6
private theorem p3253x0_6 : Sum (page 3253) 0 192 10777 := join (a:=0) (n:=96) (m:=96) (z:=(-236537)) (w:=247314) p3253x0_3 p3253x3_6
private theorem p3253x6_7 : Sum (page 3253) 192 32 (-134678) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3253x7_8 : Sum (page 3253) 224 32 148605 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3253x8_9 : Sum (page 3253) 256 32 120697 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3253x7_9 : Sum (page 3253) 224 64 269302 := join (a:=224) (n:=32) (m:=32) (z:=148605) (w:=120697) p3253x7_8 p3253x8_9
private theorem p3253x6_9 : Sum (page 3253) 192 96 134624 := join (a:=192) (n:=32) (m:=64) (z:=(-134678)) (w:=269302) p3253x6_7 p3253x7_9
private theorem p3253x9_10 : Sum (page 3253) 288 32 (-214159) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3253x10_11 : Sum (page 3253) 320 32 (-69064) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3253x9_11 : Sum (page 3253) 288 64 (-283223) := join (a:=288) (n:=32) (m:=32) (z:=(-214159)) (w:=(-69064)) p3253x9_10 p3253x10_11
private theorem p3253x11_12 : Sum (page 3253) 352 32 128736 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3253x12_13 : Sum (page 3253) 384 27 125112 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3253x11_13 : Sum (page 3253) 352 59 253848 := join (a:=352) (n:=32) (m:=27) (z:=128736) (w:=125112) p3253x11_12 p3253x12_13
private theorem p3253x9_13 : Sum (page 3253) 288 123 (-29375) := join (a:=288) (n:=64) (m:=59) (z:=(-283223)) (w:=253848) p3253x9_11 p3253x11_13
private theorem p3253x6_13 : Sum (page 3253) 192 219 105249 := join (a:=192) (n:=96) (m:=123) (z:=134624) (w:=(-29375)) p3253x6_9 p3253x9_13
private theorem p3253x0_13 : Sum (page 3253) 0 411 116026 := join (a:=0) (n:=192) (m:=219) (z:=10777) (w:=105249) p3253x0_6 p3253x6_13
private theorem r3253 : Mixed 3253 3254 := rect_one (certify (K:=730) (blocks:=411) (s:=775) (t:=116026) (by decide +kernel) s3253x0_4 p3253x0_13 (by decide +kernel))
private theorem g3253 : Mixed 3254 3257 := from_sparse (skip_interval (n:=3) (w:=0x200602) (by decide +kernel))
private theorem s3257x0_1 : Sum (candidate 3257) 1 192 2688 := checked (by decide +kernel)
private theorem s3257x1_2 : Sum (candidate 3257) 193 192 (-7994) := checked (by decide +kernel)
private theorem s3257x0_2 : Sum (candidate 3257) 1 384 (-5306) := join (a:=1) (n:=192) (m:=192) (z:=2688) (w:=(-7994)) s3257x0_1 s3257x1_2
private theorem s3257x2_3 : Sum (candidate 3257) 385 192 2712 := checked (by decide +kernel)
private theorem s3257x3_4 : Sum (candidate 3257) 577 153 3269 := checked (by decide +kernel)
private theorem s3257x2_4 : Sum (candidate 3257) 385 345 5981 := join (a:=385) (n:=192) (m:=153) (z:=2712) (w:=3269) s3257x2_3 s3257x3_4
private theorem s3257x0_4 : Sum (candidate 3257) 1 729 675 := join (a:=1) (n:=384) (m:=345) (z:=(-5306)) (w:=5981) s3257x0_2 s3257x2_4
private theorem p3257x0_1 : Sum (page 3257) 0 32 282826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3257x1_2 : Sum (page 3257) 32 32 (-227880) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3257x2_3 : Sum (page 3257) 64 32 (-291251) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3257x1_3 : Sum (page 3257) 32 64 (-519131) := join (a:=32) (n:=32) (m:=32) (z:=(-227880)) (w:=(-291251)) p3257x1_2 p3257x2_3
private theorem p3257x0_3 : Sum (page 3257) 0 96 (-236305) := join (a:=0) (n:=32) (m:=64) (z:=282826) (w:=(-519131)) p3257x0_1 p3257x1_3
private theorem p3257x3_4 : Sum (page 3257) 96 32 206531 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3257x4_5 : Sum (page 3257) 128 32 30711 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3257x5_6 : Sum (page 3257) 160 32 9937 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3257x4_6 : Sum (page 3257) 128 64 40648 := join (a:=128) (n:=32) (m:=32) (z:=30711) (w:=9937) p3257x4_5 p3257x5_6
private theorem p3257x3_6 : Sum (page 3257) 96 96 247179 := join (a:=96) (n:=32) (m:=64) (z:=206531) (w:=40648) p3257x3_4 p3257x4_6
private theorem p3257x0_6 : Sum (page 3257) 0 192 10874 := join (a:=0) (n:=96) (m:=96) (z:=(-236305)) (w:=247179) p3257x0_3 p3257x3_6
private theorem p3257x6_7 : Sum (page 3257) 192 32 (-134559) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3257x7_8 : Sum (page 3257) 224 32 148555 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3257x8_9 : Sum (page 3257) 256 32 120446 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3257x7_9 : Sum (page 3257) 224 64 269001 := join (a:=224) (n:=32) (m:=32) (z:=148555) (w:=120446) p3257x7_8 p3257x8_9
private theorem p3257x6_9 : Sum (page 3257) 192 96 134442 := join (a:=192) (n:=32) (m:=64) (z:=(-134559)) (w:=269001) p3257x6_7 p3257x7_9
private theorem p3257x9_10 : Sum (page 3257) 288 32 (-213890) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3257x10_11 : Sum (page 3257) 320 32 (-69011) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3257x9_11 : Sum (page 3257) 288 64 (-282901) := join (a:=288) (n:=32) (m:=32) (z:=(-213890)) (w:=(-69011)) p3257x9_10 p3257x10_11
private theorem p3257x11_12 : Sum (page 3257) 352 32 128588 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3257x12_13 : Sum (page 3257) 384 27 124963 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3257x11_13 : Sum (page 3257) 352 59 253551 := join (a:=352) (n:=32) (m:=27) (z:=128588) (w:=124963) p3257x11_12 p3257x12_13
private theorem p3257x9_13 : Sum (page 3257) 288 123 (-29350) := join (a:=288) (n:=64) (m:=59) (z:=(-282901)) (w:=253551) p3257x9_11 p3257x11_13
private theorem p3257x6_13 : Sum (page 3257) 192 219 105092 := join (a:=192) (n:=96) (m:=123) (z:=134442) (w:=(-29350)) p3257x6_9 p3257x9_13
private theorem p3257x0_13 : Sum (page 3257) 0 411 115966 := join (a:=0) (n:=192) (m:=219) (z:=10874) (w:=105092) p3257x0_6 p3257x6_13
private theorem r3257 : Mixed 3257 3258 := rect_one (certify (K:=729) (blocks:=411) (s:=675) (t:=115966) (by decide +kernel) s3257x0_4 p3257x0_13 (by decide +kernel))
private theorem g3257 : Mixed 3258 3259 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s3259x0_1 : Sum (candidate 3259) 1 192 3188 := checked (by decide +kernel)
private theorem s3259x1_2 : Sum (candidate 3259) 193 192 (-8649) := checked (by decide +kernel)
private theorem s3259x0_2 : Sum (candidate 3259) 1 384 (-5461) := join (a:=1) (n:=192) (m:=192) (z:=3188) (w:=(-8649)) s3259x0_1 s3259x1_2
private theorem s3259x2_3 : Sum (candidate 3259) 385 192 2606 := checked (by decide +kernel)
private theorem s3259x3_4 : Sum (candidate 3259) 577 153 3444 := checked (by decide +kernel)
private theorem s3259x2_4 : Sum (candidate 3259) 385 345 6050 := join (a:=385) (n:=192) (m:=153) (z:=2606) (w:=3444) s3259x2_3 s3259x3_4
private theorem s3259x0_4 : Sum (candidate 3259) 1 729 589 := join (a:=1) (n:=384) (m:=345) (z:=(-5461)) (w:=6050) s3259x0_2 s3259x2_4
private theorem p3259x0_1 : Sum (page 3259) 0 32 282607 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3259x1_2 : Sum (page 3259) 32 32 (-227853) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3259x2_3 : Sum (page 3259) 64 32 (-291012) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3259x1_3 : Sum (page 3259) 32 64 (-518865) := join (a:=32) (n:=32) (m:=32) (z:=(-227853)) (w:=(-291012)) p3259x1_2 p3259x2_3
private theorem p3259x0_3 : Sum (page 3259) 0 96 (-236258) := join (a:=0) (n:=32) (m:=64) (z:=282607) (w:=(-518865)) p3259x0_1 p3259x1_3
private theorem p3259x3_4 : Sum (page 3259) 96 32 206520 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3259x4_5 : Sum (page 3259) 128 32 30684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3259x5_6 : Sum (page 3259) 160 32 9960 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3259x4_6 : Sum (page 3259) 128 64 40644 := join (a:=128) (n:=32) (m:=32) (z:=30684) (w:=9960) p3259x4_5 p3259x5_6
private theorem p3259x3_6 : Sum (page 3259) 96 96 247164 := join (a:=96) (n:=32) (m:=64) (z:=206520) (w:=40644) p3259x3_4 p3259x4_6
private theorem p3259x0_6 : Sum (page 3259) 0 192 10906 := join (a:=0) (n:=96) (m:=96) (z:=(-236258)) (w:=247164) p3259x0_3 p3259x3_6
private theorem p3259x6_7 : Sum (page 3259) 192 32 (-134438) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3259x7_8 : Sum (page 3259) 224 32 148447 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3259x8_9 : Sum (page 3259) 256 32 120481 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3259x7_9 : Sum (page 3259) 224 64 268928 := join (a:=224) (n:=32) (m:=32) (z:=148447) (w:=120481) p3259x7_8 p3259x8_9
private theorem p3259x6_9 : Sum (page 3259) 192 96 134490 := join (a:=192) (n:=32) (m:=64) (z:=(-134438)) (w:=268928) p3259x6_7 p3259x7_9
private theorem p3259x9_10 : Sum (page 3259) 288 32 (-213762) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3259x10_11 : Sum (page 3259) 320 32 (-68969) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3259x9_11 : Sum (page 3259) 288 64 (-282731) := join (a:=288) (n:=32) (m:=32) (z:=(-213762)) (w:=(-68969)) p3259x9_10 p3259x10_11
private theorem p3259x11_12 : Sum (page 3259) 352 32 128433 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3259x12_13 : Sum (page 3259) 384 27 124954 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3259x11_13 : Sum (page 3259) 352 59 253387 := join (a:=352) (n:=32) (m:=27) (z:=128433) (w:=124954) p3259x11_12 p3259x12_13
private theorem p3259x9_13 : Sum (page 3259) 288 123 (-29344) := join (a:=288) (n:=64) (m:=59) (z:=(-282731)) (w:=253387) p3259x9_11 p3259x11_13
private theorem p3259x6_13 : Sum (page 3259) 192 219 105146 := join (a:=192) (n:=96) (m:=123) (z:=134490) (w:=(-29344)) p3259x6_9 p3259x9_13
private theorem p3259x0_13 : Sum (page 3259) 0 411 116052 := join (a:=0) (n:=192) (m:=219) (z:=10906) (w:=105146) p3259x0_6 p3259x6_13
private theorem r3259 : Mixed 3259 3260 := rect_one (certify (K:=729) (blocks:=411) (s:=589) (t:=116052) (by decide +kernel) s3259x0_4 p3259x0_13 (by decide +kernel))
private theorem g3259 : Mixed 3260 3271 := from_sparse (skip_interval (n:=11) (w:=0x80e040d8080a33068080604) (by decide +kernel))
private theorem s3271x0_1 : Sum (candidate 3271) 1 192 2958 := checked (by decide +kernel)
private theorem s3271x1_2 : Sum (candidate 3271) 193 192 (-8405) := checked (by decide +kernel)
private theorem s3271x0_2 : Sum (candidate 3271) 1 384 (-5447) := join (a:=1) (n:=192) (m:=192) (z:=2958) (w:=(-8405)) s3271x0_1 s3271x1_2
private theorem s3271x2_3 : Sum (candidate 3271) 385 192 2457 := checked (by decide +kernel)
private theorem s3271x3_4 : Sum (candidate 3271) 577 152 3793 := checked (by decide +kernel)
private theorem s3271x2_4 : Sum (candidate 3271) 385 344 6250 := join (a:=385) (n:=192) (m:=152) (z:=2457) (w:=3793) s3271x2_3 s3271x3_4
private theorem s3271x0_4 : Sum (candidate 3271) 1 728 803 := join (a:=1) (n:=384) (m:=344) (z:=(-5447)) (w:=6250) s3271x0_2 s3271x2_4
private theorem p3271x0_1 : Sum (page 3271) 0 32 281619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3271x1_2 : Sum (page 3271) 32 32 (-226921) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3271x2_3 : Sum (page 3271) 64 32 (-289989) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3271x1_3 : Sum (page 3271) 32 64 (-516910) := join (a:=32) (n:=32) (m:=32) (z:=(-226921)) (w:=(-289989)) p3271x1_2 p3271x2_3
private theorem p3271x0_3 : Sum (page 3271) 0 96 (-235291) := join (a:=0) (n:=32) (m:=64) (z:=281619) (w:=(-516910)) p3271x0_1 p3271x1_3
private theorem p3271x3_4 : Sum (page 3271) 96 32 205619 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3271x4_5 : Sum (page 3271) 128 32 30626 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3271x5_6 : Sum (page 3271) 160 32 9917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3271x4_6 : Sum (page 3271) 128 64 40543 := join (a:=128) (n:=32) (m:=32) (z:=30626) (w:=9917) p3271x4_5 p3271x5_6
private theorem p3271x3_6 : Sum (page 3271) 96 96 246162 := join (a:=96) (n:=32) (m:=64) (z:=205619) (w:=40543) p3271x3_4 p3271x4_6
private theorem p3271x0_6 : Sum (page 3271) 0 192 10871 := join (a:=0) (n:=96) (m:=96) (z:=(-235291)) (w:=246162) p3271x0_3 p3271x3_6
private theorem p3271x6_7 : Sum (page 3271) 192 32 (-133928) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3271x7_8 : Sum (page 3271) 224 32 147851 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3271x8_9 : Sum (page 3271) 256 32 119946 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3271x7_9 : Sum (page 3271) 224 64 267797 := join (a:=224) (n:=32) (m:=32) (z:=147851) (w:=119946) p3271x7_8 p3271x8_9
private theorem p3271x6_9 : Sum (page 3271) 192 96 133869 := join (a:=192) (n:=32) (m:=64) (z:=(-133928)) (w:=267797) p3271x6_7 p3271x7_9
private theorem p3271x9_10 : Sum (page 3271) 288 32 (-212950) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3271x10_11 : Sum (page 3271) 320 32 (-68675) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3271x9_11 : Sum (page 3271) 288 64 (-281625) := join (a:=288) (n:=32) (m:=32) (z:=(-212950)) (w:=(-68675)) p3271x9_10 p3271x10_11
private theorem p3271x11_12 : Sum (page 3271) 352 32 127957 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3271x12_13 : Sum (page 3271) 384 26 99126 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3271x11_13 : Sum (page 3271) 352 58 227083 := join (a:=352) (n:=32) (m:=26) (z:=127957) (w:=99126) p3271x11_12 p3271x12_13
private theorem p3271x9_13 : Sum (page 3271) 288 122 (-54542) := join (a:=288) (n:=64) (m:=58) (z:=(-281625)) (w:=227083) p3271x9_11 p3271x11_13
private theorem p3271x6_13 : Sum (page 3271) 192 218 79327 := join (a:=192) (n:=96) (m:=122) (z:=133869) (w:=(-54542)) p3271x6_9 p3271x9_13
private theorem p3271x0_13 : Sum (page 3271) 0 410 90198 := join (a:=0) (n:=192) (m:=218) (z:=10871) (w:=79327) p3271x0_6 p3271x6_13
private theorem r3271 : Mixed 3271 3272 := rect_one (certify (K:=728) (blocks:=410) (s:=803) (t:=90198) (by decide +kernel) s3271x0_4 p3271x0_13 (by decide +kernel))
private theorem g3271 : Mixed 3272 3299 := from_sparse (skip_interval (n:=27) (w:=0x80620028084a04018081608098081204188082210018083a040c8080608) (by decide +kernel))
private theorem s3299x0_1 : Sum (candidate 3299) 1 192 3046 := checked (by decide +kernel)
private theorem s3299x1_2 : Sum (candidate 3299) 193 192 (-8411) := checked (by decide +kernel)
private theorem s3299x0_2 : Sum (candidate 3299) 1 384 (-5365) := join (a:=1) (n:=192) (m:=192) (z:=3046) (w:=(-8411)) s3299x0_1 s3299x1_2
private theorem s3299x2_3 : Sum (candidate 3299) 385 192 1587 := checked (by decide +kernel)
private theorem s3299x3_4 : Sum (candidate 3299) 577 147 4856 := checked (by decide +kernel)
private theorem s3299x2_4 : Sum (candidate 3299) 385 339 6443 := join (a:=385) (n:=192) (m:=147) (z:=1587) (w:=4856) s3299x2_3 s3299x3_4
private theorem s3299x0_4 : Sum (candidate 3299) 1 723 1078 := join (a:=1) (n:=384) (m:=339) (z:=(-5365)) (w:=6443) s3299x0_2 s3299x2_4
private theorem p3299x0_1 : Sum (page 3299) 0 32 279250 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3299x1_2 : Sum (page 3299) 32 32 (-224943) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3299x2_3 : Sum (page 3299) 64 32 (-287503) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3299x1_3 : Sum (page 3299) 32 64 (-512446) := join (a:=32) (n:=32) (m:=32) (z:=(-224943)) (w:=(-287503)) p3299x1_2 p3299x2_3
private theorem p3299x0_3 : Sum (page 3299) 0 96 (-233196) := join (a:=0) (n:=32) (m:=64) (z:=279250) (w:=(-512446)) p3299x0_1 p3299x1_3
private theorem p3299x3_4 : Sum (page 3299) 96 32 203897 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3299x4_5 : Sum (page 3299) 128 32 30308 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3299x5_6 : Sum (page 3299) 160 32 9779 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3299x4_6 : Sum (page 3299) 128 64 40087 := join (a:=128) (n:=32) (m:=32) (z:=30308) (w:=9779) p3299x4_5 p3299x5_6
private theorem p3299x3_6 : Sum (page 3299) 96 96 243984 := join (a:=96) (n:=32) (m:=64) (z:=203897) (w:=40087) p3299x3_4 p3299x4_6
private theorem p3299x0_6 : Sum (page 3299) 0 192 10788 := join (a:=0) (n:=96) (m:=96) (z:=(-233196)) (w:=243984) p3299x0_3 p3299x3_6
private theorem p3299x6_7 : Sum (page 3299) 192 32 (-132814) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3299x7_8 : Sum (page 3299) 224 32 146552 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3299x8_9 : Sum (page 3299) 256 32 118917 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3299x7_9 : Sum (page 3299) 224 64 265469 := join (a:=224) (n:=32) (m:=32) (z:=146552) (w:=118917) p3299x7_8 p3299x8_9
private theorem p3299x6_9 : Sum (page 3299) 192 96 132655 := join (a:=192) (n:=32) (m:=64) (z:=(-132814)) (w:=265469) p3299x6_7 p3299x7_9
private theorem p3299x9_10 : Sum (page 3299) 288 32 (-211138) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3299x10_11 : Sum (page 3299) 320 32 (-68081) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3299x9_11 : Sum (page 3299) 288 64 (-279219) := join (a:=288) (n:=32) (m:=32) (z:=(-211138)) (w:=(-68081)) p3299x9_10 p3299x10_11
private theorem p3299x11_12 : Sum (page 3299) 352 32 126916 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3299x12_13 : Sum (page 3299) 384 25 129247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3299x11_13 : Sum (page 3299) 352 57 256163 := join (a:=352) (n:=32) (m:=25) (z:=126916) (w:=129247) p3299x11_12 p3299x12_13
private theorem p3299x9_13 : Sum (page 3299) 288 121 (-23056) := join (a:=288) (n:=64) (m:=57) (z:=(-279219)) (w:=256163) p3299x9_11 p3299x11_13
private theorem p3299x6_13 : Sum (page 3299) 192 217 109599 := join (a:=192) (n:=96) (m:=121) (z:=132655) (w:=(-23056)) p3299x6_9 p3299x9_13
private theorem p3299x0_13 : Sum (page 3299) 0 409 120387 := join (a:=0) (n:=192) (m:=217) (z:=10788) (w:=109599) p3299x0_6 p3299x6_13
private theorem r3299 : Mixed 3299 3300 := rect_one (certify (K:=723) (blocks:=409) (s:=1078) (t:=120387) (by decide +kernel) s3299x0_4 p3299x0_13 (by decide +kernel))
private theorem g3299 : Mixed 3300 3301 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s3301x0_1 : Sum (candidate 3301) 1 192 2931 := checked (by decide +kernel)
private theorem s3301x1_2 : Sum (candidate 3301) 193 192 (-8337) := checked (by decide +kernel)
private theorem s3301x0_2 : Sum (candidate 3301) 1 384 (-5406) := join (a:=1) (n:=192) (m:=192) (z:=2931) (w:=(-8337)) s3301x0_1 s3301x1_2
private theorem s3301x2_3 : Sum (candidate 3301) 385 192 1646 := checked (by decide +kernel)
private theorem s3301x3_4 : Sum (candidate 3301) 577 149 5130 := checked (by decide +kernel)
private theorem s3301x2_4 : Sum (candidate 3301) 385 341 6776 := join (a:=385) (n:=192) (m:=149) (z:=1646) (w:=5130) s3301x2_3 s3301x3_4
private theorem s3301x0_4 : Sum (candidate 3301) 1 725 1370 := join (a:=1) (n:=384) (m:=341) (z:=(-5406)) (w:=6776) s3301x0_2 s3301x2_4
private theorem p3301x0_1 : Sum (page 3301) 0 32 279105 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3301x1_2 : Sum (page 3301) 32 32 (-224930) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3301x2_3 : Sum (page 3301) 64 32 (-287349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3301x1_3 : Sum (page 3301) 32 64 (-512279) := join (a:=32) (n:=32) (m:=32) (z:=(-224930)) (w:=(-287349)) p3301x1_2 p3301x2_3
private theorem p3301x0_3 : Sum (page 3301) 0 96 (-233174) := join (a:=0) (n:=32) (m:=64) (z:=279105) (w:=(-512279)) p3301x0_1 p3301x1_3
private theorem p3301x3_4 : Sum (page 3301) 96 32 203807 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3301x4_5 : Sum (page 3301) 128 32 30336 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3301x5_6 : Sum (page 3301) 160 32 9799 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3301x4_6 : Sum (page 3301) 128 64 40135 := join (a:=128) (n:=32) (m:=32) (z:=30336) (w:=9799) p3301x4_5 p3301x5_6
private theorem p3301x3_6 : Sum (page 3301) 96 96 243942 := join (a:=96) (n:=32) (m:=64) (z:=203807) (w:=40135) p3301x3_4 p3301x4_6
private theorem p3301x0_6 : Sum (page 3301) 0 192 10768 := join (a:=0) (n:=96) (m:=96) (z:=(-233174)) (w:=243942) p3301x0_3 p3301x3_6
private theorem p3301x6_7 : Sum (page 3301) 192 32 (-132683) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3301x7_8 : Sum (page 3301) 224 32 146494 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3301x8_9 : Sum (page 3301) 256 32 118826 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3301x7_9 : Sum (page 3301) 224 64 265320 := join (a:=224) (n:=32) (m:=32) (z:=146494) (w:=118826) p3301x7_8 p3301x8_9
private theorem p3301x6_9 : Sum (page 3301) 192 96 132637 := join (a:=192) (n:=32) (m:=64) (z:=(-132683)) (w:=265320) p3301x6_7 p3301x7_9
private theorem p3301x9_10 : Sum (page 3301) 288 32 (-210995) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3301x10_11 : Sum (page 3301) 320 32 (-68036) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3301x9_11 : Sum (page 3301) 288 64 (-279031) := join (a:=288) (n:=32) (m:=32) (z:=(-210995)) (w:=(-68036)) p3301x9_10 p3301x10_11
private theorem p3301x11_12 : Sum (page 3301) 352 32 126862 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3301x12_13 : Sum (page 3301) 384 24 116145 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3301x11_13 : Sum (page 3301) 352 56 243007 := join (a:=352) (n:=32) (m:=24) (z:=126862) (w:=116145) p3301x11_12 p3301x12_13
private theorem p3301x9_13 : Sum (page 3301) 288 120 (-36024) := join (a:=288) (n:=64) (m:=56) (z:=(-279031)) (w:=243007) p3301x9_11 p3301x11_13
private theorem p3301x6_13 : Sum (page 3301) 192 216 96613 := join (a:=192) (n:=96) (m:=120) (z:=132637) (w:=(-36024)) p3301x6_9 p3301x9_13
private theorem p3301x0_13 : Sum (page 3301) 0 408 107381 := join (a:=0) (n:=192) (m:=216) (z:=10768) (w:=96613) p3301x0_6 p3301x6_13
private theorem r3301 : Mixed 3301 3302 := rect_one (certify (K:=725) (blocks:=408) (s:=1370) (t:=107381) (by decide +kernel) s3301x0_4 p3301x0_13 (by decide +kernel))
private theorem g3301 : Mixed 3302 3307 := from_sparse (skip_interval (n:=5) (w:=0x2028201202) (by decide +kernel))
private theorem s3307x0_1 : Sum (candidate 3307) 1 192 3175 := checked (by decide +kernel)
private theorem s3307x1_2 : Sum (candidate 3307) 193 192 (-8509) := checked (by decide +kernel)
private theorem s3307x0_2 : Sum (candidate 3307) 1 384 (-5334) := join (a:=1) (n:=192) (m:=192) (z:=3175) (w:=(-8509)) s3307x0_1 s3307x1_2
private theorem s3307x2_3 : Sum (candidate 3307) 385 192 1411 := checked (by decide +kernel)
private theorem s3307x3_4 : Sum (candidate 3307) 577 147 5317 := checked (by decide +kernel)
private theorem s3307x2_4 : Sum (candidate 3307) 385 339 6728 := join (a:=385) (n:=192) (m:=147) (z:=1411) (w:=5317) s3307x2_3 s3307x3_4
private theorem s3307x0_4 : Sum (candidate 3307) 1 723 1394 := join (a:=1) (n:=384) (m:=339) (z:=(-5334)) (w:=6728) s3307x0_2 s3307x2_4
private theorem p3307x0_1 : Sum (page 3307) 0 32 278544 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3307x1_2 : Sum (page 3307) 32 32 (-224528) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3307x2_3 : Sum (page 3307) 64 32 (-286798) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3307x1_3 : Sum (page 3307) 32 64 (-511326) := join (a:=32) (n:=32) (m:=32) (z:=(-224528)) (w:=(-286798)) p3307x1_2 p3307x2_3
private theorem p3307x0_3 : Sum (page 3307) 0 96 (-232782) := join (a:=0) (n:=32) (m:=64) (z:=278544) (w:=(-511326)) p3307x0_1 p3307x1_3
private theorem p3307x3_4 : Sum (page 3307) 96 32 203478 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3307x4_5 : Sum (page 3307) 128 32 30255 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3307x5_6 : Sum (page 3307) 160 32 9814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3307x4_6 : Sum (page 3307) 128 64 40069 := join (a:=128) (n:=32) (m:=32) (z:=30255) (w:=9814) p3307x4_5 p3307x5_6
private theorem p3307x3_6 : Sum (page 3307) 96 96 243547 := join (a:=96) (n:=32) (m:=64) (z:=203478) (w:=40069) p3307x3_4 p3307x4_6
private theorem p3307x0_6 : Sum (page 3307) 0 192 10765 := join (a:=0) (n:=96) (m:=96) (z:=(-232782)) (w:=243547) p3307x0_3 p3307x3_6
private theorem p3307x6_7 : Sum (page 3307) 192 32 (-132489) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3307x7_8 : Sum (page 3307) 224 32 146188 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3307x8_9 : Sum (page 3307) 256 32 118630 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3307x7_9 : Sum (page 3307) 224 64 264818 := join (a:=224) (n:=32) (m:=32) (z:=146188) (w:=118630) p3307x7_8 p3307x8_9
private theorem p3307x6_9 : Sum (page 3307) 192 96 132329 := join (a:=192) (n:=32) (m:=64) (z:=(-132489)) (w:=264818) p3307x6_7 p3307x7_9
private theorem p3307x9_10 : Sum (page 3307) 288 32 (-210653) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3307x10_11 : Sum (page 3307) 320 32 (-67917) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3307x9_11 : Sum (page 3307) 288 64 (-278570) := join (a:=288) (n:=32) (m:=32) (z:=(-210653)) (w:=(-67917)) p3307x9_10 p3307x10_11
private theorem p3307x11_12 : Sum (page 3307) 352 32 126584 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3307x12_13 : Sum (page 3307) 384 24 115949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3307x11_13 : Sum (page 3307) 352 56 242533 := join (a:=352) (n:=32) (m:=24) (z:=126584) (w:=115949) p3307x11_12 p3307x12_13
private theorem p3307x9_13 : Sum (page 3307) 288 120 (-36037) := join (a:=288) (n:=64) (m:=56) (z:=(-278570)) (w:=242533) p3307x9_11 p3307x11_13
private theorem p3307x6_13 : Sum (page 3307) 192 216 96292 := join (a:=192) (n:=96) (m:=120) (z:=132329) (w:=(-36037)) p3307x6_9 p3307x9_13
private theorem p3307x0_13 : Sum (page 3307) 0 408 107057 := join (a:=0) (n:=192) (m:=216) (z:=10765) (w:=96292) p3307x0_6 p3307x6_13
private theorem r3307 : Mixed 3307 3308 := rect_one (certify (K:=723) (blocks:=408) (s:=1394) (t:=107057) (by decide +kernel) s3307x0_4 p3307x0_13 (by decide +kernel))
private theorem g3307 : Mixed 3308 3313 := from_sparse (skip_interval (n:=5) (w:=0x10038080604) (by decide +kernel))
private theorem s3313x0_1 : Sum (candidate 3313) 1 192 3078 := checked (by decide +kernel)
private theorem s3313x1_2 : Sum (candidate 3313) 193 192 (-8133) := checked (by decide +kernel)
private theorem s3313x0_2 : Sum (candidate 3313) 1 384 (-5055) := join (a:=1) (n:=192) (m:=192) (z:=3078) (w:=(-8133)) s3313x0_1 s3313x1_2
private theorem s3313x2_3 : Sum (candidate 3313) 385 192 1071 := checked (by decide +kernel)
private theorem s3313x3_4 : Sum (candidate 3313) 577 146 5414 := checked (by decide +kernel)
private theorem s3313x2_4 : Sum (candidate 3313) 385 338 6485 := join (a:=385) (n:=192) (m:=146) (z:=1071) (w:=5414) s3313x2_3 s3313x3_4
private theorem s3313x0_4 : Sum (candidate 3313) 1 722 1430 := join (a:=1) (n:=384) (m:=338) (z:=(-5055)) (w:=6485) s3313x0_2 s3313x2_4
private theorem p3313x0_1 : Sum (page 3313) 0 32 278041 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3313x1_2 : Sum (page 3313) 32 32 (-224040) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3313x2_3 : Sum (page 3313) 64 32 (-286265) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3313x1_3 : Sum (page 3313) 32 64 (-510305) := join (a:=32) (n:=32) (m:=32) (z:=(-224040)) (w:=(-286265)) p3313x1_2 p3313x2_3
private theorem p3313x0_3 : Sum (page 3313) 0 96 (-232264) := join (a:=0) (n:=32) (m:=64) (z:=278041) (w:=(-510305)) p3313x0_1 p3313x1_3
private theorem p3313x3_4 : Sum (page 3313) 96 32 202994 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3313x4_5 : Sum (page 3313) 128 32 30192 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3313x5_6 : Sum (page 3313) 160 32 9772 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3313x4_6 : Sum (page 3313) 128 64 39964 := join (a:=128) (n:=32) (m:=32) (z:=30192) (w:=9772) p3313x4_5 p3313x5_6
private theorem p3313x3_6 : Sum (page 3313) 96 96 242958 := join (a:=96) (n:=32) (m:=64) (z:=202994) (w:=39964) p3313x3_4 p3313x4_6
private theorem p3313x0_6 : Sum (page 3313) 0 192 10694 := join (a:=0) (n:=96) (m:=96) (z:=(-232264)) (w:=242958) p3313x0_3 p3313x3_6
private theorem p3313x6_7 : Sum (page 3313) 192 32 (-132229) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3313x7_8 : Sum (page 3313) 224 32 145932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3313x8_9 : Sum (page 3313) 256 32 118438 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3313x7_9 : Sum (page 3313) 224 64 264370 := join (a:=224) (n:=32) (m:=32) (z:=145932) (w:=118438) p3313x7_8 p3313x8_9
private theorem p3313x6_9 : Sum (page 3313) 192 96 132141 := join (a:=192) (n:=32) (m:=64) (z:=(-132229)) (w:=264370) p3313x6_7 p3313x7_9
private theorem p3313x9_10 : Sum (page 3313) 288 32 (-210207) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3313x10_11 : Sum (page 3313) 320 32 (-67847) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3313x9_11 : Sum (page 3313) 288 64 (-278054) := join (a:=288) (n:=32) (m:=32) (z:=(-210207)) (w:=(-67847)) p3313x9_10 p3313x10_11
private theorem p3313x11_12 : Sum (page 3313) 352 32 126404 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3313x12_13 : Sum (page 3313) 384 24 115686 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3313x11_13 : Sum (page 3313) 352 56 242090 := join (a:=352) (n:=32) (m:=24) (z:=126404) (w:=115686) p3313x11_12 p3313x12_13
private theorem p3313x9_13 : Sum (page 3313) 288 120 (-35964) := join (a:=288) (n:=64) (m:=56) (z:=(-278054)) (w:=242090) p3313x9_11 p3313x11_13
private theorem p3313x6_13 : Sum (page 3313) 192 216 96177 := join (a:=192) (n:=96) (m:=120) (z:=132141) (w:=(-35964)) p3313x6_9 p3313x9_13
private theorem p3313x0_13 : Sum (page 3313) 0 408 106871 := join (a:=0) (n:=192) (m:=216) (z:=10694) (w:=96177) p3313x0_6 p3313x6_13
private theorem r3313 : Mixed 3313 3314 := rect_one (certify (K:=722) (blocks:=408) (s:=1430) (t:=106871) (by decide +kernel) s3313x0_4 p3313x0_13 (by decide +kernel))
private theorem g3313 : Mixed 3314 3319 := from_sparse (skip_interval (n:=5) (w:=0x20f8100602) (by decide +kernel))
private theorem s3319x0_1 : Sum (candidate 3319) 1 192 3275 := checked (by decide +kernel)
private theorem s3319x1_2 : Sum (candidate 3319) 193 192 (-8547) := checked (by decide +kernel)
private theorem s3319x0_2 : Sum (candidate 3319) 1 384 (-5272) := join (a:=1) (n:=192) (m:=192) (z:=3275) (w:=(-8547)) s3319x0_1 s3319x1_2
private theorem s3319x2_3 : Sum (candidate 3319) 385 192 1146 := checked (by decide +kernel)
private theorem s3319x3_4 : Sum (candidate 3319) 577 146 5724 := checked (by decide +kernel)
private theorem s3319x2_4 : Sum (candidate 3319) 385 338 6870 := join (a:=385) (n:=192) (m:=146) (z:=1146) (w:=5724) s3319x2_3 s3319x3_4
private theorem s3319x0_4 : Sum (candidate 3319) 1 722 1598 := join (a:=1) (n:=384) (m:=338) (z:=(-5272)) (w:=6870) s3319x0_2 s3319x2_4
private theorem p3319x0_1 : Sum (page 3319) 0 32 277582 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3319x1_2 : Sum (page 3319) 32 32 (-223672) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3319x2_3 : Sum (page 3319) 64 32 (-285714) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3319x1_3 : Sum (page 3319) 32 64 (-509386) := join (a:=32) (n:=32) (m:=32) (z:=(-223672)) (w:=(-285714)) p3319x1_2 p3319x2_3
private theorem p3319x0_3 : Sum (page 3319) 0 96 (-231804) := join (a:=0) (n:=32) (m:=64) (z:=277582) (w:=(-509386)) p3319x0_1 p3319x1_3
private theorem p3319x3_4 : Sum (page 3319) 96 32 202689 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3319x4_5 : Sum (page 3319) 128 32 30076 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3319x5_6 : Sum (page 3319) 160 32 9751 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3319x4_6 : Sum (page 3319) 128 64 39827 := join (a:=128) (n:=32) (m:=32) (z:=30076) (w:=9751) p3319x4_5 p3319x5_6
private theorem p3319x3_6 : Sum (page 3319) 96 96 242516 := join (a:=96) (n:=32) (m:=64) (z:=202689) (w:=39827) p3319x3_4 p3319x4_6
private theorem p3319x0_6 : Sum (page 3319) 0 192 10712 := join (a:=0) (n:=96) (m:=96) (z:=(-231804)) (w:=242516) p3319x0_3 p3319x3_6
private theorem p3319x6_7 : Sum (page 3319) 192 32 (-132006) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3319x7_8 : Sum (page 3319) 224 32 145673 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3319x8_9 : Sum (page 3319) 256 32 118261 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3319x7_9 : Sum (page 3319) 224 64 263934 := join (a:=224) (n:=32) (m:=32) (z:=145673) (w:=118261) p3319x7_8 p3319x8_9
private theorem p3319x6_9 : Sum (page 3319) 192 96 131928 := join (a:=192) (n:=32) (m:=64) (z:=(-132006)) (w:=263934) p3319x6_7 p3319x7_9
private theorem p3319x9_10 : Sum (page 3319) 288 32 (-209869) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3319x10_11 : Sum (page 3319) 320 32 (-67685) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3319x9_11 : Sum (page 3319) 288 64 (-277554) := join (a:=288) (n:=32) (m:=32) (z:=(-209869)) (w:=(-67685)) p3319x9_10 p3319x10_11
private theorem p3319x11_12 : Sum (page 3319) 352 32 126061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3319x12_13 : Sum (page 3319) 384 23 121332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3319x11_13 : Sum (page 3319) 352 55 247393 := join (a:=352) (n:=32) (m:=23) (z:=126061) (w:=121332) p3319x11_12 p3319x12_13
private theorem p3319x9_13 : Sum (page 3319) 288 119 (-30161) := join (a:=288) (n:=64) (m:=55) (z:=(-277554)) (w:=247393) p3319x9_11 p3319x11_13
private theorem p3319x6_13 : Sum (page 3319) 192 215 101767 := join (a:=192) (n:=96) (m:=119) (z:=131928) (w:=(-30161)) p3319x6_9 p3319x9_13
private theorem p3319x0_13 : Sum (page 3319) 0 407 112479 := join (a:=0) (n:=192) (m:=215) (z:=10712) (w:=101767) p3319x0_6 p3319x6_13
private theorem r3319 : Mixed 3319 3320 := rect_one (certify (K:=722) (blocks:=407) (s:=1598) (t:=112479) (by decide +kernel) s3319x0_4 p3319x0_13 (by decide +kernel))
private theorem g3319 : Mixed 3320 3323 := from_sparse (skip_interval (n:=3) (w:=0x85208) (by decide +kernel))
private theorem s3323x0_1 : Sum (candidate 3323) 1 192 2721 := checked (by decide +kernel)
private theorem s3323x1_2 : Sum (candidate 3323) 193 192 (-8207) := checked (by decide +kernel)
private theorem s3323x0_2 : Sum (candidate 3323) 1 384 (-5486) := join (a:=1) (n:=192) (m:=192) (z:=2721) (w:=(-8207)) s3323x0_1 s3323x1_2
private theorem s3323x2_3 : Sum (candidate 3323) 385 192 1185 := checked (by decide +kernel)
private theorem s3323x3_4 : Sum (candidate 3323) 577 146 6065 := checked (by decide +kernel)
private theorem s3323x2_4 : Sum (candidate 3323) 385 338 7250 := join (a:=385) (n:=192) (m:=146) (z:=1185) (w:=6065) s3323x2_3 s3323x3_4
private theorem s3323x0_4 : Sum (candidate 3323) 1 722 1764 := join (a:=1) (n:=384) (m:=338) (z:=(-5486)) (w:=7250) s3323x0_2 s3323x2_4
private theorem p3323x0_1 : Sum (page 3323) 0 32 277209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3323x1_2 : Sum (page 3323) 32 32 (-223441) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3323x2_3 : Sum (page 3323) 64 32 (-285349) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3323x1_3 : Sum (page 3323) 32 64 (-508790) := join (a:=32) (n:=32) (m:=32) (z:=(-223441)) (w:=(-285349)) p3323x1_2 p3323x2_3
private theorem p3323x0_3 : Sum (page 3323) 0 96 (-231581) := join (a:=0) (n:=32) (m:=64) (z:=277209) (w:=(-508790)) p3323x0_1 p3323x1_3
private theorem p3323x3_4 : Sum (page 3323) 96 32 202425 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3323x4_5 : Sum (page 3323) 128 32 30107 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3323x5_6 : Sum (page 3323) 160 32 9727 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3323x4_6 : Sum (page 3323) 128 64 39834 := join (a:=128) (n:=32) (m:=32) (z:=30107) (w:=9727) p3323x4_5 p3323x5_6
private theorem p3323x3_6 : Sum (page 3323) 96 96 242259 := join (a:=96) (n:=32) (m:=64) (z:=202425) (w:=39834) p3323x3_4 p3323x4_6
private theorem p3323x0_6 : Sum (page 3323) 0 192 10678 := join (a:=0) (n:=96) (m:=96) (z:=(-231581)) (w:=242259) p3323x0_3 p3323x3_6
private theorem p3323x6_7 : Sum (page 3323) 192 32 (-131824) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3323x7_8 : Sum (page 3323) 224 32 145536 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3323x8_9 : Sum (page 3323) 256 32 118011 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3323x7_9 : Sum (page 3323) 224 64 263547 := join (a:=224) (n:=32) (m:=32) (z:=145536) (w:=118011) p3323x7_8 p3323x8_9
private theorem p3323x6_9 : Sum (page 3323) 192 96 131723 := join (a:=192) (n:=32) (m:=64) (z:=(-131824)) (w:=263547) p3323x6_7 p3323x7_9
private theorem p3323x9_10 : Sum (page 3323) 288 32 (-209591) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3323x10_11 : Sum (page 3323) 320 32 (-67568) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3323x9_11 : Sum (page 3323) 288 64 (-277159) := join (a:=288) (n:=32) (m:=32) (z:=(-209591)) (w:=(-67568)) p3323x9_10 p3323x10_11
private theorem p3323x11_12 : Sum (page 3323) 352 32 125915 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3323x12_13 : Sum (page 3323) 384 23 121156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3323x11_13 : Sum (page 3323) 352 55 247071 := join (a:=352) (n:=32) (m:=23) (z:=125915) (w:=121156) p3323x11_12 p3323x12_13
private theorem p3323x9_13 : Sum (page 3323) 288 119 (-30088) := join (a:=288) (n:=64) (m:=55) (z:=(-277159)) (w:=247071) p3323x9_11 p3323x11_13
private theorem p3323x6_13 : Sum (page 3323) 192 215 101635 := join (a:=192) (n:=96) (m:=119) (z:=131723) (w:=(-30088)) p3323x6_9 p3323x9_13
private theorem p3323x0_13 : Sum (page 3323) 0 407 112313 := join (a:=0) (n:=192) (m:=215) (z:=10678) (w:=101635) p3323x0_6 p3323x6_13
private theorem r3323 : Mixed 3323 3324 := rect_one (certify (K:=722) (blocks:=407) (s:=1764) (t:=112313) (by decide +kernel) s3323x0_4 p3323x0_13 (by decide +kernel))
private theorem g3323 : Mixed 3324 3329 := from_sparse (skip_interval (n:=5) (w:=0xd018083204) (by decide +kernel))
private theorem s3329x0_1 : Sum (candidate 3329) 1 192 3187 := checked (by decide +kernel)
private theorem s3329x1_2 : Sum (candidate 3329) 193 192 (-8192) := checked (by decide +kernel)
private theorem s3329x0_2 : Sum (candidate 3329) 1 384 (-5005) := join (a:=1) (n:=192) (m:=192) (z:=3187) (w:=(-8192)) s3329x0_1 s3329x1_2
private theorem s3329x2_3 : Sum (candidate 3329) 385 192 782 := checked (by decide +kernel)
private theorem s3329x3_4 : Sum (candidate 3329) 577 144 5909 := checked (by decide +kernel)
private theorem s3329x2_4 : Sum (candidate 3329) 385 336 6691 := join (a:=385) (n:=192) (m:=144) (z:=782) (w:=5909) s3329x2_3 s3329x3_4
private theorem s3329x0_4 : Sum (candidate 3329) 1 720 1686 := join (a:=1) (n:=384) (m:=336) (z:=(-5005)) (w:=6691) s3329x0_2 s3329x2_4
private theorem p3329x0_1 : Sum (page 3329) 0 32 276695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3329x1_2 : Sum (page 3329) 32 32 (-223028) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3329x2_3 : Sum (page 3329) 64 32 (-284881) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3329x1_3 : Sum (page 3329) 32 64 (-507909) := join (a:=32) (n:=32) (m:=32) (z:=(-223028)) (w:=(-284881)) p3329x1_2 p3329x2_3
private theorem p3329x0_3 : Sum (page 3329) 0 96 (-231214) := join (a:=0) (n:=32) (m:=64) (z:=276695) (w:=(-507909)) p3329x0_1 p3329x1_3
private theorem p3329x3_4 : Sum (page 3329) 96 32 202067 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3329x4_5 : Sum (page 3329) 128 32 30061 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3329x5_6 : Sum (page 3329) 160 32 9723 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3329x4_6 : Sum (page 3329) 128 64 39784 := join (a:=128) (n:=32) (m:=32) (z:=30061) (w:=9723) p3329x4_5 p3329x5_6
private theorem p3329x3_6 : Sum (page 3329) 96 96 241851 := join (a:=96) (n:=32) (m:=64) (z:=202067) (w:=39784) p3329x3_4 p3329x4_6
private theorem p3329x0_6 : Sum (page 3329) 0 192 10637 := join (a:=0) (n:=96) (m:=96) (z:=(-231214)) (w:=241851) p3329x0_3 p3329x3_6
private theorem p3329x6_7 : Sum (page 3329) 192 32 (-131576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3329x7_8 : Sum (page 3329) 224 32 145247 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3329x8_9 : Sum (page 3329) 256 32 117778 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3329x7_9 : Sum (page 3329) 224 64 263025 := join (a:=224) (n:=32) (m:=32) (z:=145247) (w:=117778) p3329x7_8 p3329x8_9
private theorem p3329x6_9 : Sum (page 3329) 192 96 131449 := join (a:=192) (n:=32) (m:=64) (z:=(-131576)) (w:=263025) p3329x6_7 p3329x7_9
private theorem p3329x9_10 : Sum (page 3329) 288 32 (-209249) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3329x10_11 : Sum (page 3329) 320 32 (-67510) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3329x9_11 : Sum (page 3329) 288 64 (-276759) := join (a:=288) (n:=32) (m:=32) (z:=(-209249)) (w:=(-67510)) p3329x9_10 p3329x10_11
private theorem p3329x11_12 : Sum (page 3329) 352 32 125828 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3329x12_13 : Sum (page 3329) 384 23 120920 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3329x11_13 : Sum (page 3329) 352 55 246748 := join (a:=352) (n:=32) (m:=23) (z:=125828) (w:=120920) p3329x11_12 p3329x12_13
private theorem p3329x9_13 : Sum (page 3329) 288 119 (-30011) := join (a:=288) (n:=64) (m:=55) (z:=(-276759)) (w:=246748) p3329x9_11 p3329x11_13
private theorem p3329x6_13 : Sum (page 3329) 192 215 101438 := join (a:=192) (n:=96) (m:=119) (z:=131449) (w:=(-30011)) p3329x6_9 p3329x9_13
private theorem p3329x0_13 : Sum (page 3329) 0 407 112075 := join (a:=0) (n:=192) (m:=215) (z:=10637) (w:=101438) p3329x0_6 p3329x6_13
private theorem r3329 : Mixed 3329 3330 := rect_one (certify (K:=720) (blocks:=407) (s:=1686) (t:=112075) (by decide +kernel) s3329x0_4 p3329x0_13 (by decide +kernel))
private theorem g3329 : Mixed 3330 3331 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s3331x0_1 : Sum (candidate 3331) 1 192 2844 := checked (by decide +kernel)
private theorem s3331x1_2 : Sum (candidate 3331) 193 192 (-8166) := checked (by decide +kernel)
private theorem s3331x0_2 : Sum (candidate 3331) 1 384 (-5322) := join (a:=1) (n:=192) (m:=192) (z:=2844) (w:=(-8166)) s3331x0_1 s3331x1_2
private theorem s3331x2_3 : Sum (candidate 3331) 385 192 896 := checked (by decide +kernel)
private theorem s3331x3_4 : Sum (candidate 3331) 577 144 6192 := checked (by decide +kernel)
private theorem s3331x2_4 : Sum (candidate 3331) 385 336 7088 := join (a:=385) (n:=192) (m:=144) (z:=896) (w:=6192) s3331x2_3 s3331x3_4
private theorem s3331x0_4 : Sum (candidate 3331) 1 720 1766 := join (a:=1) (n:=384) (m:=336) (z:=(-5322)) (w:=7088) s3331x0_2 s3331x2_4
private theorem p3331x0_1 : Sum (page 3331) 0 32 276563 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3331x1_2 : Sum (page 3331) 32 32 (-222832) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3331x2_3 : Sum (page 3331) 64 32 (-284721) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3331x1_3 : Sum (page 3331) 32 64 (-507553) := join (a:=32) (n:=32) (m:=32) (z:=(-222832)) (w:=(-284721)) p3331x1_2 p3331x2_3
private theorem p3331x0_3 : Sum (page 3331) 0 96 (-230990) := join (a:=0) (n:=32) (m:=64) (z:=276563) (w:=(-507553)) p3331x0_1 p3331x1_3
private theorem p3331x3_4 : Sum (page 3331) 96 32 201929 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3331x4_5 : Sum (page 3331) 128 32 29989 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3331x5_6 : Sum (page 3331) 160 32 9682 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3331x4_6 : Sum (page 3331) 128 64 39671 := join (a:=128) (n:=32) (m:=32) (z:=29989) (w:=9682) p3331x4_5 p3331x5_6
private theorem p3331x3_6 : Sum (page 3331) 96 96 241600 := join (a:=96) (n:=32) (m:=64) (z:=201929) (w:=39671) p3331x3_4 p3331x4_6
private theorem p3331x0_6 : Sum (page 3331) 0 192 10610 := join (a:=0) (n:=96) (m:=96) (z:=(-230990)) (w:=241600) p3331x0_3 p3331x3_6
private theorem p3331x6_7 : Sum (page 3331) 192 32 (-131481) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3331x7_8 : Sum (page 3331) 224 32 145199 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3331x8_9 : Sum (page 3331) 256 32 117797 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3331x7_9 : Sum (page 3331) 224 64 262996 := join (a:=224) (n:=32) (m:=32) (z:=145199) (w:=117797) p3331x7_8 p3331x8_9
private theorem p3331x6_9 : Sum (page 3331) 192 96 131515 := join (a:=192) (n:=32) (m:=64) (z:=(-131481)) (w:=262996) p3331x6_7 p3331x7_9
private theorem p3331x9_10 : Sum (page 3331) 288 32 (-209163) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3331x10_11 : Sum (page 3331) 320 32 (-67394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3331x9_11 : Sum (page 3331) 288 64 (-276557) := join (a:=288) (n:=32) (m:=32) (z:=(-209163)) (w:=(-67394)) p3331x9_10 p3331x10_11
private theorem p3331x11_12 : Sum (page 3331) 352 32 125632 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3331x12_13 : Sum (page 3331) 384 23 120795 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3331x11_13 : Sum (page 3331) 352 55 246427 := join (a:=352) (n:=32) (m:=23) (z:=125632) (w:=120795) p3331x11_12 p3331x12_13
private theorem p3331x9_13 : Sum (page 3331) 288 119 (-30130) := join (a:=288) (n:=64) (m:=55) (z:=(-276557)) (w:=246427) p3331x9_11 p3331x11_13
private theorem p3331x6_13 : Sum (page 3331) 192 215 101385 := join (a:=192) (n:=96) (m:=119) (z:=131515) (w:=(-30130)) p3331x6_9 p3331x9_13
private theorem p3331x0_13 : Sum (page 3331) 0 407 111995 := join (a:=0) (n:=192) (m:=215) (z:=10610) (w:=101385) p3331x0_6 p3331x6_13
private theorem r3331 : Mixed 3331 3332 := rect_one (certify (K:=720) (blocks:=407) (s:=1766) (t:=111995) (by decide +kernel) s3331x0_4 p3331x0_13 (by decide +kernel))
private theorem g3331 : Mixed 3332 3343 := from_sparse (skip_interval (n:=11) (w:=0x81a04048085e08028080604) (by decide +kernel))
private theorem s3343x0_1 : Sum (candidate 3343) 1 192 2583 := checked (by decide +kernel)
private theorem s3343x1_2 : Sum (candidate 3343) 193 192 (-7888) := checked (by decide +kernel)
private theorem s3343x0_2 : Sum (candidate 3343) 1 384 (-5305) := join (a:=1) (n:=192) (m:=192) (z:=2583) (w:=(-7888)) s3343x0_1 s3343x1_2
private theorem s3343x2_3 : Sum (candidate 3343) 385 192 556 := checked (by decide +kernel)
private theorem s3343x3_4 : Sum (candidate 3343) 577 143 6691 := checked (by decide +kernel)
private theorem s3343x2_4 : Sum (candidate 3343) 385 335 7247 := join (a:=385) (n:=192) (m:=143) (z:=556) (w:=6691) s3343x2_3 s3343x3_4
private theorem s3343x0_4 : Sum (candidate 3343) 1 719 1942 := join (a:=1) (n:=384) (m:=335) (z:=(-5305)) (w:=7247) s3343x0_2 s3343x2_4
private theorem p3343x0_1 : Sum (page 3343) 0 32 275579 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3343x1_2 : Sum (page 3343) 32 32 (-222087) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3343x2_3 : Sum (page 3343) 64 32 (-283790) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3343x1_3 : Sum (page 3343) 32 64 (-505877) := join (a:=32) (n:=32) (m:=32) (z:=(-222087)) (w:=(-283790)) p3343x1_2 p3343x2_3
private theorem p3343x0_3 : Sum (page 3343) 0 96 (-230298) := join (a:=0) (n:=32) (m:=64) (z:=275579) (w:=(-505877)) p3343x0_1 p3343x1_3
private theorem p3343x3_4 : Sum (page 3343) 96 32 201264 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3343x4_5 : Sum (page 3343) 128 32 29881 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3343x5_6 : Sum (page 3343) 160 32 9764 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3343x4_6 : Sum (page 3343) 128 64 39645 := join (a:=128) (n:=32) (m:=32) (z:=29881) (w:=9764) p3343x4_5 p3343x5_6
private theorem p3343x3_6 : Sum (page 3343) 96 96 240909 := join (a:=96) (n:=32) (m:=64) (z:=201264) (w:=39645) p3343x3_4 p3343x4_6
private theorem p3343x0_6 : Sum (page 3343) 0 192 10611 := join (a:=0) (n:=96) (m:=96) (z:=(-230298)) (w:=240909) p3343x0_3 p3343x3_6
private theorem p3343x6_7 : Sum (page 3343) 192 32 (-131049) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3343x7_8 : Sum (page 3343) 224 32 144639 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3343x8_9 : Sum (page 3343) 256 32 117368 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3343x7_9 : Sum (page 3343) 224 64 262007 := join (a:=224) (n:=32) (m:=32) (z:=144639) (w:=117368) p3343x7_8 p3343x8_9
private theorem p3343x6_9 : Sum (page 3343) 192 96 130958 := join (a:=192) (n:=32) (m:=64) (z:=(-131049)) (w:=262007) p3343x6_7 p3343x7_9
private theorem p3343x9_10 : Sum (page 3343) 288 32 (-208339) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3343x10_11 : Sum (page 3343) 320 32 (-67237) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3343x9_11 : Sum (page 3343) 288 64 (-275576) := join (a:=288) (n:=32) (m:=32) (z:=(-208339)) (w:=(-67237)) p3343x9_10 p3343x10_11
private theorem p3343x11_12 : Sum (page 3343) 352 32 125238 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3343x12_13 : Sum (page 3343) 384 22 115397 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3343x11_13 : Sum (page 3343) 352 54 240635 := join (a:=352) (n:=32) (m:=22) (z:=125238) (w:=115397) p3343x11_12 p3343x12_13
private theorem p3343x9_13 : Sum (page 3343) 288 118 (-34941) := join (a:=288) (n:=64) (m:=54) (z:=(-275576)) (w:=240635) p3343x9_11 p3343x11_13
private theorem p3343x6_13 : Sum (page 3343) 192 214 96017 := join (a:=192) (n:=96) (m:=118) (z:=130958) (w:=(-34941)) p3343x6_9 p3343x9_13
private theorem p3343x0_13 : Sum (page 3343) 0 406 106628 := join (a:=0) (n:=192) (m:=214) (z:=10611) (w:=96017) p3343x0_6 p3343x6_13
private theorem r3343 : Mixed 3343 3344 := rect_one (certify (K:=719) (blocks:=406) (s:=1942) (t:=106628) (by decide +kernel) s3343x0_4 p3343x0_13 (by decide +kernel))
private theorem g3343 : Mixed 3344 3347 := from_sparse (skip_interval (n:=3) (w:=0x80610) (by decide +kernel))
private theorem s3347x0_1 : Sum (candidate 3347) 1 192 2803 := checked (by decide +kernel)
private theorem s3347x1_2 : Sum (candidate 3347) 193 192 (-8043) := checked (by decide +kernel)
private theorem s3347x0_2 : Sum (candidate 3347) 1 384 (-5240) := join (a:=1) (n:=192) (m:=192) (z:=2803) (w:=(-8043)) s3347x0_1 s3347x1_2
private theorem s3347x2_3 : Sum (candidate 3347) 385 192 417 := checked (by decide +kernel)
private theorem s3347x3_4 : Sum (candidate 3347) 577 142 6678 := checked (by decide +kernel)
private theorem s3347x2_4 : Sum (candidate 3347) 385 334 7095 := join (a:=385) (n:=192) (m:=142) (z:=417) (w:=6678) s3347x2_3 s3347x3_4
private theorem s3347x0_4 : Sum (candidate 3347) 1 718 1855 := join (a:=1) (n:=384) (m:=334) (z:=(-5240)) (w:=7095) s3347x0_2 s3347x2_4
private theorem p3347x0_1 : Sum (page 3347) 0 32 275211 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3347x1_2 : Sum (page 3347) 32 32 (-221777) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3347x2_3 : Sum (page 3347) 64 32 (-283365) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3347x1_3 : Sum (page 3347) 32 64 (-505142) := join (a:=32) (n:=32) (m:=32) (z:=(-221777)) (w:=(-283365)) p3347x1_2 p3347x2_3
private theorem p3347x0_3 : Sum (page 3347) 0 96 (-229931) := join (a:=0) (n:=32) (m:=64) (z:=275211) (w:=(-505142)) p3347x0_1 p3347x1_3
private theorem p3347x3_4 : Sum (page 3347) 96 32 200973 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3347x4_5 : Sum (page 3347) 128 32 29816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3347x5_6 : Sum (page 3347) 160 32 9699 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3347x4_6 : Sum (page 3347) 128 64 39515 := join (a:=128) (n:=32) (m:=32) (z:=29816) (w:=9699) p3347x4_5 p3347x5_6
private theorem p3347x3_6 : Sum (page 3347) 96 96 240488 := join (a:=96) (n:=32) (m:=64) (z:=200973) (w:=39515) p3347x3_4 p3347x4_6
private theorem p3347x0_6 : Sum (page 3347) 0 192 10557 := join (a:=0) (n:=96) (m:=96) (z:=(-229931)) (w:=240488) p3347x0_3 p3347x3_6
private theorem p3347x6_7 : Sum (page 3347) 192 32 (-130837) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3347x7_8 : Sum (page 3347) 224 32 144482 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3347x8_9 : Sum (page 3347) 256 32 117183 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3347x7_9 : Sum (page 3347) 224 64 261665 := join (a:=224) (n:=32) (m:=32) (z:=144482) (w:=117183) p3347x7_8 p3347x8_9
private theorem p3347x6_9 : Sum (page 3347) 192 96 130828 := join (a:=192) (n:=32) (m:=64) (z:=(-130837)) (w:=261665) p3347x6_7 p3347x7_9
private theorem p3347x9_10 : Sum (page 3347) 288 32 (-208064) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3347x10_11 : Sum (page 3347) 320 32 (-67132) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3347x9_11 : Sum (page 3347) 288 64 (-275196) := join (a:=288) (n:=32) (m:=32) (z:=(-208064)) (w:=(-67132)) p3347x9_10 p3347x10_11
private theorem p3347x11_12 : Sum (page 3347) 352 32 125122 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3347x12_13 : Sum (page 3347) 384 22 115253 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3347x11_13 : Sum (page 3347) 352 54 240375 := join (a:=352) (n:=32) (m:=22) (z:=125122) (w:=115253) p3347x11_12 p3347x12_13
private theorem p3347x9_13 : Sum (page 3347) 288 118 (-34821) := join (a:=288) (n:=64) (m:=54) (z:=(-275196)) (w:=240375) p3347x9_11 p3347x11_13
private theorem p3347x6_13 : Sum (page 3347) 192 214 96007 := join (a:=192) (n:=96) (m:=118) (z:=130828) (w:=(-34821)) p3347x6_9 p3347x9_13
private theorem p3347x0_13 : Sum (page 3347) 0 406 106564 := join (a:=0) (n:=192) (m:=214) (z:=10557) (w:=96007) p3347x0_6 p3347x6_13
private theorem r3347 : Mixed 3347 3348 := rect_one (certify (K:=718) (blocks:=406) (s:=1855) (t:=106564) (by decide +kernel) s3347x0_4 p3347x0_13 (by decide +kernel))
private theorem g3347 : Mixed 3348 3359 := from_sparse (skip_interval (n:=11) (w:=0x81204028080e08018082204) (by decide +kernel))
private theorem s3359x0_1 : Sum (candidate 3359) 1 192 2880 := checked (by decide +kernel)
private theorem s3359x1_2 : Sum (candidate 3359) 193 192 (-7983) := checked (by decide +kernel)
private theorem s3359x0_2 : Sum (candidate 3359) 1 384 (-5103) := join (a:=1) (n:=192) (m:=192) (z:=2880) (w:=(-7983)) s3359x0_1 s3359x1_2
private theorem s3359x2_3 : Sum (candidate 3359) 385 192 152 := checked (by decide +kernel)
private theorem s3359x3_4 : Sum (candidate 3359) 577 141 7099 := checked (by decide +kernel)
private theorem s3359x2_4 : Sum (candidate 3359) 385 333 7251 := join (a:=385) (n:=192) (m:=141) (z:=152) (w:=7099) s3359x2_3 s3359x3_4
private theorem s3359x0_4 : Sum (candidate 3359) 1 717 2148 := join (a:=1) (n:=384) (m:=333) (z:=(-5103)) (w:=7251) s3359x0_2 s3359x2_4
private theorem p3359x0_1 : Sum (page 3359) 0 32 274226 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3359x1_2 : Sum (page 3359) 32 32 (-220959) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3359x2_3 : Sum (page 3359) 64 32 (-282401) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3359x1_3 : Sum (page 3359) 32 64 (-503360) := join (a:=32) (n:=32) (m:=32) (z:=(-220959)) (w:=(-282401)) p3359x1_2 p3359x2_3
private theorem p3359x0_3 : Sum (page 3359) 0 96 (-229134) := join (a:=0) (n:=32) (m:=64) (z:=274226) (w:=(-503360)) p3359x0_1 p3359x1_3
private theorem p3359x3_4 : Sum (page 3359) 96 32 200241 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3359x4_5 : Sum (page 3359) 128 32 29747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3359x5_6 : Sum (page 3359) 160 32 9652 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3359x4_6 : Sum (page 3359) 128 64 39399 := join (a:=128) (n:=32) (m:=32) (z:=29747) (w:=9652) p3359x4_5 p3359x5_6
private theorem p3359x3_6 : Sum (page 3359) 96 96 239640 := join (a:=96) (n:=32) (m:=64) (z:=200241) (w:=39399) p3359x3_4 p3359x4_6
private theorem p3359x0_6 : Sum (page 3359) 0 192 10506 := join (a:=0) (n:=96) (m:=96) (z:=(-229134)) (w:=239640) p3359x0_3 p3359x3_6
private theorem p3359x6_7 : Sum (page 3359) 192 32 (-130414) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3359x7_8 : Sum (page 3359) 224 32 143938 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3359x8_9 : Sum (page 3359) 256 32 116814 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3359x7_9 : Sum (page 3359) 224 64 260752 := join (a:=224) (n:=32) (m:=32) (z:=143938) (w:=116814) p3359x7_8 p3359x8_9
private theorem p3359x6_9 : Sum (page 3359) 192 96 130338 := join (a:=192) (n:=32) (m:=64) (z:=(-130414)) (w:=260752) p3359x6_7 p3359x7_9
private theorem p3359x9_10 : Sum (page 3359) 288 32 (-207392) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3359x10_11 : Sum (page 3359) 320 32 (-66866) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3359x9_11 : Sum (page 3359) 288 64 (-274258) := join (a:=288) (n:=32) (m:=32) (z:=(-207392)) (w:=(-66866)) p3359x9_10 p3359x10_11
private theorem p3359x11_12 : Sum (page 3359) 352 32 124715 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3359x12_13 : Sum (page 3359) 384 21 111234 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3359x11_13 : Sum (page 3359) 352 53 235949 := join (a:=352) (n:=32) (m:=21) (z:=124715) (w:=111234) p3359x11_12 p3359x12_13
private theorem p3359x9_13 : Sum (page 3359) 288 117 (-38309) := join (a:=288) (n:=64) (m:=53) (z:=(-274258)) (w:=235949) p3359x9_11 p3359x11_13
private theorem p3359x6_13 : Sum (page 3359) 192 213 92029 := join (a:=192) (n:=96) (m:=117) (z:=130338) (w:=(-38309)) p3359x6_9 p3359x9_13
private theorem p3359x0_13 : Sum (page 3359) 0 405 102535 := join (a:=0) (n:=192) (m:=213) (z:=10506) (w:=92029) p3359x0_6 p3359x6_13
private theorem r3359 : Mixed 3359 3360 := rect_one (certify (K:=717) (blocks:=405) (s:=2148) (t:=102535) (by decide +kernel) s3359x0_4 p3359x0_13 (by decide +kernel))
private theorem g3359 : Mixed 3360 3361 := from_sparse (skip_interval (n:=1) (w:=0x20) (by decide +kernel))
private theorem s3361x0_1 : Sum (candidate 3361) 1 192 2558 := checked (by decide +kernel)
private theorem s3361x1_2 : Sum (candidate 3361) 193 192 (-7725) := checked (by decide +kernel)
private theorem s3361x0_2 : Sum (candidate 3361) 1 384 (-5167) := join (a:=1) (n:=192) (m:=192) (z:=2558) (w:=(-7725)) s3361x0_1 s3361x1_2
private theorem s3361x2_3 : Sum (candidate 3361) 385 192 53 := checked (by decide +kernel)
private theorem s3361x3_4 : Sum (candidate 3361) 577 141 7222 := checked (by decide +kernel)
private theorem s3361x2_4 : Sum (candidate 3361) 385 333 7275 := join (a:=385) (n:=192) (m:=141) (z:=53) (w:=7222) s3361x2_3 s3361x3_4
private theorem s3361x0_4 : Sum (candidate 3361) 1 717 2108 := join (a:=1) (n:=384) (m:=333) (z:=(-5167)) (w:=7275) s3361x0_2 s3361x2_4
private theorem p3361x0_1 : Sum (page 3361) 0 32 274085 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3361x1_2 : Sum (page 3361) 32 32 (-220936) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3361x2_3 : Sum (page 3361) 64 32 (-282215) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3361x1_3 : Sum (page 3361) 32 64 (-503151) := join (a:=32) (n:=32) (m:=32) (z:=(-220936)) (w:=(-282215)) p3361x1_2 p3361x2_3
private theorem p3361x0_3 : Sum (page 3361) 0 96 (-229066) := join (a:=0) (n:=32) (m:=64) (z:=274085) (w:=(-503151)) p3361x0_1 p3361x1_3
private theorem p3361x3_4 : Sum (page 3361) 96 32 200209 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3361x4_5 : Sum (page 3361) 128 32 29732 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3361x5_6 : Sum (page 3361) 160 32 9662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3361x4_6 : Sum (page 3361) 128 64 39394 := join (a:=128) (n:=32) (m:=32) (z:=29732) (w:=9662) p3361x4_5 p3361x5_6
private theorem p3361x3_6 : Sum (page 3361) 96 96 239603 := join (a:=96) (n:=32) (m:=64) (z:=200209) (w:=39394) p3361x3_4 p3361x4_6
private theorem p3361x0_6 : Sum (page 3361) 0 192 10537 := join (a:=0) (n:=96) (m:=96) (z:=(-229066)) (w:=239603) p3361x0_3 p3361x3_6
private theorem p3361x6_7 : Sum (page 3361) 192 32 (-130271) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3361x7_8 : Sum (page 3361) 224 32 143877 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3361x8_9 : Sum (page 3361) 256 32 116793 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3361x7_9 : Sum (page 3361) 224 64 260670 := join (a:=224) (n:=32) (m:=32) (z:=143877) (w:=116793) p3361x7_8 p3361x8_9
private theorem p3361x6_9 : Sum (page 3361) 192 96 130399 := join (a:=192) (n:=32) (m:=64) (z:=(-130271)) (w:=260670) p3361x6_7 p3361x7_9
private theorem p3361x9_10 : Sum (page 3361) 288 32 (-207253) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3361x10_11 : Sum (page 3361) 320 32 (-66872) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3361x9_11 : Sum (page 3361) 288 64 (-274125) := join (a:=288) (n:=32) (m:=32) (z:=(-207253)) (w:=(-66872)) p3361x9_10 p3361x10_11
private theorem p3361x11_12 : Sum (page 3361) 352 32 124559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3361x12_13 : Sum (page 3361) 384 21 111205 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3361x11_13 : Sum (page 3361) 352 53 235764 := join (a:=352) (n:=32) (m:=21) (z:=124559) (w:=111205) p3361x11_12 p3361x12_13
private theorem p3361x9_13 : Sum (page 3361) 288 117 (-38361) := join (a:=288) (n:=64) (m:=53) (z:=(-274125)) (w:=235764) p3361x9_11 p3361x11_13
private theorem p3361x6_13 : Sum (page 3361) 192 213 92038 := join (a:=192) (n:=96) (m:=117) (z:=130399) (w:=(-38361)) p3361x6_9 p3361x9_13
private theorem p3361x0_13 : Sum (page 3361) 0 405 102575 := join (a:=0) (n:=192) (m:=213) (z:=10537) (w:=92038) p3361x0_6 p3361x6_13
private theorem r3361 : Mixed 3361 3362 := rect_one (certify (K:=717) (blocks:=405) (s:=2108) (t:=102575) (by decide +kernel) s3361x0_4 p3361x0_13 (by decide +kernel))
private theorem g3361 : Mixed 3362 3371 := from_sparse (skip_interval (n:=9) (w:=0x2018200e02028100602) (by decide +kernel))
private theorem s3371x0_1 : Sum (candidate 3371) 1 192 2661 := checked (by decide +kernel)
private theorem s3371x1_2 : Sum (candidate 3371) 193 192 (-7927) := checked (by decide +kernel)
private theorem s3371x0_2 : Sum (candidate 3371) 1 384 (-5266) := join (a:=1) (n:=192) (m:=192) (z:=2661) (w:=(-7927)) s3371x0_1 s3371x1_2
private theorem s3371x2_3 : Sum (candidate 3371) 385 192 238 := checked (by decide +kernel)
private theorem s3371x3_4 : Sum (candidate 3371) 577 141 7516 := checked (by decide +kernel)
private theorem s3371x2_4 : Sum (candidate 3371) 385 333 7754 := join (a:=385) (n:=192) (m:=141) (z:=238) (w:=7516) s3371x2_3 s3371x3_4
private theorem s3371x0_4 : Sum (candidate 3371) 1 717 2488 := join (a:=1) (n:=384) (m:=333) (z:=(-5266)) (w:=7754) s3371x0_2 s3371x2_4
private theorem p3371x0_1 : Sum (page 3371) 0 32 273251 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3371x1_2 : Sum (page 3371) 32 32 (-220224) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3371x2_3 : Sum (page 3371) 64 32 (-281324) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3371x1_3 : Sum (page 3371) 32 64 (-501548) := join (a:=32) (n:=32) (m:=32) (z:=(-220224)) (w:=(-281324)) p3371x1_2 p3371x2_3
private theorem p3371x0_3 : Sum (page 3371) 0 96 (-228297) := join (a:=0) (n:=32) (m:=64) (z:=273251) (w:=(-501548)) p3371x0_1 p3371x1_3
private theorem p3371x3_4 : Sum (page 3371) 96 32 199496 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3371x4_5 : Sum (page 3371) 128 32 29684 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3371x5_6 : Sum (page 3371) 160 32 9596 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3371x4_6 : Sum (page 3371) 128 64 39280 := join (a:=128) (n:=32) (m:=32) (z:=29684) (w:=9596) p3371x4_5 p3371x5_6
private theorem p3371x3_6 : Sum (page 3371) 96 96 238776 := join (a:=96) (n:=32) (m:=64) (z:=199496) (w:=39280) p3371x3_4 p3371x4_6
private theorem p3371x0_6 : Sum (page 3371) 0 192 10479 := join (a:=0) (n:=96) (m:=96) (z:=(-228297)) (w:=238776) p3371x0_3 p3371x3_6
private theorem p3371x6_7 : Sum (page 3371) 192 32 (-129893) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3371x7_8 : Sum (page 3371) 224 32 143418 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3371x8_9 : Sum (page 3371) 256 32 116401 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3371x7_9 : Sum (page 3371) 224 64 259819 := join (a:=224) (n:=32) (m:=32) (z:=143418) (w:=116401) p3371x7_8 p3371x8_9
private theorem p3371x6_9 : Sum (page 3371) 192 96 129926 := join (a:=192) (n:=32) (m:=64) (z:=(-129893)) (w:=259819) p3371x6_7 p3371x7_9
private theorem p3371x9_10 : Sum (page 3371) 288 32 (-206634) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3371x10_11 : Sum (page 3371) 320 32 (-66655) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3371x9_11 : Sum (page 3371) 288 64 (-273289) := join (a:=288) (n:=32) (m:=32) (z:=(-206634)) (w:=(-66655)) p3371x9_10 p3371x10_11
private theorem p3371x11_12 : Sum (page 3371) 352 32 124263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3371x12_13 : Sum (page 3371) 384 20 118703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3371x11_13 : Sum (page 3371) 352 52 242966 := join (a:=352) (n:=32) (m:=20) (z:=124263) (w:=118703) p3371x11_12 p3371x12_13
private theorem p3371x9_13 : Sum (page 3371) 288 116 (-30323) := join (a:=288) (n:=64) (m:=52) (z:=(-273289)) (w:=242966) p3371x9_11 p3371x11_13
private theorem p3371x6_13 : Sum (page 3371) 192 212 99603 := join (a:=192) (n:=96) (m:=116) (z:=129926) (w:=(-30323)) p3371x6_9 p3371x9_13
private theorem p3371x0_13 : Sum (page 3371) 0 404 110082 := join (a:=0) (n:=192) (m:=212) (z:=10479) (w:=99603) p3371x0_6 p3371x6_13
private theorem r3371 : Mixed 3371 3372 := rect_one (certify (K:=717) (blocks:=404) (s:=2488) (t:=110082) (by decide +kernel) s3371x0_4 p3371x0_13 (by decide +kernel))
private theorem g3371 : Mixed 3372 3373 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s3373x0_1 : Sum (candidate 3373) 1 192 2527 := checked (by decide +kernel)
private theorem s3373x1_2 : Sum (candidate 3373) 193 192 (-7488) := checked (by decide +kernel)
private theorem s3373x0_2 : Sum (candidate 3373) 1 384 (-4961) := join (a:=1) (n:=192) (m:=192) (z:=2527) (w:=(-7488)) s3373x0_1 s3373x1_2
private theorem s3373x2_3 : Sum (candidate 3373) 385 192 227 := checked (by decide +kernel)
private theorem s3373x3_4 : Sum (candidate 3373) 577 140 7308 := checked (by decide +kernel)
private theorem s3373x2_4 : Sum (candidate 3373) 385 332 7535 := join (a:=385) (n:=192) (m:=140) (z:=227) (w:=7308) s3373x2_3 s3373x3_4
private theorem s3373x0_4 : Sum (candidate 3373) 1 716 2574 := join (a:=1) (n:=384) (m:=332) (z:=(-4961)) (w:=7535) s3373x0_2 s3373x2_4
private theorem p3373x0_1 : Sum (page 3373) 0 32 273046 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3373x1_2 : Sum (page 3373) 32 32 (-220090) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3373x2_3 : Sum (page 3373) 64 32 (-281175) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3373x1_3 : Sum (page 3373) 32 64 (-501265) := join (a:=32) (n:=32) (m:=32) (z:=(-220090)) (w:=(-281175)) p3373x1_2 p3373x2_3
private theorem p3373x0_3 : Sum (page 3373) 0 96 (-228219) := join (a:=0) (n:=32) (m:=64) (z:=273046) (w:=(-501265)) p3373x0_1 p3373x1_3
private theorem p3373x3_4 : Sum (page 3373) 96 32 199475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3373x4_5 : Sum (page 3373) 128 32 29636 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3373x5_6 : Sum (page 3373) 160 32 9616 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3373x4_6 : Sum (page 3373) 128 64 39252 := join (a:=128) (n:=32) (m:=32) (z:=29636) (w:=9616) p3373x4_5 p3373x5_6
private theorem p3373x3_6 : Sum (page 3373) 96 96 238727 := join (a:=96) (n:=32) (m:=64) (z:=199475) (w:=39252) p3373x3_4 p3373x4_6
private theorem p3373x0_6 : Sum (page 3373) 0 192 10508 := join (a:=0) (n:=96) (m:=96) (z:=(-228219)) (w:=238727) p3373x0_3 p3373x3_6
private theorem p3373x6_7 : Sum (page 3373) 192 32 (-129850) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3373x7_8 : Sum (page 3373) 224 32 143346 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3373x8_9 : Sum (page 3373) 256 32 116335 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3373x7_9 : Sum (page 3373) 224 64 259681 := join (a:=224) (n:=32) (m:=32) (z:=143346) (w:=116335) p3373x7_8 p3373x8_9
private theorem p3373x6_9 : Sum (page 3373) 192 96 129831 := join (a:=192) (n:=32) (m:=64) (z:=(-129850)) (w:=259681) p3373x6_7 p3373x7_9
private theorem p3373x9_10 : Sum (page 3373) 288 32 (-206533) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3373x10_11 : Sum (page 3373) 320 32 (-66632) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3373x9_11 : Sum (page 3373) 288 64 (-273165) := join (a:=288) (n:=32) (m:=32) (z:=(-206533)) (w:=(-66632)) p3373x9_10 p3373x10_11
private theorem p3373x11_12 : Sum (page 3373) 352 32 124045 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3373x12_13 : Sum (page 3373) 384 20 118620 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3373x11_13 : Sum (page 3373) 352 52 242665 := join (a:=352) (n:=32) (m:=20) (z:=124045) (w:=118620) p3373x11_12 p3373x12_13
private theorem p3373x9_13 : Sum (page 3373) 288 116 (-30500) := join (a:=288) (n:=64) (m:=52) (z:=(-273165)) (w:=242665) p3373x9_11 p3373x11_13
private theorem p3373x6_13 : Sum (page 3373) 192 212 99331 := join (a:=192) (n:=96) (m:=116) (z:=129831) (w:=(-30500)) p3373x6_9 p3373x9_13
private theorem p3373x0_13 : Sum (page 3373) 0 404 109839 := join (a:=0) (n:=192) (m:=212) (z:=10508) (w:=99331) p3373x0_6 p3373x6_13
private theorem r3373 : Mixed 3373 3374 := rect_one (certify (K:=716) (blocks:=404) (s:=2574) (t:=109839) (by decide +kernel) s3373x0_4 p3373x0_13 (by decide +kernel))
private theorem g3373 : Mixed 3374 3389 := from_sparse (skip_interval (n:=15) (w:=0x100602028202202018103e02058403602) (by decide +kernel))
private theorem s3389x0_1 : Sum (candidate 3389) 1 192 2620 := checked (by decide +kernel)
private theorem s3389x1_2 : Sum (candidate 3389) 193 192 (-7361) := checked (by decide +kernel)
private theorem s3389x0_2 : Sum (candidate 3389) 1 384 (-4741) := join (a:=1) (n:=192) (m:=192) (z:=2620) (w:=(-7361)) s3389x0_1 s3389x1_2
private theorem s3389x2_3 : Sum (candidate 3389) 385 192 (-135) := checked (by decide +kernel)
private theorem s3389x3_4 : Sum (candidate 3389) 577 139 7645 := checked (by decide +kernel)
private theorem s3389x2_4 : Sum (candidate 3389) 385 331 7510 := join (a:=385) (n:=192) (m:=139) (z:=(-135)) (w:=7645) s3389x2_3 s3389x3_4
private theorem s3389x0_4 : Sum (candidate 3389) 1 715 2769 := join (a:=1) (n:=384) (m:=331) (z:=(-4741)) (w:=7510) s3389x0_2 s3389x2_4
private theorem p3389x0_1 : Sum (page 3389) 0 32 271849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3389x1_2 : Sum (page 3389) 32 32 (-219037) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3389x2_3 : Sum (page 3389) 64 32 (-279922) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3389x1_3 : Sum (page 3389) 32 64 (-498959) := join (a:=32) (n:=32) (m:=32) (z:=(-219037)) (w:=(-279922)) p3389x1_2 p3389x2_3
private theorem p3389x0_3 : Sum (page 3389) 0 96 (-227110) := join (a:=0) (n:=32) (m:=64) (z:=271849) (w:=(-498959)) p3389x0_1 p3389x1_3
private theorem p3389x3_4 : Sum (page 3389) 96 32 198542 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3389x4_5 : Sum (page 3389) 128 32 29483 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3389x5_6 : Sum (page 3389) 160 32 9450 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3389x4_6 : Sum (page 3389) 128 64 38933 := join (a:=128) (n:=32) (m:=32) (z:=29483) (w:=9450) p3389x4_5 p3389x5_6
private theorem p3389x3_6 : Sum (page 3389) 96 96 237475 := join (a:=96) (n:=32) (m:=64) (z:=198542) (w:=38933) p3389x3_4 p3389x4_6
private theorem p3389x0_6 : Sum (page 3389) 0 192 10365 := join (a:=0) (n:=96) (m:=96) (z:=(-227110)) (w:=237475) p3389x0_3 p3389x3_6
private theorem p3389x6_7 : Sum (page 3389) 192 32 (-129297) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3389x7_8 : Sum (page 3389) 224 32 142721 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3389x8_9 : Sum (page 3389) 256 32 115777 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3389x7_9 : Sum (page 3389) 224 64 258498 := join (a:=224) (n:=32) (m:=32) (z:=142721) (w:=115777) p3389x7_8 p3389x8_9
private theorem p3389x6_9 : Sum (page 3389) 192 96 129201 := join (a:=192) (n:=32) (m:=64) (z:=(-129297)) (w:=258498) p3389x6_7 p3389x7_9
private theorem p3389x9_10 : Sum (page 3389) 288 32 (-205575) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3389x10_11 : Sum (page 3389) 320 32 (-66207) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3389x9_11 : Sum (page 3389) 288 64 (-271782) := join (a:=288) (n:=32) (m:=32) (z:=(-205575)) (w:=(-66207)) p3389x9_10 p3389x10_11
private theorem p3389x11_12 : Sum (page 3389) 352 32 123522 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3389x12_13 : Sum (page 3389) 384 19 93156 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3389x11_13 : Sum (page 3389) 352 51 216678 := join (a:=352) (n:=32) (m:=19) (z:=123522) (w:=93156) p3389x11_12 p3389x12_13
private theorem p3389x9_13 : Sum (page 3389) 288 115 (-55104) := join (a:=288) (n:=64) (m:=51) (z:=(-271782)) (w:=216678) p3389x9_11 p3389x11_13
private theorem p3389x6_13 : Sum (page 3389) 192 211 74097 := join (a:=192) (n:=96) (m:=115) (z:=129201) (w:=(-55104)) p3389x6_9 p3389x9_13
private theorem p3389x0_13 : Sum (page 3389) 0 403 84462 := join (a:=0) (n:=192) (m:=211) (z:=10365) (w:=74097) p3389x0_6 p3389x6_13
private theorem r3389 : Mixed 3389 3390 := rect_one (certify (K:=715) (blocks:=403) (s:=2769) (t:=84462) (by decide +kernel) s3389x0_4 p3389x0_13 (by decide +kernel))
private theorem g3389 : Mixed 3390 3391 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s3391x0_1 : Sum (candidate 3391) 1 192 2862 := checked (by decide +kernel)
private theorem s3391x1_2 : Sum (candidate 3391) 193 192 (-7875) := checked (by decide +kernel)
private theorem s3391x0_2 : Sum (candidate 3391) 1 384 (-5013) := join (a:=1) (n:=192) (m:=192) (z:=2862) (w:=(-7875)) s3391x0_1 s3391x1_2
private theorem s3391x2_3 : Sum (candidate 3391) 385 192 123 := checked (by decide +kernel)
private theorem s3391x3_4 : Sum (candidate 3391) 577 138 7836 := checked (by decide +kernel)
private theorem s3391x2_4 : Sum (candidate 3391) 385 330 7959 := join (a:=385) (n:=192) (m:=138) (z:=123) (w:=7836) s3391x2_3 s3391x3_4
private theorem s3391x0_4 : Sum (candidate 3391) 1 714 2946 := join (a:=1) (n:=384) (m:=330) (z:=(-5013)) (w:=7959) s3391x0_2 s3391x2_4
private theorem p3391x0_1 : Sum (page 3391) 0 32 271637 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3391x1_2 : Sum (page 3391) 32 32 (-218878) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3391x2_3 : Sum (page 3391) 64 32 (-279729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3391x1_3 : Sum (page 3391) 32 64 (-498607) := join (a:=32) (n:=32) (m:=32) (z:=(-218878)) (w:=(-279729)) p3391x1_2 p3391x2_3
private theorem p3391x0_3 : Sum (page 3391) 0 96 (-226970) := join (a:=0) (n:=32) (m:=64) (z:=271637) (w:=(-498607)) p3391x0_1 p3391x1_3
private theorem p3391x3_4 : Sum (page 3391) 96 32 198370 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3391x4_5 : Sum (page 3391) 128 32 29453 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3391x5_6 : Sum (page 3391) 160 32 9475 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3391x4_6 : Sum (page 3391) 128 64 38928 := join (a:=128) (n:=32) (m:=32) (z:=29453) (w:=9475) p3391x4_5 p3391x5_6
private theorem p3391x3_6 : Sum (page 3391) 96 96 237298 := join (a:=96) (n:=32) (m:=64) (z:=198370) (w:=38928) p3391x3_4 p3391x4_6
private theorem p3391x0_6 : Sum (page 3391) 0 192 10328 := join (a:=0) (n:=96) (m:=96) (z:=(-226970)) (w:=237298) p3391x0_3 p3391x3_6
private theorem p3391x6_7 : Sum (page 3391) 192 32 (-129292) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3391x7_8 : Sum (page 3391) 224 32 142586 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3391x8_9 : Sum (page 3391) 256 32 115746 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3391x7_9 : Sum (page 3391) 224 64 258332 := join (a:=224) (n:=32) (m:=32) (z:=142586) (w:=115746) p3391x7_8 p3391x8_9
private theorem p3391x6_9 : Sum (page 3391) 192 96 129040 := join (a:=192) (n:=32) (m:=64) (z:=(-129292)) (w:=258332) p3391x6_7 p3391x7_9
private theorem p3391x9_10 : Sum (page 3391) 288 32 (-205394) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3391x10_11 : Sum (page 3391) 320 32 (-66282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3391x9_11 : Sum (page 3391) 288 64 (-271676) := join (a:=288) (n:=32) (m:=32) (z:=(-205394)) (w:=(-66282)) p3391x9_10 p3391x10_11
private theorem p3391x11_12 : Sum (page 3391) 352 32 123459 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3391x12_13 : Sum (page 3391) 384 19 93012 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3391x11_13 : Sum (page 3391) 352 51 216471 := join (a:=352) (n:=32) (m:=19) (z:=123459) (w:=93012) p3391x11_12 p3391x12_13
private theorem p3391x9_13 : Sum (page 3391) 288 115 (-55205) := join (a:=288) (n:=64) (m:=51) (z:=(-271676)) (w:=216471) p3391x9_11 p3391x11_13
private theorem p3391x6_13 : Sum (page 3391) 192 211 73835 := join (a:=192) (n:=96) (m:=115) (z:=129040) (w:=(-55205)) p3391x6_9 p3391x9_13
private theorem p3391x0_13 : Sum (page 3391) 0 403 84163 := join (a:=0) (n:=192) (m:=211) (z:=10328) (w:=73835) p3391x0_6 p3391x6_13
private theorem r3391 : Mixed 3391 3392 := rect_one (certify (K:=714) (blocks:=403) (s:=2946) (t:=84163) (by decide +kernel) s3391x0_4 p3391x0_13 (by decide +kernel))
private theorem g3391 : Mixed 3392 3407 := from_sparse (skip_interval (n:=15) (w:=0x80604148082608018085604028081235) (by decide +kernel))
private theorem s3407x0_1 : Sum (candidate 3407) 1 192 2219 := checked (by decide +kernel)
private theorem s3407x1_2 : Sum (candidate 3407) 193 192 (-7010) := checked (by decide +kernel)
private theorem s3407x0_2 : Sum (candidate 3407) 1 384 (-4791) := join (a:=1) (n:=192) (m:=192) (z:=2219) (w:=(-7010)) s3407x0_1 s3407x1_2
private theorem s3407x2_3 : Sum (candidate 3407) 385 192 (-157) := checked (by decide +kernel)
private theorem s3407x3_4 : Sum (candidate 3407) 577 137 8015 := checked (by decide +kernel)
private theorem s3407x2_4 : Sum (candidate 3407) 385 329 7858 := join (a:=385) (n:=192) (m:=137) (z:=(-157)) (w:=8015) s3407x2_3 s3407x3_4
private theorem s3407x0_4 : Sum (candidate 3407) 1 713 3067 := join (a:=1) (n:=384) (m:=329) (z:=(-4791)) (w:=7858) s3407x0_2 s3407x2_4
private theorem p3407x0_1 : Sum (page 3407) 0 32 270358 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3407x1_2 : Sum (page 3407) 32 32 (-217876) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3407x2_3 : Sum (page 3407) 64 32 (-278344) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3407x1_3 : Sum (page 3407) 32 64 (-496220) := join (a:=32) (n:=32) (m:=32) (z:=(-217876)) (w:=(-278344)) p3407x1_2 p3407x2_3
private theorem p3407x0_3 : Sum (page 3407) 0 96 (-225862) := join (a:=0) (n:=32) (m:=64) (z:=270358) (w:=(-496220)) p3407x0_1 p3407x1_3
private theorem p3407x3_4 : Sum (page 3407) 96 32 197442 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3407x4_5 : Sum (page 3407) 128 32 29342 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3407x5_6 : Sum (page 3407) 160 32 9539 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3407x4_6 : Sum (page 3407) 128 64 38881 := join (a:=128) (n:=32) (m:=32) (z:=29342) (w:=9539) p3407x4_5 p3407x5_6
private theorem p3407x3_6 : Sum (page 3407) 96 96 236323 := join (a:=96) (n:=32) (m:=64) (z:=197442) (w:=38881) p3407x3_4 p3407x4_6
private theorem p3407x0_6 : Sum (page 3407) 0 192 10461 := join (a:=0) (n:=96) (m:=96) (z:=(-225862)) (w:=236323) p3407x0_3 p3407x3_6
private theorem p3407x6_7 : Sum (page 3407) 192 32 (-128576) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3407x7_8 : Sum (page 3407) 224 32 141919 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3407x8_9 : Sum (page 3407) 256 32 115165 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3407x7_9 : Sum (page 3407) 224 64 257084 := join (a:=224) (n:=32) (m:=32) (z:=141919) (w:=115165) p3407x7_8 p3407x8_9
private theorem p3407x6_9 : Sum (page 3407) 192 96 128508 := join (a:=192) (n:=32) (m:=64) (z:=(-128576)) (w:=257084) p3407x6_7 p3407x7_9
private theorem p3407x9_10 : Sum (page 3407) 288 32 (-204479) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3407x10_11 : Sum (page 3407) 320 32 (-66032) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3407x9_11 : Sum (page 3407) 288 64 (-270511) := join (a:=288) (n:=32) (m:=32) (z:=(-204479)) (w:=(-66032)) p3407x9_10 p3407x10_11
private theorem p3407x11_12 : Sum (page 3407) 352 32 122816 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3407x12_13 : Sum (page 3407) 384 18 96924 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3407x11_13 : Sum (page 3407) 352 50 219740 := join (a:=352) (n:=32) (m:=18) (z:=122816) (w:=96924) p3407x11_12 p3407x12_13
private theorem p3407x9_13 : Sum (page 3407) 288 114 (-50771) := join (a:=288) (n:=64) (m:=50) (z:=(-270511)) (w:=219740) p3407x9_11 p3407x11_13
private theorem p3407x6_13 : Sum (page 3407) 192 210 77737 := join (a:=192) (n:=96) (m:=114) (z:=128508) (w:=(-50771)) p3407x6_9 p3407x9_13
private theorem p3407x0_13 : Sum (page 3407) 0 402 88198 := join (a:=0) (n:=192) (m:=210) (z:=10461) (w:=77737) p3407x0_6 p3407x6_13
private theorem r3407 : Mixed 3407 3408 := rect_one (certify (K:=713) (blocks:=402) (s:=3067) (t:=88198) (by decide +kernel) s3407x0_4 p3407x0_13 (by decide +kernel))
private theorem g3407 : Mixed 3408 3413 := from_sparse (skip_interval (n:=5) (w:=0x4048080e10) (by decide +kernel))
private theorem s3413x0_1 : Sum (candidate 3413) 1 192 2108 := checked (by decide +kernel)
private theorem s3413x1_2 : Sum (candidate 3413) 193 192 (-6682) := checked (by decide +kernel)
private theorem s3413x0_2 : Sum (candidate 3413) 1 384 (-4574) := join (a:=1) (n:=192) (m:=192) (z:=2108) (w:=(-6682)) s3413x0_1 s3413x1_2
private theorem s3413x2_3 : Sum (candidate 3413) 385 192 (-409) := checked (by decide +kernel)
private theorem s3413x3_4 : Sum (candidate 3413) 577 135 7911 := checked (by decide +kernel)
private theorem s3413x2_4 : Sum (candidate 3413) 385 327 7502 := join (a:=385) (n:=192) (m:=135) (z:=(-409)) (w:=7911) s3413x2_3 s3413x3_4
private theorem s3413x0_4 : Sum (candidate 3413) 1 711 2928 := join (a:=1) (n:=384) (m:=327) (z:=(-4574)) (w:=7502) s3413x0_2 s3413x2_4
private theorem p3413x0_1 : Sum (page 3413) 0 32 269935 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3413x1_2 : Sum (page 3413) 32 32 (-217584) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3413x2_3 : Sum (page 3413) 64 32 (-277947) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3413x1_3 : Sum (page 3413) 32 64 (-495531) := join (a:=32) (n:=32) (m:=32) (z:=(-217584)) (w:=(-277947)) p3413x1_2 p3413x2_3
private theorem p3413x0_3 : Sum (page 3413) 0 96 (-225596) := join (a:=0) (n:=32) (m:=64) (z:=269935) (w:=(-495531)) p3413x0_1 p3413x1_3
private theorem p3413x3_4 : Sum (page 3413) 96 32 197095 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3413x4_5 : Sum (page 3413) 128 32 29212 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3413x5_6 : Sum (page 3413) 160 32 9479 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3413x4_6 : Sum (page 3413) 128 64 38691 := join (a:=128) (n:=32) (m:=32) (z:=29212) (w:=9479) p3413x4_5 p3413x5_6
private theorem p3413x3_6 : Sum (page 3413) 96 96 235786 := join (a:=96) (n:=32) (m:=64) (z:=197095) (w:=38691) p3413x3_4 p3413x4_6
private theorem p3413x0_6 : Sum (page 3413) 0 192 10190 := join (a:=0) (n:=96) (m:=96) (z:=(-225596)) (w:=235786) p3413x0_3 p3413x3_6
private theorem p3413x6_7 : Sum (page 3413) 192 32 (-128316) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3413x7_8 : Sum (page 3413) 224 32 141653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3413x8_9 : Sum (page 3413) 256 32 114999 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3413x7_9 : Sum (page 3413) 224 64 256652 := join (a:=224) (n:=32) (m:=32) (z:=141653) (w:=114999) p3413x7_8 p3413x8_9
private theorem p3413x6_9 : Sum (page 3413) 192 96 128336 := join (a:=192) (n:=32) (m:=64) (z:=(-128316)) (w:=256652) p3413x6_7 p3413x7_9
private theorem p3413x9_10 : Sum (page 3413) 288 32 (-204117) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3413x10_11 : Sum (page 3413) 320 32 (-65799) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3413x9_11 : Sum (page 3413) 288 64 (-269916) := join (a:=288) (n:=32) (m:=32) (z:=(-204117)) (w:=(-65799)) p3413x9_10 p3413x10_11
private theorem p3413x11_12 : Sum (page 3413) 352 32 122695 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3413x12_13 : Sum (page 3413) 384 18 96776 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3413x11_13 : Sum (page 3413) 352 50 219471 := join (a:=352) (n:=32) (m:=18) (z:=122695) (w:=96776) p3413x11_12 p3413x12_13
private theorem p3413x9_13 : Sum (page 3413) 288 114 (-50445) := join (a:=288) (n:=64) (m:=50) (z:=(-269916)) (w:=219471) p3413x9_11 p3413x11_13
private theorem p3413x6_13 : Sum (page 3413) 192 210 77891 := join (a:=192) (n:=96) (m:=114) (z:=128336) (w:=(-50445)) p3413x6_9 p3413x9_13
private theorem p3413x0_13 : Sum (page 3413) 0 402 88081 := join (a:=0) (n:=192) (m:=210) (z:=10190) (w:=77891) p3413x0_6 p3413x6_13
private theorem r3413 : Mixed 3413 3414 := rect_one (certify (K:=711) (blocks:=402) (s:=2928) (t:=88081) (by decide +kernel) s3413x0_4 p3413x0_13 (by decide +kernel))
private theorem g3413 : Mixed 3414 3433 := from_sparse (skip_interval (n:=19) (w:=0x205e020d8102e020c8800602058101a02018200a02) (by decide +kernel))
private theorem s3433x0_1 : Sum (candidate 3433) 1 192 1458 := checked (by decide +kernel)
private theorem s3433x1_2 : Sum (candidate 3433) 193 192 (-6027) := checked (by decide +kernel)
private theorem s3433x0_2 : Sum (candidate 3433) 1 384 (-4569) := join (a:=1) (n:=192) (m:=192) (z:=1458) (w:=(-6027)) s3433x0_1 s3433x1_2
private theorem s3433x2_3 : Sum (candidate 3433) 385 192 (-924) := checked (by decide +kernel)
private theorem s3433x3_4 : Sum (candidate 3433) 577 133 8454 := checked (by decide +kernel)
private theorem s3433x2_4 : Sum (candidate 3433) 385 325 7530 := join (a:=385) (n:=192) (m:=133) (z:=(-924)) (w:=8454) s3433x2_3 s3433x3_4
private theorem s3433x0_4 : Sum (candidate 3433) 1 709 2961 := join (a:=1) (n:=384) (m:=325) (z:=(-4569)) (w:=7530) s3433x0_2 s3433x2_4
private theorem p3433x0_1 : Sum (page 3433) 0 32 268312 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3433x1_2 : Sum (page 3433) 32 32 (-216211) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3433x2_3 : Sum (page 3433) 64 32 (-276338) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3433x1_3 : Sum (page 3433) 32 64 (-492549) := join (a:=32) (n:=32) (m:=32) (z:=(-216211)) (w:=(-276338)) p3433x1_2 p3433x2_3
private theorem p3433x0_3 : Sum (page 3433) 0 96 (-224237) := join (a:=0) (n:=32) (m:=64) (z:=268312) (w:=(-492549)) p3433x0_1 p3433x1_3
private theorem p3433x3_4 : Sum (page 3433) 96 32 195974 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3433x4_5 : Sum (page 3433) 128 32 29106 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3433x5_6 : Sum (page 3433) 160 32 9506 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3433x4_6 : Sum (page 3433) 128 64 38612 := join (a:=128) (n:=32) (m:=32) (z:=29106) (w:=9506) p3433x4_5 p3433x5_6
private theorem p3433x3_6 : Sum (page 3433) 96 96 234586 := join (a:=96) (n:=32) (m:=64) (z:=195974) (w:=38612) p3433x3_4 p3433x4_6
private theorem p3433x0_6 : Sum (page 3433) 0 192 10349 := join (a:=0) (n:=96) (m:=96) (z:=(-224237)) (w:=234586) p3433x0_3 p3433x3_6
private theorem p3433x6_7 : Sum (page 3433) 192 32 (-127635) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3433x7_8 : Sum (page 3433) 224 32 140961 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3433x8_9 : Sum (page 3433) 256 32 114345 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3433x7_9 : Sum (page 3433) 224 64 255306 := join (a:=224) (n:=32) (m:=32) (z:=140961) (w:=114345) p3433x7_8 p3433x8_9
private theorem p3433x6_9 : Sum (page 3433) 192 96 127671 := join (a:=192) (n:=32) (m:=64) (z:=(-127635)) (w:=255306) p3433x6_7 p3433x7_9
private theorem p3433x9_10 : Sum (page 3433) 288 32 (-202888) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3433x10_11 : Sum (page 3433) 320 32 (-65459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3433x9_11 : Sum (page 3433) 288 64 (-268347) := join (a:=288) (n:=32) (m:=32) (z:=(-202888)) (w:=(-65459)) p3433x9_10 p3433x10_11
private theorem p3433x11_12 : Sum (page 3433) 352 32 121949 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3433x12_13 : Sum (page 3433) 384 17 87662 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3433x11_13 : Sum (page 3433) 352 49 209611 := join (a:=352) (n:=32) (m:=17) (z:=121949) (w:=87662) p3433x11_12 p3433x12_13
private theorem p3433x9_13 : Sum (page 3433) 288 113 (-58736) := join (a:=288) (n:=64) (m:=49) (z:=(-268347)) (w:=209611) p3433x9_11 p3433x11_13
private theorem p3433x6_13 : Sum (page 3433) 192 209 68935 := join (a:=192) (n:=96) (m:=113) (z:=127671) (w:=(-58736)) p3433x6_9 p3433x9_13
private theorem p3433x0_13 : Sum (page 3433) 0 401 79284 := join (a:=0) (n:=192) (m:=209) (z:=10349) (w:=68935) p3433x0_6 p3433x6_13
private theorem r3433 : Mixed 3433 3434 := rect_one (certify (K:=709) (blocks:=401) (s:=2961) (t:=79284) (by decide +kernel) s3433x0_4 p3433x0_13 (by decide +kernel))
private theorem g3433 : Mixed 3434 3449 := from_sparse (skip_interval (n:=15) (w:=0x201202028101602018402602038100602) (by decide +kernel))
private theorem s3449x0_1 : Sum (candidate 3449) 1 192 1650 := checked (by decide +kernel)
private theorem s3449x1_2 : Sum (candidate 3449) 193 192 (-5884) := checked (by decide +kernel)
private theorem s3449x0_2 : Sum (candidate 3449) 1 384 (-4234) := join (a:=1) (n:=192) (m:=192) (z:=1650) (w:=(-5884)) s3449x0_1 s3449x1_2
private theorem s3449x2_3 : Sum (candidate 3449) 385 192 (-1112) := checked (by decide +kernel)
private theorem s3449x3_4 : Sum (candidate 3449) 577 131 8609 := checked (by decide +kernel)
private theorem s3449x2_4 : Sum (candidate 3449) 385 323 7497 := join (a:=385) (n:=192) (m:=131) (z:=(-1112)) (w:=8609) s3449x2_3 s3449x3_4
private theorem s3449x0_4 : Sum (candidate 3449) 1 707 3263 := join (a:=1) (n:=384) (m:=323) (z:=(-4234)) (w:=7497) s3449x0_2 s3449x2_4
private theorem p3449x0_1 : Sum (page 3449) 0 32 267075 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3449x1_2 : Sum (page 3449) 32 32 (-215221) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3449x2_3 : Sum (page 3449) 64 32 (-274925) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3449x1_3 : Sum (page 3449) 32 64 (-490146) := join (a:=32) (n:=32) (m:=32) (z:=(-215221)) (w:=(-274925)) p3449x1_2 p3449x2_3
private theorem p3449x0_3 : Sum (page 3449) 0 96 (-223071) := join (a:=0) (n:=32) (m:=64) (z:=267075) (w:=(-490146)) p3449x0_1 p3449x1_3
private theorem p3449x3_4 : Sum (page 3449) 96 32 194984 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3449x4_5 : Sum (page 3449) 128 32 28982 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3449x5_6 : Sum (page 3449) 160 32 9386 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3449x4_6 : Sum (page 3449) 128 64 38368 := join (a:=128) (n:=32) (m:=32) (z:=28982) (w:=9386) p3449x4_5 p3449x5_6
private theorem p3449x3_6 : Sum (page 3449) 96 96 233352 := join (a:=96) (n:=32) (m:=64) (z:=194984) (w:=38368) p3449x3_4 p3449x4_6
private theorem p3449x0_6 : Sum (page 3449) 0 192 10281 := join (a:=0) (n:=96) (m:=96) (z:=(-223071)) (w:=233352) p3449x0_3 p3449x3_6
private theorem p3449x6_7 : Sum (page 3449) 192 32 (-127034) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3449x7_8 : Sum (page 3449) 224 32 140182 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3449x8_9 : Sum (page 3449) 256 32 113797 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3449x7_9 : Sum (page 3449) 224 64 253979 := join (a:=224) (n:=32) (m:=32) (z:=140182) (w:=113797) p3449x7_8 p3449x8_9
private theorem p3449x6_9 : Sum (page 3449) 192 96 126945 := join (a:=192) (n:=32) (m:=64) (z:=(-127034)) (w:=253979) p3449x6_7 p3449x7_9
private theorem p3449x9_10 : Sum (page 3449) 288 32 (-201948) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3449x10_11 : Sum (page 3449) 320 32 (-65156) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3449x9_11 : Sum (page 3449) 288 64 (-267104) := join (a:=288) (n:=32) (m:=32) (z:=(-201948)) (w:=(-65156)) p3449x9_10 p3449x10_11
private theorem p3449x11_12 : Sum (page 3449) 352 32 121324 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3449x12_13 : Sum (page 3449) 384 16 62559 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3449x11_13 : Sum (page 3449) 352 48 183883 := join (a:=352) (n:=32) (m:=16) (z:=121324) (w:=62559) p3449x11_12 p3449x12_13
private theorem p3449x9_13 : Sum (page 3449) 288 112 (-83221) := join (a:=288) (n:=64) (m:=48) (z:=(-267104)) (w:=183883) p3449x9_11 p3449x11_13
private theorem p3449x6_13 : Sum (page 3449) 192 208 43724 := join (a:=192) (n:=96) (m:=112) (z:=126945) (w:=(-83221)) p3449x6_9 p3449x9_13
private theorem p3449x0_13 : Sum (page 3449) 0 400 54005 := join (a:=0) (n:=192) (m:=208) (z:=10281) (w:=43724) p3449x0_6 p3449x6_13
private theorem r3449 : Mixed 3449 3450 := rect_one (certify (K:=707) (blocks:=400) (s:=3263) (t:=54005) (by decide +kernel) s3449x0_4 p3449x0_13 (by decide +kernel))
private theorem g3449 : Mixed 3450 3457 := from_sparse (skip_interval (n:=7) (w:=0x6c0a02018100e02) (by decide +kernel))
private theorem s3457x0_1 : Sum (candidate 3457) 1 192 1552 := checked (by decide +kernel)
private theorem s3457x1_2 : Sum (candidate 3457) 193 192 (-5676) := checked (by decide +kernel)
private theorem s3457x0_2 : Sum (candidate 3457) 1 384 (-4124) := join (a:=1) (n:=192) (m:=192) (z:=1552) (w:=(-5676)) s3457x0_1 s3457x1_2
private theorem s3457x2_3 : Sum (candidate 3457) 385 192 (-1213) := checked (by decide +kernel)
private theorem s3457x3_4 : Sum (candidate 3457) 577 131 8831 := checked (by decide +kernel)
private theorem s3457x2_4 : Sum (candidate 3457) 385 323 7618 := join (a:=385) (n:=192) (m:=131) (z:=(-1213)) (w:=8831) s3457x2_3 s3457x3_4
private theorem s3457x0_4 : Sum (candidate 3457) 1 707 3494 := join (a:=1) (n:=384) (m:=323) (z:=(-4124)) (w:=7618) s3457x0_2 s3457x2_4
private theorem p3457x0_1 : Sum (page 3457) 0 32 266466 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3457x1_2 : Sum (page 3457) 32 32 (-214698) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3457x2_3 : Sum (page 3457) 64 32 (-274332) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3457x1_3 : Sum (page 3457) 32 64 (-489030) := join (a:=32) (n:=32) (m:=32) (z:=(-214698)) (w:=(-274332)) p3457x1_2 p3457x2_3
private theorem p3457x0_3 : Sum (page 3457) 0 96 (-222564) := join (a:=0) (n:=32) (m:=64) (z:=266466) (w:=(-489030)) p3457x0_1 p3457x1_3
private theorem p3457x3_4 : Sum (page 3457) 96 32 194585 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3457x4_5 : Sum (page 3457) 128 32 28849 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3457x5_6 : Sum (page 3457) 160 32 9424 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3457x4_6 : Sum (page 3457) 128 64 38273 := join (a:=128) (n:=32) (m:=32) (z:=28849) (w:=9424) p3457x4_5 p3457x5_6
private theorem p3457x3_6 : Sum (page 3457) 96 96 232858 := join (a:=96) (n:=32) (m:=64) (z:=194585) (w:=38273) p3457x3_4 p3457x4_6
private theorem p3457x0_6 : Sum (page 3457) 0 192 10294 := join (a:=0) (n:=96) (m:=96) (z:=(-222564)) (w:=232858) p3457x0_3 p3457x3_6
private theorem p3457x6_7 : Sum (page 3457) 192 32 (-126688) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3457x7_8 : Sum (page 3457) 224 32 139853 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3457x8_9 : Sum (page 3457) 256 32 113507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3457x7_9 : Sum (page 3457) 224 64 253360 := join (a:=224) (n:=32) (m:=32) (z:=139853) (w:=113507) p3457x7_8 p3457x8_9
private theorem p3457x6_9 : Sum (page 3457) 192 96 126672 := join (a:=192) (n:=32) (m:=64) (z:=(-126688)) (w:=253360) p3457x6_7 p3457x7_9
private theorem p3457x9_10 : Sum (page 3457) 288 32 (-201516) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3457x10_11 : Sum (page 3457) 320 32 (-65043) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3457x9_11 : Sum (page 3457) 288 64 (-266559) := join (a:=288) (n:=32) (m:=32) (z:=(-201516)) (w:=(-65043)) p3457x9_10 p3457x10_11
private theorem p3457x11_12 : Sum (page 3457) 352 32 121020 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3457x12_13 : Sum (page 3457) 384 15 70831 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3457x11_13 : Sum (page 3457) 352 47 191851 := join (a:=352) (n:=32) (m:=15) (z:=121020) (w:=70831) p3457x11_12 p3457x12_13
private theorem p3457x9_13 : Sum (page 3457) 288 111 (-74708) := join (a:=288) (n:=64) (m:=47) (z:=(-266559)) (w:=191851) p3457x9_11 p3457x11_13
private theorem p3457x6_13 : Sum (page 3457) 192 207 51964 := join (a:=192) (n:=96) (m:=111) (z:=126672) (w:=(-74708)) p3457x6_9 p3457x9_13
private theorem p3457x0_13 : Sum (page 3457) 0 399 62258 := join (a:=0) (n:=192) (m:=207) (z:=10294) (w:=51964) p3457x0_6 p3457x6_13
private theorem r3457 : Mixed 3457 3458 := rect_one (certify (K:=707) (blocks:=399) (s:=3494) (t:=62258) (by decide +kernel) s3457x0_4 p3457x0_13 (by decide +kernel))
private theorem g3457 : Mixed 3458 3461 := from_sparse (skip_interval (n:=3) (w:=0x100602) (by decide +kernel))
private theorem s3461x0_1 : Sum (candidate 3461) 1 192 1064 := checked (by decide +kernel)
private theorem s3461x1_2 : Sum (candidate 3461) 193 192 (-5443) := checked (by decide +kernel)
private theorem s3461x0_2 : Sum (candidate 3461) 1 384 (-4379) := join (a:=1) (n:=192) (m:=192) (z:=1064) (w:=(-5443)) s3461x0_1 s3461x1_2
private theorem s3461x2_3 : Sum (candidate 3461) 385 192 (-1121) := checked (by decide +kernel)
private theorem s3461x3_4 : Sum (candidate 3461) 577 131 9041 := checked (by decide +kernel)
private theorem s3461x2_4 : Sum (candidate 3461) 385 323 7920 := join (a:=385) (n:=192) (m:=131) (z:=(-1121)) (w:=9041) s3461x2_3 s3461x3_4
private theorem s3461x0_4 : Sum (candidate 3461) 1 707 3541 := join (a:=1) (n:=384) (m:=323) (z:=(-4379)) (w:=7920) s3461x0_2 s3461x2_4
private theorem p3461x0_1 : Sum (page 3461) 0 32 266123 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3461x1_2 : Sum (page 3461) 32 32 (-214459) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3461x2_3 : Sum (page 3461) 64 32 (-273987) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3461x1_3 : Sum (page 3461) 32 64 (-488446) := join (a:=32) (n:=32) (m:=32) (z:=(-214459)) (w:=(-273987)) p3461x1_2 p3461x2_3
private theorem p3461x0_3 : Sum (page 3461) 0 96 (-222323) := join (a:=0) (n:=32) (m:=64) (z:=266123) (w:=(-488446)) p3461x0_1 p3461x1_3
private theorem p3461x3_4 : Sum (page 3461) 96 32 194332 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3461x4_5 : Sum (page 3461) 128 32 28846 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3461x5_6 : Sum (page 3461) 160 32 9446 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3461x4_6 : Sum (page 3461) 128 64 38292 := join (a:=128) (n:=32) (m:=32) (z:=28846) (w:=9446) p3461x4_5 p3461x5_6
private theorem p3461x3_6 : Sum (page 3461) 96 96 232624 := join (a:=96) (n:=32) (m:=64) (z:=194332) (w:=38292) p3461x3_4 p3461x4_6
private theorem p3461x0_6 : Sum (page 3461) 0 192 10301 := join (a:=0) (n:=96) (m:=96) (z:=(-222323)) (w:=232624) p3461x0_3 p3461x3_6
private theorem p3461x6_7 : Sum (page 3461) 192 32 (-126603) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3461x7_8 : Sum (page 3461) 224 32 139703 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3461x8_9 : Sum (page 3461) 256 32 113391 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3461x7_9 : Sum (page 3461) 224 64 253094 := join (a:=224) (n:=32) (m:=32) (z:=139703) (w:=113391) p3461x7_8 p3461x8_9
private theorem p3461x6_9 : Sum (page 3461) 192 96 126491 := join (a:=192) (n:=32) (m:=64) (z:=(-126603)) (w:=253094) p3461x6_7 p3461x7_9
private theorem p3461x9_10 : Sum (page 3461) 288 32 (-201326) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3461x10_11 : Sum (page 3461) 320 32 (-64952) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3461x9_11 : Sum (page 3461) 288 64 (-266278) := join (a:=288) (n:=32) (m:=32) (z:=(-201326)) (w:=(-64952)) p3461x9_10 p3461x10_11
private theorem p3461x11_12 : Sum (page 3461) 352 32 120932 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3461x12_13 : Sum (page 3461) 384 15 70765 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3461x11_13 : Sum (page 3461) 352 47 191697 := join (a:=352) (n:=32) (m:=15) (z:=120932) (w:=70765) p3461x11_12 p3461x12_13
private theorem p3461x9_13 : Sum (page 3461) 288 111 (-74581) := join (a:=288) (n:=64) (m:=47) (z:=(-266278)) (w:=191697) p3461x9_11 p3461x11_13
private theorem p3461x6_13 : Sum (page 3461) 192 207 51910 := join (a:=192) (n:=96) (m:=111) (z:=126491) (w:=(-74581)) p3461x6_9 p3461x9_13
private theorem p3461x0_13 : Sum (page 3461) 0 399 62211 := join (a:=0) (n:=192) (m:=207) (z:=10301) (w:=51910) p3461x0_6 p3461x6_13
private theorem r3461 : Mixed 3461 3462 := rect_one (certify (K:=707) (blocks:=399) (s:=3541) (t:=62211) (by decide +kernel) s3461x0_4 p3461x0_13 (by decide +kernel))
private theorem g3461 : Mixed 3462 3463 := from_sparse (skip_interval (n:=1) (w:=0x2) (by decide +kernel))
private theorem s3463x0_1 : Sum (candidate 3463) 1 192 1158 := checked (by decide +kernel)
private theorem s3463x1_2 : Sum (candidate 3463) 193 192 (-5303) := checked (by decide +kernel)
private theorem s3463x0_2 : Sum (candidate 3463) 1 384 (-4145) := join (a:=1) (n:=192) (m:=192) (z:=1158) (w:=(-5303)) s3463x0_1 s3463x1_2
private theorem s3463x2_3 : Sum (candidate 3463) 385 192 (-1402) := checked (by decide +kernel)
private theorem s3463x3_4 : Sum (candidate 3463) 577 130 8793 := checked (by decide +kernel)
private theorem s3463x2_4 : Sum (candidate 3463) 385 322 7391 := join (a:=385) (n:=192) (m:=130) (z:=(-1402)) (w:=8793) s3463x2_3 s3463x3_4
private theorem s3463x0_4 : Sum (candidate 3463) 1 706 3246 := join (a:=1) (n:=384) (m:=322) (z:=(-4145)) (w:=7391) s3463x0_2 s3463x2_4
private theorem p3463x0_1 : Sum (page 3463) 0 32 265964 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3463x1_2 : Sum (page 3463) 32 32 (-214395) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3463x2_3 : Sum (page 3463) 64 32 (-273807) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3463x1_3 : Sum (page 3463) 32 64 (-488202) := join (a:=32) (n:=32) (m:=32) (z:=(-214395)) (w:=(-273807)) p3463x1_2 p3463x2_3
private theorem p3463x0_3 : Sum (page 3463) 0 96 (-222238) := join (a:=0) (n:=32) (m:=64) (z:=265964) (w:=(-488202)) p3463x0_1 p3463x1_3
private theorem p3463x3_4 : Sum (page 3463) 96 32 194340 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3463x4_5 : Sum (page 3463) 128 32 28923 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3463x5_6 : Sum (page 3463) 160 32 9374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3463x4_6 : Sum (page 3463) 128 64 38297 := join (a:=128) (n:=32) (m:=32) (z:=28923) (w:=9374) p3463x4_5 p3463x5_6
private theorem p3463x3_6 : Sum (page 3463) 96 96 232637 := join (a:=96) (n:=32) (m:=64) (z:=194340) (w:=38297) p3463x3_4 p3463x4_6
private theorem p3463x0_6 : Sum (page 3463) 0 192 10399 := join (a:=0) (n:=96) (m:=96) (z:=(-222238)) (w:=232637) p3463x0_3 p3463x3_6
private theorem p3463x6_7 : Sum (page 3463) 192 32 (-126529) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3463x7_8 : Sum (page 3463) 224 32 139664 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3463x8_9 : Sum (page 3463) 256 32 113298 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3463x7_9 : Sum (page 3463) 224 64 252962 := join (a:=224) (n:=32) (m:=32) (z:=139664) (w:=113298) p3463x7_8 p3463x8_9
private theorem p3463x6_9 : Sum (page 3463) 192 96 126433 := join (a:=192) (n:=32) (m:=64) (z:=(-126529)) (w:=252962) p3463x6_7 p3463x7_9
private theorem p3463x9_10 : Sum (page 3463) 288 32 (-201161) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3463x10_11 : Sum (page 3463) 320 32 (-64875) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3463x9_11 : Sum (page 3463) 288 64 (-266036) := join (a:=288) (n:=32) (m:=32) (z:=(-201161)) (w:=(-64875)) p3463x9_10 p3463x10_11
private theorem p3463x11_12 : Sum (page 3463) 352 32 120891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3463x12_13 : Sum (page 3463) 384 15 70726 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3463x11_13 : Sum (page 3463) 352 47 191617 := join (a:=352) (n:=32) (m:=15) (z:=120891) (w:=70726) p3463x11_12 p3463x12_13
private theorem p3463x9_13 : Sum (page 3463) 288 111 (-74419) := join (a:=288) (n:=64) (m:=47) (z:=(-266036)) (w:=191617) p3463x9_11 p3463x11_13
private theorem p3463x6_13 : Sum (page 3463) 192 207 52014 := join (a:=192) (n:=96) (m:=111) (z:=126433) (w:=(-74419)) p3463x6_9 p3463x9_13
private theorem p3463x0_13 : Sum (page 3463) 0 399 62413 := join (a:=0) (n:=192) (m:=207) (z:=10399) (w:=52014) p3463x0_6 p3463x6_13
private theorem r3463 : Mixed 3463 3464 := rect_one (certify (K:=706) (blocks:=399) (s:=3246) (t:=62413) (by decide +kernel) s3463x0_4 p3463x0_13 (by decide +kernel))
private theorem g3463 : Mixed 3464 3467 := from_sparse (skip_interval (n:=3) (w:=0x81208) (by decide +kernel))
private theorem s3467x0_1 : Sum (candidate 3467) 1 192 1162 := checked (by decide +kernel)
private theorem s3467x1_2 : Sum (candidate 3467) 193 192 (-5588) := checked (by decide +kernel)
private theorem s3467x0_2 : Sum (candidate 3467) 1 384 (-4426) := join (a:=1) (n:=192) (m:=192) (z:=1162) (w:=(-5588)) s3467x0_1 s3467x1_2
private theorem s3467x2_3 : Sum (candidate 3467) 385 192 (-1224) := checked (by decide +kernel)
private theorem s3467x3_4 : Sum (candidate 3467) 577 129 8952 := checked (by decide +kernel)
private theorem s3467x2_4 : Sum (candidate 3467) 385 321 7728 := join (a:=385) (n:=192) (m:=129) (z:=(-1224)) (w:=8952) s3467x2_3 s3467x3_4
private theorem s3467x0_4 : Sum (candidate 3467) 1 705 3302 := join (a:=1) (n:=384) (m:=321) (z:=(-4426)) (w:=7728) s3467x0_2 s3467x2_4
private theorem p3467x0_1 : Sum (page 3467) 0 32 265725 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3467x1_2 : Sum (page 3467) 32 32 (-214115) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3467x2_3 : Sum (page 3467) 64 32 (-273615) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3467x1_3 : Sum (page 3467) 32 64 (-487730) := join (a:=32) (n:=32) (m:=32) (z:=(-214115)) (w:=(-273615)) p3467x1_2 p3467x2_3
private theorem p3467x0_3 : Sum (page 3467) 0 96 (-222005) := join (a:=0) (n:=32) (m:=64) (z:=265725) (w:=(-487730)) p3467x0_1 p3467x1_3
private theorem p3467x3_4 : Sum (page 3467) 96 32 194080 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3467x4_5 : Sum (page 3467) 128 32 28844 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3467x5_6 : Sum (page 3467) 160 32 9326 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3467x4_6 : Sum (page 3467) 128 64 38170 := join (a:=128) (n:=32) (m:=32) (z:=28844) (w:=9326) p3467x4_5 p3467x5_6
private theorem p3467x3_6 : Sum (page 3467) 96 96 232250 := join (a:=96) (n:=32) (m:=64) (z:=194080) (w:=38170) p3467x3_4 p3467x4_6
private theorem p3467x0_6 : Sum (page 3467) 0 192 10245 := join (a:=0) (n:=96) (m:=96) (z:=(-222005)) (w:=232250) p3467x0_3 p3467x3_6
private theorem p3467x6_7 : Sum (page 3467) 192 32 (-126291) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3467x7_8 : Sum (page 3467) 224 32 139431 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3467x8_9 : Sum (page 3467) 256 32 113236 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3467x7_9 : Sum (page 3467) 224 64 252667 := join (a:=224) (n:=32) (m:=32) (z:=139431) (w:=113236) p3467x7_8 p3467x8_9
private theorem p3467x6_9 : Sum (page 3467) 192 96 126376 := join (a:=192) (n:=32) (m:=64) (z:=(-126291)) (w:=252667) p3467x6_7 p3467x7_9
private theorem p3467x9_10 : Sum (page 3467) 288 32 (-200968) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3467x10_11 : Sum (page 3467) 320 32 (-64802) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3467x9_11 : Sum (page 3467) 288 64 (-265770) := join (a:=288) (n:=32) (m:=32) (z:=(-200968)) (w:=(-64802)) p3467x9_10 p3467x10_11
private theorem p3467x11_12 : Sum (page 3467) 352 32 120728 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3467x12_13 : Sum (page 3467) 384 15 70685 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3467x11_13 : Sum (page 3467) 352 47 191413 := join (a:=352) (n:=32) (m:=15) (z:=120728) (w:=70685) p3467x11_12 p3467x12_13
private theorem p3467x9_13 : Sum (page 3467) 288 111 (-74357) := join (a:=288) (n:=64) (m:=47) (z:=(-265770)) (w:=191413) p3467x9_11 p3467x11_13
private theorem p3467x6_13 : Sum (page 3467) 192 207 52019 := join (a:=192) (n:=96) (m:=111) (z:=126376) (w:=(-74357)) p3467x6_9 p3467x9_13
private theorem p3467x0_13 : Sum (page 3467) 0 399 62264 := join (a:=0) (n:=192) (m:=207) (z:=10245) (w:=52019) p3467x0_6 p3467x6_13
private theorem r3467 : Mixed 3467 3468 := rect_one (certify (K:=705) (blocks:=399) (s:=3302) (t:=62264) (by decide +kernel) s3467x0_4 p3467x0_13 (by decide +kernel))
private theorem g3467 : Mixed 3468 3469 := from_sparse (skip_interval (n:=1) (w:=0x4) (by decide +kernel))
private theorem s3469x0_1 : Sum (candidate 3469) 1 192 1413 := checked (by decide +kernel)
private theorem s3469x1_2 : Sum (candidate 3469) 193 192 (-5167) := checked (by decide +kernel)
private theorem s3469x0_2 : Sum (candidate 3469) 1 384 (-3754) := join (a:=1) (n:=192) (m:=192) (z:=1413) (w:=(-5167)) s3469x0_1 s3469x1_2
private theorem s3469x2_3 : Sum (candidate 3469) 385 192 (-1689) := checked (by decide +kernel)
private theorem s3469x3_4 : Sum (candidate 3469) 577 131 8930 := checked (by decide +kernel)
private theorem s3469x2_4 : Sum (candidate 3469) 385 323 7241 := join (a:=385) (n:=192) (m:=131) (z:=(-1689)) (w:=8930) s3469x2_3 s3469x3_4
private theorem s3469x0_4 : Sum (candidate 3469) 1 707 3487 := join (a:=1) (n:=384) (m:=323) (z:=(-3754)) (w:=7241) s3469x0_2 s3469x2_4
private theorem p3469x0_1 : Sum (page 3469) 0 32 265543 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3469x1_2 : Sum (page 3469) 32 32 (-213976) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3469x2_3 : Sum (page 3469) 64 32 (-273462) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3469x1_3 : Sum (page 3469) 32 64 (-487438) := join (a:=32) (n:=32) (m:=32) (z:=(-213976)) (w:=(-273462)) p3469x1_2 p3469x2_3
private theorem p3469x0_3 : Sum (page 3469) 0 96 (-221895) := join (a:=0) (n:=32) (m:=64) (z:=265543) (w:=(-487438)) p3469x0_1 p3469x1_3
private theorem p3469x3_4 : Sum (page 3469) 96 32 193891 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3469x4_5 : Sum (page 3469) 128 32 28833 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3469x5_6 : Sum (page 3469) 160 32 9374 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3469x4_6 : Sum (page 3469) 128 64 38207 := join (a:=128) (n:=32) (m:=32) (z:=28833) (w:=9374) p3469x4_5 p3469x5_6
private theorem p3469x3_6 : Sum (page 3469) 96 96 232098 := join (a:=96) (n:=32) (m:=64) (z:=193891) (w:=38207) p3469x3_4 p3469x4_6
private theorem p3469x0_6 : Sum (page 3469) 0 192 10203 := join (a:=0) (n:=96) (m:=96) (z:=(-221895)) (w:=232098) p3469x0_3 p3469x3_6
private theorem p3469x6_7 : Sum (page 3469) 192 32 (-126278) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3469x7_8 : Sum (page 3469) 224 32 139440 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3469x8_9 : Sum (page 3469) 256 32 113120 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3469x7_9 : Sum (page 3469) 224 64 252560 := join (a:=224) (n:=32) (m:=32) (z:=139440) (w:=113120) p3469x7_8 p3469x8_9
private theorem p3469x6_9 : Sum (page 3469) 192 96 126282 := join (a:=192) (n:=32) (m:=64) (z:=(-126278)) (w:=252560) p3469x6_7 p3469x7_9
private theorem p3469x9_10 : Sum (page 3469) 288 32 (-200819) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3469x10_11 : Sum (page 3469) 320 32 (-64797) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3469x9_11 : Sum (page 3469) 288 64 (-265616) := join (a:=288) (n:=32) (m:=32) (z:=(-200819)) (w:=(-64797)) p3469x9_10 p3469x10_11
private theorem p3469x11_12 : Sum (page 3469) 352 32 120747 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3469x12_13 : Sum (page 3469) 384 14 73477 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3469x11_13 : Sum (page 3469) 352 46 194224 := join (a:=352) (n:=32) (m:=14) (z:=120747) (w:=73477) p3469x11_12 p3469x12_13
private theorem p3469x9_13 : Sum (page 3469) 288 110 (-71392) := join (a:=288) (n:=64) (m:=46) (z:=(-265616)) (w:=194224) p3469x9_11 p3469x11_13
private theorem p3469x6_13 : Sum (page 3469) 192 206 54890 := join (a:=192) (n:=96) (m:=110) (z:=126282) (w:=(-71392)) p3469x6_9 p3469x9_13
private theorem p3469x0_13 : Sum (page 3469) 0 398 65093 := join (a:=0) (n:=192) (m:=206) (z:=10203) (w:=54890) p3469x0_6 p3469x6_13
private theorem r3469 : Mixed 3469 3470 := rect_one (certify (K:=707) (blocks:=398) (s:=3487) (t:=65093) (by decide +kernel) s3469x0_4 p3469x0_13 (by decide +kernel))
private theorem g3469 : Mixed 3470 3481 := from_sparse (skip_interval (n:=11) (w:=0x2062020181032020b8400602) (by decide +kernel))
private theorem s3481x0_1 : Sum (candidate 3481) 1 192 858 := checked (by decide +kernel)
private theorem s3481x1_2 : Sum (candidate 3481) 193 192 (-4933) := checked (by decide +kernel)
private theorem s3481x0_2 : Sum (candidate 3481) 1 384 (-4075) := join (a:=1) (n:=192) (m:=192) (z:=858) (w:=(-4933)) s3481x0_1 s3481x1_2
private theorem s3481x2_3 : Sum (candidate 3481) 385 192 (-1535) := checked (by decide +kernel)
private theorem s3481x3_4 : Sum (candidate 3481) 577 128 9172 := checked (by decide +kernel)
private theorem s3481x2_4 : Sum (candidate 3481) 385 320 7637 := join (a:=385) (n:=192) (m:=128) (z:=(-1535)) (w:=9172) s3481x2_3 s3481x3_4
private theorem s3481x0_4 : Sum (candidate 3481) 1 704 3562 := join (a:=1) (n:=384) (m:=320) (z:=(-4075)) (w:=7637) s3481x0_2 s3481x2_4
private theorem p3481x0_1 : Sum (page 3481) 0 32 264606 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3481x1_2 : Sum (page 3481) 32 32 (-213282) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3481x2_3 : Sum (page 3481) 64 32 (-272487) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3481x1_3 : Sum (page 3481) 32 64 (-485769) := join (a:=32) (n:=32) (m:=32) (z:=(-213282)) (w:=(-272487)) p3481x1_2 p3481x2_3
private theorem p3481x0_3 : Sum (page 3481) 0 96 (-221163) := join (a:=0) (n:=32) (m:=64) (z:=264606) (w:=(-485769)) p3481x0_1 p3481x1_3
private theorem p3481x3_4 : Sum (page 3481) 96 32 193299 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3481x4_5 : Sum (page 3481) 128 32 28658 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3481x5_6 : Sum (page 3481) 160 32 9328 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3481x4_6 : Sum (page 3481) 128 64 37986 := join (a:=128) (n:=32) (m:=32) (z:=28658) (w:=9328) p3481x4_5 p3481x5_6
private theorem p3481x3_6 : Sum (page 3481) 96 96 231285 := join (a:=96) (n:=32) (m:=64) (z:=193299) (w:=37986) p3481x3_4 p3481x4_6
private theorem p3481x0_6 : Sum (page 3481) 0 192 10122 := join (a:=0) (n:=96) (m:=96) (z:=(-221163)) (w:=231285) p3481x0_3 p3481x3_6
private theorem p3481x6_7 : Sum (page 3481) 192 32 (-125884) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3481x7_8 : Sum (page 3481) 224 32 138864 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3481x8_9 : Sum (page 3481) 256 32 112782 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3481x7_9 : Sum (page 3481) 224 64 251646 := join (a:=224) (n:=32) (m:=32) (z:=138864) (w:=112782) p3481x7_8 p3481x8_9
private theorem p3481x6_9 : Sum (page 3481) 192 96 125762 := join (a:=192) (n:=32) (m:=64) (z:=(-125884)) (w:=251646) p3481x6_7 p3481x7_9
private theorem p3481x9_10 : Sum (page 3481) 288 32 (-200088) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3481x10_11 : Sum (page 3481) 320 32 (-64497) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3481x9_11 : Sum (page 3481) 288 64 (-264585) := join (a:=288) (n:=32) (m:=32) (z:=(-200088)) (w:=(-64497)) p3481x9_10 p3481x10_11
private theorem p3481x11_12 : Sum (page 3481) 352 32 120256 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3481x12_13 : Sum (page 3481) 384 14 73172 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3481x11_13 : Sum (page 3481) 352 46 193428 := join (a:=352) (n:=32) (m:=14) (z:=120256) (w:=73172) p3481x11_12 p3481x12_13
private theorem p3481x9_13 : Sum (page 3481) 288 110 (-71157) := join (a:=288) (n:=64) (m:=46) (z:=(-264585)) (w:=193428) p3481x9_11 p3481x11_13
private theorem p3481x6_13 : Sum (page 3481) 192 206 54605 := join (a:=192) (n:=96) (m:=110) (z:=125762) (w:=(-71157)) p3481x6_9 p3481x9_13
private theorem p3481x0_13 : Sum (page 3481) 0 398 64727 := join (a:=0) (n:=192) (m:=206) (z:=10122) (w:=54605) p3481x0_6 p3481x6_13
private theorem r3481 : Mixed 3481 3482 := rect_one (certify (K:=704) (blocks:=398) (s:=3562) (t:=64727) (by decide +kernel) s3481x0_4 p3481x0_13 (by decide +kernel))
private theorem g3481 : Mixed 3482 3491 := from_sparse (skip_interval (n:=9) (w:=0x2018801602028105602) (by decide +kernel))
private theorem s3491x0_1 : Sum (candidate 3491) 1 192 660 := checked (by decide +kernel)
private theorem s3491x1_2 : Sum (candidate 3491) 193 192 (-4349) := checked (by decide +kernel)
private theorem s3491x0_2 : Sum (candidate 3491) 1 384 (-3689) := join (a:=1) (n:=192) (m:=192) (z:=660) (w:=(-4349)) s3491x0_1 s3491x1_2
private theorem s3491x2_3 : Sum (candidate 3491) 385 192 (-1825) := checked (by decide +kernel)
private theorem s3491x3_4 : Sum (candidate 3491) 577 128 9214 := checked (by decide +kernel)
private theorem s3491x2_4 : Sum (candidate 3491) 385 320 7389 := join (a:=385) (n:=192) (m:=128) (z:=(-1825)) (w:=9214) s3491x2_3 s3491x3_4
private theorem s3491x0_4 : Sum (candidate 3491) 1 704 3700 := join (a:=1) (n:=384) (m:=320) (z:=(-3689)) (w:=7389) s3491x0_2 s3491x2_4
private theorem p3491x0_1 : Sum (page 3491) 0 32 263914 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3491x1_2 : Sum (page 3491) 32 32 (-212600) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3491x2_3 : Sum (page 3491) 64 32 (-271760) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3491x1_3 : Sum (page 3491) 32 64 (-484360) := join (a:=32) (n:=32) (m:=32) (z:=(-212600)) (w:=(-271760)) p3491x1_2 p3491x2_3
private theorem p3491x0_3 : Sum (page 3491) 0 96 (-220446) := join (a:=0) (n:=32) (m:=64) (z:=263914) (w:=(-484360)) p3491x0_1 p3491x1_3
private theorem p3491x3_4 : Sum (page 3491) 96 32 192653 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3491x4_5 : Sum (page 3491) 128 32 28628 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3491x5_6 : Sum (page 3491) 160 32 9323 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3491x4_6 : Sum (page 3491) 128 64 37951 := join (a:=128) (n:=32) (m:=32) (z:=28628) (w:=9323) p3491x4_5 p3491x5_6
private theorem p3491x3_6 : Sum (page 3491) 96 96 230604 := join (a:=96) (n:=32) (m:=64) (z:=192653) (w:=37951) p3491x3_4 p3491x4_6
private theorem p3491x0_6 : Sum (page 3491) 0 192 10158 := join (a:=0) (n:=96) (m:=96) (z:=(-220446)) (w:=230604) p3491x0_3 p3491x3_6
private theorem p3491x6_7 : Sum (page 3491) 192 32 (-125512) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3491x7_8 : Sum (page 3491) 224 32 138507 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3491x8_9 : Sum (page 3491) 256 32 112395 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3491x7_9 : Sum (page 3491) 224 64 250902 := join (a:=224) (n:=32) (m:=32) (z:=138507) (w:=112395) p3491x7_8 p3491x8_9
private theorem p3491x6_9 : Sum (page 3491) 192 96 125390 := join (a:=192) (n:=32) (m:=64) (z:=(-125512)) (w:=250902) p3491x6_7 p3491x7_9
private theorem p3491x9_10 : Sum (page 3491) 288 32 (-199520) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3491x10_11 : Sum (page 3491) 320 32 (-64372) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3491x9_11 : Sum (page 3491) 288 64 (-263892) := join (a:=288) (n:=32) (m:=32) (z:=(-199520)) (w:=(-64372)) p3491x9_10 p3491x10_11
private theorem p3491x11_12 : Sum (page 3491) 352 32 119928 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3491x12_13 : Sum (page 3491) 384 13 64557 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3491x11_13 : Sum (page 3491) 352 45 184485 := join (a:=352) (n:=32) (m:=13) (z:=119928) (w:=64557) p3491x11_12 p3491x12_13
private theorem p3491x9_13 : Sum (page 3491) 288 109 (-79407) := join (a:=288) (n:=64) (m:=45) (z:=(-263892)) (w:=184485) p3491x9_11 p3491x11_13
private theorem p3491x6_13 : Sum (page 3491) 192 205 45983 := join (a:=192) (n:=96) (m:=109) (z:=125390) (w:=(-79407)) p3491x6_9 p3491x9_13
private theorem p3491x0_13 : Sum (page 3491) 0 397 56141 := join (a:=0) (n:=192) (m:=205) (z:=10158) (w:=45983) p3491x0_6 p3491x6_13
private theorem r3491 : Mixed 3491 3492 := rect_one (certify (K:=704) (blocks:=397) (s:=3700) (t:=56141) (by decide +kernel) s3491x0_4 p3491x0_13 (by decide +kernel))
private theorem g3491 : Mixed 3492 3499 := from_sparse (skip_interval (n:=7) (w:=0x81a08018080e04) (by decide +kernel))
private theorem s3499x0_1 : Sum (candidate 3499) 1 192 496 := checked (by decide +kernel)
private theorem s3499x1_2 : Sum (candidate 3499) 193 192 (-4247) := checked (by decide +kernel)
private theorem s3499x0_2 : Sum (candidate 3499) 1 384 (-3751) := join (a:=1) (n:=192) (m:=192) (z:=496) (w:=(-4247)) s3499x0_1 s3499x1_2
private theorem s3499x2_3 : Sum (candidate 3499) 385 192 (-2014) := checked (by decide +kernel)
private theorem s3499x3_4 : Sum (candidate 3499) 577 127 9335 := checked (by decide +kernel)
private theorem s3499x2_4 : Sum (candidate 3499) 385 319 7321 := join (a:=385) (n:=192) (m:=127) (z:=(-2014)) (w:=9335) s3499x2_3 s3499x3_4
private theorem s3499x0_4 : Sum (candidate 3499) 1 703 3570 := join (a:=1) (n:=384) (m:=319) (z:=(-3751)) (w:=7321) s3499x0_2 s3499x2_4
private theorem p3499x0_1 : Sum (page 3499) 0 32 263278 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3499x1_2 : Sum (page 3499) 32 32 (-212209) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3499x2_3 : Sum (page 3499) 64 32 (-271045) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3499x1_3 : Sum (page 3499) 32 64 (-483254) := join (a:=32) (n:=32) (m:=32) (z:=(-212209)) (w:=(-271045)) p3499x1_2 p3499x2_3
private theorem p3499x0_3 : Sum (page 3499) 0 96 (-219976) := join (a:=0) (n:=32) (m:=64) (z:=263278) (w:=(-483254)) p3499x0_1 p3499x1_3
private theorem p3499x3_4 : Sum (page 3499) 96 32 192263 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3499x4_5 : Sum (page 3499) 128 32 28569 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3499x5_6 : Sum (page 3499) 160 32 9266 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3499x4_6 : Sum (page 3499) 128 64 37835 := join (a:=128) (n:=32) (m:=32) (z:=28569) (w:=9266) p3499x4_5 p3499x5_6
private theorem p3499x3_6 : Sum (page 3499) 96 96 230098 := join (a:=96) (n:=32) (m:=64) (z:=192263) (w:=37835) p3499x3_4 p3499x4_6
private theorem p3499x0_6 : Sum (page 3499) 0 192 10122 := join (a:=0) (n:=96) (m:=96) (z:=(-219976)) (w:=230098) p3499x0_3 p3499x3_6
private theorem p3499x6_7 : Sum (page 3499) 192 32 (-125220) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3499x7_8 : Sum (page 3499) 224 32 138159 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3499x8_9 : Sum (page 3499) 256 32 112248 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3499x7_9 : Sum (page 3499) 224 64 250407 := join (a:=224) (n:=32) (m:=32) (z:=138159) (w:=112248) p3499x7_8 p3499x8_9
private theorem p3499x6_9 : Sum (page 3499) 192 96 125187 := join (a:=192) (n:=32) (m:=64) (z:=(-125220)) (w:=250407) p3499x6_7 p3499x7_9
private theorem p3499x9_10 : Sum (page 3499) 288 32 (-199055) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3499x10_11 : Sum (page 3499) 320 32 (-64206) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3499x9_11 : Sum (page 3499) 288 64 (-263261) := join (a:=288) (n:=32) (m:=32) (z:=(-199055)) (w:=(-64206)) p3499x9_10 p3499x10_11
private theorem p3499x11_12 : Sum (page 3499) 352 32 119706 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3499x12_13 : Sum (page 3499) 384 13 64432 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3499x11_13 : Sum (page 3499) 352 45 184138 := join (a:=352) (n:=32) (m:=13) (z:=119706) (w:=64432) p3499x11_12 p3499x12_13
private theorem p3499x9_13 : Sum (page 3499) 288 109 (-79123) := join (a:=288) (n:=64) (m:=45) (z:=(-263261)) (w:=184138) p3499x9_11 p3499x11_13
private theorem p3499x6_13 : Sum (page 3499) 192 205 46064 := join (a:=192) (n:=96) (m:=109) (z:=125187) (w:=(-79123)) p3499x6_9 p3499x9_13
private theorem p3499x0_13 : Sum (page 3499) 0 397 56186 := join (a:=0) (n:=192) (m:=205) (z:=10122) (w:=46064) p3499x0_6 p3499x6_13
private theorem r3499 : Mixed 3499 3500 := rect_one (certify (K:=703) (blocks:=397) (s:=3570) (t:=56186) (by decide +kernel) s3499x0_4 p3499x0_13 (by decide +kernel))
private theorem g3499 : Mixed 3500 3511 := from_sparse (skip_interval (n:=11) (w:=0x83a04018080a100f8081204) (by decide +kernel))
private theorem s3511x0_1 : Sum (candidate 3511) 1 192 384 := checked (by decide +kernel)
private theorem s3511x1_2 : Sum (candidate 3511) 193 192 (-4187) := checked (by decide +kernel)
private theorem s3511x0_2 : Sum (candidate 3511) 1 384 (-3803) := join (a:=1) (n:=192) (m:=192) (z:=384) (w:=(-4187)) s3511x0_1 s3511x1_2
private theorem s3511x2_3 : Sum (candidate 3511) 385 192 (-1762) := checked (by decide +kernel)
private theorem s3511x3_4 : Sum (candidate 3511) 577 126 9462 := checked (by decide +kernel)
private theorem s3511x2_4 : Sum (candidate 3511) 385 318 7700 := join (a:=385) (n:=192) (m:=126) (z:=(-1762)) (w:=9462) s3511x2_3 s3511x3_4
private theorem s3511x0_4 : Sum (candidate 3511) 1 702 3897 := join (a:=1) (n:=384) (m:=318) (z:=(-3803)) (w:=7700) s3511x0_2 s3511x2_4
private theorem p3511x0_1 : Sum (page 3511) 0 32 262287 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3511x1_2 : Sum (page 3511) 32 32 (-211352) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3511x2_3 : Sum (page 3511) 64 32 (-270186) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3511x1_3 : Sum (page 3511) 32 64 (-481538) := join (a:=32) (n:=32) (m:=32) (z:=(-211352)) (w:=(-270186)) p3511x1_2 p3511x2_3
private theorem p3511x0_3 : Sum (page 3511) 0 96 (-219251) := join (a:=0) (n:=32) (m:=64) (z:=262287) (w:=(-481538)) p3511x0_1 p3511x1_3
private theorem p3511x3_4 : Sum (page 3511) 96 32 191601 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3511x4_5 : Sum (page 3511) 128 32 28426 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3511x5_6 : Sum (page 3511) 160 32 9306 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3511x4_6 : Sum (page 3511) 128 64 37732 := join (a:=128) (n:=32) (m:=32) (z:=28426) (w:=9306) p3511x4_5 p3511x5_6
private theorem p3511x3_6 : Sum (page 3511) 96 96 229333 := join (a:=96) (n:=32) (m:=64) (z:=191601) (w:=37732) p3511x3_4 p3511x4_6
private theorem p3511x0_6 : Sum (page 3511) 0 192 10082 := join (a:=0) (n:=96) (m:=96) (z:=(-219251)) (w:=229333) p3511x0_3 p3511x3_6
private theorem p3511x6_7 : Sum (page 3511) 192 32 (-124729) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3511x7_8 : Sum (page 3511) 224 32 137725 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3511x8_9 : Sum (page 3511) 256 32 111739 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3511x7_9 : Sum (page 3511) 224 64 249464 := join (a:=224) (n:=32) (m:=32) (z:=137725) (w:=111739) p3511x7_8 p3511x8_9
private theorem p3511x6_9 : Sum (page 3511) 192 96 124735 := join (a:=192) (n:=32) (m:=64) (z:=(-124729)) (w:=249464) p3511x6_7 p3511x7_9
private theorem p3511x9_10 : Sum (page 3511) 288 32 (-198467) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3511x10_11 : Sum (page 3511) 320 32 (-63960) := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3511x9_11 : Sum (page 3511) 288 64 (-262427) := join (a:=288) (n:=32) (m:=32) (z:=(-198467)) (w:=(-63960)) p3511x9_10 p3511x10_11
private theorem p3511x11_12 : Sum (page 3511) 352 32 119160 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3511x12_13 : Sum (page 3511) 384 12 47376 := page_batch Pack.uWord_ok Pack.vWord_ok Pack.mask_ok (by decide) (by decide +kernel)
private theorem p3511x11_13 : Sum (page 3511) 352 44 166536 := join (a:=352) (n:=32) (m:=12) (z:=119160) (w:=47376) p3511x11_12 p3511x12_13
private theorem p3511x9_13 : Sum (page 3511) 288 108 (-95891) := join (a:=288) (n:=64) (m:=44) (z:=(-262427)) (w:=166536) p3511x9_11 p3511x11_13
private theorem p3511x6_13 : Sum (page 3511) 192 204 28844 := join (a:=192) (n:=96) (m:=108) (z:=124735) (w:=(-95891)) p3511x6_9 p3511x9_13
private theorem p3511x0_13 : Sum (page 3511) 0 396 38926 := join (a:=0) (n:=192) (m:=204) (z:=10082) (w:=28844) p3511x0_6 p3511x6_13
private theorem r3511 : Mixed 3511 3512 := rect_one (certify (K:=702) (blocks:=396) (s:=3897) (t:=38926) (by decide +kernel) s3511x0_4 p3511x0_13 (by decide +kernel))
private theorem g3511 : Mixed 3512 3517 := from_sparse (skip_interval (n:=5) (w:=0x4028080608) (by decide +kernel))
private theorem h0_1 : Mixed 3121 3122 := r3121
private theorem h1_2 : Mixed 3122 3125 := g3121
private theorem h2_3 : Mixed 3125 3126 := r3125
private theorem h1_3 : Mixed 3122 3126 := mixed_join (b:=3125) h1_2 h2_3
private theorem h0_3 : Mixed 3121 3126 := mixed_join (b:=3122) h0_1 h1_3
private theorem h3_4 : Mixed 3126 3137 := g3125
private theorem h4_5 : Mixed 3137 3138 := r3137
private theorem h5_6 : Mixed 3138 3163 := g3137
private theorem h4_6 : Mixed 3137 3163 := mixed_join (b:=3138) h4_5 h5_6
private theorem h3_6 : Mixed 3126 3163 := mixed_join (b:=3137) h3_4 h4_6
private theorem h0_6 : Mixed 3121 3163 := mixed_join (b:=3126) h0_3 h3_6
private theorem h6_7 : Mixed 3163 3164 := r3163
private theorem h7_8 : Mixed 3164 3167 := g3163
private theorem h8_9 : Mixed 3167 3168 := r3167
private theorem h7_9 : Mixed 3164 3168 := mixed_join (b:=3167) h7_8 h8_9
private theorem h6_9 : Mixed 3163 3168 := mixed_join (b:=3164) h6_7 h7_9
private theorem h9_10 : Mixed 3168 3169 := g3167
private theorem h10_11 : Mixed 3169 3170 := r3169
private theorem h11_12 : Mixed 3170 3181 := g3169
private theorem h10_12 : Mixed 3169 3181 := mixed_join (b:=3170) h10_11 h11_12
private theorem h9_12 : Mixed 3168 3181 := mixed_join (b:=3169) h9_10 h10_12
private theorem h6_12 : Mixed 3163 3181 := mixed_join (b:=3168) h6_9 h9_12
private theorem h0_12 : Mixed 3121 3181 := mixed_join (b:=3163) h0_6 h6_12
private theorem h12_13 : Mixed 3181 3182 := r3181
private theorem h13_14 : Mixed 3182 3187 := g3181
private theorem h14_15 : Mixed 3187 3188 := r3187
private theorem h13_15 : Mixed 3182 3188 := mixed_join (b:=3187) h13_14 h14_15
private theorem h12_15 : Mixed 3181 3188 := mixed_join (b:=3182) h12_13 h13_15
private theorem h15_16 : Mixed 3188 3191 := g3187
private theorem h16_17 : Mixed 3191 3192 := r3191
private theorem h17_18 : Mixed 3192 3203 := g3191
private theorem h16_18 : Mixed 3191 3203 := mixed_join (b:=3192) h16_17 h17_18
private theorem h15_18 : Mixed 3188 3203 := mixed_join (b:=3191) h15_16 h16_18
private theorem h12_18 : Mixed 3181 3203 := mixed_join (b:=3188) h12_15 h15_18
private theorem h18_19 : Mixed 3203 3204 := r3203
private theorem h19_20 : Mixed 3204 3209 := g3203
private theorem h20_21 : Mixed 3209 3210 := r3209
private theorem h19_21 : Mixed 3204 3210 := mixed_join (b:=3209) h19_20 h20_21
private theorem h18_21 : Mixed 3203 3210 := mixed_join (b:=3204) h18_19 h19_21
private theorem h21_22 : Mixed 3210 3217 := g3209
private theorem h22_23 : Mixed 3217 3218 := r3217
private theorem h23_24 : Mixed 3218 3221 := g3217
private theorem h22_24 : Mixed 3217 3221 := mixed_join (b:=3218) h22_23 h23_24
private theorem h21_24 : Mixed 3210 3221 := mixed_join (b:=3217) h21_22 h22_24
private theorem h18_24 : Mixed 3203 3221 := mixed_join (b:=3210) h18_21 h21_24
private theorem h12_24 : Mixed 3181 3221 := mixed_join (b:=3203) h12_18 h18_24
private theorem h0_24 : Mixed 3121 3221 := mixed_join (b:=3181) h0_12 h12_24
private theorem h24_25 : Mixed 3221 3222 := r3221
private theorem h25_26 : Mixed 3222 3229 := g3221
private theorem h26_27 : Mixed 3229 3230 := r3229
private theorem h25_27 : Mixed 3222 3230 := mixed_join (b:=3229) h25_26 h26_27
private theorem h24_27 : Mixed 3221 3230 := mixed_join (b:=3222) h24_25 h25_27
private theorem h27_28 : Mixed 3230 3251 := g3229
private theorem h28_29 : Mixed 3251 3252 := r3251
private theorem h29_30 : Mixed 3252 3253 := g3251
private theorem h28_30 : Mixed 3251 3253 := mixed_join (b:=3252) h28_29 h29_30
private theorem h27_30 : Mixed 3230 3253 := mixed_join (b:=3251) h27_28 h28_30
private theorem h24_30 : Mixed 3221 3253 := mixed_join (b:=3230) h24_27 h27_30
private theorem h30_31 : Mixed 3253 3254 := r3253
private theorem h31_32 : Mixed 3254 3257 := g3253
private theorem h32_33 : Mixed 3257 3258 := r3257
private theorem h31_33 : Mixed 3254 3258 := mixed_join (b:=3257) h31_32 h32_33
private theorem h30_33 : Mixed 3253 3258 := mixed_join (b:=3254) h30_31 h31_33
private theorem h33_34 : Mixed 3258 3259 := g3257
private theorem h34_35 : Mixed 3259 3260 := r3259
private theorem h35_36 : Mixed 3260 3271 := g3259
private theorem h34_36 : Mixed 3259 3271 := mixed_join (b:=3260) h34_35 h35_36
private theorem h33_36 : Mixed 3258 3271 := mixed_join (b:=3259) h33_34 h34_36
private theorem h30_36 : Mixed 3253 3271 := mixed_join (b:=3258) h30_33 h33_36
private theorem h24_36 : Mixed 3221 3271 := mixed_join (b:=3253) h24_30 h30_36
private theorem h36_37 : Mixed 3271 3272 := r3271
private theorem h37_38 : Mixed 3272 3299 := g3271
private theorem h38_39 : Mixed 3299 3300 := r3299
private theorem h37_39 : Mixed 3272 3300 := mixed_join (b:=3299) h37_38 h38_39
private theorem h36_39 : Mixed 3271 3300 := mixed_join (b:=3272) h36_37 h37_39
private theorem h39_40 : Mixed 3300 3301 := g3299
private theorem h40_41 : Mixed 3301 3302 := r3301
private theorem h41_42 : Mixed 3302 3307 := g3301
private theorem h40_42 : Mixed 3301 3307 := mixed_join (b:=3302) h40_41 h41_42
private theorem h39_42 : Mixed 3300 3307 := mixed_join (b:=3301) h39_40 h40_42
private theorem h36_42 : Mixed 3271 3307 := mixed_join (b:=3300) h36_39 h39_42
private theorem h42_43 : Mixed 3307 3308 := r3307
private theorem h43_44 : Mixed 3308 3313 := g3307
private theorem h44_45 : Mixed 3313 3314 := r3313
private theorem h43_45 : Mixed 3308 3314 := mixed_join (b:=3313) h43_44 h44_45
private theorem h42_45 : Mixed 3307 3314 := mixed_join (b:=3308) h42_43 h43_45
private theorem h45_46 : Mixed 3314 3319 := g3313
private theorem h46_47 : Mixed 3319 3320 := r3319
private theorem h47_48 : Mixed 3320 3323 := g3319
private theorem h46_48 : Mixed 3319 3323 := mixed_join (b:=3320) h46_47 h47_48
private theorem h45_48 : Mixed 3314 3323 := mixed_join (b:=3319) h45_46 h46_48
private theorem h42_48 : Mixed 3307 3323 := mixed_join (b:=3314) h42_45 h45_48
private theorem h36_48 : Mixed 3271 3323 := mixed_join (b:=3307) h36_42 h42_48
private theorem h24_48 : Mixed 3221 3323 := mixed_join (b:=3271) h24_36 h36_48
private theorem h0_48 : Mixed 3121 3323 := mixed_join (b:=3221) h0_24 h24_48
private theorem h48_49 : Mixed 3323 3324 := r3323
private theorem h49_50 : Mixed 3324 3329 := g3323
private theorem h50_51 : Mixed 3329 3330 := r3329
private theorem h49_51 : Mixed 3324 3330 := mixed_join (b:=3329) h49_50 h50_51
private theorem h48_51 : Mixed 3323 3330 := mixed_join (b:=3324) h48_49 h49_51
private theorem h51_52 : Mixed 3330 3331 := g3329
private theorem h52_53 : Mixed 3331 3332 := r3331
private theorem h53_54 : Mixed 3332 3343 := g3331
private theorem h52_54 : Mixed 3331 3343 := mixed_join (b:=3332) h52_53 h53_54
private theorem h51_54 : Mixed 3330 3343 := mixed_join (b:=3331) h51_52 h52_54
private theorem h48_54 : Mixed 3323 3343 := mixed_join (b:=3330) h48_51 h51_54
private theorem h54_55 : Mixed 3343 3344 := r3343
private theorem h55_56 : Mixed 3344 3347 := g3343
private theorem h56_57 : Mixed 3347 3348 := r3347
private theorem h55_57 : Mixed 3344 3348 := mixed_join (b:=3347) h55_56 h56_57
private theorem h54_57 : Mixed 3343 3348 := mixed_join (b:=3344) h54_55 h55_57
private theorem h57_58 : Mixed 3348 3359 := g3347
private theorem h58_59 : Mixed 3359 3360 := r3359
private theorem h59_60 : Mixed 3360 3361 := g3359
private theorem h58_60 : Mixed 3359 3361 := mixed_join (b:=3360) h58_59 h59_60
private theorem h57_60 : Mixed 3348 3361 := mixed_join (b:=3359) h57_58 h58_60
private theorem h54_60 : Mixed 3343 3361 := mixed_join (b:=3348) h54_57 h57_60
private theorem h48_60 : Mixed 3323 3361 := mixed_join (b:=3343) h48_54 h54_60
private theorem h60_61 : Mixed 3361 3362 := r3361
private theorem h61_62 : Mixed 3362 3371 := g3361
private theorem h62_63 : Mixed 3371 3372 := r3371
private theorem h61_63 : Mixed 3362 3372 := mixed_join (b:=3371) h61_62 h62_63
private theorem h60_63 : Mixed 3361 3372 := mixed_join (b:=3362) h60_61 h61_63
private theorem h63_64 : Mixed 3372 3373 := g3371
private theorem h64_65 : Mixed 3373 3374 := r3373
private theorem h65_66 : Mixed 3374 3389 := g3373
private theorem h64_66 : Mixed 3373 3389 := mixed_join (b:=3374) h64_65 h65_66
private theorem h63_66 : Mixed 3372 3389 := mixed_join (b:=3373) h63_64 h64_66
private theorem h60_66 : Mixed 3361 3389 := mixed_join (b:=3372) h60_63 h63_66
private theorem h66_67 : Mixed 3389 3390 := r3389
private theorem h67_68 : Mixed 3390 3391 := g3389
private theorem h68_69 : Mixed 3391 3392 := r3391
private theorem h67_69 : Mixed 3390 3392 := mixed_join (b:=3391) h67_68 h68_69
private theorem h66_69 : Mixed 3389 3392 := mixed_join (b:=3390) h66_67 h67_69
private theorem h69_70 : Mixed 3392 3407 := g3391
private theorem h70_71 : Mixed 3407 3408 := r3407
private theorem h71_72 : Mixed 3408 3413 := g3407
private theorem h70_72 : Mixed 3407 3413 := mixed_join (b:=3408) h70_71 h71_72
private theorem h69_72 : Mixed 3392 3413 := mixed_join (b:=3407) h69_70 h70_72
private theorem h66_72 : Mixed 3389 3413 := mixed_join (b:=3392) h66_69 h69_72
private theorem h60_72 : Mixed 3361 3413 := mixed_join (b:=3389) h60_66 h66_72
private theorem h48_72 : Mixed 3323 3413 := mixed_join (b:=3361) h48_60 h60_72
private theorem h72_73 : Mixed 3413 3414 := r3413
private theorem h73_74 : Mixed 3414 3433 := g3413
private theorem h74_75 : Mixed 3433 3434 := r3433
private theorem h73_75 : Mixed 3414 3434 := mixed_join (b:=3433) h73_74 h74_75
private theorem h72_75 : Mixed 3413 3434 := mixed_join (b:=3414) h72_73 h73_75
private theorem h75_76 : Mixed 3434 3449 := g3433
private theorem h76_77 : Mixed 3449 3450 := r3449
private theorem h77_78 : Mixed 3450 3457 := g3449
private theorem h76_78 : Mixed 3449 3457 := mixed_join (b:=3450) h76_77 h77_78
private theorem h75_78 : Mixed 3434 3457 := mixed_join (b:=3449) h75_76 h76_78
private theorem h72_78 : Mixed 3413 3457 := mixed_join (b:=3434) h72_75 h75_78
private theorem h78_79 : Mixed 3457 3458 := r3457
private theorem h79_80 : Mixed 3458 3461 := g3457
private theorem h80_81 : Mixed 3461 3462 := r3461
private theorem h79_81 : Mixed 3458 3462 := mixed_join (b:=3461) h79_80 h80_81
private theorem h78_81 : Mixed 3457 3462 := mixed_join (b:=3458) h78_79 h79_81
private theorem h81_82 : Mixed 3462 3463 := g3461
private theorem h82_83 : Mixed 3463 3464 := r3463
private theorem h83_84 : Mixed 3464 3467 := g3463
private theorem h82_84 : Mixed 3463 3467 := mixed_join (b:=3464) h82_83 h83_84
private theorem h81_84 : Mixed 3462 3467 := mixed_join (b:=3463) h81_82 h82_84
private theorem h78_84 : Mixed 3457 3467 := mixed_join (b:=3462) h78_81 h81_84
private theorem h72_84 : Mixed 3413 3467 := mixed_join (b:=3457) h72_78 h78_84
private theorem h84_85 : Mixed 3467 3468 := r3467
private theorem h85_86 : Mixed 3468 3469 := g3467
private theorem h86_87 : Mixed 3469 3470 := r3469
private theorem h85_87 : Mixed 3468 3470 := mixed_join (b:=3469) h85_86 h86_87
private theorem h84_87 : Mixed 3467 3470 := mixed_join (b:=3468) h84_85 h85_87
private theorem h87_88 : Mixed 3470 3481 := g3469
private theorem h88_89 : Mixed 3481 3482 := r3481
private theorem h89_90 : Mixed 3482 3491 := g3481
private theorem h88_90 : Mixed 3481 3491 := mixed_join (b:=3482) h88_89 h89_90
private theorem h87_90 : Mixed 3470 3491 := mixed_join (b:=3481) h87_88 h88_90
private theorem h84_90 : Mixed 3467 3491 := mixed_join (b:=3470) h84_87 h87_90
private theorem h90_91 : Mixed 3491 3492 := r3491
private theorem h91_92 : Mixed 3492 3499 := g3491
private theorem h92_93 : Mixed 3499 3500 := r3499
private theorem h91_93 : Mixed 3492 3500 := mixed_join (b:=3499) h91_92 h92_93
private theorem h90_93 : Mixed 3491 3500 := mixed_join (b:=3492) h90_91 h91_93
private theorem h93_94 : Mixed 3500 3511 := g3499
private theorem h94_95 : Mixed 3511 3512 := r3511
private theorem h95_96 : Mixed 3512 3517 := g3511
private theorem h94_96 : Mixed 3511 3517 := mixed_join (b:=3512) h94_95 h95_96
private theorem h93_96 : Mixed 3500 3517 := mixed_join (b:=3511) h93_94 h94_96
private theorem h90_96 : Mixed 3491 3517 := mixed_join (b:=3500) h90_93 h93_96
private theorem h84_96 : Mixed 3467 3517 := mixed_join (b:=3491) h84_90 h90_96
private theorem h72_96 : Mixed 3413 3517 := mixed_join (b:=3467) h72_84 h84_96
private theorem h48_96 : Mixed 3323 3517 := mixed_join (b:=3413) h48_72 h72_96
private theorem h0_96 : Mixed 3121 3517 := mixed_join (b:=3323) h0_48 h48_96
public theorem rows : Mixed 3121 3517 := h0_96
end ButheNumeric.Rect.RectGroup010
